/-
Maps to the circle from domains whose boundary has no corners.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.PartitionOfUnity

/-!
# The map to the circle of a periodic domain

A periodic domain `φ` of two systems of curves `A`, `B` on a compact surface is, off the curves,
the difference `F - G` of two real functions, `F` continuous off `A` and `G` continuous off `B`.
The local decompositions at the crossings and the trivial ones off `A` and off `B` are glued by
a partition of unity.  Since the difference is an integer, `exp (2π F)` and `exp (2π G)` are one
map to the circle: the map that is dual to the homology class of the domain.

## Main results

* `FloerAnalysis.Diag.exists_circleMap_of_cover`: the gluing.
* `FloerAnalysis.Diag.exists_circleMap_of_isPeriodicDomain`: the map of a periodic domain.
-/

open Set Filter Topology Metric Function
open scoped Real

noncomputable section

namespace FloerAnalysis.Diag

/-- An integer jump `φ` between two closed sets that is locally a difference of integer jumps,
one across `A` and one across `B`, on a finite cover in which every common point lies in only one
set, is a difference of real functions with one exponential. -/
theorem exists_circleMap_of_cover {X ι : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Fintype ι] {A B : Set X} {φ : X → ℤ} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcov : univ ⊆ ⋃ i, U i) (f g : ι → X → ℤ)
    (hf : ∀ i, ∀ x ∈ U i \ A, ∀ᶠ y in 𝓝 x, f i y = f i x)
    (hg : ∀ i, ∀ x ∈ U i \ B, ∀ᶠ y in 𝓝 x, g i y = g i x)
    (hfg : ∀ i, ∀ x ∈ U i \ (A ∪ B), f i x - g i x = φ x)
    (huniq : ∀ x ∈ A ∩ B, ∀ i j, x ∈ U i → x ∈ U j → i = j)
    (hA : IsClosed A) (hB : IsClosed B) :
    ∃ (θ : C(X, Circle)) (F G : X → ℝ), ContinuousOn F Aᶜ ∧ ContinuousOn G Bᶜ ∧
      (∀ x ∉ A, θ x = Circle.exp (2 * π * F x)) ∧ (∀ x ∉ B, θ x = Circle.exp (2 * π * G x)) ∧
      ∀ x ∉ A ∪ B, F x - G x = φ x := by
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcov
  have hsum : ∀ x, ∑ i, ρ i x = 1 := fun x => by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hzero : ∀ i x, x ∉ U i → ∀ᶠ y in 𝓝 x, ρ i y = 0 := fun i x hx => by
    filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds fun h => hx (hρ i h)] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  set F : X → ℝ := fun x => ∑ i, ρ i x * f i x with hFdef
  set G : X → ℝ := fun x => ∑ i, ρ i x * g i x with hGdef
  -- the two sums are continuous off the two sets
  have hcont : ∀ (h : ι → X → ℤ) (C : Set X), IsClosed C →
      (∀ i, ∀ x ∈ U i \ C, ∀ᶠ y in 𝓝 x, h i y = h i x) →
      ContinuousOn (fun x => ∑ i, ρ i x * (h i x : ℝ)) Cᶜ := by
    intro h C hC hh
    refine continuousOn_finsetSum _ fun i _ x hx => ContinuousAt.continuousWithinAt ?_
    by_cases hxU : x ∈ U i
    · have : ContinuousAt (fun y => ρ i y * (h i x : ℝ)) x :=
        ((ρ i).continuous.continuousAt).mul continuousAt_const
      refine this.congr ((hh i x ⟨hxU, hx⟩).mono fun y hy => ?_)
      simp [hy]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ((hzero i x hxU).mono fun y hy => ?_)
      simp [hy]
  have hFc : ContinuousOn F Aᶜ := hcont f A hA hf
  have hGc : ContinuousOn G Bᶜ := hcont g B hB hg
  have hdiff : ∀ x ∉ A ∪ B, F x - G x = φ x := fun x hx => by
    rw [hFdef, hGdef, ← Finset.sum_sub_distrib,
      ← mul_one (φ x : ℝ), ← hsum x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hxU : x ∈ U i
    · rw [← mul_sub, ← Int.cast_sub, hfg i x ⟨hxU, hx⟩]
      ring
    · rw [(hzero i x hxU).self_of_nhds]
      ring
  let t : X → Circle := fun x =>
    if x ∈ A then Circle.exp (2 * π * G x) else Circle.exp (2 * π * F x)
  have htF : ∀ x ∉ A, t x = Circle.exp (2 * π * F x) := fun x hx => if_neg hx
  have htG : ∀ x ∉ B, t x = Circle.exp (2 * π * G x) := fun x hx => by
    by_cases hxA : x ∈ A
    · exact if_pos hxA
    · rw [htF x hxA, ← sub_add_cancel (F x) (G x), hdiff x (not_or.2 ⟨hxA, hx⟩),
        mul_add, Circle.exp_add, mul_comm (2 * π) (φ x : ℝ), Circle.exp_int_mul_two_pi, one_mul]
  have ht : Continuous t := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxA : x ∈ A
    · by_cases hxB : x ∈ B
      · -- near a common point only one set of the cover counts
        obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcov (mem_univ x))
        have hev : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ i₀ → ρ i y = 0 := by
          refine eventually_all.2 fun i => ?_
          by_cases hi : i = i₀
          · exact Eventually.of_forall fun y hne => absurd hi hne
          · exact (hzero i x fun h => hi (huniq x ⟨hxA, hxB⟩ i i₀ h hi₀)).mono fun y hy _ => hy
        refine (continuousAt_const (y := (1 : Circle))).congr ?_
        filter_upwards [hev] with y hy
        have h1 : ρ i₀ y = 1 := by
          rw [← hsum y, Finset.sum_eq_single i₀ (fun i _ hi => hy i hi) (fun h => absurd
            (Finset.mem_univ _) h)]
        have hval : ∀ h : ι → X → ℤ, ∑ i, ρ i y * (h i y : ℝ) = h i₀ y := fun h => by
          rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hy i hi, zero_mul])
            (fun h => absurd (Finset.mem_univ _) h), h1, one_mul]
        simp only [t, hFdef, hGdef, hval]
        split_ifs <;> rw [mul_comm (2 * π), Circle.exp_int_mul_two_pi]
      · refine ContinuousAt.congr ?_ (Eventually.mono (hB.isOpen_compl.eventually_mem hxB)
          fun y hy => (htG y hy).symm)
        exact Circle.exp.continuous.continuousAt.comp
          (continuousAt_const.mul (hGc.continuousAt (hB.isOpen_compl.mem_nhds hxB)))
    · refine ContinuousAt.congr ?_ (Eventually.mono (hA.isOpen_compl.eventually_mem hxA)
        fun y hy => (htF y hy).symm)
      exact Circle.exp.continuous.continuousAt.comp
        (continuousAt_const.mul (hFc.continuousAt (hA.isOpen_compl.mem_nhds hxA)))
  exact ⟨⟨t, ht⟩, F, G, hFc, hGc, htF, htG, hdiff⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The map to the circle of a periodic domain of two transverse systems of curves on a compact,
locally connected surface. -/
theorem exists_circleMap_of_isPeriodicDomain {S A B b : Set M} [CompactSpace S]
    [LocallyConnectedSpace S] (hA : IsClosed A) (hB : IsClosed B)
    (htr : ∀ p ∈ A ∩ B, ∃ c, Manifold3.IsCrossingChart S A B p c)
    {φ : M → ℤ} (hφ : Manifold3.IsPeriodicDomain S A B b φ) :
    ∃ (θ : C(S, Circle)) (F G : S → ℝ), ContinuousOn F {x | (x : M) ∉ A} ∧
      ContinuousOn G {x | (x : M) ∉ B} ∧
      (∀ x : S, (x : M) ∉ A → θ x = Circle.exp (2 * π * F x)) ∧
      (∀ x : S, (x : M) ∉ B → θ x = Circle.exp (2 * π * G x)) ∧
      ∀ x : S, (x : M) ∉ A ∪ B → F x - G x = φ x := by
  classical
  set A' : Set S := Subtype.val ⁻¹' A with hA'
  set B' : Set S := Subtype.val ⁻¹' B with hB'
  have hA'c : IsClosed A' := hA.preimage continuous_subtype_val
  have hB'c : IsClosed B' := hB.preimage continuous_subtype_val
  have hloc : ∀ x : S, (x : M) ∉ A ∪ B → ∀ᶠ y : S in 𝓝 x, φ y = φ x := by
    intro x hx
    set V : Set S := connectedComponentIn (A' ∪ B')ᶜ x
    have hV : V ∈ 𝓝 x := ((hA'c.union hB'c).isOpen_compl.connectedComponentIn).mem_nhds
      (mem_connectedComponentIn hx)
    refine mem_of_superset hV fun y hy => hφ.1 x ⟨x.2, hx⟩ y ?_
    refine (isPreconnected_connectedComponentIn.image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_ (mem_image_of_mem _ hy)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.2, connectedComponentIn_subset _ _ hz⟩
  -- the crossings and their charts
  choose c hc using fun p : ↥(A' ∩ B') => htr p ⟨p.2.1, p.2.2⟩
  have hsrc : ∀ p, (p : S) ∈ (c p).source ∧ c p p = 0 := fun p => by
    have h0 : (0 : ℂ) ∈ (c p).target := (hc p).target_eq ▸ mem_ball_self one_pos
    have he : (c p).symm 0 = (p : S) := Subtype.ext (hc p).symm_zero
    exact ⟨he ▸ (c p).map_target h0, he ▸ (c p).right_inv h0⟩
  have hball : ∀ p, ∀ x ∈ (c p).source, c p x ∈ ball (0 : ℂ) 1 := fun p x hx =>
    (hc p).target_eq ▸ (c p).map_source hx
  have hax : ∀ p, ∀ x ∈ (c p).source, (x ∈ A' ↔ (c p x).im = 0) ∧ (x ∈ B' ↔ (c p x).re = 0) :=
    fun p x hx => by
      have h := (hc p).2.2 _ (hball p x hx)
      rwa [(c p).left_inv hx] at h
  have hsingle : ∀ p, ∀ x ∈ (c p).source, x ∈ A' ∩ B' → x = p := fun p x hx h =>
    (c p).injOn hx (hsrc p).1 <| by
      rw [(hsrc p).2]
      exact Complex.ext ((hax p x hx).2.1 h.2) ((hax p x hx).1.1 h.1)
  have : Finite ↥(A' ∩ B') := by
    obtain ⟨s, hs⟩ := (hA'c.inter hB'c).isCompact.elim_finite_subcover
      (fun p => (c p).source) (fun p => (c p).open_source)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hsrc ⟨x, hx⟩).1⟩
    refine ((s.finite_toSet.image Subtype.val).subset fun x hx => ?_).to_subtype
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hs hx)
    exact ⟨p, hp, (hsingle p x hxp hx).symm⟩
  have := Fintype.ofFinite ↥(A' ∩ B')
  -- the multiplicities of the four quarters
  let P : ZMod 4 → ℂ :=
    ![⟨1 / 4, 1 / 4⟩, ⟨-1 / 4, 1 / 4⟩, ⟨-1 / 4, -1 / 4⟩, ⟨1 / 4, -1 / 4⟩]
  have hP : ∀ j, P j ∈ HeegaardFloer.sector j := by
    intro j
    have hn : ∀ a b : ℝ, |a| = 1 / 4 → |b| = 1 / 4 → ‖(⟨a, b⟩ : ℂ)‖ < 1 := fun a b ha hb =>
      lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) (by simp only; linarith)
    fin_cases j
    · exact (Manifold3.mem_sector_zero_iff _).2 ⟨hn _ _ (by norm_num) (by norm_num), by norm_num [P],
        by norm_num [P]⟩
    · exact (Manifold3.mem_sector_one_iff _).2 ⟨hn _ _ (by norm_num) (by norm_num), by norm_num [P],
        by norm_num [P]⟩
    · exact (Manifold3.mem_sector_two_iff _).2 ⟨hn _ _ (by norm_num) (by norm_num), by norm_num [P],
        by norm_num [P]⟩
    · exact (Manifold3.mem_sector_three_iff _).2 ⟨hn _ _ (by norm_num) (by norm_num),
        by norm_num [P], by norm_num [P]⟩
  have P0 : P 0 = ⟨1 / 4, 1 / 4⟩ := rfl
  have P1 : P 1 = ⟨-1 / 4, 1 / 4⟩ := rfl
  have P2 : P 2 = ⟨-1 / 4, -1 / 4⟩ := rfl
  have P3 : P 3 = ⟨1 / 4, -1 / 4⟩ := rfl
  let q : ↥(A' ∩ B') → ZMod 4 → ℤ := fun p j => φ ((c p).symm (P j) : S)
  have hq : ∀ p, q p 0 - q p 1 + q p 2 - q p 3 = 0 := fun p => by
    have h := hφ.2.2 p ⟨p.2.1, p.2.2⟩ (c p) (hc p) (fun j => ((c p).symm (P j) : S))
      fun j => mem_image_of_mem _ (hP j)
    rwa [Manifold3.sum_neg_one_pow_mul_quarter fun j => φ ((c p).symm (P j) : S)] at h
  -- on a chart the value depends on the quarter alone
  have hquarter : ∀ p, ∀ x ∈ (c p).source, x ∉ A' ∪ B' →
      φ x = q p (if 0 < (c p x).im then (if 0 < (c p x).re then 0 else 1)
        else if 0 < (c p x).re then 3 else 2) := by
    intro p x hx hxn
    set z := c p x
    have hzb : ‖z‖ < 1 := mem_ball_zero_iff.1 (hball p x hx)
    have hzi : z.im ≠ 0 := fun h => hxn (Or.inl ((hax p x hx).1.2 h))
    have hzr : z.re ≠ 0 := fun h => hxn (Or.inr ((hax p x hx).2.2 h))
    have key : ∀ j, 0 < z.re * (P j).re → 0 < z.im * (P j).im → φ x = q p j := by
      intro j hr hi
      let L : Set ℂ := ball 0 1 ∩ {y | 0 < y.re * z.re} ∩ {y | 0 < y.im * z.im}
      have hL : Convex ℝ L := ((convex_ball 0 1).inter (convex_halfSpace_gt
        ⟨fun a b => by simp [add_mul], fun a b => by simp [mul_assoc]⟩ 0)).inter
        (convex_halfSpace_gt ⟨fun a b => by simp [add_mul], fun a b => by simp [mul_assoc]⟩ 0)
      have hLo : ∀ y ∈ L, (((c p).symm y : S) : M) ∉ A ∪ B := by
        rintro y ⟨⟨hy, hyr⟩, hyi⟩ (hA | hB)
        · have : y.im = 0 := ((hc p).mem_lower_iff hy).1 hA
          simp [this] at hyi
        · have : y.re = 0 := ((hc p).mem_upper_iff hy).1 hB
          simp [this] at hyr
      have hzL : z ∈ L := ⟨⟨mem_ball_zero_iff.2 hzb, mul_self_pos.2 hzr⟩, mul_self_pos.2 hzi⟩
      have hPL : P j ∈ L := ⟨⟨mem_ball_zero_iff.2 (hP j).1,
        show 0 < (P j).re * z.re by rw [mul_comm]; exact hr⟩,
        show 0 < (P j).im * z.im by rw [mul_comm]; exact hi⟩
      have hx' : ((c p).symm z : S) = x := (c p).left_inv hx
      refine (hφ.1 _ ⟨x.2, hxn⟩ _ ?_).symm
      rw [← hx']
      exact (hc p).mem_connectedComponentIn_of_convex hL
        (inter_subset_left.trans inter_subset_left) hLo hzL hPL
    rcases lt_or_gt_of_ne hzi with hi | hi <;> rcases lt_or_gt_of_ne hzr with hr | hr
    · rw [if_neg hi.not_gt, if_neg hr.not_gt]
      exact key 2 (mul_pos_of_neg_of_neg hr (by rw [P2]; norm_num))
        (mul_pos_of_neg_of_neg hi (by rw [P2]; norm_num))
    · rw [if_neg hi.not_gt, if_pos hr]
      exact key 3 (mul_pos hr (by rw [P3]; norm_num))
        (mul_pos_of_neg_of_neg hi (by rw [P3]; norm_num))
    · rw [if_pos hi, if_neg hr.not_gt]
      exact key 1 (mul_pos_of_neg_of_neg hr (by rw [P1]; norm_num))
        (mul_pos hi (by rw [P1]; norm_num))
    · rw [if_pos hi, if_pos hr]
      exact key 0 (mul_pos hr (by rw [P0]; norm_num)) (mul_pos hi (by rw [P0]; norm_num))
  -- the cover and the decompositions
  let U : Option (Option ↥(A' ∩ B')) → Set S := fun o =>
    o.elim B'ᶜ fun o' => o'.elim A'ᶜ fun p => (c p).source
  let f : Option (Option ↥(A' ∩ B')) → S → ℤ := fun o => o.elim (fun x => φ x)
    fun o' => o'.elim (fun _ => 0) fun p x =>
      q p 2 + if 0 < (c p x).im then q p 1 - q p 2 else 0
  let g : Option (Option ↥(A' ∩ B')) → S → ℤ := fun o => o.elim (fun _ => 0)
    fun o' => o'.elim (fun x => -φ x) fun p x =>
      if 0 < (c p x).re then q p 2 - q p 3 else 0
  have hside : ∀ p (π' : ℂ → ℝ), Continuous π' → ∀ x ∈ (c p).source, π' (c p x) ≠ 0 →
      ∀ᶠ y in 𝓝 x, (0 < π' (c p y) ↔ 0 < π' (c p x)) := fun p π' hπ x hx h0 => by
    have ht : ContinuousAt (fun y => π' (c p y)) x := hπ.continuousAt.comp ((c p).continuousAt hx)
    rcases lt_or_gt_of_ne h0 with h | h
    · exact (ht.eventually_lt_const h).mono fun y hy => iff_of_false hy.not_gt h.not_gt
    · exact (ht.eventually_const_lt h).mono fun y hy => iff_of_true hy h
  obtain ⟨θ, F, G, h⟩ := exists_circleMap_of_cover (A := A') (B := B') (φ := fun x => φ x) U
    (fun o => match o with
      | none => hB'c.isOpen_compl
      | some none => hA'c.isOpen_compl
      | some (some p) => (c p).open_source)
    (fun x _ => by
      by_cases hxA : x ∈ A'
      · by_cases hxB : x ∈ B'
        · exact mem_iUnion.2 ⟨some (some ⟨x, hxA, hxB⟩), (hsrc ⟨x, hxA, hxB⟩).1⟩
        · exact mem_iUnion.2 ⟨none, hxB⟩
      · exact mem_iUnion.2 ⟨some none, hxA⟩)
    f g
    (fun o x hx => match o with
      | none => hloc x (fun h => h.elim hx.2 hx.1)
      | some none => Eventually.of_forall fun _ => rfl
      | some (some p) => (hside p _ Complex.continuous_im x hx.1
          fun h => hx.2 ((hax p x hx.1).1.2 h)).mono fun y hy => by simp [f, hy])
    (fun o x hx => match o with
      | none => Eventually.of_forall fun _ => rfl
      | some none => (hloc x (fun h => h.elim hx.1 hx.2)).mono fun y hy => congrArg Neg.neg hy
      | some (some p) => (hside p _ Complex.continuous_re x hx.1
          fun h => hx.2 ((hax p x hx.1).2.2 h)).mono fun y hy => by simp [g, hy])
    (fun o x hx => match o with
      | none => sub_zero _
      | some none => (zero_sub _).trans (neg_neg _)
      | some (some p) => by
          rw [hquarter p x hx.1 hx.2]
          have h := hq p
          simp only [f, g, Option.elim_some]
          split_ifs <;> linarith)
    (fun x hx o o' ho ho' => by
      have key : ∀ o, x ∈ U o → o = some (some ⟨x, hx⟩) := fun o ho => by
        rcases o with - | - | p
        · exact absurd hx.2 ho
        · exact absurd hx.1 ho
        · exact congrArg (fun p => some (some p)) (Subtype.ext (hsingle p x ho hx).symm)
      rw [key o ho, key o' ho'])
    hA'c hB'c
  exact ⟨θ, F, G, h⟩

end FloerAnalysis.Diag
