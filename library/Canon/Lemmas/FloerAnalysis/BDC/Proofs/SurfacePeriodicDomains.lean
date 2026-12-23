/-
Periodic domains of a cell code from maps of its surface to the circle.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.CircleMissesPoint
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Periodic domains from maps to the circle

A map `θ` of a surface to the circle with one logarithm off the lower circles and another off the
upper circles gives an integer function off all circles, the difference of the two logarithms in
whole turns.  It splits locally, so on a cell code it is, up to a constant, a periodic domain.
If it is constant, the two logarithms fit together off the crossings and extend over them, so `θ`
has a logarithm.

## Main results

* `FloerAnalysis.exists_isSplit_of_logs`: the integer function.
* `FloerAnalysis.exists_isDomain_of_isSplit`: a split function on a cell code gives a domain.
* `FloerAnalysis.isNull_of_log_off_crossings`: a logarithm off the crossings extends.
-/

open Set Function Metric Topology Filter HeegaardFloer Bruschlinsky Manifold3
open scoped Real

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X]

/-- An integer function whose multiple by a full turn is continuous is continuous. -/
private theorem continuousOn_of_eq_int_mul {s : Set X} {h : X → ℝ} {n : X → ℤ} (hh : ContinuousOn h s)
    (he : ∀ x ∈ s, h x = n x * (2 * π)) : ContinuousOn n s := by
  rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
  refine (hh.div_const (2 * π)).congr fun x hx => ?_
  simp [he x hx, Real.pi_ne_zero]

/-- Two logarithms of one value differ by whole turns. -/
private theorem sub_eq_round_mul {s t : ℝ} (h : Circle.exp s = Circle.exp t) :
    s - t = round ((s - t) / (2 * π)) * (2 * π) := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  have e : (s - t) / (2 * π) = n := by
    rw [hn]
    field_simp
    ring
  rw [e, round_intCast, hn]
  ring

/-- Near every point a map to the circle has a logarithm. -/
private theorem exists_local_log (θ : C(X, Circle)) (p : X) :
    ∃ (U : Set X) (ℓ : X → ℝ), IsOpen U ∧ p ∈ U ∧ ContinuousOn ℓ U ∧
      ∀ x ∈ U, θ x = Circle.exp (ℓ x) := by
  classical
  let a : Circle := θ p * Circle.exp π
  have ha : θ p ≠ a := fun h => by
    have h' : (1 : Circle) = Circle.exp π := mul_left_cancel ((mul_one (θ p)).trans h)
    have := congrArg (fun z : Circle => (z : ℂ)) h'
    simp at this
    norm_num at this
  have hU : IsOpen {x | θ x ≠ a} := isOpen_ne.preimage θ.continuous
  obtain ⟨l, hl⟩ := Circle.exists_continuous_lift_of_forall_ne
    (θ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C({x // θ x ≠ a}, X))) a fun x => x.2
  obtain ⟨t, ht⟩ := Circle.exp_surjective a
  refine ⟨{x | θ x ≠ a}, fun x => if hx : θ x ≠ a then t + l ⟨x, hx⟩ else 0, hU, ha, ?_,
    fun x (hx : θ x ≠ a) => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_const.add l.continuous : Continuous fun x => t + l x).congr fun x => ?_
    simp only [Set.domRestrict_apply, dif_pos (show θ x ≠ a from x.2)]
    rfl
  · simp only [dif_pos hx, Circle.exp_add, ht]
    exact hl ⟨x, hx⟩

/-- A map with a logarithm on a set has one defined everywhere and continuous there. -/
theorem exists_log_of_isNull_restrict (θ : C(X, Circle)) {A : Set X}
    (h : IsNull (θ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C({x // x ∉ A}, X)))) :
    ∃ F : X → ℝ, ContinuousOn F Aᶜ ∧ ∀ x ∉ A, θ x = Circle.exp (F x) := by
  classical
  obtain ⟨l, hl⟩ := h
  refine ⟨fun x => if hx : x ∉ A then l ⟨x, hx⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine l.continuous.congr fun x => ?_
    simp only [Set.domRestrict_apply, dif_pos (show (x : X) ∉ A from x.2)]
  · simp only [dif_pos hx]
    exact hl ⟨x, hx⟩

/-- **The difference of two logarithms splits locally.** -/
theorem exists_isSplit_of_logs (θ : C(X, Circle)) {A B : Set X} {F G : X → ℝ}
    (hF : ContinuousOn F Aᶜ) (hF' : ∀ x ∉ A, θ x = Circle.exp (F x))
    (hG : ContinuousOn G Bᶜ) (hG' : ∀ x ∉ B, θ x = Circle.exp (G x)) :
    ∃ φ : X → ℤ, IsSplit A B φ ∧ ∀ x ∉ A ∪ B, F x - G x = φ x * (2 * π) := by
  have hφ : ∀ x ∉ A ∪ B, F x - G x = round ((F x - G x) / (2 * π)) * (2 * π) := fun x hx =>
    sub_eq_round_mul ((hF' x fun h => hx (Or.inl h)).symm.trans (hG' x fun h => hx (Or.inr h)))
  refine ⟨fun x => round ((F x - G x) / (2 * π)), fun p => ?_, hφ⟩
  obtain ⟨U, ℓ, hU, hp, hℓ, hℓ'⟩ := exists_local_log θ p
  refine ⟨U, hU, hp, fun x => round ((F x - ℓ x) / (2 * π)),
    fun x => round ((ℓ x - G x) / (2 * π)), ?_, ?_, fun x hx => ?_⟩
  · exact continuousOn_of_eq_int_mul
      ((hF.mono fun x hx => hx.2).sub (hℓ.mono sdiff_subset))
      fun x hx => sub_eq_round_mul ((hF' x hx.2).symm.trans (hℓ' x hx.1))
  · exact continuousOn_of_eq_int_mul
      ((hℓ.mono sdiff_subset).sub (hG.mono fun x hx => hx.2))
      fun x hx => sub_eq_round_mul ((hℓ' x hx.1).symm.trans (hG' x hx.2))
  · have h1 := sub_eq_round_mul ((hF' x fun h => hx.2 (Or.inl h)).symm.trans (hℓ' x hx.1))
    have h2 := sub_eq_round_mul ((hℓ' x hx.1).symm.trans (hG' x fun h => hx.2 (Or.inr h)))
    have h3 := hφ x hx.2
    have key : ((round ((F x - G x) / (2 * π)) : ℤ) : ℝ) * (2 * π) =
        ((round ((F x - ℓ x) / (2 * π)) + round ((ℓ x - G x) / (2 * π)) : ℤ) : ℝ) * (2 * π) := by
      push_cast
      linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' key

/-- **A logarithm off finitely many crossings extends**: it does so over every point with an
open neighbourhood on which the map has a logarithm, which meets the others in no point and stays
preconnected without it. -/
theorem isNull_of_log_off_points (θ : C(X, Circle)) {C : Set X} (hC : IsClosed C) {L : X → ℝ}
    (hL : ContinuousOn L Cᶜ) (hL' : ∀ x ∉ C, θ x = Circle.exp (L x))
    (hloc : ∀ p ∈ C, ∀ U, IsOpen U → p ∈ U → ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      Disjoint (V \ {p}) C ∧ IsPreconnected (V \ {p})) :
    IsNull θ := by
  classical
  have hW : ∀ p ∈ C, ∃ (V : Set X) (ℓ : X → ℝ), IsOpen V ∧ p ∈ V ∧ ContinuousOn ℓ V ∧
      θ p = Circle.exp (ℓ p) ∧ ∀ x ∈ V \ {p}, x ∉ C ∧ L x = ℓ x := by
    intro p hp
    obtain ⟨U, ℓ, hU, hpU, hℓ, hℓ'⟩ := exists_local_log θ p
    obtain ⟨V, hV, hpV, hVU, hdis, hpre⟩ := hloc p hp U hU hpU
    have hout : ∀ x ∈ V \ {p}, x ∉ C := fun x hx => disjoint_left.1 hdis hx
    have hn : ContinuousOn (fun x => round ((L x - ℓ x) / (2 * π))) (V \ {p}) :=
      continuousOn_of_eq_int_mul ((hL.mono hout).sub (hℓ.mono fun x hx => hVU hx.1))
        fun x hx => sub_eq_round_mul ((hL' x (hout x hx)).symm.trans (hℓ' x (hVU hx.1)))
    obtain ⟨n, hcn⟩ : ∃ n : ℤ, ∀ x ∈ V \ {p}, round ((L x - ℓ x) / (2 * π)) = n := by
      rcases (V \ {p}).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
      · exact ⟨0, by simp [h]⟩
      · exact ⟨_, fun x hx => hpre.constant hn hx hx₀⟩
    refine ⟨V, fun x => ℓ x + n * (2 * π), hV, hpV, (hℓ.mono hVU).add continuousOn_const, ?_,
      fun x hx => ⟨hout x hx, ?_⟩⟩
    · rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hℓ' p hpU]
    · have h := sub_eq_round_mul ((hL' x (hout x hx)).symm.trans (hℓ' x (hVU hx.1)))
      rw [hcn x hx] at h
      linarith
  choose V ℓ hV hmem hℓ hexp hout using hW
  let L' : X → ℝ := fun x => if hx : x ∈ C then ℓ x hx x else L x
  have hcont : Continuous L' := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ C
    · refine ((hℓ x hx).continuousAt ((hV x hx).mem_nhds (hmem x hx))).congr ?_
      filter_upwards [(hV x hx).mem_nhds (hmem x hx)] with y hy
      by_cases e : y = x
      · subst e
        simp only [L', dif_pos hx]
      · obtain ⟨h1, h2⟩ := hout x hx y ⟨hy, e⟩
        simp only [L', dif_neg h1, h2]
    · refine (hL.continuousAt (hC.isOpen_compl.mem_nhds hx)).congr ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
      simp only [L', dif_neg (show y ∉ C from hy)]
  refine ⟨⟨L', hcont⟩, fun x => ?_⟩
  by_cases hx : x ∈ C
  · simpa [L', hx] using hexp x hx
  · simpa [L', hx] using hL' x hx

variable {Y : Type*} [TopologicalSpace Y] {g m : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

/-- **A split function on a cell code gives a periodic domain**, its values at the corners less
that at the basepoint; if the domain is zero the function is constant off the circles. -/
theorem exists_isDomain_of_isSplit (hcode : IsCellCode S a b w edge circ P) :
    ∃ (w' : S) (q : Fin m × ZMod 4 → S),
      (w' : S) ∉ Subtype.val ⁻¹' range a ∪ Subtype.val ⁻¹' range b ∧
      ∀ φ : S → ℤ, IsSplit (Subtype.val ⁻¹' range a) (Subtype.val ⁻¹' range b) φ →
        HeegaardFloer.IsDomain edge P (fun d => φ (q d) - φ w') ∅ ∅ ∧
        ((∀ d, φ (q d) = φ w') → ∀ x : S,
          x ∉ Subtype.val ⁻¹' range a ∪ Subtype.val ⁻¹' range b → φ x = φ w') := by
  obtain ⟨pt, c, -, -, hchart, -, hedge, ⟨hw, hP⟩, -, hcorner⟩ := hcode
  choose z hz using sector_nonempty
  let q : Fin m × ZMod 4 → S := fun d => (c d.1).symm (z d.2)
  let A : Set S := Subtype.val ⁻¹' range a
  let B : Set S := Subtype.val ⁻¹' range b
  refine ⟨⟨w, hw.1⟩, q, hw.2, fun φ hφ => ?_⟩
  have hoff : ∀ {x : S}, (x : Y) ∈ S \ (range a ∪ range b) → x ∈ (A ∪ B)ᶜ := fun h => h.2
  -- constancy on preconnected sets off the circles
  have hconst : ∀ T : Set Y, IsPreconnected T → T ⊆ S \ (range a ∪ range b) →
      ∀ x y : S, (x : Y) ∈ T → (y : Y) ∈ T → φ x = φ y := fun T hT hsub x y hx hy => by
    refine eq_of_continuousOn_of_isPreconnected hφ.continuousOn
      (t := Subtype.val ⁻¹' T) ((IsInducing.subtypeVal.isPreconnected_image).1 ?_)
      (fun v hv => hoff (hsub hv)) hx hy
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 fun v hv => (hsub hv).1]
  have hcs : ∀ p j, cornerSet (c p) j ⊆ S \ (range a ∪ range b) ∧
      IsPreconnected (cornerSet (c p) j) := fun p j => by
    have hc : IsCrossingChart S (range a) (range b) (pt p) (c p) := hchart p
    exact ⟨hc.cornerSet_subset j, hc.isPreconnected_cornerSet j⟩
  have hq : ∀ d, (q d : Y) ∈ cornerSet (c d.1) d.2 := fun d => mem_image_of_mem _ (hz d.2)
  have hreg : ∀ (d : Fin m × ZMod 4) (y : S),
      cornerSet (c d.1) d.2 ⊆ region S (range a ∪ range b) (y : Y) →
      φ (q d) = φ y := fun d y hd => by
    have hne : (y : Y) ∈ S \ (range a ∪ range b) := by
      by_contra hne
      have h := hd (hq d)
      rw [region, connectedComponentIn_eq_empty hne] at h
      exact h
    exact hconst _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _ _
      (hd (hq d)) (mem_connectedComponentIn hne)
  refine ⟨⟨fun d => ?_, fun d hd => sub_eq_zero.2 (hreg d ⟨w, hw.1⟩ ((hP d).1 hd)), fun p => ?_⟩,
    fun hall x hx => ?_⟩
  · obtain ⟨-, -, h, hh, -, -, -, -, -, hs⟩ := hedge d
    obtain ⟨h0, h1, hmem⟩ := hs 1 ⟨zero_lt_one, le_rfl⟩
    have hpre : IsPreconnected ((fun t => h t 1) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (hh.comp (f := fun t : ℝ => (t, (1 : ℝ))) (by fun_prop)
        fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
    have hsub : (fun t => h t 1) '' Icc 0 1 ⊆ S \ (range a ∪ range b) := by
      rintro _ ⟨t, ht, rfl⟩
      exact hmem t ht
    have e0 : φ ⟨h 0 1, ((hcs _ _).1 h0).1⟩ = φ (q d) :=
      hconst _ (hcs _ _).2 (hcs _ _).1 _ _ h0 (hq d)
    have e1 : φ ⟨h 1 1, ((hcs _ _).1 h1).1⟩ = φ (q (faceNext edge d)) :=
      hconst _ (hcs _ _).2 (hcs _ _).1 _ _ h1 (hq _)
    have e2 := hconst _ hpre hsub ⟨h 0 1, ((hcs _ _).1 h0).1⟩ ⟨h 1 1, ((hcs _ _).1 h1).1⟩
      ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
    simp only
    linarith
  · have hc' : IsCrossingChart (univ : Set S) A B ((c p).symm 0)
        ((Homeomorph.Set.univ S).toOpenPartialHomeomorph.trans (c p)) := by
      obtain ⟨htar, h0, hax⟩ := hchart p
      exact ⟨by simp [htar], rfl, hax⟩
    have h := sum_cornerSet_eq_zero_of_isSplit hφ hc' (q := fun j => q (p, j)) fun j =>
      ⟨z j, hz j, rfl⟩
    rw [sum_neg_one_pow_val_mul] at h
    simp only [Finset.notMem_empty, if_false, sub_self]
    linarith
  · by_cases hwx : w ∈ region S (range a ∪ range b) (x : Y)
    · exact hconst _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        x ⟨w, hw.1⟩ (mem_connectedComponentIn ⟨x.2, hx⟩) hwx
    · obtain ⟨d, hd⟩ := hcorner x ⟨x.2, hx⟩ hwx
      exact (hreg d x hd).symm.trans (hall d)

/-- **A logarithm off the crossings of a cell code extends.** -/
theorem isNull_of_log_off_crossings (hcode : IsCellCode S a b w edge circ P) (θ : C(S, Circle))
    (hC : IsClosed (Subtype.val ⁻¹' range a ∩ Subtype.val ⁻¹' range b : Set S)) {L : S → ℝ}
    (hL : ContinuousOn L (Subtype.val ⁻¹' range a ∩ Subtype.val ⁻¹' range b)ᶜ)
    (hL' : ∀ x : S, x ∉ Subtype.val ⁻¹' range a ∩ Subtype.val ⁻¹' range b →
      θ x = Circle.exp (L x)) : IsNull θ := by
  obtain ⟨pt, c, ⟨-, hpt⟩, -, hchart, -⟩ := hcode
  refine isNull_of_log_off_points θ hC hL hL' fun x hx U hU hxU => ?_
  obtain ⟨p, hp⟩ := (hpt (x : Y)).2 hx
  obtain ⟨htar, h0, hax⟩ := hchart p
  obtain rfl : (c p).symm 0 = x := Subtype.ext (h0.trans hp)
  have h0t : (0 : ℂ) ∈ (c p).target := htar ▸ mem_ball_self one_pos
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1
    (((c p).continuousAt_symm h0t).preimage_mem_nhds (hU.mem_nhds hxU))
  set r := min ε 1 with hrdef
  have hr : 0 < r := lt_min hε one_pos
  have hr1 : ball (0 : ℂ) r ⊆ (c p).target := htar ▸ ball_subset_ball (min_le_right _ _)
  have hinj : ∀ v ∈ ball (0 : ℂ) r, (c p).symm v = (c p).symm 0 → v = 0 := fun v hv e =>
    (c p).symm.injOn (hr1 hv) h0t e
  refine ⟨(c p).symm '' ball 0 r, (c p).isOpen_image_symm_of_subset_target isOpen_ball hr1,
    mem_image_of_mem _ (mem_ball_self hr), ?_, disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hεU (ball_subset_ball (min_le_left _ _) hv)
  · rintro _ ⟨⟨v, hv, rfl⟩, hne⟩ ⟨hva, hvb⟩
    refine hne ?_
    have hax' := hax v (htar ▸ hr1 hv)
    rw [show v = 0 from Complex.ext (hax'.2.1 hvb) (hax'.1.1 hva)]
    rfl
  · have heq : (c p).symm '' ball 0 r \ {(c p).symm 0} =
        (c p).symm '' ((fun v : ℂ => (r : ℂ) * v) '' {v | 0 < ‖v‖ ∧ ‖v‖ < 1}) := by
      ext y
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hne⟩
        have hv0 : v ≠ 0 := fun e => hne (by rw [e]; rfl)
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
        refine ⟨v, ⟨v / r, ⟨?_, ?_⟩, mul_div_cancel₀ v hrC⟩, rfl⟩
        · simpa [norm_div, abs_of_pos hr] using div_pos (norm_pos_iff.2 hv0) hr
        · simpa [norm_div, abs_of_pos hr, div_lt_one hr] using hv
      · rintro ⟨_, ⟨v, ⟨hv0, hv1⟩, rfl⟩, rfl⟩
        have hm : (r : ℂ) * v ∈ ball (0 : ℂ) r := by
          simpa [abs_of_pos hr] using mul_lt_of_lt_one_right hr hv1
        refine ⟨mem_image_of_mem _ hm, fun e => ?_⟩
        have := hinj _ hm e
        simp [hr.ne', norm_pos_iff.1 hv0] at this
    rw [heq]
    refine ((RoundSphere.isPreconnected_puncturedBall (by simp [Complex.rank_real_complex])).image _
      (by fun_prop)).image _ ((c p).continuousOn_symm.mono ?_)
    rintro _ ⟨v, ⟨-, hv1⟩, rfl⟩
    exact hr1 (by simpa [abs_of_pos hr] using mul_lt_of_lt_one_right hr hv1)

end FloerAnalysis
