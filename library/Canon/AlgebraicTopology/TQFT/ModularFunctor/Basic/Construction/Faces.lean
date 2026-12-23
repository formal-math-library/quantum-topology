import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Faces

/-- points with nonnegative coordinates of sum 1, at most two of them positive -/
def GoodPt {m : ℕ} (y : Fin m →₀ ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧
    ∀ j k, j ≠ k → 0 < y j → 0 < y k → ∀ l, l ≠ j → l ≠ k → y l = 0

/-- the standard targets ∂Δ² and Δ¹ -/
def Good {m : ℕ} (T : SimplicialComplex ℝ (Fin m →₀ ℝ)) : Prop :=
  (∀ y ∈ T.space, GoodPt y) ∧
  (∀ j k : Fin m, j ≠ k → ∀ s ∈ Icc (0 : ℝ) 1,
    AffineMap.lineMap (Finsupp.single j (1 : ℝ)) (Finsupp.single k 1) s ∈ T.space) ∧
  ∀ j : Fin m, ∃ k, k ≠ j

lemma convexHull_single_sub {m : ℕ} (s : Finset (Fin m)) :
    convexHull ℝ ((s.image fun i => Finsupp.single i (1 : ℝ) : Finset _) : Set (Fin m →₀ ℝ)) ⊆
      {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ l ∉ s, y l = 0} := by
  refine convexHull_min ?_ ?_
  · intro y hy
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    refine ⟨fun l => ?_, ?_, fun l hl => ?_⟩
    · simp only [Finsupp.single_apply]; split_ifs <;> norm_num
    · simp [Finsupp.single_apply]
    · rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hl hi
  · intro y hy z hz a b ha hb hab
    refine ⟨fun l => ?_, ?_, fun l hl => ?_⟩
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hy.1 l; have := hz.1 l; positivity
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hy.2.1, hz.2.1]
      linarith
    · simp [hy.2.2 l hl, hz.2.2 l hl]

lemma lineMap_mem' {m : ℕ} (P : PreAbstractSimplicialComplex (Fin m)) (j k : Fin m)
    (h : ({j, k} : Finset (Fin m)) ∈ P.faces) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (Finsupp.single j (1 : ℝ)) (Finsupp.single k (1 : ℝ)) s ∈
      (onFinsupp P : SimplicialComplex ℝ (Fin m →₀ ℝ)).space := by
  rw [mem_space_iff]
  refine ⟨({j, k} : Finset (Fin m)).image fun i => Finsupp.single i (1 : ℝ), ⟨{j, k}, h, rfl⟩, ?_⟩
  rw [Finset.image_insert, Finset.image_singleton, Finset.coe_pair, convexHull_pair]
  exact ⟨1 - s, s, by linarith [hs.2], hs.1, by ring,
    (AffineMap.lineMap_apply_module ..).symm⟩

lemma fin3 : ∀ a b c d : Fin (2 + 1), a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by
  decide

lemma fin2 : ∀ a b c : Fin (1 + 1), a ≠ b → c ≠ a → c ≠ b → False := by decide

lemma good_bdry : Good (stdSimplexBoundary 2) := by
  refine ⟨fun y hy => ?_, fun j k hjk s hs => lineMap_mem' _ j k ?_ s hs,
    fun j => ⟨j + 1, by revert j; decide⟩⟩
  · rw [mem_space_iff] at hy
    obtain ⟨u, ⟨s, hs, rfl⟩, hy⟩ := hy
    obtain ⟨h0, h1, h2⟩ := convexHull_single_sub s hy
    refine ⟨h0, h1, fun j k hjk hj hk l hlj hlk => ?_⟩
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ s := by
      by_contra hc; push Not at hc
      exact hs.2 (Finset.eq_univ_iff_forall.2 hc)
    have e := h2 l₀ hl₀
    have h1' : l₀ ≠ j := by rintro rfl; linarith
    have h2' : l₀ ≠ k := by rintro rfl; linarith
    rw [fin3 j k l l₀ hjk hlj hlk h1' h2', e]
  · refine ⟨⟨j, by simp⟩, fun h => ?_⟩
    have hcard : ({j, k} : Finset (Fin (2 + 1))).card =
        (Finset.univ : Finset (Fin (2 + 1))).card := congrArg Finset.card h
    rw [Finset.card_pair hjk, Finset.card_fin] at hcard
    omega

lemma good_simplex : Good (stdSimplex 1) := by
  refine ⟨fun y hy => ?_, fun j k hjk s hs => lineMap_mem' _ j k ?_ s hs,
    fun j => ⟨j + 1, by revert j; decide⟩⟩
  swap
  · exact ⟨j, by simp⟩
  rw [mem_space_iff] at hy
  obtain ⟨u, ⟨s, hs, rfl⟩, hy⟩ := hy
  obtain ⟨h0, h1, h2⟩ := convexHull_single_sub s hy
  refine ⟨h0, h1, fun j k hjk hj hk l hlj hlk => ?_⟩
  exact (fin2 j k l hjk hlj hlk).elim

lemma GoodPt.dich {m : ℕ} {y : Fin m →₀ ℝ} (hy : GoodPt y) :
    (∃ j k, j ≠ k ∧ 0 < y j ∧ 0 < y k) ∨ ∃ j, y = Finsupp.single j 1 := by
  by_cases h : ∃ j k, j ≠ k ∧ 0 < y j ∧ 0 < y k
  · exact Or.inl h
  right
  push Not at h
  have hs : ∑ i, y i ≠ 0 := by rw [hy.2.1]; exact one_ne_zero
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hj' : 0 < y j := lt_of_le_of_ne (hy.1 j) (Ne.symm hj)
  have hk : ∀ k, k ≠ j → y k = 0 := fun k hk => le_antisymm (h j k (Ne.symm hk) hj') (hy.1 k)
  have h1 : y j = 1 := by rw [← hy.2.1, Fintype.sum_eq_single j hk]
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  by_cases hi : i = j
  · subst hi; simp [h1]
  · simp [Ne.symm hi, hk i hi]

lemma GoodPt.sum_two {m : ℕ} {y : Fin m →₀ ℝ} (hy : GoodPt y) {j k : Fin m} (hjk : j ≠ k)
    (hj : 0 < y j) (hk : 0 < y k) : y j + y k = 1 := by
  rw [← hy.2.1, Fintype.sum_eq_add j k hjk (fun l hl => hy.2.2 j k hjk hj hk l hl.1 hl.2)]

/-- on the open edge through e_j and e_k the k-th coordinate determines the point -/
lemma GoodPt.ext_k {m : ℕ} {y y' : Fin m →₀ ℝ} (hy : GoodPt y) (hy' : GoodPt y') {j k : Fin m}
    (hjk : j ≠ k) (hj : 0 < y j) (hk : 0 < y k) (hj' : 0 < y' j) (hk' : 0 < y' k)
    (h : y k = y' k) : y = y' := by
  have e := hy.sum_two hjk hj hk
  have e' := hy'.sum_two hjk hj' hk'
  ext l
  by_cases hl : l = k
  · rw [hl, h]
  by_cases hl' : l = j
  · rw [hl']; linarith
  rw [hy.2.2 j k hjk hj hk l hl' hl, hy'.2.2 j k hjk hj' hk' l hl' hl]

lemma GoodPt.onSeg {m : ℕ} {y : Fin m →₀ ℝ} (hy : GoodPt y) (hne : ∀ j : Fin m, ∃ k, k ≠ j) :
    ∃ j k, j ≠ k ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      y = AffineMap.lineMap (Finsupp.single j (1 : ℝ)) (Finsupp.single k 1) s := by
  rcases hy.dich with ⟨j, k, hjk, hj, hk⟩ | ⟨j, rfl⟩
  · have e := hy.sum_two hjk hj hk
    refine ⟨j, k, hjk, y k, ⟨hk.le, by linarith⟩, Finsupp.ext fun l => ?_⟩
    simp only [AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hl : l = k
    · subst hl; simp [hjk]
    by_cases hl' : l = j
    · subst hl'; simp [Ne.symm hl]; linarith
    · simp [Ne.symm hl, Ne.symm hl', hy.2.2 j k hjk hj hk l hl' hl]
  · obtain ⟨k, hk⟩ := hne j
    exact ⟨j, k, Ne.symm hk, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- a circle (three segments) has no continuous injective map to ℝ -/
lemma noCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ) (S : Set E)
    (hg : ContinuousOn g S) (hinj : InjOn g S) (x y z : E)
    (hxy : segment ℝ x y ⊆ S) (hyz : segment ℝ y z ⊆ S) (hxz : segment ℝ x z ⊆ S)
    (hx : x ∉ segment ℝ y z) (hy : y ∉ segment ℝ x z) (hz : z ∉ segment ℝ x y) : False := by
  have key : ∀ a b c, segment ℝ b c ⊆ S → a ∈ S → a ∉ segment ℝ b c →
      g a ∈ uIcc (g b) (g c) → False := by
    intro a b c hbc ha habc hm
    have hpc : _root_.IsPreconnected (g '' segment ℝ b c) :=
      (convex_segment b c).isPreconnected.image g (hg.mono hbc)
    obtain ⟨w, hw, hgw⟩ := (isPreconnected_iff_ordConnected.1 hpc).uIcc_subset
      (mem_image_of_mem g (left_mem_segment ℝ b c))
      (mem_image_of_mem g (right_mem_segment ℝ b c)) hm
    exact habc (hinj (hbc hw) ha hgw ▸ hw)
  have hxS : x ∈ S := hxy (left_mem_segment ℝ x y)
  have hyS : y ∈ S := hxy (right_mem_segment ℝ x y)
  have hzS : z ∈ S := hxz (right_mem_segment ℝ x z)
  rcases le_total (g x) (g y) with h1 | h1 <;> rcases le_total (g y) (g z) with h2 | h2 <;>
    rcases le_total (g x) (g z) with h3 | h3 <;>
    first
    | exact key x y z hyz hxS hx (mem_uIcc.2 (by first
        | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩))
    | exact key y x z hxz hyS hy (mem_uIcc.2 (by first
        | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩))
    | exact key z x y hxy hzS hz (mem_uIcc.2 (by first
        | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩))

lemma mem_seg_of_lineMap {E : Type*} [AddCommGroup E] [Module ℝ E] (p a b c : E) {δ : ℝ}
    (hδ : δ ≠ 0) (h : AffineMap.lineMap p a δ ∈
      segment ℝ (AffineMap.lineMap p b δ) (AffineMap.lineMap p c δ)) : a ∈ segment ℝ b c := by
  simp only [← AffineMap.homothety_eq_lineMap, ← image_segment] at h
  obtain ⟨w, hw, e⟩ := h
  have : w = a := by
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_left_inj] at e
    exact sub_left_injective (smul_right_injective E hδ e)
  exact this ▸ hw

lemma not_mem_seg {E : Type*} [AddCommGroup E] [Module ℝ E] (L : SimplicialComplex ℝ E)
    {t : Finset E} (ht : t ∈ L.faces) {a b c : E} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hab : a ≠ b) (hac : a ≠ c) : a ∉ segment ℝ b c := by
  classical
  intro h
  have h1 : ({a} : Finset E) ∈ L.faces :=
    L.down_closed ht (by simpa using ha) (Finset.singleton_nonempty a)
  have h2 : ({b, c} : Finset E) ∈ L.faces := L.down_closed ht
    (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;>
      assumption) (Finset.insert_nonempty _ _)
  have := L.inter_subset_convexHull h1 h2
    ⟨by rw [Finset.coe_singleton, convexHull_singleton]; rfl, by
      rw [Finset.coe_pair, convexHull_pair]; exact h⟩
  have e : ((({a} : Finset E) : Set E) ∩ (({b, c} : Finset E) : Set E)) = ∅ := by
    ext x; simp only [Finset.coe_singleton, Finset.coe_insert, mem_inter_iff, mem_singleton_iff,
      mem_insert_iff, mem_empty_iff_false, iff_false, not_and]
    rintro rfl; push Not; exact ⟨hab, hac⟩
  rw [e, convexHull_empty] at this
  exact this

variable {N m : ℕ}

/-- a face with three vertices cannot sit in a complex PL-equivalent to ∂Δ² or Δ¹ -/
lemma noTriangle (L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
    (T : SimplicialComplex ℝ (Fin m →₀ ℝ)) (hT : Good T) (ψ : PLEquiv L T)
    (hc : ∀ j, Continuous fun x => (ψ.toEquiv x : Fin m →₀ ℝ) j)
    {t : Finset (EuclideanSpace ℝ (Fin N))} (ht : t ∈ L.faces) (h3 : 3 ≤ t.card) : False := by
  classical
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, h12, h13, h23⟩ := Finset.two_lt_card.1 (by omega : 2 < t.card)
  set G : EuclideanSpace ℝ (Fin N) → (Fin m →₀ ℝ) :=
    fun x => if h : x ∈ L.space then (ψ.toEquiv ⟨x, h⟩ : Fin m →₀ ℝ) else 0 with hG
  have hGood : ∀ x ∈ L.space, GoodPt (G x) := fun x hx => by
    simp only [hG, dif_pos hx]; exact hT.1 _ (ψ.toEquiv ⟨x, hx⟩).2
  have hGinj : InjOn G L.space := fun x hx x' hx' h => by
    simp only [hG, dif_pos hx, dif_pos hx'] at h
    exact congrArg Subtype.val (ψ.toEquiv.injective (Subtype.ext h))
  have hGc : ∀ j, ContinuousOn (fun x => G x j) L.space := fun j => by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hc j using 1
    ext x
    simp [hG]
  have hsub : convexHull ℝ (t : Set _) ⊆ L.space := convexHull_subset_space ht
  have hW : {x | x ∈ L.space ∧ ∃ j, G x = Finsupp.single j 1}.Finite := by
    refine (Set.finite_range fun j : Fin m =>
      if h : ∃ x ∈ L.space, G x = Finsupp.single j 1 then h.choose else 0).subset ?_
    rintro x ⟨hx, j, hj⟩
    refine ⟨j, ?_⟩
    have h : ∃ x ∈ L.space, G x = Finsupp.single j 1 := ⟨x, hx, hj⟩
    simp only [dif_pos h]
    exact hGinj h.choose_spec.1 hx (h.choose_spec.2.trans hj.symm)
  have hinf : (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => AffineMap.lineMap a1 a2 ((n : ℝ) + 2)⁻¹) ?_ ?_
    · intro n n' h
      have := AffineMap.lineMap_injective ℝ h12 h
      simp only [inv_inj, add_left_inj, Nat.cast_inj] at this
      exact this
    · intro n
      exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ ha1)
        (subset_convexHull ℝ _ ha2) ⟨by positivity, inv_le_one_of_one_le₀ (by
          have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)⟩
  obtain ⟨p, hpt, hpW⟩ := (hinf.sdiff hW).nonempty
  have hpL := hsub hpt
  obtain ⟨j, k, hjk, hj, hk⟩ : ∃ j k, j ≠ k ∧ 0 < G p j ∧ 0 < G p k := by
    rcases (hGood p hpL).dich with h | ⟨j, hj⟩
    · exact h
    · exact (hpW ⟨hpL, j, hj⟩).elim
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ x ∈ L.space, dist x p < ε → 0 < G x j ∧ 0 < G x k := by
    have e1 := ((hGc j) p hpL).eventually (lt_mem_nhds hj)
    have e2 := ((hGc k) p hpL).eventually (lt_mem_nhds hk)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (e1.and e2)
    exact ⟨ε, hε, fun x hx hd => hb ⟨hd, hx⟩⟩
  set S := Metric.ball p ε ∩ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) with hSdef
  have hS : ∀ x ∈ S, x ∈ L.space ∧ 0 < G x j ∧ 0 < G x k := fun x hx =>
    ⟨hsub hx.2, hball x (hsub hx.2) hx.1⟩
  have hginj : InjOn (fun x => G x k) S := fun x hx x' hx' h => by
    obtain ⟨hxL, hxj, hxk⟩ := hS x hx
    obtain ⟨hxL', hxj', hxk'⟩ := hS x' hx'
    exact hGinj hxL hxL' ((hGood x hxL).ext_k (hGood x' hxL') hjk hxj hxk hxj' hxk' h)
  have hgc : ContinuousOn (fun x => G x k) S := (hGc k).mono fun x hx => (hS x hx).1
  have hconv : Convex ℝ S := (convex_ball p ε).inter (convex_convexHull ℝ _)
  set D := dist p a1 + dist p a2 + dist p a3 + 1 with hD
  have hD0 : 0 < D := by positivity
  set δ := min (1 / 2) (ε / (2 * D)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδε : δ * D ≤ ε / 2 := by
    calc δ * D ≤ ε / (2 * D) * D := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
  have hX : ∀ a ∈ t, dist p a ≤ D → AffineMap.lineMap p a δ ∈ S := fun a ha hda => by
    refine ⟨?_, (convex_convexHull ℝ _).lineMap_mem hpt (subset_convexHull ℝ _ ha)
      ⟨hδ0.le, hδ1⟩⟩
    rw [Metric.mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos hδ0]
    calc δ * dist p a ≤ δ * D := by gcongr
      _ ≤ ε / 2 := hδε
      _ < ε := by linarith
  have d1 := dist_nonneg (x := p) (y := a1)
  have d2 := dist_nonneg (x := p) (y := a2)
  have d3 := dist_nonneg (x := p) (y := a3)
  have hX1 := hX a1 ha1 (by rw [hD]; linarith)
  have hX2 := hX a2 ha2 (by rw [hD]; linarith)
  have hX3 := hX a3 ha3 (by rw [hD]; linarith)
  refine noCircle (fun x => G x k) S hgc hginj _ _ _ (hconv.segment_subset hX1 hX2)
    (hconv.segment_subset hX2 hX3) (hconv.segment_subset hX1 hX3) ?_ ?_ ?_
  · exact fun h => not_mem_seg L ht ha1 ha2 ha3 h12 h13 (mem_seg_of_lineMap p _ _ _ hδ0.ne' h)
  · exact fun h => not_mem_seg L ht ha2 ha1 ha3 (Ne.symm h12) h23
      (mem_seg_of_lineMap p _ _ _ hδ0.ne' h)
  · exact fun h => not_mem_seg L ht ha3 ha1 ha2 (Ne.symm h13) (Ne.symm h23)
      (mem_seg_of_lineMap p _ _ _ hδ0.ne' h)

/-- the coordinate topology on a set of points of `Fin m →₀ ℝ` -/
def coordTop (S : Set (Fin m →₀ ℝ)) : TopologicalSpace S :=
  TopologicalSpace.induced (fun x j => (x : Fin m →₀ ℝ) j) inferInstance

/-- a vertex lying in no edge cannot sit in a complex PL-equivalent to ∂Δ² or Δ¹ -/
lemma noIsolated (L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
    (T : SimplicialComplex ℝ (Fin m →₀ ℝ)) (hT : Good T) (ψ : PLEquiv L T)
    (hc : ∀ j, Continuous fun x => (ψ.toEquiv x : Fin m →₀ ℝ) j)
    {w : EuclideanSpace ℝ (Fin N)} (hw : {w} ∈ L.faces)
    (hiso : ∀ t ∈ L.faces, w ∈ t → t = {w}) : False := by
  classical
  let _ : TopologicalSpace T.space := coordTop T.space
  have : T2Space T.space := by
    refine Topology.IsEmbedding.t2Space
      (f := fun x : T.space => fun j => (x : Fin m →₀ ℝ) j) ⟨⟨rfl⟩, ?_⟩
    intro x y h
    exact Subtype.ext (Finsupp.ext fun j => congrFun h j)
  have hfin : L.faces.Finite := ψ.isPLMap_toFun.1
  have : CompactSpace L.space := isCompact_iff_compactSpace.1
    (hfin.isCompact_biUnion fun s _ => (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)))
  have hψc : Continuous ψ.toEquiv := continuous_induced_rng.2 (continuous_pi hc)
  have hψs : Continuous ψ.toEquiv.symm := hψc.continuous_symm_of_equiv_compact_to_t2
  have hwL : w ∈ L.space := L.subset_space hw (Finset.mem_singleton_self w)
  have hcl : IsClopen {x : L.space | (x : EuclideanSpace ℝ (Fin N)) = w} := by
    constructor
    · exact isClosed_singleton.preimage continuous_subtype_val
    · have hC : IsClosed (⋃ s ∈ {s ∈ L.faces | w ∉ s},
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N)))) :=
        (hfin.subset (sep_subset _ _)).isClosed_biUnion
          fun s _ => (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
      have e : {x : L.space | (x : EuclideanSpace ℝ (Fin N)) = w} =
          (Subtype.val ⁻¹' (⋃ s ∈ {s ∈ L.faces | w ∉ s},
            convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N)))))ᶜ := by
        ext ⟨x, hx⟩
        simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_iUnion, exists_prop,
          not_exists, not_and]
        constructor
        · rintro rfl s ⟨hs, hws⟩ hx'
          exact hws ((vertex_mem_convexHull_iff (mem_vertices.2 hw) hs).1 hx')
        · intro h
          obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
          by_cases hws : w ∈ s
          · rw [hiso s hs hws, Finset.coe_singleton, convexHull_singleton] at hxs
            exact hxs
          · exact (h s ⟨hs, hws⟩ hxs).elim
      rw [e]
      exact (hC.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨j, k, hjk, s₀, hs₀, hy⟩ := (hT.1 _ (ψ.toEquiv ⟨w, hwL⟩).2).onSeg hT.2.2
  set σ : unitInterval → T.space := fun u =>
    ⟨AffineMap.lineMap (Finsupp.single j (1 : ℝ)) (Finsupp.single k 1) (u : ℝ),
      hT.2.1 j k hjk u u.2⟩ with hσdef
  have hσ : Continuous σ := continuous_induced_rng.2 (continuous_pi fun i => by
    simp only [σ, Function.comp_def, AffineMap.lineMap_apply_module, Finsupp.add_apply,
      Finsupp.smul_apply]
    fun_prop)
  set Q := (fun u => ψ.toEquiv.symm (σ u)) ⁻¹'
    {x : L.space | (x : EuclideanSpace ℝ (Fin N)) = w} with hQdef
  have hQ : IsClopen Q := hcl.preimage (hψs.comp hσ)
  have hu₀ : (⟨s₀, hs₀⟩ : unitInterval) ∈ Q := by
    show (ψ.toEquiv.symm (σ ⟨s₀, hs₀⟩) : EuclideanSpace ℝ (Fin N)) = w
    have : σ ⟨s₀, hs₀⟩ = ψ.toEquiv ⟨w, hwL⟩ := Subtype.ext hy.symm
    rw [this, Equiv.symm_apply_apply]
  have huniv : Q = univ := (isClopen_iff.1 hQ).resolve_left (nonempty_iff_ne_empty.1 ⟨_, hu₀⟩)
  have h0 : (0 : unitInterval) ∈ Q := huniv ▸ mem_univ _
  have h1 : (1 : unitInterval) ∈ Q := huniv ▸ mem_univ _
  have e01 : σ 0 = σ 1 := ψ.toEquiv.symm.injective (Subtype.ext (h0.trans h1.symm))
  have := congrArg Subtype.val e01
  simp only [σ, Set.Icc.coe_zero, Set.Icc.coe_one, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at this
  exact hjk ((Finsupp.single_left_inj one_ne_zero).1 this)

/-- a face with at least four vertices gives a face with at least three in a vertex link -/
lemma link_face {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) {v : E} (hv : v ∈ s)
    (h4 : 4 ≤ s.card) : ∃ t ∈ (K.link {v}).faces, 3 ≤ t.card := by
  have hc : (s.erase v).card = s.card - 1 := Finset.card_erase_of_mem hv
  refine ⟨s.erase v, ⟨K.down_closed hs (Finset.erase_subset v s)
    (Finset.card_pos.1 (by omega)), Finset.disjoint_singleton_left.2 (Finset.notMem_erase v s),
    ?_⟩, by omega⟩
  rw [← Finset.insert_eq, Finset.insert_erase hv]
  exact hs

/-- an edge in no triangle makes its end an isolated vertex of the link of the other end -/
lemma link_iso {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) (h2 : s.card = 2) {v w : E}
    (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) (hno : ∀ t ∈ K.faces, s ⊆ t → t.card ≠ 3) :
    {w} ∈ (K.link {v}).faces ∧ ∀ t ∈ (K.link {v}).faces, w ∈ t → t = {w} := by
  have hs' : s = {v, w} := (Finset.eq_of_subset_of_card_le
    (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;>
      assumption) (by rw [h2, Finset.card_pair hvw])).symm
  refine ⟨⟨K.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w),
    Finset.disjoint_singleton.2 hvw, ?_⟩, fun t ht hwt => ?_⟩
  · rw [← Finset.insert_eq, ← hs']
    exact hs
  by_contra hne
  obtain ⟨u, hut, huw⟩ : ∃ u ∈ t, u ≠ w := by
    by_contra h'
    push Not at h'
    exact hne (Finset.eq_singleton_iff_unique_mem.2 ⟨hwt, h'⟩)
  have huv : u ≠ v := by
    rintro rfl
    exact Finset.disjoint_singleton_left.1 ht.2.1 hut
  have hus : u ∉ s := by
    rw [hs']; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv, huw⟩
  have hsub : insert u s ⊆ {v} ∪ t := by
    intro x
    rw [hs']
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    rintro (rfl | rfl | rfl)
    · exact Or.inr hut
    · exact Or.inl rfl
    · exact Or.inr hwt
  exact hno (insert u s) (K.down_closed ht.2.2 hsub (Finset.insert_nonempty _ _))
    (Finset.subset_insert u s) (by rw [Finset.card_insert_of_notMem hus, h2])

end Faces

namespace Faces
open scoped Classical in
/-- every face of the triangulation of a surface has at most three vertices -/
theorem faceCard (h : PLCont) : FaceCard := by
  intro Y s hs
  by_contra hcard
  have h4 : 4 ≤ s.card := by omega
  obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  have hvK : v ∈ Y.pl.complex.vertices :=
    Y.pl.complex.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨t, ht, h3⟩ := link_face Y.pl.complex hs hv h4
  rcases Y.pl.isCombinatorialManifoldWithBoundary.2 v hvK with hψ | hψ
  · exact Nonempty.elim hψ fun ψ =>
      noTriangle _ _ good_bdry ψ (h _ _ _ _ ψ.isPLMap_toFun) ht h3
  · exact Nonempty.elim hψ fun ψ =>
      noTriangle _ _ good_simplex ψ (h _ _ _ _ ψ.isPLMap_toFun) ht h3
end Faces

namespace Faces
open scoped Classical in
/-- every edge of the triangulation of a surface lies in a triangle -/
theorem edgeInTri (h : PLCont) : EdgeInTri := by
  intro Y s hs h2
  by_contra hno
  push Not at hno
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 h2
  have hv : v ∈ ({v, w} : Finset _) := Finset.mem_insert_self v {w}
  have hw : w ∈ ({v, w} : Finset _) := Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  have hvK : v ∈ Y.pl.complex.vertices :=
    Y.pl.complex.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨hw1, hw2⟩ := link_iso Y.pl.complex hs h2 hv hw hvw hno
  rcases Y.pl.isCombinatorialManifoldWithBoundary.2 v hvK with hψ | hψ
  · exact Nonempty.elim hψ fun ψ =>
      noIsolated _ _ good_bdry ψ (h _ _ _ _ ψ.isPLMap_toFun) hw1 hw2
  · exact Nonempty.elim hψ fun ψ =>
      noIsolated _ _ good_simplex ψ (h _ _ _ _ ψ.isPLMap_toFun) hw1 hw2

end Faces

end DijkgraafWitten
