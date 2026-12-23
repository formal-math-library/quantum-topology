/-
The top simplices of a convex part of a complex at a simplex of one dimension less.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Cofaces in a convex part

A convex part of dimension `n` of a finite complex is a union of its closed simplices.  A simplex
of dimension `n - 1` in it is in two simplices of dimension `n` of the part when it has an inner
point of the part, and in one when an affine function that is nowhere positive on the part
vanishes on it.

## Main definitions

* `LowDimensionalTopology.Tower.cofacesIn`: the simplices at a simplex with one corner more, in a part.

## Main results

* `LowDimensionalTopology.Tower.card_cofacesIn_eq_one`, `LowDimensionalTopology.Tower.card_cofacesIn_eq_two`.
-/

open Set Module Canon

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} {A : Set E} {a τ : Finset E} {n : ℕ} {x v : E}

/-- From an inner point one can go on away from every other point. -/
theorem exists_pos_mem_of_mem_intrinsicInterior (hx : x ∈ intrinsicInterior ℝ A) (hv : v ∈ A) :
    ∃ r : ℝ, 0 < r ∧ x + r • (x - v) ∈ A := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hx
  let c : ℝ → affineSpan ℝ A := fun r => ⟨r • ((y : E) - v) +ᵥ (y : E),
    AffineSubspace.smul_vsub_vadd_mem _ r y.2 (subset_affineSpan ℝ A hv) y.2⟩
  have hc : Continuous c := by fun_prop
  have h0 : c 0 = y := Subtype.ext (by simp [c])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_interior.preimage hc).mem_nhds (show (0 : ℝ) ∈ c ⁻¹' interior _ by
      rw [mem_preimage, h0]; exact hy))
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have h := interior_subset (hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith))
  simpa [c, vadd_eq_add, add_comm] using h

variable (A) in
/-- The simplices at a simplex with one corner more, in a part of a finite complex. -/
def cofacesIn (hK : K.faces.Finite) (a : Finset E) : Finset (Finset E) := by
  classical
  exact hK.toFinset.filter fun τ => τ.card = a.card + 1 ∧ a ⊆ τ ∧ (τ : Set E) ⊆ A

/-- Membership in the cofaces. -/
theorem mem_cofacesIn {hK : K.faces.Finite} :
    τ ∈ cofacesIn A hK a ↔ τ ∈ K.faces ∧ τ.card = a.card + 1 ∧ a ⊆ τ ∧ (τ : Set E) ⊆ A := by
  classical
  simp [cofacesIn]

variable [FiniteDimensional ℝ E]

/-- A simplex of full dimension in a part spans it. -/
theorem affineSpan_eq_of_card (hdim : finrank ℝ (vectorSpan ℝ A) = n) (hτ : τ ∈ K.faces)
    (hn : τ.card = n + 1) (hA : (τ : Set E) ⊆ A) :
    affineSpan ℝ (τ : Set E) = affineSpan ℝ A := by
  have h := (K.indep hτ).affineSpan_eq_of_le_of_card_eq_finrank_add_one
    (sp := affineSpan ℝ A) (affineSpan_mono ℝ (by simpa using hA))
    (by rw [direction_affineSpan, hdim, Fintype.card_coe, hn])
  simpa using h

omit [FiniteDimensional ℝ E] in
/-- The values of an affine function on a simplex. -/
theorem affine_apply_eq_zero (g : E →ᴬ[ℝ] ℝ) (ha : ∀ y ∈ a, g y = 0)
    (hx : x ∈ affineSpan ℝ (a : Set E)) : g x = 0 :=
  (AffineMap.eqOn_affineSpan (f := g.toAffineMap) (g := AffineMap.const ℝ E 0)
    (s := (a : Set E)) fun y hy => ha y hy) hx

variable (hK : K.faces.Finite) (hA : IsCellUnion K A) (hconv : Convex ℝ A)
  (hdim : finrank ℝ (vectorSpan ℝ A) = n) (ha : a ∈ K.faces) (han : a.card = n)
  (haA : (a : Set E) ⊆ A) {g : E →ᴬ[ℝ] ℝ} (hg : ∀ y ∈ a, g y = 0)
include hK hA hconv hdim ha han haA hg

omit hA hconv in
/-- A function that vanishes on the simplex and not on the part is not zero at the new corner, and
two new corners on one side are one. -/
theorem apex_spec (hne : ∃ y ∈ A, g y ≠ 0) {τ τ' : Finset E} (hτ : τ ∈ cofacesIn A hK a)
    (hτ' : τ' ∈ cofacesIn A hK a) :
    ∃ z ∈ τ, z ∉ a ∧ g z ≠ 0 ∧ (∀ y ∈ τ, y = z ∨ y ∈ a) ∧
      ∀ z' ∈ τ', 0 < g z * g z' → τ = τ' := by
  classical
  obtain ⟨hτK, hτn, haτ, hτA⟩ := mem_cofacesIn.1 hτ
  obtain ⟨hτK', hτn', haτ', hτA'⟩ := mem_cofacesIn.1 hτ'
  have hget : ∀ {σ : Finset E}, σ.card = a.card + 1 → a ⊆ σ →
      ∃ z, z ∉ a ∧ σ = insert z a := fun {σ} hσ haσ => by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (σ \ a).card = 1 by
      rw [Finset.card_sdiff_of_subset haσ, hσ]; omega)
    refine ⟨z, (Finset.mem_sdiff.1 (hz.symm.subset (Finset.mem_singleton_self z))).2, ?_⟩
    rw [Finset.insert_eq, ← hz, Finset.sdiff_union_of_subset haσ]
  obtain ⟨z, hza, rfl⟩ := hget hτn haτ
  obtain ⟨w, hwa, rfl⟩ := hget hτn' haτ'
  have hspan := affineSpan_eq_of_card hdim hτK (by rw [hτn, han]) hτA
  have hz0 : g z ≠ 0 := fun e => by
    obtain ⟨y, hy, hy0⟩ := hne
    refine hy0 (affine_apply_eq_zero g (fun u hu => ?_) (hspan ▸ subset_affineSpan ℝ A hy))
    rcases Finset.mem_insert.1 hu with rfl | hu
    exacts [e, hg u hu]
  refine ⟨z, Finset.mem_insert_self _ _, hza, hz0, fun y hy => Finset.mem_insert.1 hy,
    fun z' hz' hpos => ?_⟩
  obtain rfl : z' = w := (Finset.mem_insert.1 hz').resolve_right fun h => by
    simp [hg z' h] at hpos
  -- the second corner on the first simplex
  obtain ⟨c, hc, hz'eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
    (p := fun y : ↥(insert z a) => (y : E)) (p1 := z')
    (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hspan]
        exact subset_affineSpan ℝ A (hτA' (by simp)))
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hc] at hz'eq
  let w' : E → ℝ := fun y => if h : y ∈ insert z a then c ⟨y, h⟩ else 0
  have hw' : ∑ y ∈ insert z a, w' y = 1 := by
    rw [← Finset.sum_coe_sort, ← hc]
    exact Finset.sum_congr rfl fun y _ => dif_pos y.2
  have hsum : ∑ y ∈ insert z a, w' y • y = z' := by
    rw [hz'eq, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun y _ => by simp only [w', dif_pos y.2]
  have hgz : g z' = w' z * g z := by
    rw [← hsum, affine_sum_smul g hw', Finset.sum_insert hza, Finset.sum_eq_zero fun y hy => by
      rw [hg y hy, smul_zero]]
    simp
  have hwz : 0 < w' z := by
    rw [hgz] at hpos
    nlinarith [mul_self_pos.2 hz0]
  rcases a.eq_empty_or_nonempty with rfl | hane
  · simp only [Finset.sum_insert hza, Finset.sum_empty, add_zero] at hw' hsum
    rw [hw', one_smul] at hsum
    rw [hsum]
  -- a point in both open simplices
  set M : ℝ := ∑ y ∈ a, |w' y| + 1 with hM
  have hM0 : 0 < M := by positivity
  set ε : ℝ := 1 / (2 * a.card * M + 2) with hε
  have hcard : (0 : ℝ) < a.card := Nat.cast_pos.2 hane.card_pos
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by positivity)]
    nlinarith [mul_pos hcard hM0]
  have hkey : ε * (a.card * M + 1) ≤ 1 / 2 := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hweight : ∀ y ∈ a, 0 < (1 - ε) / a.card + ε * w' y := fun y hy => by
    have h1 : |w' y| + 1 ≤ M := by
      have := Finset.single_le_sum (f := fun y => |w' y|) (fun u _ => abs_nonneg _) hy
      linarith
    rw [div_add' _ _ _ hcard.ne', lt_div_iff₀ hcard, zero_mul]
    nlinarith [neg_abs_le (w' y), mul_le_mul_of_nonneg_left h1 (mul_nonneg hε0.le hcard.le),
      mul_pos hε0 hcard]
  refine face_eq_of_mem_openFace hτK hτK'
    (x := (1 - ε) • (∑ y ∈ a, ((1 : ℝ) / a.card) • y) + ε • z')
    ⟨fun y => if y = z then ε * w' z else (1 - ε) / a.card + ε * w' y, fun y hy => ?_, ?_, ?_⟩
    ⟨fun y => if y = z' then ε else (1 - ε) / a.card, fun y _ => ?_, ?_, ?_⟩
  · simp only
    split_ifs with h
    · exact mul_pos hε0 hwz
    · exact hweight y ((Finset.mem_insert.1 hy).resolve_left h)
  · rw [Finset.sum_insert hza, if_pos rfl, Finset.sum_congr rfl fun y hy =>
      if_neg (ne_of_mem_of_not_mem hy hza)]
    rw [Finset.sum_insert hza] at hw'
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [mul_div_cancel₀ _ hcard.ne']
    linear_combination ε * hw'
  · beta_reduce
    rw [Finset.sum_insert hza, if_pos rfl, Finset.sum_congr rfl fun y hy => by
      rw [if_neg (ne_of_mem_of_not_mem hy hza)]]
    rw [← hsum, Finset.sum_insert hza]
    simp only [smul_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib,
      div_eq_mul_inv, one_mul]
    abel
  · simp only
    split_ifs
    · exact hε0
    · exact div_pos (by linarith) hcard
  · rw [Finset.sum_insert hwa, if_pos rfl, Finset.sum_congr rfl fun y hy =>
      if_neg (ne_of_mem_of_not_mem hy hwa), Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard.ne']
    ring
  · beta_reduce
    rw [Finset.sum_insert hwa, if_pos rfl, Finset.sum_congr rfl fun y hy => by
      rw [if_neg (ne_of_mem_of_not_mem hy hwa)]]
    simp only [Finset.smul_sum, smul_smul, div_eq_mul_inv, one_mul]
    abel

/-- Beside the simplex there is a coface on every side that the part reaches. -/
theorem exists_coface (hx : x ∈ openFace a) {y : E} (hy : y ∈ A) (hy0 : g y ≠ 0) :
    ∃ τ ∈ cofacesIn A hK a, ∃ z ∈ τ, 0 < g z * g y := by
  classical
  obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK ha hx
  have hxA : x ∈ A := convexHull_min haA hconv (openFace_subset_convexHull a hx)
  have hx0 : g x = 0 := affine_apply_eq_zero g hg
    (convexHull_subset_affineSpan _ (openFace_subset_convexHull a hx))
  have hcont : Continuous fun l : ℝ => (1 - l) • x + l • y := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) 0 (by simpa using hxU)
  set l := min (δ / 2) (1 / 2)
  have hl : 0 < l := lt_min (by linarith) (by norm_num)
  have hl1 : l ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set p := (1 - l) • x + l • y with hp
  have hpU : p ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hl]
    linarith [min_le_left (δ / 2) (1 / 2)])
  have hpA : p ∈ A := hconv hxA hy (by linarith) hl.le (by ring)
  have hgp : g p = l * g y := by
    rw [hp, show g ((1 - l) • x + l • y) = _ from
      Convex.combo_affine_apply (f := g.toAffineMap) (by ring)]
    show (1 - l) • g x + l • g y = l * g y
    rw [hx0]; simp
  obtain ⟨τ, hτ, haτ, hpτ⟩ := hstar p ⟨hA.subset hpA, hpU⟩
  have hτA : (τ : Set E) ⊆ A :=
    (subset_convexHull ℝ _).trans (hA.convexHull_subset τ hτ ⟨p, hpτ, hpA⟩)
  obtain ⟨w, hw, hw1, hwp⟩ := hpτ
  rw [← hwp, affine_sum_smul g hw1] at hgp
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ τ, 0 < g z * g y := by
    by_contra hcon
    push Not at hcon
    have h2 : l * g y * g y ≤ 0 := by
      rw [← hgp, Finset.sum_mul]
      exact Finset.sum_nonpos fun z hz => by
        rw [smul_eq_mul, mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (hw z hz).le (hcon z hz)
    nlinarith [mul_pos hl (mul_self_pos.2 hy0)]
  have hza : z ∉ a := fun h => by simp [hg z h] at hzy
  refine ⟨τ, mem_cofacesIn.2 ⟨hτ, le_antisymm ?_ ?_, haτ, hτA⟩, z, hz, hzy⟩
  · have h1 := Submodule.finrank_mono (vectorSpan_mono ℝ hτA)
    have h2 := (K.indep hτ).finrank_vectorSpan (n := τ.card - 1)
      (by simp only [Fintype.card_coe]; have := (K.nonempty_of_mem_faces hτ).card_pos; omega)
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h2
    omega
  · have := Finset.card_le_card (Finset.insert_subset hz haτ)
    rw [Finset.card_insert_of_notMem hza] at this
    omega

/-- **On the rim of a convex part a simplex has one coface.** -/
theorem card_cofacesIn_eq_one (hle : ∀ y ∈ A, g y ≤ 0) (hne : ∃ y ∈ A, g y ≠ 0) :
    (cofacesIn A hK a).card = 1 := by
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces ha)
  obtain ⟨y, hy, hy0⟩ := hne
  obtain ⟨τ, hτ, -⟩ := exists_coface hK hA hconv hdim ha han haA hg hx hy hy0
  refine Finset.card_eq_one.2 ⟨τ, Finset.eq_singleton_iff_unique_mem.2 ⟨hτ, fun σ hσ => ?_⟩⟩
  obtain ⟨z, hz, -, hz0, -, huniq⟩ :=
    apex_spec hK hdim ha han haA hg ⟨y, hy, hy0⟩ hσ hτ
  obtain ⟨z', hz', -, hz0', -, -⟩ :=
    apex_spec hK hdim ha han haA hg ⟨y, hy, hy0⟩ hτ hσ
  refine huniq z' hz' (mul_pos_of_neg_of_neg ?_ ?_)
  · exact lt_of_le_of_ne (hle z ((mem_cofacesIn.1 hσ).2.2.2 hz)) hz0
  · exact lt_of_le_of_ne (hle z' ((mem_cofacesIn.1 hτ).2.2.2 hz')) hz0'

/-- **At an inner point of a convex part a simplex has two cofaces.** -/
theorem card_cofacesIn_eq_two (hx : x ∈ openFace a) (hxi : x ∈ intrinsicInterior ℝ A)
    (hne : ∃ y ∈ A, g y ≠ 0) : (cofacesIn A hK a).card = 2 := by
  classical
  obtain ⟨y, hy, hy0⟩ := hne
  obtain ⟨r, hr, hyr⟩ := exists_pos_mem_of_mem_intrinsicInterior hxi hy
  have hx0 : g x = 0 := affine_apply_eq_zero g hg
    (convexHull_subset_affineSpan _ (openFace_subset_convexHull a hx))
  have hgr : g (x + r • (x - y)) = -r * g y := by
    have h := g.toAffineMap.map_vadd x (r • (x - y))
    have h' := g.toAffineMap.linearMap_vsub x y
    simp only [vadd_eq_add, vsub_eq_sub, map_smul, ContinuousAffineMap.coe_toAffineMap] at h h'
    rw [add_comm x, h, h', hx0, smul_eq_mul]
    ring
  have hne' : g (x + r • (x - y)) ≠ 0 := by rw [hgr]; simp [hr.ne', hy0]
  obtain ⟨τ, hτ, z, hz, hzy⟩ := exists_coface hK hA hconv hdim ha han haA hg hx hy hy0
  obtain ⟨τ', hτ', z', hz', hzy'⟩ := exists_coface hK hA hconv hdim ha han haA hg hx hyr hne'
  rw [hgr] at hzy'
  have hneg : g z * g z' < 0 := by
    by_contra hnot
    push Not at hnot
    nlinarith [mul_nonneg hnot (mul_nonneg hr.le (mul_self_nonneg (g y))), mul_pos hzy hzy']
  refine Finset.card_eq_two.2 ⟨τ, τ', fun e => ?_, ?_⟩
  · subst e
    obtain ⟨w, -, -, -, hall, -⟩ := apex_spec hK hdim ha han haA hg ⟨y, hy, hy0⟩ hτ hτ
    have hw : ∀ v ∈ τ, g v ≠ 0 → v = w := fun v hv hv0 =>
      (hall v hv).resolve_right fun h => hv0 (hg v h)
    rw [hw z hz (left_ne_zero_of_mul hzy.ne'), hw z' hz' (left_ne_zero_of_mul hzy'.ne')] at hneg
    nlinarith [mul_self_nonneg (g w)]
  · ext σ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hσ => ?_, by rintro (rfl | rfl) <;> assumption⟩
    obtain ⟨w, hw, -, hw0, -, h1⟩ := apex_spec hK hdim ha han haA hg ⟨y, hy, hy0⟩ hσ hτ
    obtain ⟨w', hw', -, -, hall, h2⟩ :=
      apex_spec hK hdim ha han haA hg ⟨y, hy, hy0⟩ hσ hτ'
    obtain rfl : w = w' := (hall w hw).resolve_right fun h => hw0 (hg w h)
    rcases lt_or_gt_of_ne (mul_ne_zero hw0 (left_ne_zero_of_mul hzy.ne')) with h | h
    · refine .inr (h2 z' hz' ?_)
      nlinarith [mul_pos_of_neg_of_neg h hneg, mul_self_pos.2 (left_ne_zero_of_mul hzy.ne')]
    · exact .inl (h1 z hz h)

end LowDimensionalTopology.Tower
