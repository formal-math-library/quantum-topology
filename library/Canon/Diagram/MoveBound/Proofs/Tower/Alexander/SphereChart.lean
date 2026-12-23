/-
A chart of the boundary of a tetrahedron outside a window.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.RingFlip
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# A chart of the boundary of a tetrahedron

If an open set meets the boundary of a tetrahedron, the boundary outside it has a chart with
boundedly many pieces both ways: three facets are projected into the fourth, and what is left of
the fourth outside a small triangle about a point of the open set is turned outside.

## Main definitions

* `LowDimensionalTopology.Tower.facetProjection`, `lowerLift`, `upperLift`.

## Main results

* `LowDimensionalTopology.Tower.exists_sphereChart`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

open Plane

/-- The boundary of a tetrahedron by coordinates. -/
theorem mem_frontier_iff_coord {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : AffineBasis ι ℝ E) (x : E) :
    x ∈ frontier (convexHull ℝ (range b)) ↔ (∀ i, 0 ≤ b.coord i x) ∧ ∃ i, b.coord i x = 0 := by
  rw [((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_eq, b.interior_convexHull,
    b.convexHull_eq_nonneg_coord, mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, not_forall]
  exact and_congr_right fun h => exists_congr fun i =>
    ⟨fun hi => le_antisymm (not_lt.1 hi) (h i), fun hi => hi.le.not_gt⟩

variable (b : AffineBasis (Fin 4) ℝ Space3) (B : AffineBasis (Fin 3) ℝ ℂ)

/-- The projection along the last corner: the three facets through it go onto the triangle. -/
def facetProjection : Space3 →ᵃ[ℝ] ℂ :=
  ∑ i : Fin 3, (LinearMap.toSpanSingleton ℝ ℂ (B i)).toAffineMap.comp
    (b.coord i.castSucc + (3⁻¹ : ℝ) • b.coord 3)

/-- The lift to the facet opposite the last corner. -/
def lowerLift : ℂ →ᵃ[ℝ] Space3 :=
  ∑ i : Fin 3, (LinearMap.toSpanSingleton ℝ Space3 (b i.castSucc)).toAffineMap.comp (B.coord i)

/-- The lift to the facets through the last corner, on the side of the least coordinate `j`. -/
def sideLift (j : Fin 3) : ℂ →ᵃ[ℝ] Space3 :=
  ∑ i : Fin 3, (LinearMap.toSpanSingleton ℝ Space3 (b i.castSucc)).toAffineMap.comp
      (B.coord i - B.coord j) +
    (LinearMap.toSpanSingleton ℝ Space3 (b 3)).toAffineMap.comp ((3 : ℝ) • B.coord j)

/-- The lift to the facets through the last corner. -/
def upperLift (y : ℂ) : Space3 :=
  let m := Finset.univ.inf' Finset.univ_nonempty fun i => B.coord i y
  ∑ i : Fin 3, (B.coord i y - m) • b i.castSucc + (3 * m) • b 3

/-- The coordinates of the projection. -/
theorem coord_facetProjection (x : Space3) (i : Fin 3) :
    B.coord i (facetProjection b B x) = b.coord i.castSucc x + 3⁻¹ * b.coord 3 x := by
  have hsum := b.sum_coord_apply_eq_one (k := ℝ) x
  rw [Fin.sum_univ_four] at hsum
  let w : Fin 3 → ℝ := fun j => b.coord j.castSucc x + 3⁻¹ * b.coord 3 x
  have hw : ∑ j, w j = 1 := by
    rw [Fin.sum_univ_three]
    simp only [w]
    show b.coord 0 x + _ + (b.coord 1 x + _) + (b.coord 2 x + _) = _
    linarith
  have e : facetProjection b B x = Finset.univ.affineCombination ℝ B w := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw]
    simp [facetProjection, w, Fin.sum_univ_three, add_smul]
  rw [e, B.coord_apply_combination_of_mem (Finset.mem_univ i) hw]

/-- The coordinates of a combination of the corners. -/
theorem coord_combination {z : Fin 3 → ℝ} {s : ℝ} (h : ∑ i, z i + s = 1) :
    (∀ i : Fin 3, b.coord i.castSucc (∑ j : Fin 3, z j • b j.castSucc + s • b 3) = z i) ∧
      b.coord 3 (∑ j : Fin 3, z j • b j.castSucc + s • b 3) = s := by
  let w : Fin 4 → ℝ := ![z 0, z 1, z 2, s]
  have hw : ∑ j, w j = 1 := by
    rw [Fin.sum_univ_four, ← h, Fin.sum_univ_three]
    simp [w]
  have e : ∑ j : Fin 3, z j • b j.castSucc + s • b 3 = Finset.univ.affineCombination ℝ b w := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw, Fin.sum_univ_four,
      Fin.sum_univ_three]
    simp [w]
  refine ⟨fun i => ?_, ?_⟩ <;> rw [e, b.coord_apply_combination_of_mem (Finset.mem_univ _) hw]
  · fin_cases i <;> simp [w]
  · simp [w]

/-- The coordinates of the lower lift. -/
theorem coord_lowerLift (y : ℂ) :
    (∀ i : Fin 3, b.coord i.castSucc (lowerLift b B y) = B.coord i y) ∧
      b.coord 3 (lowerLift b B y) = 0 := by
  have e : lowerLift b B y = ∑ j : Fin 3, B.coord j y • b j.castSucc + (0 : ℝ) • b 3 := by
    simp [lowerLift, Fin.sum_univ_three]
  rw [e]
  exact coord_combination b (by simp)

/-- The coordinates of the upper lift. -/
theorem coord_upperLift (y : ℂ) :
    (∀ i : Fin 3, b.coord i.castSucc (upperLift b B y) =
        B.coord i y - Finset.univ.inf' Finset.univ_nonempty fun j => B.coord j y) ∧
      b.coord 3 (upperLift b B y) =
        3 * Finset.univ.inf' Finset.univ_nonempty fun j => B.coord j y := by
  refine coord_combination b (z := fun i => _) ?_
  rw [Finset.sum_sub_distrib, B.sum_coord_apply_eq_one]
  simp

/-- A point of a boundary has its projection in the triangle. -/
theorem facetProjection_mem {x : Space3} (hx : ∀ i, 0 ≤ b.coord i x) :
    facetProjection b B x ∈ convexHull ℝ (range B) := by
  rw [B.convexHull_eq_nonneg_coord]
  intro i
  rw [coord_facetProjection]
  have := hx i.castSucc
  have := hx 3
  positivity

/-- The lower lift has the projection as its inverse. -/
theorem facetProjection_lowerLift (y : ℂ) : facetProjection b B (lowerLift b B y) = y :=
  B.ext_elem fun i => by
    rw [coord_facetProjection, (coord_lowerLift b B y).1 i, (coord_lowerLift b B y).2]
    ring

/-- The upper lift has the projection as its inverse. -/
theorem facetProjection_upperLift (y : ℂ) : facetProjection b B (upperLift b B y) = y :=
  B.ext_elem fun i => by
    rw [coord_facetProjection, (coord_upperLift b B y).1 i, (coord_upperLift b B y).2]
    ring

/-- On the lower facet the projection has the lower lift as its inverse. -/
theorem lowerLift_facetProjection {x : Space3} (h : b.coord 3 x = 0) :
    lowerLift b B (facetProjection b B x) = x := by
  refine b.ext_elem fun i => ?_
  induction i using Fin.lastCases with
  | last => exact (coord_lowerLift b B _).2.trans h.symm
  | cast i => rw [(coord_lowerLift b B _).1 i, coord_facetProjection, h, mul_zero, add_zero]

/-- On the upper facets the projection has the upper lift as its inverse. -/
theorem upperLift_facetProjection {x : Space3} (hx : ∀ i, 0 ≤ b.coord i x) {j : Fin 3}
    (h : b.coord j.castSucc x = 0) : upperLift b B (facetProjection b B x) = x := by
  have hm : (Finset.univ.inf' Finset.univ_nonempty fun i => B.coord i (facetProjection b B x)) =
      3⁻¹ * b.coord 3 x := by
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ j)).trans_eq ?_)
      (Finset.le_inf' _ _ fun i _ => ?_)
    · rw [coord_facetProjection, h, zero_add]
    · rw [coord_facetProjection]
      exact le_add_of_nonneg_left (hx _)
  refine b.ext_elem fun i => ?_
  induction i using Fin.lastCases with
  | last => exact ((coord_upperLift b B _).2.trans (by rw [hm]; show _ = b.coord 3 x; ring))
  | cast i => rw [(coord_upperLift b B _).1 i, coord_facetProjection, hm]; ring

/-- The upper lift has three pieces. -/
theorem hasPiecesOn_upperLift (X : Set ℂ) : HasPiecesOn 3 (upperLift b B) X := by
  refine ⟨sideLift b B, fun y _ => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => B.coord i y
  refine ⟨j, ?_⟩
  simp [upperLift, sideLift, hj, Fin.sum_univ_three, sub_smul]
  abel

/-- A triangle twice as large, seen from `q`. -/
theorem exists_doubleTriangle {q : ℂ} (hq : ∀ i, 0 < B.coord i q) :
    ∃ B₂ : AffineBasis (Fin 3) ℝ ℂ, convexHull ℝ (range B₂) = {y | cornerGauge B q y ≤ 2} := by
  let e : ℂ ≃ᵃ[ℝ] ℂ := AffineEquiv.homothetyUnitsMulHom q (Units.mk0 2 two_ne_zero)
  have he : ∀ y, e y = q + (2 : ℝ) • (y - q) := fun y => by
    simp [e, AffineMap.homothety_apply, add_comm]
  let B₂ : AffineBasis (Fin 3) ℝ ℂ := ⟨e ∘ B, B.ind.map' e.toAffineMap e.injective, by
    rw [range_comp]; exact e.span_eq_top_iff.1 B.tot⟩
  have hcoord : ∀ i y, B.coord i (e y) = B.coord i q + 2 * (B.coord i y - B.coord i q) :=
    fun i y => by
      have h := (B.coord i).linearMap_vsub y q
      simp only [vsub_eq_sub] at h
      rw [he, add_comm, ← vadd_eq_add, AffineMap.map_vadd, map_smul, h, vadd_eq_add, smul_eq_mul,
        add_comm]
  have hle : ∀ y, cornerGauge B q (e y) ≤ 2 ↔ cornerGauge B q y ≤ 1 := fun y => by
    simp only [cornerGauge, Finset.sup'_le_iff, hcoord]
    refine forall₂_congr fun i _ => ?_
    have hne := (hq i).ne'
    rw [show (B.coord i q + 2 * (B.coord i y - B.coord i q)) / B.coord i q =
      2 * (B.coord i y / B.coord i q) - 1 by field_simp; ring]
    constructor <;> intro <;> linarith
  refine ⟨B₂, ?_⟩
  rw [show range B₂ = e '' range B from range_comp e B, ← AffineEquiv.coe_toAffineMap,
    ← AffineMap.image_convexHull]
  ext y
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [mem_ofPred_eq, hle, cornerGauge_le_one_iff hq, AffineEquiv.coe_toAffineMap,
    e.injective.mem_set_image]

/-- **A chart of the boundary of a tetrahedron outside an open set**, with at most `84` pieces
both ways. -/
theorem exists_sphereChart {U : Set Space3} (hU : IsOpen U)
    (hne : (U ∩ frontier (convexHull ℝ (range b))).Nonempty) :
    ∃ (B : AffineBasis (Fin 3) ℝ ℂ) (D : Set Space3) (ψ : Space3 → ℂ) (ψi : ℂ → Space3),
      D ⊆ frontier (convexHull ℝ (range b)) ∧ frontier (convexHull ℝ (range b)) ⊆ D ∪ U ∧
      IsClosed D ∧ InvOn ψi ψ D (convexHull ℝ (range B)) ∧
      BijOn ψ D (convexHull ℝ (range B)) ∧ ContinuousOn ψ D ∧
      ContinuousOn ψi (convexHull ℝ (range B)) ∧ HasPiecesOn 84 ψ D ∧
      HasPiecesOn 84 ψi (convexHull ℝ (range B)) ∧
      ∀ x ∈ D, x ∉ U → ψ x ∈ interior (convexHull ℝ (range B)) := by
  classical
  obtain ⟨x₀, hx₀U, hx₀⟩ := hne
  rw [mem_frontier_iff_coord] at hx₀
  obtain ⟨hx₀n, i₀, hi₀⟩ := hx₀
  -- number the corners so that the point is in the facet opposite the last one
  have hrange : range (b.reindex (Equiv.swap i₀ 3)) = range b := by
    rw [AffineBasis.coe_reindex, Equiv.surjective _ |>.range_comp]
  rw [← hrange]
  have hx₀3 : (b.reindex (Equiv.swap i₀ 3)).coord 3 x₀ = 0 := by
    rw [AffineBasis.coord_reindex]
    simpa using hi₀
  have hx₀n' : ∀ i, 0 ≤ (b.reindex (Equiv.swap i₀ 3)).coord i x₀ := fun i => by
    rw [AffineBasis.coord_reindex]
    exact hx₀n _
  generalize b.reindex (Equiv.swap i₀ 3) = c at hx₀3 hx₀n'
  clear hi₀ hx₀n hrange
  obtain ⟨B⟩ : Nonempty (AffineBasis (Fin 3) ℝ ℂ) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [Complex.finrank_real_complex])
  -- a point of the open facet in the open set
  obtain ⟨p, hpU, hp3, hppos⟩ : ∃ p, p ∈ U ∧ c.coord 3 p = 0 ∧
      ∀ i : Fin 3, 0 < c.coord i.castSucc p := by
    obtain ⟨hm, hm3⟩ := coord_combination c (z := fun _ => 3⁻¹) (s := 0) (by norm_num)
    set m := ∑ j : Fin 3, (3⁻¹ : ℝ) • c j.castSucc + (0 : ℝ) • c 3
    have hnear : ∀ᶠ t in nhds (0 : ℝ), AffineMap.lineMap x₀ m t ∈ U :=
      AffineMap.lineMap_continuous.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa using hx₀U))
    obtain ⟨t, ht, ht0, ht1⟩ :=
      ((hnear.filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    refine ⟨_, ht, ?_, fun i => ?_⟩
    · rw [AffineMap.apply_lineMap, hx₀3, hm3]; simp
    · rw [AffineMap.apply_lineMap, hm i, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
      nlinarith [hx₀n' i.castSucc]
  set q := facetProjection c B p
  have hq : ∀ i, 0 < B.coord i q := fun i => by
    rw [coord_facetProjection, hp3, mul_zero, add_zero]
    exact hppos i
  -- a small triangle about it lifts into the open set
  obtain ⟨ε, hε, hε1, hsmall⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ y, cornerGauge B q y ≤ ε → lowerLift c B y ∈ U := by
    have hopen : IsOpen ((lowerLift c B) ⁻¹' U) :=
      (lowerLift c B).continuous_of_finiteDimensional.isOpen_preimage _ hU
    have hqmem : q ∈ (lowerLift c B) ⁻¹' U := by
      rwa [mem_preimage, lowerLift_facetProjection c B hp3]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen q hqmem
    set M := ∑ i, ‖B i - q‖ + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => norm_nonneg _) one_pos
    refine ⟨min (1 / 2) (δ / (2 * M)), lt_min one_half_pos (by positivity),
      (min_le_left _ _).trans_lt one_half_lt_one, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    conv_lhs => rw [← ofShares_cornerShare (B := B) (q := q) y, ofShares, add_sub_cancel_left]
    calc ‖∑ i, cornerShare B q i y • (B i - q)‖
        ≤ ∑ i, ‖cornerShare B q i y • (B i - q)‖ := norm_sum_le _ _
      _ ≤ ∑ i, δ / (2 * M) * ‖B i - q‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cornerShare_nonneg hq i y)]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (hy.trans (min_le_right _ _)))
            (norm_nonneg _)
          rw [← sum_cornerShare]
          exact Finset.single_le_sum (f := fun i => cornerShare B q i y)
            (fun i _ => cornerShare_nonneg hq i y) (Finset.mem_univ i)
      _ < δ := by
          rw [← Finset.mul_sum, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          have : ∑ i, ‖B i - q‖ < M := lt_add_one _
          nlinarith
  obtain ⟨B₂, hB₂⟩ := exists_doubleTriangle B hq
  set Z := fun x => facetProjection c B x with hZ
  set F₀ : Set Space3 :=
    {x | (∀ i, 0 ≤ c.coord i x) ∧ c.coord 3 x = 0 ∧ ε ≤ cornerGauge B q (Z x)}
  set F₁ : Set Space3 := {x | (∀ i, 0 ≤ c.coord i x) ∧ ∃ j : Fin 3, c.coord j.castSucc x = 0}
  let ψ : Space3 → ℂ := fun x => if c.coord 3 x = 0 then ringMap B q ε 2 (Z x) else Z x
  let ψi : ℂ → Space3 := fun y =>
    if cornerGauge B q y ≤ 1 then upperLift c B y else lowerLift c B (ringMap B q 2 ε y)
  have hε1' : ε ≠ 1 := hε1.ne
  have hpos : ∀ y, cornerGauge B q y ≤ 1 → ∀ i, 0 ≤ B.coord i y := fun y hy => by
    have := (cornerGauge_le_one_iff hq y).1 hy
    rwa [B.convexHull_eq_nonneg_coord] at this
  -- the two rings
  have hringε : ∀ y, ε ≤ cornerGauge B q y → cornerGauge B q y ≤ 1 → y ∈ ring B q ε :=
    fun y h1 h2 => ⟨div_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hε1.le),
      div_le_one_of_le₀ (by linarith) (sub_nonneg.2 hε1.le)⟩
  have hring2 : ∀ y, 1 ≤ cornerGauge B q y → cornerGauge B q y ≤ 2 → y ∈ ring B q 2 :=
    fun y h1 h2 => ⟨div_nonneg_of_nonpos (by linarith) (by norm_num), by
      rw [levelPos, div_le_one_of_neg (by norm_num)]; linarith⟩
  have hlow : ∀ x ∈ F₀, Z x ∈ ring B q ε ∧ 1 ≤ cornerGauge B q (ringMap B q ε 2 (Z x)) ∧
      cornerGauge B q (ringMap B q ε 2 (Z x)) ≤ 2 := fun x hx => by
    have hr := hringε _ hx.2.2
      ((cornerGauge_le_one_iff hq _).2 (facetProjection_mem c B hx.1))
    obtain ⟨hg, -, -⟩ := cornerGauge_ringMap (R := 2) hq hε hε1' two_pos (by norm_num) hr
    refine ⟨hr, ?_, ?_⟩ <;> rw [hg] <;>
      linarith [hr.1, hr.2, show ((1 : ℝ) - 2) * levelPos ε (cornerGauge B q (Z x)) =
        -levelPos ε (cornerGauge B q (Z x)) by ring]
  -- where both rules apply they agree
  have hψ₁ : ∀ x ∈ F₁, ψ x = Z x := fun x ⟨hx, j, hj⟩ => by
    by_cases h3 : c.coord 3 x = 0
    · simp only [ψ, if_pos h3]
      refine ringMap_eq_self hε1' ((cornerGauge_eq_one_iff hq _).2 ⟨fun i => ?_, j, ?_⟩) <;>
        simp only [Z, coord_facetProjection, h3, mul_zero, add_zero]
      exacts [hx _, hj]
    · simp only [ψ, if_neg h3]
  have hψ₀ : ∀ x ∈ F₀, ψ x = ringMap B q ε 2 (Z x) := fun x hx => if_pos hx.2.1
  have hψiU : ∀ y, cornerGauge B q y ≤ 1 → ψi y = upperLift c B y := fun y hy => if_pos hy
  have hψiL : ∀ y, 1 ≤ cornerGauge B q y → ψi y = lowerLift c B (ringMap B q 2 ε y) := by
    intro y hy
    rcases hy.eq_or_lt with h | h
    · obtain ⟨hn, j, hj⟩ := (cornerGauge_eq_one_iff hq y).1 h.symm
      have hm : (Finset.univ.inf' Finset.univ_nonempty fun i => B.coord i y) = 0 :=
        le_antisymm ((Finset.inf'_le _ (Finset.mem_univ j)).trans_eq hj)
          (Finset.le_inf' _ _ fun i _ => hn i)
      rw [hψiU y h.symm.le, ringMap_eq_self (by norm_num) h.symm]
      simp [upperLift, lowerLift, hm, Fin.sum_univ_three]
    · exact if_neg h.not_ge
  -- the two sides and their images
  have hside₁ : ∀ x ∈ F₁, cornerGauge B q (ψ x) ≤ 1 ∧ ψi (ψ x) = x := fun x hx => by
    have hle := (cornerGauge_le_one_iff hq _).2 (facetProjection_mem c B hx.1)
    obtain ⟨hn, j, hj⟩ := hx
    rw [hψ₁ x ⟨hn, j, hj⟩]
    exact ⟨hle, (hψiU _ hle).trans (upperLift_facetProjection c B hn hj)⟩
  have hside₀ : ∀ x ∈ F₀, 1 ≤ cornerGauge B q (ψ x) ∧ cornerGauge B q (ψ x) ≤ 2 ∧
      ψi (ψ x) = x := fun x hx => by
    obtain ⟨hr, h1, h2⟩ := hlow x hx
    rw [hψ₀ x hx]
    refine ⟨h1, h2, ?_⟩
    rw [hψiL _ h1, ringMap_ringMap hq hε hε1' two_pos (by norm_num) hr]
    exact lowerLift_facetProjection c B hx.2.1
  have hback₁ : ∀ y, cornerGauge B q y ≤ 1 → ψi y ∈ F₁ ∧ ψ (ψi y) = y := fun y hy => by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => B.coord i y
    obtain ⟨hc, hc3⟩ := coord_upperLift c B y
    have hmem : upperLift c B y ∈ F₁ := by
      refine ⟨fun i => ?_, j, by rw [hc, hj, sub_self]⟩
      induction i using Fin.lastCases with
      | last =>
        show 0 ≤ c.coord 3 _
        rw [hc3]
        exact mul_nonneg (by norm_num) (Finset.le_inf' _ _ fun i _ => hpos y hy i)
      | cast i => rw [hc]; exact sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ i))
    rw [hψiU y hy]
    exact ⟨hmem, (hψ₁ _ hmem).trans (facetProjection_upperLift c B y)⟩
  have hback₀ : ∀ y, 1 ≤ cornerGauge B q y → cornerGauge B q y ≤ 2 →
      ψi y ∈ F₀ ∧ ψ (ψi y) = y := fun y h1 h2 => by
    have hr := hring2 y h1 h2
    obtain ⟨hg, -, -⟩ := cornerGauge_ringMap (R := ε) hq two_pos (by norm_num) hε hε1' hr
    have hlev : ε ≤ cornerGauge B q (ringMap B q 2 ε y) ∧
        cornerGauge B q (ringMap B q 2 ε y) ≤ 1 := by
      rw [hg]; constructor <;> nlinarith [hr.1, hr.2]
    obtain ⟨hc, hc3⟩ := coord_lowerLift c B (ringMap B q 2 ε y)
    have hmem : lowerLift c B (ringMap B q 2 ε y) ∈ F₀ := by
      refine ⟨fun i => ?_, hc3, by simp only [Z, facetProjection_lowerLift]; exact hlev.1⟩
      induction i using Fin.lastCases with
      | last => exact hc3.ge
      | cast i => rw [hc]; exact hpos _ hlev.2 i
    rw [hψiL y h1]
    refine ⟨hmem, (hψ₀ _ hmem).trans ?_⟩
    simp only [Z, facetProjection_lowerLift]
    exact ringMap_ringMap hq two_pos (by norm_num) hε hε1' hr
  have hci : ∀ i, Continuous (c.coord i) := fun i => (c.coord i).continuous_of_finiteDimensional
  have hZc : Continuous Z := (facetProjection c B).continuous_of_finiteDimensional
  have hgc : Continuous (cornerGauge B q) := Continuous.finset_sup'_apply _ fun i _ =>
    continuous_const.sub ((B.coord i).continuous_of_finiteDimensional.div_const _)
  have hF₀ : IsClosed F₀ := by
    simp only [F₀, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (hci i)).inter
      ((isClosed_eq (hci 3) continuous_const).inter
        (isClosed_le continuous_const (hgc.comp hZc)))
  have hF₁ : IsClosed F₁ := by
    simp only [F₁, ofPred_and, ofPred_forall, ofPred_exists]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (hci i)).inter
      (isClosed_iUnion_of_finite fun j => isClosed_eq (hci _) continuous_const)
  have hull : ∀ y, y ∈ convexHull ℝ (range B₂) ↔ cornerGauge B q y ≤ 2 := fun y => by
    rw [hB₂]; rfl
  refine ⟨B₂, F₁ ∪ F₀, ψ, ψi, ?_, ?_, hF₁.union hF₀, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (⟨hx, j, hj⟩ | ⟨hx, h3, -⟩) <;> rw [mem_frontier_iff_coord]
    exacts [⟨hx, _, hj⟩, ⟨hx, _, h3⟩]
  · intro x hx
    rw [mem_frontier_iff_coord] at hx
    obtain ⟨hn, i, hi⟩ := hx
    induction i using Fin.lastCases with
    | cast j => exact .inl (.inl ⟨hn, j, hi⟩)
    | last =>
      rcases le_total ε (cornerGauge B q (Z x)) with h | h
      · exact .inl (.inr ⟨hn, hi, h⟩)
      · refine .inr ?_
        rw [← lowerLift_facetProjection c B hi]
        exact hsmall _ h
  · rintro x (hx | hx)
    exacts [(hside₁ x hx).2, (hside₀ x hx).2.2]
  · intro y hy
    rw [hull] at hy
    rcases le_total (cornerGauge B q y) 1 with h | h
    exacts [(hback₁ y h).2, (hback₀ y h hy).2]
  · rintro x (hx | hx) <;> rw [hull]
    exacts [(hside₁ x hx).1.trans one_le_two, (hside₀ x hx).2.1]
  · rintro x (hx | hx) x' (hx' | hx') he <;>
      [rw [← (hside₁ x hx).2, ← (hside₁ x' hx').2, he];
       rw [← (hside₁ x hx).2, ← (hside₀ x' hx').2.2, he];
       rw [← (hside₀ x hx).2.2, ← (hside₁ x' hx').2, he];
       rw [← (hside₀ x hx).2.2, ← (hside₀ x' hx').2.2, he]]
  · intro y hy
    rw [hull] at hy
    rcases le_total (cornerGauge B q y) 1 with h | h
    exacts [⟨ψi y, .inl (hback₁ y h).1, (hback₁ y h).2⟩,
      ⟨ψi y, .inr (hback₀ y h hy).1, (hback₀ y h hy).2⟩]
  · exact (hZc.continuousOn.congr hψ₁).union_of_isClosed
      ((continuous_ringMap.comp hZc).continuousOn.congr hψ₀) hF₁ hF₀
  · have hcu : ContinuousOn ψi {y | cornerGauge B q y ≤ 1} := by
      refine ContinuousOn.congr ?_ hψiU
      refine Continuous.continuousOn ?_
      have hm : Continuous fun y => Finset.univ.inf' Finset.univ_nonempty fun i => B.coord i y :=
        Continuous.finset_inf'_apply _ fun i _ => (B.coord i).continuous_of_finiteDimensional
      exact (continuous_finsetSum _ fun i _ =>
        ((B.coord i).continuous_of_finiteDimensional.sub hm).smul continuous_const).add
          ((continuous_const.mul hm).smul continuous_const)
    refine (hcu.union_of_isClosed (((lowerLift c B).continuous_of_finiteDimensional.comp
      continuous_ringMap).continuousOn.congr hψiL) (isClosed_le hgc continuous_const)
      (isClosed_le continuous_const hgc)).mono fun y _ => le_total (cornerGauge B q y) 1
  · refine (((hasPiecesOn_affine (facetProjection c B) F₁).congr
      fun x hx => (hψ₁ x hx).symm).union ?_).mono (show 1 + 3 * 3 ^ 3 ≤ 84 by norm_num)
    exact (((hasPiecesOn_ringMap (univ : Set ℂ)).comp (hasPiecesOn_affine (facetProjection c B) F₀)
      (mapsTo_univ _ _)).congr fun x hx => (hψ₀ x hx).symm).mono (by norm_num)
  · refine (((hasPiecesOn_upperLift c B _).congr fun y hy => (hψiU y hy).symm).union
      ((((hasPiecesOn_affine (lowerLift c B) (univ : Set ℂ)).comp
        (hasPiecesOn_ringMap (B := B) (q := q) (r := 2) (R := ε) _) (mapsTo_univ _ _)).congr
          fun y hy => (hψiL y hy).symm))).mono_set (fun y _ => le_total (cornerGauge B q y) 1)
        |>.mono (by norm_num)
  · intro x hx hxU
    refine interior_maximal (t := {y | cornerGauge B q y < 2})
      (fun y hy => (hull y).2 (le_of_lt hy)) (isOpen_lt hgc continuous_const) ?_
    rcases hx with hx | hx
    · exact lt_of_le_of_lt (hside₁ x hx).1 one_lt_two
    · have hlt : ε < cornerGauge B q (Z x) := hx.2.2.lt_of_ne fun h => hxU <| by
        rw [← lowerLift_facetProjection c B hx.2.1]
        exact hsmall _ h.ge
      obtain ⟨hr, -, -⟩ := hlow x hx
      obtain ⟨hg, -, -⟩ := cornerGauge_ringMap (R := 2) hq hε hε1' two_pos (by norm_num) hr
      show cornerGauge B q (ψ x) < 2
      rw [hψ₀ x hx, hg]
      have : 0 < levelPos ε (cornerGauge B q (Z x)) :=
        div_pos (sub_pos.2 hlt) (sub_pos.2 hε1)
      linarith

end LowDimensionalTopology.Tower
