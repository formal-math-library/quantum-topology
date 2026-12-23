/-
Local exactness of closed forms on the blown-up pairs of points.
-/
import Canon.Lemmas.FieldTheoryResults.BV.ModelReading

/-!
# Local exactness at the diagonal

Near a point of the diagonal a closed form which is smooth on the blown-up pairs and vanishes on
the parts is the derivative of such a form, provided its slices in the direction of separation are
exact, and in degree zero it is a constant.

## Main definitions

* `FieldTheoryResults.BV.HasExactSlices`: the proviso.
* `FieldTheoryResults.BV.HasLocalPrimitive`: the conclusion.

## Main results

* `FieldTheoryResults.BV.exists_regionFit`: small regions around the pair.
* `FieldTheoryResults.BV.hasLocalPrimitive_of_closed`: positive degree.
* `FieldTheoryResults.BV.exists_localConst`: degree zero.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- A radius `r'` and a bound `ε` of the ratio for which the pairs of the model domain over the
ball of radius `r'` are in the half ball of radius `r`, unbounded only at a point of the
boundary. -/
structure RegionFit (x₀ : P.M) (r r' ε : ℝ) : Prop where
  pos : 0 < r'
  ratio_pos : 0 < ε
  small : ∀ b ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r' ∩ range (𝓡∂ (n + 1)),
    ‖b - extChartAt (𝓡∂ (n + 1)) x₀ x₀‖ + 2 * (b 0 * min 1 ε) < r
  height : 1 < ε ∨ ∀ b ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r' ∩ range (𝓡∂ (n + 1)), 0 < b 0
  parts : x₀ ∈ range P.incl → 1 < ε
  interior_height : (𝓡∂ (n + 1)).IsInteriorPoint x₀ →
    ∀ b ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r' ∩ range (𝓡∂ (n + 1)), 0 < b 0

variable {P} {x₀ : P.M} {r r' ε : ℝ} {V : Set (P.M × P.M)}

/-- **Small regions exist.** -/
theorem exists_regionFit (hr : 0 < r) (x₀ : P.M) : ∃ r' ε, RegionFit P x₀ r r' ε := by
  set b₀ := extChartAt (𝓡∂ (n + 1)) x₀ x₀ with hb₀
  have hb₀0 : 0 ≤ b₀ 0 := by
    have h := extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := 𝓡∂ (n + 1)) x₀)
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have hcoord : ∀ b : Coord n, |b 0 - b₀ 0| ≤ ‖b - b₀‖ := fun b => by
    simpa using PiLp.norm_apply_le (b - b₀) 0
  rcases eq_or_lt_of_le hb₀0 with h0 | hpos
  · refine ⟨r / 4, 2, by linarith, two_pos, fun b hb => ?_, Or.inl one_lt_two, fun _ => one_lt_two,
      fun hi => absurd h0.symm (ne_of_gt ?_)⟩
    · have h1 : ‖b - b₀‖ < r / 4 := mem_ball_iff_norm.1 hb.1
      have h2 := (abs_le.1 (hcoord b)).2
      rw [min_eq_left one_le_two]
      linarith
    · have h := (𝓡∂ (n + 1)).isInteriorPoint_iff.1 hi
      rw [← hb₀] at h
      have h' : b₀ ∈ interior (range (𝓡∂ (n + 1))) := interior_mono (extChartAt_target_subset_range x₀) h
      rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h'
  · set h := b₀ 0
    set e := min (1 / 2) (r / (8 * (h + r)))
    set s := min (r / 2) (h / 2)
    have he : 0 < e := lt_min (by norm_num) (by positivity)
    have hs : 0 < s := lt_min (half_pos hr) (half_pos hpos)
    refine ⟨s, e, hs, he, fun b hb => ?_, Or.inr fun b hb => ?_, fun hR => ?_, fun _ b hb => ?_⟩
    · have h1 : ‖b - b₀‖ < s := mem_ball_iff_norm.1 hb.1
      have h2 : b 0 ≤ h + r := by
        linarith [(abs_le.1 (hcoord b)).2, min_le_left (r / 2) (h / 2)]
      have h3 : b 0 * min 1 e ≤ (h + r) * (r / (8 * (h + r))) :=
        mul_le_mul h2 ((min_le_right _ _).trans (min_le_right _ _)) (le_min zero_le_one he.le)
          (by linarith)
      rw [show (h + r) * (r / (8 * (h + r))) = r / 8 by field_simp] at h3
      linarith [min_le_left (r / 2) (h / 2)]
    · linarith [(abs_le.1 (hcoord b)).1, mem_ball_iff_norm.1 hb.1, min_le_right (r / 2) (h / 2)]
    · obtain ⟨y, hy⟩ := hR
      exact absurd ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
        (mem_extChartAt_source (I := 𝓡∂ (n + 1)) x₀)).1 (hy ▸ isBoundaryPoint_incl P y)) hpos.ne'
    · linarith [(abs_le.1 (hcoord b)).1, mem_ball_iff_norm.1 hb.1, min_le_right (r / 2) (h / 2)]

/-- The base points of the region. -/
def RegionFit.base (_h : RegionFit P x₀ r r' ε) : Set (Coord n) :=
  ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r'

variable (hF : RegionFit P x₀ r r' ε)

include hF in
/-- The base points and the centre of their ball. -/
theorem RegionFit.base_props :
    IsOpen hF.base ∧ Convex ℝ (hF.base ∩ range (𝓡∂ (n + 1))) ∧
    extChartAt (𝓡∂ (n + 1)) x₀ x₀ + (r' / 2) • normalVector n ∈
      interior (hF.base ∩ range (𝓡∂ (n + 1))) := by
  refine ⟨isOpen_ball, (convex_ball _ _).inter (𝓡∂ (n + 1)).convex_range, ?_⟩
  rw [interior_inter, interior_range_modelWithCornersEuclideanHalfSpace]
  refine ⟨?_, ?_⟩
  · rw [RegionFit.base, isOpen_ball.interior_eq, mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (half_pos hF.pos).le]
    exact half_lt_self hF.pos
  · have h0 := extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := 𝓡∂ (n + 1)) x₀)
    rw [range_modelWithCornersEuclideanHalfSpace] at h0
    have h0' : 0 ≤ extChartAt (𝓡∂ (n + 1)) x₀ x₀ 0 := h0
    show 0 < (extChartAt (𝓡∂ (n + 1)) x₀ x₀ + (r' / 2) • normalVector n) 0
    generalize extChartAt (𝓡∂ (n + 1)) x₀ x₀ = X at h0' ⊢
    simp
    linarith [hF.pos]

include hF in
/-- The pairs of the model domain over the base are in the half ball. -/
theorem RegionFit.fit {c : ModelPoint n}
    (hc : c ∈ modelSet (hF.base ∩ range (𝓡∂ (n + 1))) ε) :
    (modelPair c).1 ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r ∩ range (𝓡∂ (n + 1)) ∧
    (modelPair c).2 ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r ∩ range (𝓡∂ (n + 1)) := by
  obtain ⟨hb, hκ0, hκ1, hκε, hu, hq⟩ := hc
  have hb0 : 0 ≤ c.1.1 0 := by
    have h := hb.2
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  set s := c.1.1 0 * c.1.2
  have hs0 : 0 ≤ s := mul_nonneg hb0 hκ0
  have hs : s ≤ c.1.1 0 * min 1 ε := mul_le_mul_of_nonneg_left (le_min hκ1 hκε.le) hb0
  have hsmall := hF.small c.1.1 ⟨hb.1, hb.2⟩
  have hX : ‖(modelPair c).1 - c.1.1‖ ≤ s := by
    simp [modelPair, norm_smul, s, abs_of_nonneg hb0, abs_of_nonneg hκ0]
  have hY : ‖(modelPair c).2 - c.1.1‖ ≤ s + s := by
    rw [show (modelPair c).2 - c.1.1 = -(s • normalVector n) + s • NormedSpace.normalize c.2 by
      simp [modelPair, s]; abel]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [norm_smul, NormedSpace.norm_normalize hu, abs_of_nonneg hs0]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_ball_iff_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (modelPair c).1 c.1.1
      (extChartAt (𝓡∂ (n + 1)) x₀ x₀)]
  · rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (modelPair c).1 0
    rw [modelPair_fst_zero]
    exact mul_nonneg hb0 (sub_nonneg.2 hκ1)
  · rw [mem_ball_iff_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (modelPair c).2 c.1.1
      (extChartAt (𝓡∂ (n + 1)) x₀ x₀)]
  · rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (modelPair c).2 0
    rw [modelPair_snd_zero, normalize_apply_zero]
    refine mul_nonneg hb0 ?_
    rw [show 1 - c.1.2 + c.1.2 * (‖c.2‖⁻¹ * c.2 0) =
      ((1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0) / ‖c.2‖ by
        have := norm_pos_iff.2 hu
        field_simp]
    exact div_nonneg hq (norm_nonneg _)

include hF in
/-- The points of the region are in the piece of the chart. -/
theorem RegionFit.mem_box {p : P.M × P.M} (hp : p ∈ baseRegion P x₀ hF.base ε) :
    p.1 ∈ chartBox P x₀ r ∧ p.2 ∈ chartBox P x₀ r := by
  obtain ⟨h1, h2, hb, hε⟩ := hp
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  set d := ‖φ p.2 - φ p.1‖
  set b := φ p.1 + d • normalVector n
  have hX0 : 0 ≤ φ p.1 0 := by
    have h := extChartAt_target_subset_range x₀ (φ.map_source h1)
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have hd0 : 0 ≤ d := norm_nonneg _
  have hb0 : b 0 = φ p.1 0 + d := by simp [b]
  have hbr : b ∈ range (𝓡∂ (n + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ b 0
    linarith
  have hd : d ≤ b 0 * min 1 ε := by
    rcases le_total ε 1 with h | h
    · rw [min_eq_right h, hb0, mul_comm]
      rcases hε with he | he
      · exact he.le
      · linarith
    · rw [min_eq_left h, mul_one, hb0]
      linarith
  have hsmall := hF.small b ⟨hb, hbr⟩
  have hXb : ‖φ p.1 - b‖ = d := by simp [b, norm_smul, abs_of_nonneg hd0]
  have hY : ‖φ p.2 - φ p.1‖ = d := rfl
  refine ⟨⟨h1, mem_ball_iff_norm.2 ?_⟩, ⟨h2, mem_ball_iff_norm.2 ?_⟩⟩
  · linarith [norm_sub_le_norm_sub_add_norm_sub (φ p.1) b (φ x₀)]
  · linarith [norm_sub_le_norm_sub_add_norm_sub (φ p.1) b (φ x₀),
      norm_sub_le_norm_sub_add_norm_sub (φ p.2) (φ p.1) (φ x₀)]

include hF in
/-- The region is a neighbourhood of the pair. -/
theorem RegionFit.mem_region : (x₀, x₀) ∈ baseRegion P x₀ hF.base ε := by
  refine ⟨mem_extChartAt_source x₀, mem_extChartAt_source x₀, ?_, ?_⟩
  · simpa [RegionFit.base] using
      mem_ball_self (x := extChartAt (𝓡∂ (n + 1)) x₀ x₀) hF.pos
  · rcases hF.height with h | h
    · exact Or.inr h
    · left
      simpa using mul_pos hF.ratio_pos (h _ ⟨mem_ball_self hF.pos,
        extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)⟩)

/-- The slices of the readings of a form near a point of the diagonal are exact. -/
def HasExactSlices {q : ℕ} (δ : P.PairForm (q + 1)) (hF : RegionFit P x₀ r r' ε) : Prop :=
  ∀ G : ModelPoint n → ModelPoint n [⋀^Fin (q + 1)]→L[ℝ] ℝ,
    ContDiffOn ℝ ∞ G (modelSet (hF.base ∩ range (𝓡∂ (n + 1))) ε) →
    (∀ c ∈ interior (modelSet (hF.base ∩ range (𝓡∂ (n + 1))) ε), extDeriv G c = 0) →
    (∀ c ∈ modelSet (hF.base ∩ range (𝓡∂ (n + 1))) ε, G c = pullForm unitDirection G c) →
    (∀ c ∈ modelSet (hF.base ∩ range (𝓡∂ (n + 1))) ε, 0 < c.1.1 0 → 0 < c.1.2 →
      G c = pullForm modelPair (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (x₀, x₀) δ) c) →
    ∃ b ∈ interior (hF.base ∩ range (𝓡∂ (n + 1))),
      ∃ θ : Coord n → Coord n [⋀^Fin q]→L[ℝ] ℝ, (∀ u ≠ 0, ContDiffAt ℝ ∞ θ u) ∧
        ∀ u ≠ 0, extDeriv θ u = radialSlice b G u

/-- Near `(x₀, x₀)` the form is the derivative of one smooth on the blown-up pairs which vanishes
on the parts. -/
def HasLocalPrimitive {q : ℕ} (δ : P.PairForm (q + 1)) (x₀ : P.M) : Prop :=
  ∃ W, IsOpen W ∧ (x₀, x₀) ∈ W ∧ ∃ β : P.PairForm q, IsSmoothOnTwoPointsIn P W β ∧
    VanishesOnParts P W β ∧ ∀ p ∈ W, p.1 ≠ p.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β p = δ p

/-- An interior point has boundary in neither part near it. -/
theorem exists_faceData {B : Set (Coord n)} {b : Coord n} (hb : b ∈ B)
    (hx : x₀ ∈ range P.incl) : ∃ ℓ k p, IsFaceData B ℓ k p ∧
      ((ℓ = firstFace n ∧ x₀ ∈ P.incl '' P.aPart) ∨
        (ℓ = secondFace n ∧ x₀ ∈ P.incl '' P.bPart)) := by
  obtain ⟨y, rfl⟩ := hx
  by_cases hy : y ∈ P.aPart
  · exact ⟨_, _, _, isFaceData_first hb, Or.inl ⟨rfl, y, hy, rfl⟩⟩
  · exact ⟨_, _, _, isFaceData_second hb, Or.inr ⟨rfl, y, hy, rfl⟩⟩

/-- On a face the ratio is positive. -/
theorem pos_of_face {ℓ : ModelPoint n →L[ℝ] ℝ} (hℓ : ℓ = firstFace n ∨ ℓ = secondFace n)
    {B : Set (Coord n)} {c : ModelPoint n} (hc : c ∈ modelSet B ε) (h0 : ℓ (rayUnit c) = 0) :
    0 < c.1.2 := by
  refine lt_of_le_of_ne hc.2.1 fun h => ?_
  rcases hℓ with rfl | rfl <;>
    simp [firstFace, secondFace, rayUnit, rayCone, unitDirection, ← h,
      NormedSpace.norm_normalize hc.2.2.2.2.1] at h0

/-- **Local exactness in positive degree.** -/
theorem hasLocalPrimitive_of_closed {q : ℕ} {δ : P.PairForm (q + 1)}
    (h : IsChartRadius P V x₀ r) (hF : RegionFit P x₀ r r' ε)
    (hδ : IsSmoothOnTwoPointsIn P V δ)
    (hδc : ∀ p ∈ chartBox P x₀ r ×ˢ chartBox P x₀ r, p.1 ≠ p.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ p = 0)
    (hδ0 : VanishesOnParts P V δ) (hex : HasExactSlices δ hF) : HasLocalPrimitive δ x₀ := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  obtain ⟨hU, hB, hb₁⟩ := hF.base_props
  set B := hF.base ∩ range (𝓡∂ (n + 1))
  set W := baseRegion P x₀ hF.base ε
  have hWbox : ∀ p ∈ W, p ∈ chartBox P x₀ r ×ˢ chartBox P x₀ r := fun p hp => hF.mem_box hp
  have hWV : W ⊆ V := fun p hp => h.subset (hWbox p hp)
  have hfit : ∀ c ∈ modelSet B ε, (modelPair c).1 ∈ φ.target ∧ (modelPair c).2 ∈ φ.target :=
    fun c hc => ⟨h.target (hF.fit hc).1, h.target (hF.fit hc).2⟩
  obtain ⟨G, hG, hGh, hGe⟩ := exists_modelReading hfit hF.height hWV hδ
  have hGc : ∀ c ∈ interior (modelSet B ε), extDeriv G c = 0 :=
    extDeriv_modelReading (δ' := 0) (G' := fun _ => 0) hWV hfit hδ
      (fun p hp hne => hδc p (hWbox p hp) hne) hGe fun c _ _ _ => by
        ext v
        simp [pullForm, Manifold.formInChartB]
        rfl
  obtain ⟨b, hb, θ, hθ, hθd⟩ := hex G hG hGc hGh hGe
  obtain ⟨β₁, hβ₁, hβ₁h, hβ₁d⟩ := exists_modelPrimitive hB inter_subset_right hb hG hGc hGh hθ hθd
  obtain ⟨β, hβ, hβd, hβA, hβB⟩ : ∃ β : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ β (modelSet B ε) ∧
      (∀ c ∈ interior (modelSet B ε), extDeriv β c = G c) ∧
      (x₀ ∈ P.incl '' P.aPart → ∀ c ∈ modelSet B ε, firstFace n (rayUnit c) = 0 →
        ∀ v : Fin q → ModelPoint n,
        (∀ i, firstFace n (fderiv ℝ rayUnit c (v i)) = 0) → β c v = 0) ∧
      (x₀ ∈ P.incl '' P.bPart → ∀ c ∈ modelSet B ε, secondFace n (rayUnit c) = 0 →
        ∀ v : Fin q → ModelPoint n,
        (∀ i, secondFace n (fderiv ℝ rayUnit c (v i)) = 0) → β c v = 0) := by
    by_cases hx : x₀ ∈ range P.incl
    · obtain ⟨ℓ, k, p, hfd, hℓ⟩ := exists_faceData (B := B) (interior_subset hb₁) hx
      obtain ⟨β, hβ, hβd, hβ0⟩ := hfd.exists_modelPrimitive_face hB ⟨_, hb₁⟩ inter_subset_right
        (hF.parts hx) (fun c hc => pos_of_face (hℓ.imp (·.1) (·.1)) hc) hG hβ₁ hβ₁h hβ₁d
        (apply_eq_zero_of_face h (fun c hc => hF.fit hc) (hF.parts hx) hU hδ0 hG hGe ℓ hℓ)
      rcases hℓ with ⟨rfl, hA⟩ | ⟨rfl, hB'⟩
      · exact ⟨β, hβ, hβd, fun _ => hβ0,
          fun hb => absurd hb (disjoint_image_parts.notMem_of_mem_left hA)⟩
      · exact ⟨β, hβ, hβd, fun ha => absurd ha (disjoint_image_parts.notMem_of_mem_right hB'),
          fun _ => hβ0⟩
    · exact ⟨β₁, hβ₁, hβ₁d, fun ha => absurd (image_subset_range _ _ ha) hx,
        fun hb => absurd (image_subset_range _ _ hb) hx⟩
  have hsm := isSmoothOnTwoPointsIn_pairFormOfModel (P := P) (x₀ := x₀) hU hβ
  refine ⟨W, isOpen_baseRegion hU, hF.mem_region, pairFormOfModel P x₀ β, hsm,
    vanishesOnParts_pairFormOfModel h (fun p hp => hWbox p hp) hβA hβB, fun p hp hne => ?_⟩
  refine eq_of_eq_at_interior hU (hsm.1.extDeriv (isOpen_inter_offDiagonal (isOpen_baseRegion hU)))
    (hδ.1.mono (inter_subset_inter_left _ hWV)) (fun p hp hne h1 h2 => ?_) hp hne
  rw [extDeriv_pairFormOfModel hU hβ hp hne h1 h2]
  obtain ⟨hmem, hden, hne'⟩ := pairModel_chart_mem hp hne
  have hps : p ∈ (extChartAt II (x₀, x₀)).source := by
    rw [extChartAt_prod]; exact ⟨hp.1, hp.2.1⟩
  have hz : extChartAt II (x₀, x₀) p = (φ p.1, φ p.2) := by
    rw [extChartAt_prod]; rfl
  have hci := pairModel_chart_mem_interior hU hp hne h1 h2
  obtain ⟨hb, hκ, -⟩ := interior_modelSet inter_subset_right hci
  rw [← Manifold.LocalCohomology.chartForm_formInChartB (I := II) (x₀, x₀) δ hps]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show pullForm pairModel (extDeriv β) (extChartAt II (x₀, x₀) p)
      (fun i => tangentCoordChange II p (x₀, x₀) p (v i)) =
    Manifold.formInChartB II (x₀, x₀) δ (extChartAt II (x₀, x₀) p)
      (fun i => tangentCoordChange II p (x₀, x₀) p (v i))
  rw [hz, pullForm_congr_form pairModel ((hβd _ hci).trans (hGe _ (interior_subset hci) hb hκ)),
    pullForm_pairModel_modelPair _ hne' hden]

/-- **Local constancy in degree zero**: the form is near the pair the one with a constant value,
zero at a point of the boundary. -/
theorem exists_localConst {δ : P.PairForm 0} (hn : 1 ≤ n)
    (h : IsChartRadius P V x₀ r) (hF : RegionFit P x₀ r r' ε)
    (hδ : IsSmoothOnTwoPointsIn P V δ)
    (hδc : ∀ p ∈ chartBox P x₀ r ×ˢ chartBox P x₀ r, p.1 ≠ p.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ p = 0)
    (hδ0 : VanishesOnParts P V δ) :
    ∃ W, IsOpen W ∧ (x₀, x₀) ∈ W ∧ ∃ a : ℝ,
      (∀ p ∈ W, p.1 ≠ p.2 → δ p = Manifold.LocalCohomology.chartForm
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) (fun _ =>
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord n × Coord n) (Fin 0) a) p) ∧
      (x₀ ∈ range P.incl → a = 0) ∧ W ⊆ chartBox P x₀ r ×ˢ chartBox P x₀ r := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  obtain ⟨hU, hB, hb₁⟩ := hF.base_props
  set B := hF.base ∩ range (𝓡∂ (n + 1))
  set W := baseRegion P x₀ hF.base ε
  have hWbox : ∀ p ∈ W, p ∈ chartBox P x₀ r ×ˢ chartBox P x₀ r := fun p hp => hF.mem_box hp
  have hWV : W ⊆ V := fun p hp => h.subset (hWbox p hp)
  have hfit : ∀ c ∈ modelSet B ε, (modelPair c).1 ∈ φ.target ∧ (modelPair c).2 ∈ φ.target :=
    fun c hc => ⟨h.target (hF.fit hc).1, h.target (hF.fit hc).2⟩
  obtain ⟨G, hG, -, hGe⟩ := exists_modelReading hfit hF.height hWV hδ
  have hGc : ∀ c ∈ interior (modelSet B ε), extDeriv G c = 0 :=
    extDeriv_modelReading (δ' := 0) (G' := fun _ => 0) hWV hfit hδ
      (fun p hp hne => hδc p (hWbox p hp) hne) hGe fun c _ _ _ => by
        ext v
        simp [pullForm, Manifold.formInChartB]
        rfl
  obtain ⟨a, ha⟩ := eq_const_of_extDeriv_eq_zero hn hB inter_subset_right hb₁ hF.ratio_pos hG hGc
  set C : P.PairForm 0 := Manifold.LocalCohomology.chartForm II (x₀, x₀) fun _ =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord n × Coord n) (Fin 0) a
  refine ⟨W, isOpen_baseRegion hU, hF.mem_region, a, fun p hp hne => ?_, fun hx => ?_,
    fun p hp => hWbox p hp⟩
  · have hC : Manifold.IsSmoothFormOn II (W ∩ {z | z.1 ≠ z.2}) C := fun p hp =>
      Manifold.LocalCohomology.contDiffWithinAt_chartForm
        (by rw [extChartAt_prod]; exact ⟨hp.1.1, hp.1.2.1⟩) contDiffWithinAt_const
    refine eq_of_eq_at_interior hU (hδ.1.mono (inter_subset_inter_left _ hWV)) hC
      (fun p hp hne h1 h2 => ?_) hp hne
    obtain ⟨hmem, hden, hne'⟩ := pairModel_chart_mem hp hne
    have hps : p ∈ (extChartAt II (x₀, x₀)).source := by
      rw [extChartAt_prod]; exact ⟨hp.1, hp.2.1⟩
    have hz : extChartAt II (x₀, x₀) p = (φ p.1, φ p.2) := by
      rw [extChartAt_prod]; rfl
    have hci := pairModel_chart_mem_interior hU hp hne h1 h2
    obtain ⟨hb, hκ, -⟩ := interior_modelSet inter_subset_right hci
    rw [← Manifold.LocalCohomology.chartForm_formInChartB (I := II) (x₀, x₀) δ hps]
    simp only [C, Manifold.LocalCohomology.chartForm, hz]
    rw [← pullForm_pairModel_modelPair (Manifold.formInChartB II (x₀, x₀) δ) hne' hden,
      pullForm_congr_form pairModel (H' := fun _ =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (ModelPoint n) (Fin 0) a)
        ((hGe _ (interior_subset hci) hb hκ).symm.trans (ha _ (interior_subset hci)))]
    ext v
    rfl
  · obtain ⟨ℓ, k, p, hfd, hℓ⟩ := exists_faceData (B := B) (interior_subset hb₁) hx
    -- a point of the face off the axis
    obtain ⟨x, hxm, hx0⟩ : ∃ x ∈ rayConeOff B, ℓ x = 0 := by
      rcases hℓ with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨((_, 0), normalVector n), ⟨⟨interior_subset hb₁, le_rfl, by simp⟩, by simp⟩,
          by simp [firstFace]⟩
      · exact ⟨((_, 1), -normalVector n), ⟨⟨interior_subset hb₁, zero_le_one, by simp⟩, by simp⟩,
          by simp [secondFace, firstFace]⟩
    have h0 := apply_eq_zero_of_face h (fun c hc => hF.fit hc) (hF.parts hx) hU hδ0 hG hGe ℓ hℓ
      x hxm hx0 ![] (fun i => i.elim0)
    rw [pullForm, ha _ (rayConeInv_mem_of_one_lt (hF.parts hx) hxm)] at h0
    exact h0

end FieldTheoryResults.BV
