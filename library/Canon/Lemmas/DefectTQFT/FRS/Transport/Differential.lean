/-
How an isomorphism of world sheets moves tangent vectors.
-/
import Canon.DefectTQFT.FRS.Symmetry
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRatio
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The differential of an isomorphism of world sheets

An orientation preserving diffeomorphism of surfaces with boundary carries positive pairs to
positive pairs and positive boundary vectors to positive boundary vectors.

## Main results

* `DefectTQFT.FRS.isPositivePair_map_iff`: positive pairs.
* `DefectTQFT.FRS.isBoundaryPositive_map_iff`: positive boundary vectors.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y] {oX : Manifold.Orientation (𝓡∂ 2) X}
  {oY : Manifold.Orientation (𝓡∂ 2) Y}

/-- Positive multiples of a positive pair are positive pairs. -/
theorem isPositivePair_smul_iff {p : X} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u v : TangentSpace (𝓡∂ 2) p} :
    IsPositivePair oX p (a • u) (b • v) ↔ IsPositivePair oX p u v := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair oX p
  rw [hσ, hσ]
  have he : area (tangentCoord (a • u)) (tangentCoord (b • v)) =
      (a * b) * area (tangentCoord u) (tangentCoord v) := by
    show (a * tangentCoord u 0) * (b * tangentCoord v 1) -
      (a * tangentCoord u 1) * (b * tangentCoord v 0) = _
    simp only [area]
    ring
  rw [he, mul_left_comm, mul_pos_iff_of_pos_left (mul_pos ha hb)]

/-- A positive multiple of a positive boundary vector is one. -/
theorem isBoundaryPositive_smul_iff {p : X} {a : ℝ} (ha : 0 < a) {v : TangentSpace (𝓡∂ 2) p} :
    IsBoundaryPositive oX p (a • v) ↔ IsBoundaryPositive oX p v := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive oX p
  rw [hσ, hσ]
  show a * tangentCoord v 0 = 0 ∧ 0 < σ * (a * tangentCoord v 1) ↔ _
  rw [mul_eq_zero, mul_left_comm, mul_pos_iff_of_pos_left ha]
  simp [ha.ne']

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- At a boundary point a regular equation of the boundary has the differential of a positive
multiple of the first coordinate. -/
theorem exists_mfderiv_eq_coord_mul [IsManifold (𝓡∂ 2) ∞ X] {h : X → ℝ}
    (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ y, 0 ≤ h y)
    (hzero : ∀ y, (𝓡∂ 2).IsBoundaryPoint y → h y = 0) {x : X} (hx : (𝓡∂ 2).IsBoundaryPoint x)
    (hreg : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ c > (0 : ℝ), ∀ v : TangentSpace (𝓡∂ 2) x,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x v = c * tangentCoord v 0 := by
  obtain ⟨ε, hε, G, hG, hGy⟩ :=
    Manifold.HalfSpace.exists_halfBall_eq_coord_mul hx hs hnn hzero hreg
  set φ := extChartAt (𝓡∂ 2) x with hφ
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0} ∩ Metric.ball (φ x) ε
  have hp : φ x 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1 hx
  have hxK : φ x ∈ K := ⟨hp.ge, Metric.mem_ball_self hε⟩
  have hd : UniqueDiffWithinAt ℝ K (φ x) := by
    have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ 2) ∩ Metric.ball (φ x) ε) (φ x) :=
      ((𝓡∂ 2).uniqueDiffWithinAt_image).inter (Metric.ball_mem_nhds _ hε)
    rwa [range_modelWithCornersEuclideanHalfSpace] at hu
  have hprod := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.hasFDerivWithinAt
    (s := K) (x := φ x)).mul ((hG.differentiableOn (by simp)) _ hxK).hasFDerivWithinAt
  have hcongr := (HasFDerivWithinAt.congr hprod (f₁ := h ∘ φ.symm)
    (fun y hy => (hGy y hy).2.2) (hGy _ hxK).2.2).fderivWithin hd
  refine ⟨G (φ x), (hGy _ hxK).2.1, fun v => ?_⟩
  rw [MDifferentiableAt.mfderiv (hs.mdifferentiableAt (by simp))]
  show fderivWithin ℝ (h ∘ φ.symm) (range (𝓡∂ 2)) (φ x) v = _
  rw [← fderivWithin_inter (t := Metric.ball (φ x) ε) (Metric.ball_mem_nhds _ hε),
    range_modelWithCornersEuclideanHalfSpace]
  change fderivWithin ℝ (h ∘ φ.symm) K (φ x) v = _
  rw [hcongr]
  simp [hp, tangentCoord]
  rfl

variable (f : X ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ Y)

/-- The differential of a diffeomorphism keeps the signs of the inward coordinate: it is a
positive multiple of the old one. -/
theorem exists_coord_mfderiv {h : Y → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ y, 0 ≤ h y)
    (hzero : ∀ y, h y = 0 ↔ y ∈ (𝓡∂ 2).boundary Y)
    (hreg : ∀ y ∈ (𝓡∂ 2).boundary Y, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h y ≠ 0) {x : X}
    (hx : x ∈ (𝓡∂ 2).boundary X) : ∃ c > (0 : ℝ), ∀ v : TangentSpace (𝓡∂ 2) x,
      tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v) 0 = c * tangentCoord v 0 := by
  obtain ⟨hz, hr⟩ := Manifold.HalfSpace.regularEquation_comp f hs hzero hreg
  have hfx : f x ∈ (𝓡∂ 2).boundary Y := (hzero _).1 ((hz x).2 hx)
  obtain ⟨c, hc, hcv⟩ := exists_mfderiv_eq_coord_mul hs hnn (fun y hy => (hzero y).2 hy) hfx
    (hreg _ hfx)
  obtain ⟨d, hd, hdv⟩ := exists_mfderiv_eq_coord_mul (h := h ∘ f) (hs.comp f.contMDiff)
    (fun y => hnn _) (fun y hy => (hz y).2 hy) hx (hr x hx)
  refine ⟨d / c, div_pos hd hc, fun v => ?_⟩
  have h1 := (hdv v).symm.trans (mfderiv_comp_apply x (hs.mdifferentiableAt (by simp))
    (f.mdifferentiable (by simp) x) v)
  rw [hcv] at h1
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hc.ne', mul_comm _ c]
  exact h1

variable {f} (hf : oX.Preserves oY f)

include hf

/-- Positive pairs go to positive pairs, and only they do. -/
theorem isPositivePair_map_iff {p : X} {u v : TangentSpace (𝓡∂ 2) p} :
    IsPositivePair oY (f p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p u) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) ↔
      IsPositivePair oX p u v := by
  obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.preserves_iff oX oY f).1 hf p
  have hcomp : ∀ i : Fin 2, ![mfderiv (𝓡∂ 2) (𝓡∂ 2) f p u, mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v] i =
      A (![u, v] i) := fun i => by fin_cases i <;> simp [hA]
  constructor
  · rintro ⟨b, hb, hbo⟩
    refine ⟨b.map A.symm, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hb, hcomp, LinearEquiv.symm_apply_apply]
    · rw [Basis.orientation_map, hbo, ← hAo, ← _root_.Orientation.map_symm,
        Equiv.symm_apply_apply]
  · rintro ⟨b, hb, hbo⟩
    refine ⟨b.map A, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hb, hcomp]
    · rw [Basis.orientation_map, hbo, hAo]

/-- Positive boundary vectors go to positive boundary vectors, and only they do. -/
theorem isBoundaryPositive_map_iff {h : Y → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h)
    (hnn : ∀ y, 0 ≤ h y) (hzero : ∀ y, h y = 0 ↔ y ∈ (𝓡∂ 2).boundary Y)
    (hreg : ∀ y ∈ (𝓡∂ 2).boundary Y, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h y ≠ 0) {p : X}
    (hp : p ∈ (𝓡∂ 2).boundary X) {v : TangentSpace (𝓡∂ 2) p} :
    IsBoundaryPositive oY (f p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) ↔ IsBoundaryPositive oX p v := by
  obtain ⟨c, hc, hcv⟩ := exists_coord_mfderiv f hs hnn hzero hreg hp
  refine and_congr ?_ ⟨fun hY n hn => (isPositivePair_map_iff hf).1 (hY _ ?_), fun hX n hn => ?_⟩
  · rw [hcv]
    simp [hc.ne']
  · rw [hcv]
    exact mul_pos hc hn
  · obtain ⟨n, rfl⟩ := (f.mfderivToContinuousLinearEquiv (by simp) p).surjective n
    refine (isPositivePair_map_iff hf).2 (hX n ?_)
    have hn' : 0 < tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p n) 0 := hn
    rw [hcv] at hn'
    exact pos_of_mul_pos_right hn' hc.le

end DefectTQFT.FRS

end
