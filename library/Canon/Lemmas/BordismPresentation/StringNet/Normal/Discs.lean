import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualPaths
import Canon.Lemmas.BordismPresentation.StringNet.Cells.EdgeCone
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink

/-!
# Bands along the edges and shrunk polygons

For a small height `η` every edge of a decomposition has a band of height `η` on both sides, in
the coordinates of the two cones at its sides, and every face the polygon shrunk by `η`; the
bottom of the band is on the rim of the shrunk polygon on the right of the dart and the top on
that of the one on its left.

## Main definitions and results

* `BordismPresentation.StringNets.edgeKite`, `bandDisc`, `faceDisc`.
* `BordismPresentation.StringNets.isEmbeddedDisc_bandDisc`, `isEmbeddedDisc_faceDisc`.
* `BordismPresentation.StringNets.faceDisc_rim`, `faceDisc_rim_flip`: the shared stretches.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The first time of the side of a dart on the rim of the polygon on its left. -/
noncomputable def sideStart (base : {b : F → D // ∀ f, M.face (b f) = f}) (d : D) : ℝ :=
  (sideIndex base d : ℝ) / (_root_.StringNet.walk M (base.1 (M.face d))).length

/-- The duration of a side on the rim of the polygon on the left of a dart. -/
noncomputable def sideDuration (base : {b : F → D // ∀ f, M.face (b f) = f}) (d : D) : ℝ :=
  1 / (_root_.StringNet.walk M (base.1 (M.face d))).length

variable (Δ : CellDecomposition σ M base)

/-- The plane chart made of the two cones at the sides of an edge, with the centres as apices. -/
noncomputable def edgeKite (d : D) : ℂ → S :=
  edgeMap Δ (sideIndex base d) (sideIndex base (M.flip d)) squareCentre squareCentre

/-- The band `[2η, 1 - 2η] × [-η, η]` as the image of the square. -/
noncomputable def bandAffine (η : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  (((1 - 4 * η) • Complex.reLm).smulRight (1 : ℂ) +
      ((2 * η) • Complex.imLm).smulRight Complex.I).toAffineMap +
    AffineMap.const ℝ ℂ ((2 * η : ℝ) - (η : ℝ) * Complex.I)

theorem bandAffine_apply (η : ℝ) (z : ℂ) :
    bandAffine η z = ⟨2 * η + (1 - 4 * η) * z.re, η * (2 * z.im - 1)⟩ := by
  apply Complex.ext <;> simp [bandAffine] <;> ring

theorem det_bandAffine_pos {η : ℝ} (h : η ∈ Ioo (0 : ℝ) (1 / 4)) :
    0 < LinearMap.det (bandAffine η).linear := by
  rw [det_eq_cross]
  simp [bandAffine, cross]
  exact mul_pos (by linarith [h.2]) (by linarith [h.1])

theorem bandAffine_mem {η : ℝ} (h : η ∈ Ioo (0 : ℝ) (1 / 4)) {z : ℂ} (hz : z ∈ unitSquare) :
    bandAffine η z ∈ edgeRhombus := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  obtain ⟨h0, h1⟩ := h
  rw [bandAffine_apply]
  refine ⟨?_, ?_⟩ <;> simp only [abs_lt] <;> constructor <;> nlinarith

/-- The band of height `η` along an edge. -/
noncomputable def bandDisc (η : ℝ) (d : D) : ℂ → S :=
  edgeKite Δ d ∘ bandAffine η

/-- The polygon of a face shrunk by `η`. -/
noncomputable def faceDisc (η : ℝ) (f : F) : ℂ → S :=
  Δ.cell f ∘ AffineMap.homothety squareCentre (1 - 2 * η)

theorem isPlaneChart_edgeKite (d : D) : IsPlaneChart σ (edgeKite Δ d) edgeRhombus :=
  isPlaneChart_edgeMap Δ (get_sideIndex d) (get_sideIndex (M.flip d)) squareCentre_mem
    squareCentre_mem fun _ => rfl

theorem edgeKite_notMem_point (d : D) {z : ℂ} (hz : z ∈ edgeRhombus) :
    edgeKite Δ d z ∈ (range Δ.point)ᶜ := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · obtain ⟨w, hw, hwe⟩ := edgeMap_mem_right (j := sideIndex base d) (q := squareCentre)
      (j' := sideIndex base (M.flip d)) Δ squareCentre_mem hz h
    exact fun hp => Δ.cell_notMem _ w hw (.inl (by rw [hwe]; exact hp))
  · have hx : z.re ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := hz
      simp only [h, abs_zero] at h1 h2
      exact ⟨h1, by linarith⟩
    rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simp [h]), edgeKite,
      edgeMap_real Δ (get_sideIndex d) (Ioo_subset_Icc_self hx)]
    exact Δ.arc_notMem d _ hx
  · obtain ⟨w, hw, hwe⟩ := edgeMap_mem_left (j' := sideIndex base (M.flip d)) (q' := squareCentre)
      (j := sideIndex base d) Δ squareCentre_mem hz h
    exact fun hp => Δ.cell_notMem _ w hw (.inl (by rw [hwe]; exact hp))

theorem isEmbeddedDisc_bandDisc {η : ℝ} (h : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) :
    IsEmbeddedDisc σ (range Δ.point)ᶜ (bandDisc Δ η d) :=
  ((isPlaneChart_edgeKite Δ d).disc _ (det_bandAffine_pos h)
    (image_subset_iff.2 fun _ hz => bandAffine_mem h hz)).mono
    (image_subset_iff.2 fun _ hz => edgeKite_notMem_point Δ d hz)

theorem homothety_mem_openUnitSquare {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ unitSquare) : AffineMap.homothety squareCentre r z ∈ openUnitSquare := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  obtain ⟨h0, h1⟩ := hr
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [squareCentre] <;> nlinarith

theorem det_homothety_pos {r : ℝ} (hr : 0 < r) :
    0 < LinearMap.det (AffineMap.homothety squareCentre r).linear := by
  rw [det_eq_cross]
  simp [AffineMap.homothety_linear, cross]
  positivity

theorem isEmbeddedDisc_faceDisc {η : ℝ} (h : η ∈ Ioo (0 : ℝ) (1 / 4)) (f : F) :
    IsEmbeddedDisc σ (range Δ.point)ᶜ (faceDisc Δ η f) :=
  ((isPlaneChart_cell Δ f).disc _ (det_homothety_pos (by linarith [h.2]))
    (image_subset_iff.2 fun _ hz =>
      homothety_mem_openUnitSquare ⟨by linarith [h.2], by linarith [h.1]⟩ hz)).mono
    (image_subset_iff.2 fun z hz hp => Δ.cell_notMem f z hz (.inl hp))

/-- The top of a band is on the rim of the shrunk polygon on the left of the dart. -/
theorem faceDisc_rim {η : ℝ} (h : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) (u : ℝ) :
    faceDisc Δ η (M.face d)
        (rim (sideStart base d + sideDuration base d * ((u - η) / (1 - 2 * η)))) =
      edgeKite Δ d ⟨u, η⟩ := by
  rw [edgeKite, edgeMap, if_pos h.1.le, faceDisc, Function.comp_apply,
    AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm _ squareCentre, rimCone,
        coneTime, sideStart,
    sideDuration]
  congr 5
  ring

/-- The bottom of a band is on the rim of the shrunk polygon on the right of the dart. -/
theorem faceDisc_rim_flip {η : ℝ} (h : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) (u : ℝ) :
    faceDisc Δ η (M.face (M.flip d)) (rim (sideStart base (M.flip d) +
        sideDuration base (M.flip d) * ((1 - u - η) / (1 - 2 * η)))) =
      edgeKite Δ d ⟨u, -η⟩ := by
  rw [edgeKite, edgeMap, if_neg (show ¬ (0 : ℝ) ≤ -η by linarith [h.1]), faceDisc,
    Function.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
    add_comm _ squareCentre, rimCone, coneTime, sideStart, sideDuration,
    show similarity (-1) 1 (⟨u, -η⟩ : ℂ) = ⟨1 - u, η⟩ from Complex.ext (by simp; ring) (by simp)]
  congr 5
  ring

end BordismPresentation.StringNets
