/-
Every least Seifert surface of the sphere is a fibre surface when its cut exterior has germs
onto on fundamental groupoids.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceCut
import Canon.KnotFloer.Proofs.Fibred.SeifertTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.Exterior

/-!
# Least Seifert surfaces as fibre surfaces

A least Seifert surface of a knot of the three-sphere is carried into space; if the germs
along the edge of the exterior cut along it are onto, it has a page function there, and so has
the given one, which is a fibre surface.

## Main results

* `FarFloer.FibredDetection.exists_isPageFunction_of_isSeifertSurface`
* `FarFloer.FibredDetection.isFibreSurface_of_isSeifertSurface`
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Function Knot
open Canon Canon.Sutured

noncomputable section

namespace FarFloer.FibredDetection

/-- **Page functions of least Seifert surfaces.** -/
theorem exists_isPageFunction_of_isSeifertSurface
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : _root_.Knot.IsSeifertSurface K S)
    (htype : _root_.Surface.IsOfType S (_root_.Knot.genus K) 1 0)
    (H : ∀ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : SeifertSurface k.toPeriodOneKnot.1),
      K.IsotopicB k.toSphere →
      k.toPeriodOneKnot.1.HasSeifertGenus (_root_.Knot.genus K) → F.HasGenus (_root_.Knot.genus K) →
      ∀ τ E φ, IsSurfaceExterior F τ E φ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree,
        E.IsAdmissibleWidth φ ε → P₀.height = E.cutHeight φ ε →
        (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
          (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) → P₀.filled = ∅ → P₀.IsTaut →
        IsGermOnto P₀.height P₀.sign) :
    ∃ G, IsPageFunction K S G := by
  obtain ⟨k, F, Φ, L, hiso, hk, hF, hL, hK, hSF⟩ :=
    exists_seifertSurface_of_isSeifertSurface hS htype
  obtain ⟨τ, E, φ, hX⟩ := exists_isSurfaceExterior F
  obtain ⟨G, hG⟩ :=
    exists_isPageFunction_toSphereThree_image hX hk hF (H k F hiso hk hF τ E φ hX) hL
  rw [hSF]
  exact ⟨_, hG.comp_symm Φ (by simp) hK⟩

/-- **Least Seifert surfaces as fibre surfaces.** -/
theorem isFibreSurface_of_isSeifertSurface
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : _root_.Knot.IsSeifertSurface K S)
    (htype : _root_.Surface.IsOfType S (_root_.Knot.genus K) 1 0)
    (H : ∀ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : SeifertSurface k.toPeriodOneKnot.1),
      K.IsotopicB k.toSphere →
      k.toPeriodOneKnot.1.HasSeifertGenus (_root_.Knot.genus K) → F.HasGenus (_root_.Knot.genus K) →
      ∀ τ E φ, IsSurfaceExterior F τ E φ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree,
        E.IsAdmissibleWidth φ ε → P₀.height = E.cutHeight φ ε →
        (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
          (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) → P₀.filled = ∅ → P₀.IsTaut →
        IsGermOnto P₀.height P₀.sign) :
    _root_.Knot.IsFibreSurface K S := by
  obtain ⟨G, hG⟩ := exists_isPageFunction_of_isSeifertSurface hS htype H
  exact hG.isFibreSurface htype

end FarFloer.FibredDetection
