/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.SumMaps

/-!
# Lagrangian lines of the torus

## Main definitions and results

* `DefectTQFT.SurfaceModel.map_comap_bottom`, `DefectTQFT.SurfaceModel.map_comap_top`: a cylinder
  carries a subspace of the first cohomology of its surface to itself.
* `DefectTQFT.SurfaceModel.isCupPairing_torusX_iff`: the intersection form of the torus is the
  period form.
* `DefectTQFT.SurfaceModel.isLagrangianB_line`: the line of a non-zero class of the torus is
  Lagrangian.
* `DefectTQFT.SurfaceModel.twoTori`: the X-surface of two tori.
-/

noncomputable section

namespace DefectTQFT.SurfaceModel

open scoped Manifold
open AlgebraicTopology HQFT Manifold.FlatTorus

universe v

variable {X : Type v} [TopologicalSpace X] (x : X)

/-- The classes of a cylinder that restrict into a subspace at the bottom fill it at the top. -/
theorem map_comap_bottom (M : XManifold.{0} X x 2)
    (L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)) :
    (L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨M.cylinderCobordism.incl₀,
      M.cylinderCobordism.isClosedEmbedding₀.continuous⟩)).map (singularCohomologyB.map ℝ ℝ 1
        ⟨M.cylinderCobordism.incl₁, M.cylinderCobordism.isClosedEmbedding₁.continuous⟩) = L :=
  (congrArg (fun f => (L.comap f).map _) (map_incl_eq x M)).trans
    (map_comap_retract _ (cylProj x M) (ContinuousMap.ext fun _ => rfl) L)

/-- The classes of a cylinder that restrict into a subspace at the top fill it at the bottom. -/
theorem map_comap_top (M : XManifold.{0} X x 2)
    (L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)) :
    (L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨M.cylinderCobordism.incl₁,
      M.cylinderCobordism.isClosedEmbedding₁.continuous⟩)).map (singularCohomologyB.map ℝ ℝ 1
        ⟨M.cylinderCobordism.incl₀, M.cylinderCobordism.isClosedEmbedding₀.continuous⟩) = L :=
  (congrArg (fun f => (L.comap f).map _) (map_incl_eq x M).symm).trans
    (map_comap_retract _ (cylProj x M) (ContinuousMap.ext fun _ => rfl) L)

/-- Without map and base point the torus is the standard oriented torus. -/
theorem toClosedSurface_eq_flatTorus : toClosedSurface (torusX x) = BordismB.flatTorus := by
  have gen : ∀ o : ManifoldOrientation (𝓡 2) (Manifold.FlatTorus 2), (∀ p, o.sign p = 1) →
      ∀ p, o.toOrientation.toFun p = (Manifold.FlatTorus.orientation 2).toFun p := fun o h p =>
    (if_pos (h p)).trans (Module.Basis.orientation_reindex _ _)
  exact congrArg (fun o => (⟨Manifold.FlatTorus 2, o⟩ : BordismB.ClosedOrientedManifold 2))
    (Manifold.Orientation.ext (gen (torusX x).orientation fun _ => rfl))

/-- The intersection form of the torus is the period form. -/
theorem isCupPairing_torusX_iff
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)} :
    (toClosedSurface (torusX x)).IsCupPairing (p := 1) (q := 1) ℝ β ↔ β = periodForm ℝ := by
  have key : ∀ S : BordismB.ClosedOrientedManifold 2, S = BordismB.flatTorus →
      ∀ B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1), HEq B β →
        (S.IsCupPairing (p := 1) (q := 1) ℝ B ↔ β = periodForm ℝ) := by
    rintro S rfl B rfl
    exact ⟨fun h => h.eq (BordismB.isIntersectionForm_flatTorus_periodForm ℝ),
      fun h => h ▸ BordismB.isIntersectionForm_flatTorus_periodForm ℝ⟩
  exact key _ (toClosedSurface_eq_flatTorus x) β HEq.rfl

/-- The line of a non-zero class of the torus is Lagrangian. -/
theorem isLagrangianB_line {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) :
    (toClosedSurface (torusX x)).IsLagrangianB (Submodule.span ℝ {u}) :=
  ⟨periodForm ℝ, (isCupPairing_torusX_iff x).2 rfl,
    Manifold.FlatTorus.isLagrangian_periodForm_span_singleton hu⟩

/-- Two tori with the constant map to the base point. -/
def twoTori : XManifold.{0} X x 2 :=
  { FieldTheoryResults.HQFTUnique.sumPointed torus torus with
    charMap := ContinuousMap.const _ x
    charMap_basepoint := fun _ _ => rfl }

end DefectTQFT.SurfaceModel

end
