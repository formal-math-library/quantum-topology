/-
The Walker–Wang ground space and the skein module: statement.
-/
import Canon.FusionTheory.Coordinates
import Canon.LatticeConjectures.PlaquetteCurves.CellulatedSpace
import Canon.LatticeConjectures.WalkerWang
import Canon.Skein.Module.RibbonCoefficients
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The Walker–Wang ground space is the skein module: statement

* `LatticeConjectures.walkerWang_groundSpace_equiv_skeinModule`: for a unitary premodular
  category the ground space on a cellulated closed oriented three-manifold is its skein module.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

namespace LatticeConjectures

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type u}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The Walker–Wang ground space is the skein module.** Let `C` be a unitary premodular
category: a premodular category over `ℂ` with twist `θ` that has a braided fusion theory `T`, `B`
as its coordinates for simple objects `S`. Let `L` be the curves of the two-cells of a cellulation
on its trivalent resolved and framed one-skeleton, and let the smooth closed oriented
three-manifold `(Y, o)` be homeomorphic to the cellulated space. Then for every orientation of
the edges the configurations are the labellings along it with the states of the vertices, vertex
bases exist, and for each choice of them the `A_v` and the `B_p A` of the Walker–Wang model, with
`A` the projection on the admissible vectors, are commuting orthogonal projections, and its ground
space is linearly isomorphic to the skein module of `Y`: the vector space on the isotopy classes of
`C`-coloured ribbon graphs in `Y` modulo the relations that hold in a ball under evaluation in `C`.

Catalogue: qt-thm-w-step-walker-wang-ground-space-is-a-skein-module
Convention: C unitary: coordinates with unitary F, R, canonical twist; either orientation on each component of Y (same dimension); any cellulation by its framed skeleton and loops; any edge orientation (clause 1); a branching only fixes vertex bases; B_p is written without A = ∏ A_v, which multiplies it. -/
theorem walkerWang_groundSpace_equiv_skeinModule (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (Γ : CombinatorialMapB D V E F) {P : Type*} [Fintype P]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : Nonempty (Y ≃ₜ L.cellulatedSpace)) (o : Manifold.Orientation (𝓡 3) Y) :
    (∀ dir : (e : E) → {d : D // Γ.edge d = e},
      Function.Bijective fun c : (x : E ⊕ V) → T.SiteBasis Γ x ↦
        (fun e ↦ (c (.inl e)).1 (dir e), fun v ↦ c (.inr v))) ∧
    (∃ dir : E → D, Γ.IsBranching dir) ∧
      ∀ b : {dir : E → D // Γ.IsBranching dir},
        ((∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
          (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
          (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
          let A := (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)).starProjection
          (∀ p, IsStarProjection (L.plaquetteOp T B b p * A)) ∧
            (∀ p q, Commute (L.plaquetteOp T B b p * A) (L.plaquetteOp T B b q * A)) ∧
            ∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p * A)) ∧
        Nonempty (L.groundSpace T B b ≃ₗ[ℂ] RibbonSkein.skeinModule ℂ θ o) :=
  sorry

end LatticeConjectures
