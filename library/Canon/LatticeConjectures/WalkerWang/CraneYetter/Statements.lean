/-
The Walker–Wang ground space and the state space of the Crane–Yetter theory.
-/
import Canon.LatticeConjectures.PlaquetteCurves.CellulatedSpace
import Canon.CraneYetter.StateSpace
import Canon.FusionTheory.Coordinates
import Canon.LatticeConjectures.WalkerWang
import Canon.EulerStructure.Canonical
import Canon.LatticeConjectures.ProductCylinder

/-!
# The Walker–Wang ground space and the Crane–Yetter state space: statement

* `LatticeConjectures.walkerWang_groundSpace_equiv_craneYetterStateSpace`: the conjecture that the
  ground space on a cellulated closed oriented three-manifold is the space that the Crane–Yetter
  theory of the same category assigns to the manifold.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

namespace LatticeConjectures

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type u}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- **The Walker–Wang ground space is the Crane–Yetter state space.** Let `C` be a unitary
premodular category: a premodular category over `ℂ` with twist `θ` that has a braided fusion theory
`T`, `B` as its coordinates for simple objects `S`. Let `L` be the curves of the two-cells of any
cellulation on its trivalent resolved and framed one-skeleton, and let the closed oriented
three-manifold `Y` be homeomorphic to the cellulated space. Then for every orientation of the edges
the configurations are the labellings along it with the states of the vertices, vertex bases exist,
`Y` has an oriented triangulation of class `C¹` with an oriented product cylinder, the `A_v` and the
`B_p A`, with `A` the projection on the admissible vectors, are commuting orthogonal projections,
and for every such triangulation, product cylinder and choice of bases the ground space of the
Walker–Wang model is linearly isomorphic to the state space of the Crane–Yetter theory of `C` on
`Y`, the image of the state sum of that product cylinder; in particular all cellulations and
framings of `Y` give ground spaces of the same dimension. A branching only fixes vertex bases.

Catalogue: qt-thm-w-walkerwang-ground-space-matches-the-craneyetter
First proved or stated (we believe): Walker, Wang (2011), (3+1)-TQFTs and Topological Insulators (ground space stated as skein space); Tham (2021), On the Category of Boundary Values in the extended Crane-Yetter TQFT (identification with Crane–Yetter).
See more: walker-wang-3-1-tqfts p.14
Convention: edge orientations are free: W is the labellings along any one (clause 1); a branching (needed by the Hamiltonian, always exists) only fixes vertex bases. Z_CY(Y): state sum's image of the product cylinder; C unitary: coordinates, canonical twist; either orientation per component; B_p A, A = ∏ A_v. -/
theorem walkerWang_groundSpace_equiv_craneYetterStateSpace (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (Γ : CombinatorialMapB D V E F) {P : Type*} [Fintype P]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (hY : Nonempty (Y ≃ₜ L.cellulatedSpace)) (o : Manifold.Orientation (𝓡 3) Y) :
    (∀ dir : (e : E) → {d : D // Γ.edge d = e},
      Function.Bijective fun c : (x : E ⊕ V) → T.SiteBasis Γ x ↦
        (fun e ↦ (c (.inl e)).1 (dir e), fun v ↦ c (.inr v))) ∧
    (∃ dir : E → D, Γ.IsBranching dir) ∧
    (∃ (τ : TriangulationB Y) (oτ : τ.Orientation 3) (Z : τ.Cylinder),
      τ.IsOfClass (𝓡 3) 1 ∧ IsProductCylinder Z ∧
        Nonempty (Z.Orientation oτ) ∧
        ∀ a b c d, Module.Finite ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) ∧
    (∀ b : {dir : E → D // Γ.IsBranching dir},
      ((∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
        (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
        (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
        let A := (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)).starProjection
        (∀ p, IsStarProjection (L.plaquetteOp T B b p * A)) ∧
          (∀ p q, Commute (L.plaquetteOp T B b p * A) (L.plaquetteOp T B b q * A)) ∧
          ∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p * A))) ∧
    (∀ (b : {dir : E → D // Γ.IsBranching dir}) (τ : TriangulationB Y) (oτ : τ.Orientation 3)
      (Z : τ.Cylinder) (ε : Z.Orientation oτ), τ.IsOfClass (𝓡 3) 1 → IsProductCylinder Z →
    ∀ (basis : ∀ a b c d, Module.Basis (Fin (Module.finrank ℂ (S a ⊗ S b ⟶ S c ⊗ S d))) ℂ
      (S a ⊗ S b ⟶ S c ⊗ S d)),
    Nonempty (L.groundSpace T B b ≃ₗ[ℂ] CraneYetter.stateSpace ℂ θ S
      ⟨hC.2, hS.1, hS.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩
      basis Z ε)) ∧
    ∀ (D' V' E' F' P' : Type u) [Fintype D'] [DecidableEq D'] [Fintype V'] [DecidableEq V']
      [Fintype E'] [DecidableEq E'] [Fintype P'] (Γ' : CombinatorialMapB D' V' E' F')
      (L' : PlaquetteCurves Γ' P'), L'.IsCellulation → Nonempty (Y ≃ₜ L'.cellulatedSpace) →
    ∀ (b : {dir : E → D // Γ.IsBranching dir}) (b' : {dir : E' → D' // Γ'.IsBranching dir}),
      Module.finrank ℂ (L.groundSpace T B b) = Module.finrank ℂ (L'.groundSpace T B b') :=
  sorry

end LatticeConjectures
