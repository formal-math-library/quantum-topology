import Canon.DouglasReutter.Invariant
import Canon.DouglasReutter.TenJAction
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The canonical associated state

Over a spherical prefusion 2-category the pairing of the two associator state spaces of a state
at a tetrahedron is perfect, so it has a copairing.  The tensor product of the copairings over
all tetrahedra of a triangulation gives the canonical associated state, and the value of the 10j
action on it is the scalar that enters the state sum.

## Main definitions

* `DouglasReutter.State.copairing`: the copairing `∪_{Γ,κ}`.
* `DouglasReutter.State.totalCopairing`: the global copairing `∪_Γ`.
* `DouglasReutter.State.canonicalState`: the canonical associated state `∪_Γ(1)`.
* `DouglasReutter.State.canonicalValue`: the 10j action of the canonical associated state.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open scoped TensorProduct

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X}
  (Γ : State M T.complex.toPreAbstractSimplicialComplex)

/-- The *copairing* `∪_{Γ,κ}` of the associator state spaces of a state at a tetrahedron: the
linear map `k → V⁺(Γ, κ) ⊗ V⁻(Γ, κ)` inverse to the perfect pairing `⟨·,·⟩_{Γ,κ}`, that is the
coevaluation of `V⁺(Γ, κ)` followed by the identification of its dual space with `V⁻(Γ, κ)`
through the pairing.  It sends `1` to `∑ᵢ eᵢ ⊗ eⁱ` for every basis `eᵢ` and its dual family
`eⁱ`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.65
Convention: the complex is that of any triangulated space; sphericality is not assumed: without it the pairing is that of the back 2-spherical trace, which is perfect as well. -/
noncomputable def State.copairing (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    k →ₗ[k] Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ :=
  have : FiniteDimensional k (Γ.AssocSpace true κ) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  have := Γ.isPerfPair_pairing h S κ
  (Γ.pairing h S κ).toPerfPair.symm.toLinearMap.lTensor _ ∘ₗ
    coevaluation k (Γ.AssocSpace true κ)

/-- The *global copairing* `∪_Γ` of a state of a triangulation: the linear map from `k` to the
tensor product of all `V⁺(Γ, κ) ⊗ V⁻(Γ, κ)`, over the finitely many tetrahedra `κ`, that sends
`1` to the tensor product of the vectors `∪_{Γ,κ}(1)`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.65
See more: douglas-reutter-fusion-2-categories-4-manifolds p.64
Convention: the field is algebraically closed, the standing assumption of Douglas and Reutter (douglas-reutter-fusion-2-categories-4-manifolds p.11), over which simple 1-morphisms have one-dimensional endomorphisms and the pairing is perfect; the triangulated space need not be a manifold and carries no orientation, which the copairings do not use; sphericality is not assumed: without it the pairing is that of the back 2-spherical trace, which is perfect as well. -/
noncomputable def State.totalCopairing :
    k →ₗ[k] PiTensorProduct k fun κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ :=
  LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k fun κ => Γ.copairing h S κ 1)

/-- The *canonical associated state* of a state `Γ` of a triangulation: the vector `∪_Γ(1)` of
the tensor product over the tetrahedra of `V⁺(Γ, κ) ⊗ V⁻(Γ, κ)`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.65
See more: douglas-reutter-fusion-2-categories-4-manifolds p.64
Convention: the triangulated space need not be a manifold and carries no orientation, which the state does not use; sphericality is not assumed: without it the pairing is that of the back 2-spherical trace, which is perfect as well. -/
noncomputable def State.canonicalState :
    PiTensorProduct k fun κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      Γ.AssocSpace true κ ⊗[k] Γ.AssocSpace false κ :=
  Γ.totalCopairing h S 1

/-- The *10j action of the canonical associated state*, the scalar `Z(Γ)`: the value of the 10j
action `z(Γ)` at `∪_Γ(1)`, expanded in pure tensors.  With `∪_{Γ,κ}(1) = ∑ᵢ eᵢ ⊗ eⁱ` for a basis
`eᵢ` of `V⁺(Γ, κ)` and its dual family, it is the sum over the choices of an index at every
tetrahedron of the product over the 4-simplices of their 10j symbols on the chosen vectors.  It
is the value at `∪_Γ(1)` of any linear map that agrees with `z(Γ)` on pure tensors.  At most two
4-simplices lie on every tetrahedron, and then the sum is the same for all bases.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.66
Convention: the complex is that of any oriented triangulation with its vertices in the order of their numbering, the source's combinatorial manifolds being the case of exactly two 4-simplices on every tetrahedron; sphericality is not assumed: without it the pairing and the symbols are those of the back 2-spherical trace. -/
noncomputable def State.canonicalValue (oT : T.Orientation 4)
    (_hT : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2) : k :=
  ∑ᶠ c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ)),
    Γ.tenJProduct h S oT (fun κ => Γ.posBasis h κ (c κ))
      fun κ => Γ.dualFamily h S κ (Γ.posBasis h κ) (c κ)

end DouglasReutter
