import Canon.Lemmas.ClassicalLanglands.Connection.LiftedField
import Canon.Lemmas.ClassicalLanglands.VectorField.Frame

/-!
# A frame of invariant vector fields, lifted to products

A group scheme locally of finite type over a field has invariant vector fields giving a frame of
the vector fields on every open; they lift to every product `G × T`.

## Main results

* `ClassicalLanglands.InvariantFrame`: a frame with its tangent vectors.
* `ClassicalLanglands.exists_invariantFrame`: existence.
* `ClassicalLanglands.InvariantFrame.lift`: the lifts.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry TrivSqZeroExt TensorProduct

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

/-- Invariant vector fields forming a frame of the vector fields on every open of a group scheme,
with the tangent vectors they come from. -/
structure InvariantFrame (G : Over (Spec (CommRingCat.of k))) [GrpObj G] where
  /-- The number of vector fields. -/
  rank : ℕ
  /-- The tangent vectors at the identity. -/
  tangent : Fin rank → TangentVector k G
  /-- The vector fields. -/
  field : Fin rank → vectorFields G ⊤
  /-- They are the invariant ones of the tangent vectors. -/
  field_apply : ∀ (i : Fin rank) (U : G.left.Opens) (hU : IsAffineOpen U) (a : Γ(G.left, U)),
    haveI := isOpenImmersion_affineChart hU
    (field i).1.1 ⟨U, le_top⟩ a =
      invariantDerivation (B := Γ(G.left, U)) (affineChart hU) (tangent i) a
  /-- On every open they form a basis of the vector fields. -/
  bijective : ∀ U : G.left.Opens, Function.Bijective fun a : Fin rank → Γ(G.left, U) =>
    ∑ i, a i • restrictVectorField (le_top : U ≤ ⊤) (field i)

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A group scheme locally of finite type has an invariant frame. -/
theorem exists_invariantFrame [LocallyOfFiniteType G.hom] : Nonempty (InvariantFrame G) := by
  obtain ⟨U₀, hU₀, ε, n, hb, hε⟩ := exists_cotangentChart (G := G)
  let := ε.toRingHom.toAlgebra
  obtain ⟨b⟩ := hb
  have : IsScalarTower k Γ(G.left, U₀) k := IsScalarTower.of_algebraMap_eq' ε.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, U₀))) ⟶ G :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(G.left, U₀) j₀ = 1 := hε
  choose P hP using fun i => exists_invariantVectorField
    (tangentOfDerivation j₀ h₀ (cotangentCoord b i))
  exact ⟨⟨n, _, P, hP, fun U => globalFrame_bijective_of_affine P
    (fun W hW => invariant_bijective_affine b j₀ h₀ P hP hW) U⟩⟩

namespace InvariantFrame

variable (F : InvariantFrame G)

/-- The vector fields of an invariant frame of a commutative group commute. -/
theorem bracket_eq_zero [IsCommMonObj G] (i j : Fin F.rank) :
    vectorFieldBracket (F.field i) (F.field j) = 0 :=
  lie_eq_zero_of_invariant (F.tangent i) (F.tangent j) (F.field_apply i) (F.field_apply j)

variable (T : Over (Spec (CommRingCat.of k)))

/-- The lift of a field of the frame to a product. -/
def lift (i : Fin F.rank) : vectorFields (G ⊗ T) ⊤ :=
  (exists_isLiftedField (T := T) (F.tangent i) (F.field_apply i)).choose

/-- It is a lift. -/
theorem isLiftedField_lift (i : Fin F.rank) : IsLiftedField (F.field i) (F.lift T i) :=
  (exists_isLiftedField (T := T) (F.tangent i) (F.field_apply i)).choose_spec

end InvariantFrame

end ClassicalLanglands

end
