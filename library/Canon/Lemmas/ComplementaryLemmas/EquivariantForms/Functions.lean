import Canon.Lemmas.ComplementaryLemmas.EquivariantForms.Complex
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Adjoint
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subgroup

/-!
# Differential forms on an affine group

Let `K` be an affine group, given by its regular functions, with a finite-dimensional Lie algebra.
Then `K` acts on its functions by translations, and the Lie algebra by the invariant vector fields.
The forms on the Lie algebra with values in the functions are the differential forms on `K`, written
in the frame of the invariant vector fields.
-/

noncomputable section

open HopfAlgebra TensorProduct

namespace ComplementaryLemmas.EquivariantForms

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K : Type*} [Field k] [Group K] (S : RegularFunctions k K)

/-- The adjoint representation of a group with finite-dimensional Lie algebra is algebraic, and its
derivative is the bracket. -/
theorem isAlgebraic_adjoint [FiniteDimensional k (PointDerivation k S.Ring)] :
    S.IsAlgebraic S.adjoint fun ξ => LieAlgebra.ad k (PointDerivation k S.Ring) ξ :=
  RegularFunctions.isAlgebraic_of_separating
    (fun _ => ⟨⊤, Submodule.mem_top, inferInstance, fun _ => le_top⟩) fun η hη => by
      by_contra! h
      refine hη (PointDerivation.ext fun f => ?_)
      by_contra hf
      exact h _ hf (S.hasDerivative_adjoint f)

/-- The action of the group on its functions by translations: `(x f) (y) = f (y x)`. -/
def translation : Representation k K S.Ring :=
  (ComoduleDerivative.points (RightComodule.self k S.Ring)).comp S.points

/-- The values of a translated function. -/
theorem eval_translation (x y : K) (f : S.Ring) :
    S.eval y (translation S x f) = S.eval (y * x) f := by
  have h : ∀ t : S.Ring ⊗[k] S.Ring, S.eval y (TensorProduct.rid k S.Ring
      ((S.eval x).toLinearMap.lTensor S.Ring t)) = S.eval₂ y x t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul a b => simp [mul_comm]
  exact (h _).trans (S.eval₂_comul f y x)

/-- The action of the Lie algebra on the functions by the invariant vector fields. -/
@[reducible]
def vectorFields : LieRingModule (PointDerivation k S.Ring) S.Ring :=
  LieRingModule.compLieHom S.Ring (RightComodule.self k S.Ring).lieAction

attribute [local instance] vectorFields

/-- The functions are a module over the Lie algebra. -/
theorem lieModule_vectorFields : LieModule k (PointDerivation k S.Ring) S.Ring :=
  LieModule.compLieHom S.Ring (RightComodule.self k S.Ring).lieAction

attribute [local instance] lieModule_vectorFields

/-- The translations of functions are algebraic, and their derivatives are the invariant vector
fields. -/
theorem isAlgebraic_translation : S.IsAlgebraic (translation S) fun ξ =>
    LieModule.toEnd k (PointDerivation k S.Ring) S.Ring ξ :=
  RegularFunctions.isAlgebraic_iff_exists_comodule.2
    ⟨RightComodule.self k S.Ring, fun _ => rfl, fun _ => rfl⟩

/-- A translation takes an invariant vector field to another one. -/
theorem translation_lie (x : K) (ξ : PointDerivation k S.Ring) (f : S.Ring) :
    translation S x ⁅ξ, f⁆ = ⁅S.adjoint x ξ, translation S x f⁆ :=
  ComoduleDerivative.points_lieAction (RightComodule.self k S.Ring) (S.points x) ξ f

variable [FiniteDimensional k (PointDerivation k S.Ring)]

/-- The adjoint representation acts by automorphisms of the Lie algebra. -/
theorem adjoint_bracket (x : K) (ξ η : PointDerivation k S.Ring) :
    S.adjoint x ⁅ξ, η⁆ = ⁅S.adjoint x ξ, S.adjoint x η⁆ :=
  (isAlgebraic_adjoint S).apply_derivative x ξ η

/-- The translations of the complex of differential forms on the group. -/
def formTranslation : K →* CategoryTheory.Aut (complex k (PointDerivation k S.Ring) S.Ring) :=
  complexTranslation (adjoint_bracket S) (translation_lie S)

/-- The group acts algebraically on its differential forms, and the derivative of the translations
is the Lie derivative along the invariant vector fields. -/
theorem isAlgebraic_formTranslation (n : ℤ) :
    ∃ σ : Representation k K ((complex k (PointDerivation k S.Ring) S.Ring).X n),
      (∀ x, σ x = ((formTranslation S x).hom.f n).hom) ∧
        S.IsAlgebraic σ fun ξ => (complexLieDerivative k S.Ring ξ n).hom :=
  isAlgebraic_complexTranslation (adjoint_bracket S) (translation_lie S) (isAlgebraic_adjoint S)
    (isAlgebraic_translation S) n

end ComplementaryLemmas.EquivariantForms
