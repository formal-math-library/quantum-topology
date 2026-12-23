/-
Algebraic actions on algebras and their derivative.
-/
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Adjoint
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule

/-!
# Algebraic actions on algebras

An affine group `K`, given by its regular functions, acts algebraically on an affine scheme `Spec A`
when it acts by automorphisms on `A` and this is an algebraic representation.  Then `A` is a
comodule algebra over the coordinate ring, and the derivative of the action is by derivations of
`A`.

## Main definitions

* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.vectorField`: the derivative as a homomorphism of Lie
  algebras to the derivations.

## Main results

* `ComplementaryLemmas.RegularFunctions.isAlgebraic_automorphisms`: comodule algebras give such actions.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.RegularFunctions

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K}
  {A : Type*} [CommRing A] [Algebra k A]

section Algebraic

variable {σ : K →* (A ≃ₐ[k] A)} {a : PointDerivation k S.Ring → Module.End k A}
  (h : S.IsAlgebraic ((AlgEquiv.toLinearMapHom k A).comp σ) a)

include h in
/-- The algebra is a comodule algebra. -/
theorem IsAlgebraic.isAlgebraCoaction : h.comodule.IsAlgebraCoaction := by
  have hx : ∀ x f, TensorProduct.rid k A ((S.eval x).toLinearMap.lTensor A (h.comodule.coact f)) =
      σ x f := fun x f ↦ (h.isExpansion_coact f).1 x
  have hmap : ∀ x (t : A ⊗[k] S.Ring), TensorProduct.rid k A ((S.eval x).toLinearMap.lTensor A t) =
      ((Algebra.TensorProduct.rid k k A).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k A) (S.eval x))) t := fun _ _ ↦ rfl
  have hext : ∀ {t u : A ⊗[k] S.Ring}, (∀ x : K,
      TensorProduct.rid k A ((S.eval x).toLinearMap.lTensor A t) =
        TensorProduct.rid k A ((S.eval x).toLinearMap.lTensor A u)) → t = u := fun H ↦
    eq_of_forall_lTensor (fun x : K ↦ (S.eval x).toLinearMap)
      (fun _ hf ↦ Ring.ext fun x ↦ (hf x).trans (_root_.map_zero _).symm) H
  refine ⟨hext fun x ↦ ?_, fun f g ↦ hext fun x ↦ ?_⟩
  · rw [hx, hmap, map_one, map_one]
  · rw [hx, hmap, map_mul, map_mul, ← hmap, ← hmap, hx, hx]

/-- **The derivative of an algebraic action on an algebra** is by derivations. -/
def IsAlgebraic.vectorField : PointDerivation k S.Ring →ₗ⁅k⁆ Derivation k A A :=
  GroupSchemeAction.vectorField h.isAlgebraCoaction

/-- The values of the derivative. -/
theorem IsAlgebraic.vectorField_apply (ξ : PointDerivation k S.Ring) :
    (h.vectorField ξ : A →ₗ[k] A) = a ξ :=
  h.lieAction_comodule ξ

end Algebraic

/-- A comodule algebra over the coordinate ring is an algebraic action. -/
theorem isAlgebraic_automorphisms {P : RightComodule k S.Ring A} (hP : P.IsAlgebraCoaction) :
    S.IsAlgebraic ((AlgEquiv.toLinearMapHom k A).comp
      ((GroupSchemeAction.automorphisms hP).comp S.points))
        fun ξ ↦ (GroupSchemeAction.vectorField hP ξ : A →ₗ[k] A) :=
  isAlgebraic_iff_exists_comodule.2 ⟨P, fun _ ↦ rfl, fun _ ↦ rfl⟩

end ComplementaryLemmas.RegularFunctions
