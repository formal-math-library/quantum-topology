/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.DifferentialOperator
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Mathlib.RingTheory.Localization.Defs

/-!
# Transport of differential operators along an isomorphism of algebras

An isomorphism of algebras identifies their differential operators by conjugation and carries
coordinates to coordinates.

## Main results

* `DerivedGeometry.differentialOperatorsEquiv`
* `DerivedGeometry.CoordinateSystem.nonempty_of_algEquiv`
-/

noncomputable section

namespace DerivedGeometry

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (e : A ≃ₐ[k] B)

/-- Conjugation by an isomorphism keeps the order of an operator. -/
theorem isDifferentialOperatorLE_conj {n : ℕ} {P : Module.End k A}
    (h : IsDifferentialOperatorLE A n P) :
    IsDifferentialOperatorLE B n (e.toLinearEquiv.conjAlgEquiv k P : Module.End k B) := by
  induction n generalizing P with
  | zero =>
    intro b x
    change e (P (e.symm (b * x))) = b * e (P (e.symm x))
    rw [map_mul e.symm, show P (e.symm b * e.symm x) = e.symm b * P (e.symm x) from h _ _,
      map_mul e,
      e.apply_symm_apply]
  | succ n ih =>
    intro b
    convert ih (h (e.symm b)) using 1
    refine LinearMap.ext fun x => ?_
    change e (P (e.symm (b * x))) - b * e (P (e.symm x)) =
      e (P (e.symm b * e.symm x) - e.symm b * P (e.symm x))
    rw [map_mul e.symm, map_sub e, map_mul e (e.symm b), e.apply_symm_apply]

/-- The isomorphism of differential operators given by an isomorphism of algebras. -/
def differentialOperatorsEquiv : differentialOperators k A ≃ₐ[k] differentialOperators k B :=
  AlgEquiv.ofBijective
    (((e.toLinearEquiv.conjAlgEquiv k).toAlgHom.comp (differentialOperators k A).val).codRestrict
      (differentialOperators k B) fun P => by
        obtain ⟨n, hn⟩ := P.2
        exact ⟨n, isDifferentialOperatorLE_conj e hn⟩)
    ⟨fun P Q h => Subtype.ext ((e.toLinearEquiv.conjAlgEquiv k).injective
        (congrArg Subtype.val h)),
      fun Q => by
        obtain ⟨n, hn⟩ := Q.2
        refine ⟨⟨_, n, isDifferentialOperatorLE_conj e.symm hn⟩, Subtype.ext ?_⟩
        refine LinearMap.ext fun x => ?_
        change e (e.symm ((Q : Module.End k B) (e (e.symm x)))) = (Q : Module.End k B) x
        rw [e.apply_symm_apply, e.apply_symm_apply]⟩

theorem differentialOperatorsEquiv_apply (P : differentialOperators k A) (x : B) :
    (differentialOperatorsEquiv e P : Module.End k B) x =
      e ((P : Module.End k A) (e.symm x)) :=
  rfl

include e in
/-- An algebra isomorphic to one with coordinates has coordinates. -/
theorem CoordinateSystem.nonempty_of_algEquiv {ι : Type*} (c : CoordinateSystem k A ι) :
    Nonempty (CoordinateSystem k B ι) :=
  letI : Algebra A B := e.toAlgHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun a => (e.commutes a).symm
  haveI : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
  haveI : IsLocalization (⊥ : Submonoid A) B :=
    IsLocalization.isLocalization_of_algEquiv (⊥ : Submonoid A)
      ({ e with commutes' := fun _ => rfl } : A ≃ₐ[A] B)
  ⟨c.localization ⊥ B⟩

end DerivedGeometry
