/-
Functoriality of the normalized enveloping algebra of a central extension.
-/
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central

/-!
# Maps of normalized enveloping algebras

The normalized enveloping algebra of a central extension is its enveloping algebra with the central
element `1` set equal to the unit.  A map of Lie algebras that preserves the central elements gives
a map of these algebras.

## Main definitions

* `ComplementaryLemmas.normalizedMap`: the map of algebras of a map of central extensions.
* `ComplementaryLemmas.normalizedCongr`: the isomorphism of algebras of an isomorphism.
-/

universe u v w

noncomputable section

open LieAlgebra

namespace ComplementaryLemmas

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L] {L' : Type w} [LieRing L']
  [LieAlgebra k L'] {one : LieAlgebra.center k L} {one' : LieAlgebra.center k L'}

/-- The map of normalized enveloping algebras of a map of Lie algebras that preserves the central
elements. -/
def normalizedMap (f : L →ₗ⁅k⁆ L') (h : f one = one') :
    NormalizedEnvelopingAlgebra k one →ₐ[k] NormalizedEnvelopingAlgebra k one' :=
  RingQuot.liftAlgHom k ⟨UniversalEnvelopingAlgebra.lift k
      (((NormalizedEnvelopingAlgebra.mk k one').toLieHom.comp (UniversalEnvelopingAlgebra.ι k)).comp
        f), by
    rintro _ _ ⟨rfl, rfl⟩
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, map_one, LieHom.comp_apply, h]
    exact (RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩).trans (map_one _)⟩

/-- The values of `normalizedMap` on the Lie algebra. -/
theorem normalizedMap_mk (f : L →ₗ⁅k⁆ L') (h : f one = one') (x : L) :
    normalizedMap f h (NormalizedEnvelopingAlgebra.mk k one (UniversalEnvelopingAlgebra.ι k x)) =
      NormalizedEnvelopingAlgebra.mk k one' (UniversalEnvelopingAlgebra.ι k (f x)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (UniversalEnvelopingAlgebra.lift_ι_apply ..)

/-- Two maps from a normalized enveloping algebra that agree on the Lie algebra are equal. -/
theorem normalized_algHom_ext {A : Type*} [Ring A] [Algebra k A]
    {f f' : NormalizedEnvelopingAlgebra k one →ₐ[k] A}
    (h : ∀ x, f (NormalizedEnvelopingAlgebra.mk k one (UniversalEnvelopingAlgebra.ι k x)) =
      f' (NormalizedEnvelopingAlgebra.mk k one (UniversalEnvelopingAlgebra.ι k x))) : f = f' := by
  refine RingQuot.ringQuot_ext' k _ _ (UniversalEnvelopingAlgebra.hom_ext k ?_)
  ext x : 1
  exact h x

/-- The isomorphism of normalized enveloping algebras of an isomorphism of Lie algebras that
preserves the central elements. -/
def normalizedCongr (e : L ≃ₗ⁅k⁆ L') (h : e one = one') :
    NormalizedEnvelopingAlgebra k one ≃ₐ[k] NormalizedEnvelopingAlgebra k one' :=
  AlgEquiv.ofAlgHom (normalizedMap e.toLieHom h)
    (normalizedMap e.symm.toLieHom (by rw [← h]; exact e.symm_apply_apply _))
    (normalized_algHom_ext fun x => by
      rw [AlgHom.comp_apply, normalizedMap_mk, normalizedMap_mk]
      exact congrArg
        (fun y => NormalizedEnvelopingAlgebra.mk k _ (UniversalEnvelopingAlgebra.ι k y))
        (e.apply_symm_apply x))
    (normalized_algHom_ext fun x => by
      rw [AlgHom.comp_apply, normalizedMap_mk, normalizedMap_mk]
      exact congrArg
        (fun y => NormalizedEnvelopingAlgebra.mk k _ (UniversalEnvelopingAlgebra.ι k y))
        (e.symm_apply_apply x))

/-- The values of `normalizedCongr` on the Lie algebra. -/
theorem normalizedCongr_mk (e : L ≃ₗ⁅k⁆ L') (h : e one = one') (x : L) :
    normalizedCongr e h (NormalizedEnvelopingAlgebra.mk k one (UniversalEnvelopingAlgebra.ι k x)) =
      NormalizedEnvelopingAlgebra.mk k one' (UniversalEnvelopingAlgebra.ι k (e x)) :=
  normalizedMap_mk e.toLieHom h x

end ComplementaryLemmas
