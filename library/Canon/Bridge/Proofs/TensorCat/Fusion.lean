import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Other.Proofs.Category.ScalarEnd
import Canon.TensorCat.Basic

/-!
# Fusion categories in the two parts of the library

`TensorCat.IsFusion` is a property of a linear monoidal category; `Canon.IsFusionCategory` takes
the abelian, rigid and bilinear structures as instances and asks for semisimplicity by finite
direct sums. For given structures the two properties agree.

## Main results

* `TensorCat.IsFusion.toOtherFusionCategory`: from `TensorCat.IsFusion`.
* `TensorCat.IsFusion.of_otherFusionCategory`: from `Canon.IsFusionCategory`.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- A fusion category in the sense of `TensorCat.IsFusion`, with its abelian, rigid and bilinear
structures as instances, is a fusion category in the sense of `Canon.IsFusionCategory`. -/
theorem IsFusion.toOtherFusionCategory [IsFusion k C] : Canon.IsFusionCategory k C where
  isSemisimpleObject X := by
    obtain ⟨n, S, b, hS, hb, he⟩ := exists_bicone_simple k X
    exact ⟨n, S, hS, b, hb, he⟩
  finiteDimensional_hom X Y := IsLocallyFinite.finite_hom X Y
  finite_simpleClass := by
    obtain ⟨n, S, hS, hex⟩ := IsMultifusion.finite_simples (k := k) (C := C)
    refine Finite.of_surjective
      (fun i => @Canon.SimpleClass.mk C _ _ (S i) (hS i)) fun s => ?_
    obtain ⟨X, hX, rfl⟩ := Canon.SimpleClass.mk_surjective s
    obtain ⟨i, ⟨e⟩⟩ := hex X hX
    have := hS i
    exact ⟨i, Canon.SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩
  finrank_end_unit :=
    ((LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
      IsFusion.unit_end).finrank_eq).symm.trans (Module.finrank_self k)

/-- A fusion category in the sense of `Canon.IsFusionCategory` is one in the sense of
`TensorCat.IsFusion`. -/
theorem IsFusion.of_otherFusionCategory [Canon.IsFusionCategory k C] : IsFusion k C where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom X Y := Canon.IsMultifusionCategory.finiteDimensional_hom X Y
  hasFiniteLength X := by
    have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    obtain ⟨n, S, hS, b, hb, he⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
    exact hasFiniteLength_of_exists_bicone_simple ⟨n, S, b, hS, hb, he⟩
  rigid := ⟨inferInstance⟩
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  isSemisimpleObject X := by
    obtain ⟨n, S, hS, b, hb, he⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
    exact IsSemisimpleObject.of_bicone ⟨n, S, b, hS, hb, he⟩
  enoughProjectives := ⟨fun X => by
    have hC : ∀ Y : C, IsSemisimpleObject Y := fun Y => by
      obtain ⟨n, S, hS, b, hb, he⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject Y
      exact IsSemisimpleObject.of_bicone ⟨n, S, b, hS, hb, he⟩
    have := CategoryTheory.Semisimple.projective_of_isSemisimple hC X
    exact ⟨{ p := X, f := 𝟙 X }⟩⟩
  finite_simples := by
    have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
    refine ⟨Nat.card (Canon.SimpleClass C),
      fun i => ((Finite.equivFin (Canon.SimpleClass C)).symm i).rep,
      fun i => inferInstance, fun X hX => ?_⟩
    refine ⟨Finite.equivFin _ (Canon.SimpleClass.mk X), ?_⟩
    obtain ⟨e⟩ := Canon.SimpleClass.rep_mk X
    exact ⟨e.symm ≪≫ eqToIso (by simp only [Equiv.symm_apply_apply])⟩
  unit_end := by
    have h := (Canon.hasScalarEnd_unit k C).bijective_smul_id
    have heq : ⇑(algebraMap k (End (𝟙_ C))) = fun c : k => c • 𝟙 (𝟙_ C) :=
      funext fun c => Algebra.algebraMap_eq_smul_one c
    rw [heq]
    exact h

end TensorCat
