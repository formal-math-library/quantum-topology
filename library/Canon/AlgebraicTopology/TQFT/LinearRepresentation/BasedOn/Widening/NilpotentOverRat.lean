import Canon.AlgebraicTopology.TQFT.LinearRepresentation.BasedOn
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith


noncomputable section

universe v

namespace CategoryTheory.LinearRepresentation.NilpotentOverRat

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

variable (K : Type v) [Field K]

def idRep : LinearRepresentation K (ModuleCat.{v} K) where
  toFunctor := 𝟭 (ModuleCat.{v} K)

theorem isBasedOn_idRep (A : Type v) [CommRing A] [Algebra K A] (τ : A →ₗ[K] K) :
    IsBasedOn (idRep K) (Y := ModuleCat.of K A) (ModuleCat.ofHom (LinearMap.mul' K A))
      (ModuleCat.ofHom (Algebra.linearMap K A)) (ModuleCat.ofHom τ) A τ := by
  refine ⟨LinearEquiv.refl K A, fun x y => ?_, ?_, fun x => ?_⟩
  · exact LinearMap.mul'_apply (R := K) (A := A)
  · exact map_one (algebraMap K A)
  · rfl

theorem isNilpotent_of_isBasedOn_dualNumber {V : Type*} [Category V] [MonoidalCategory V]
    [SymmetricCategory V] {Z : LinearRepresentation K V} {Y : V} {m : Y ⊗ Y ⟶ Y}
    {e : 𝟙_ V ⟶ Y} {c : Y ⟶ 𝟙_ V} {τ : DualNumber K →ₗ[K] K}
    (h : IsBasedOn Z m e c (DualNumber K) τ) (hτ : τ DualNumber.eps ≠ 0) :
    IsNilpotent Z m e c := by
  have hnil : ∀ x : DualNumber K, _root_.IsNilpotent x ↔ TrivSqZeroExt.fst x = 0 := fun x => by
    refine ⟨fun hx => _root_.IsNilpotent.eq_zero
      (_root_.IsNilpotent.map hx (TrivSqZeroExt.fstHom K K K)), fun hx => ⟨2, ?_⟩⟩
    ext
    · simp only [pow_two, TrivSqZeroExt.fst_mul, hx, mul_zero, TrivSqZeroExt.fst_zero]
    · simp only [pow_two, TrivSqZeroExt.snd_mul, hx, smul_eq_mul, zero_mul, MulOpposite.op_zero,
        zero_smul, add_zero, TrivSqZeroExt.snd_zero]
  have hsoc : (⨅ (x : DualNumber K) (_ : _root_.IsNilpotent x),
      LinearMap.ker (LinearMap.mulLeft K x)) = K ∙ DualNumber.eps := by
    ext y
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mulLeft_apply, hnil,
      Submodule.mem_span_singleton]
    constructor
    · intro hy
      have := congrArg TrivSqZeroExt.snd (hy DualNumber.eps (by simp only [DualNumber.fst_eps]))
      refine ⟨TrivSqZeroExt.snd y, ?_⟩
      ext
      · simp_all only [ne_eq, TrivSqZeroExt.snd_mul, DualNumber.fst_eps, smul_eq_mul, zero_mul,
          DualNumber.snd_eps, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, zero_add,
          TrivSqZeroExt.snd_zero, TrivSqZeroExt.fst_smul, mul_zero]
      · simp_all only [ne_eq, TrivSqZeroExt.snd_mul, DualNumber.fst_eps, smul_eq_mul, zero_mul,
          DualNumber.snd_eps, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, zero_add,
          TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_smul, mul_one]
    · rintro ⟨a, rfl⟩ x hx
      ext
      · simp only [Algebra.mul_smul_comm, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_mul, hx,
          DualNumber.fst_eps, mul_zero, smul_eq_mul, TrivSqZeroExt.fst_zero]
      · simp only [Algebra.mul_smul_comm, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_mul, hx,
          DualNumber.snd_eps, smul_eq_mul, mul_one, DualNumber.fst_eps, MulOpposite.op_zero,
          zero_smul, add_zero, mul_zero, TrivSqZeroExt.snd_zero]
  have heps : (DualNumber.eps : DualNumber K) ≠ 0 := fun h₀ =>
    one_ne_zero (congrArg TrivSqZeroExt.snd h₀)
  refine ⟨DualNumber K, inferInstance, inferInstance, τ,
    ⟨inferInstanceAs (Module.Finite K (K × K)),
    fun a => ⟨TrivSqZeroExt.fst a, (hnil _).2 (by
      simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl,
        sub_self])⟩,
    ⟨DualNumber.eps, (hnil _).2 (by simp only [DualNumber.fst_eps]), heps⟩, ?_, ?_⟩, h⟩
  · rw [hsoc, finrank_span_singleton heps]
  · exact ⟨DualNumber.eps, hsoc ▸ Submodule.mem_span_singleton_self _, hτ⟩

theorem isNilpotent_idRep :
    IsNilpotent (idRep K) (Y := ModuleCat.of K (DualNumber K))
      (ModuleCat.ofHom (LinearMap.mul' K (DualNumber K)))
      (ModuleCat.ofHom (Algebra.linearMap K (DualNumber K)))
      (ModuleCat.ofHom (TrivSqZeroExt.sndHom K K)) := by
  refine isNilpotent_of_isBasedOn_dualNumber K (isBasedOn_idRep K _ _) ?_
  change TrivSqZeroExt.snd (DualNumber.eps : DualNumber K) ≠ 0
  rw [DualNumber.snd_eps]
  exact one_ne_zero

theorem isNilpotent_rat :
    IsNilpotent (idRep ℚ) (Y := ModuleCat.of ℚ (DualNumber ℚ))
      (ModuleCat.ofHom (LinearMap.mul' ℚ (DualNumber ℚ)))
      (ModuleCat.ofHom (Algebra.linearMap ℚ (DualNumber ℚ)))
      (ModuleCat.ofHom (TrivSqZeroExt.sndHom ℚ ℚ)) :=
  isNilpotent_idRep ℚ

theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) two_pos
  nlinarith [sq_nonneg z]

theorem isNilpotent_algebraicClosure :
    IsAlgClosed (AlgebraicClosure ℚ) ∧
      IsNilpotent (idRep (AlgebraicClosure ℚ))
        (Y := ModuleCat.of _ (DualNumber (AlgebraicClosure ℚ)))
        (ModuleCat.ofHom (LinearMap.mul' _ _)) (ModuleCat.ofHom (Algebra.linearMap _ _))
        (ModuleCat.ofHom (TrivSqZeroExt.sndHom (AlgebraicClosure ℚ) (AlgebraicClosure ℚ))) :=
  ⟨inferInstance, isNilpotent_idRep _⟩

end CategoryTheory.LinearRepresentation.NilpotentOverRat
