import Canon.AlgebraicTopology.TQFT.LinearRepresentation.BasedOn
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith


noncomputable section

universe v

namespace CategoryTheory.LinearRepresentation.SimpleOverRat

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

theorem isSimple_idRep (l : Kˣ) :
    IsSimple (idRep K) (Y := ModuleCat.of K K) (ModuleCat.ofHom (LinearMap.mul' K K))
      (ModuleCat.ofHom (Algebra.linearMap K K))
      (ModuleCat.ofHom (LinearMap.oneDimFrobeniusCounit l)) :=
  ⟨l, isBasedOn_idRep K K _⟩

def two : ℚˣ := Units.mk0 2 two_ne_zero

theorem isSimple_rat :
    IsSimple (idRep ℚ) (Y := ModuleCat.of ℚ ℚ) (ModuleCat.ofHom (LinearMap.mul' ℚ ℚ))
      (ModuleCat.ofHom (Algebra.linearMap ℚ ℚ))
      (ModuleCat.ofHom (LinearMap.oneDimFrobeniusCounit two)) :=
  isSimple_idRep ℚ two

theorem counit_rat_one : LinearMap.oneDimFrobeniusCounit two (1 : ℚ) = 1 / 2 := by
  simp [LinearMap.oneDimFrobeniusCounit, two]

theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) two_pos
  nlinarith [sq_nonneg z]

theorem isSimple_algebraicClosure :
    IsAlgClosed (AlgebraicClosure ℚ) ∧
      IsSimple (idRep (AlgebraicClosure ℚ)) (Y := ModuleCat.of _ (AlgebraicClosure ℚ))
        (ModuleCat.ofHom (LinearMap.mul' _ _)) (ModuleCat.ofHom (Algebra.linearMap _ _))
        (ModuleCat.ofHom (LinearMap.oneDimFrobeniusCounit (1 : (AlgebraicClosure ℚ)ˣ))) :=
  ⟨inferInstance, isSimple_idRep _ 1⟩

end CategoryTheory.LinearRepresentation.SimpleOverRat
