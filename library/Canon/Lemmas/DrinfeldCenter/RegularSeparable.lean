/-
A multifusion category whose Drinfeld centre has regular morphisms is separable.
-/
import Canon.Lemmas.DrinfeldCenter.Fusion
import Canon.TensorCat.Separable

/-!
# Separability from regularity of the Drinfeld centre

A morphism `φ` is (von Neumann) regular when `φ ≫ ψ ≫ φ = φ` for some `ψ` in the opposite
direction. A multifusion category over a perfect field is a separable tensor category as soon
as every morphism of its Drinfeld centre is regular in the centre
(`TensorCat.IsMultifusion.isSeparable_of_regular_center`): the centre is a linear category
with split idempotents and finite-dimensional morphism spaces, and such a category with
regular morphisms is semisimple.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Idempotents

universe w v u

namespace TensorCat

/-- A multifusion category over a perfect field is a separable tensor category if every
morphism `φ` of its Drinfeld centre is von Neumann regular in the centre, `φ ≫ ψ ≫ φ = φ` for
some morphism `ψ` of the centre: the centre is then semisimple. -/
theorem IsMultifusion.isSeparable_of_regular_center {k : Type w} [Field k] [PerfectField k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (h : IsMultifusion k C)
    (hreg : ∀ {X Y : DrinfeldCenter C} (φ : X ⟶ Y), ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ) :
    IsSeparable k C := by
  have hadd : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hlin : MonoidalLinear k C := IsMultitensor.monoidalLinear
  obtain ⟨ab, -⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : IsIdempotentComplete C := isIdempotentComplete_of_abelian C
  have : IsIdempotentComplete (DrinfeldCenter C) := CenterRetract.isIdempotentComplete
  exact ⟨inferInstance, h, hadd, DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k,
    DrinfeldCenter.isInherited k C,
    SemisimpleAbelian.isSemisimple_of_regular k hreg
      (fun X => DrinfeldCenter.finite_hom (IsLocallyFinite.finite_hom (k := k)) X X)⟩

end TensorCat
