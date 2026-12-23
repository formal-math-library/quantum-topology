import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.Center.InductionDimension
import Canon.Lemmas.DrinfeldCenter.Fusion
import Canon.Lemmas.DrinfeldCenter.MultifusionRegular
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.UnitSplit
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# The Drinfeld centre of a multifusion category

* `TensorCat.DrinfeldCenter.isMultifusion_of_isMultifusion`: the Drinfeld centre of a multifusion
  category over an algebraically closed field of characteristic zero is multifusion.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace TensorCat.DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsMultifusion k C]

include k in
/-- The Drinfeld centre of a multifusion category over an algebraically closed field of
characteristic zero is multifusion. -/
theorem isMultifusion_of_isMultifusion : IsMultifusion k (DrinfeldCenter C) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let _ : Fintype (SimpleClass C) :=
    @Fintype.ofFinite _ (SimpleClass.finite_of_isFiniteAbelian k C)
  have hs := MoritaCentre.isSplitSemisimple_out_of_isMultifusion k C
  have hreg : ∀ {X Y : DrinfeldCenter C} (φ : X ⟶ Y), ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ :=
    fun φ => exists_comp_comp_eq_of_isMultifusion k φ
  have hfin := finite_hom fun A B : C => IsLocallyFinite.finite_hom (k := k) A B
  let := IsLocallyFinite.toAbelian k C
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have : IsIdempotentComplete (DrinfeldCenter C) := CenterRetract.isIdempotentComplete
  have : HasFiniteBiproducts (DrinfeldCenter C) := CenterBiproduct.hasFiniteBiproducts
  exact SemisimpleAbelian.isMultifusion_of_regular k hreg hfin _
    (fun A hA => CenterInduction.exists_induction_hom_ne_zero'
      (fun a : SimpleClass C => (a.out)ᘁ) hs A hA) ⟨inferInstance⟩ inferInstance inferInstance

end TensorCat.DrinfeldCenter
