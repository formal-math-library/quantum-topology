import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Multifusion
import Canon.Lemmas.PrTensor.Fusion
import Canon.PrTensor.SubBrTens

/-!
# The unit object of `BrFus`

The category of all vector spaces is a braided fusion category in the presentable setting whose
unit has the scalars as endomorphisms. The category underlying a multifusion category is finite
semisimple, so identity 2-morphisms lie in `BrFus`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

namespace BraidedDualizability.Closure

variable {k : Type u} [Field k]

/-- The category of vector spaces is an object of `BrFus`. -/
theorem isObj_vect : SubBrTens.IsBrFus.IsObj (BrTensCat.vect k) := by
  refine ⟨⟨(PrTensorLemmas.isCpRigid_moduleCat k).toIsPrTensor,
    ⟨PrTensorLemmas.isCpRigid_moduleCat k, fun V => ?_,
      ⟨1, fun _ => ModuleCat.of k k, fun _ => PrTensorLemmas.simple_moduleCat_unit k,
        fun X hX => ⟨0, @PrTensorLemmas.nonempty_iso_unit_of_simple k _ X hX⟩⟩,
      PrTensorLemmas.finite_end_unit_moduleCat k⟩,
    PrTensorLemmas.simple_moduleCat_unit k⟩,
    PrTensorLemmas.bijective_algebraMap_end_unit_moduleCat k⟩
  obtain ⟨ι, c, hc, rfl⟩ := PrTensorLemmas.nonempty_isColimit_cofan_basis k V
  exact ⟨ι, _, c, fun _ => PrTensorLemmas.simple_moduleCat_unit k, hc, ⟨Iso.refl _⟩⟩

/-- A multifusion category in the presentable setting is finite semisimple as a linear
category. -/
theorem isFiniteSemisimple_of_isPrMultifusion (C : TensCat k)
    (h : IsPrMultifusion k C.carrier) : IsFiniteSemisimple k C.carrier := by
  obtain ⟨hab, hC⟩ := exists_isIndMultifusionCategory C h
  exact isFiniteSemisimple_of_ind ⟨hab, hC.toIsIndFiniteSemisimple⟩

end BraidedDualizability.Closure
