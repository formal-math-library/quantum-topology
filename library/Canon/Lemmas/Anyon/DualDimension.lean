/-
The dimension of a unitary dual is the Frobenius–Perron dimension.
-/
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.FSymbol.FPdim
import Canon.Lemmas.FusionMat.PositiveDagger
import Canon.Lemmas.TensorCat.CStar.Conjugate.Spherical
import Canon.Lemmas.TensorCat.CStar.StandardPairing
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.Unitary

/-!
# The dimension of a unitary dual

* `Anyon.UnitaryDual.dim_eq_fpDim`: it is the Frobenius–Perron dimension of the object.
* `Anyon.UnitaryDual.dim_fibonacci_ne_one`: for the Fibonacci anyon it is not `1`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon.UnitaryDual

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The quantum dimension given by a unitary dual is the Frobenius–Perron dimension, so it does not
depend on the dual. -/
theorem dim_eq_fpDim (p : UnitaryDual a) : UnitaryDual.dim p = FPdim a := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsFusion.simple_unit ℂ C
  obtain ⟨a', p₀, hR, hL⟩ := exists_exactPairing_trace_eq_fpTrace a
  have hid : rightTr p.exactPairing (𝟙 a) = endScalar ℂ (p.coev ≫ dagger p.coev) := by
    change endScalar ℂ (p.coev ≫ (𝟙 a) ▷ p.dual ≫ dagger p.coev) = _
    rw [id_whiskerRight, Category.id_comp]
  have hp : rightTr p.exactPairing = leftTr p.exactPairing := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ a) x
    rw [← hc]
    change rightTr p.exactPairing (c • 𝟙 a : End a) = leftTr p.exactPairing (c • 𝟙 a : End a)
    rw [map_smul, map_smul]
    congr 1
    change endScalar ℂ (p.coev ≫ (𝟙 a) ▷ p.dual ≫ dagger p.coev) =
      endScalar ℂ (dagger (dagger p.coev') ≫ p.dual ◁ (𝟙 a) ≫ dagger p.coev')
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, dagger_dagger,
      p.balanced]
  have h := rightTr_eq_fpTrace_of_rightTr_eq_leftTr p₀ hR hL p.exactPairing hp
  rw [h, fpTrace_id, p.coev_comp_dagger, endScalar_smul_id (k := ℂ) (id_nonzero _)] at hid
  exact (Complex.ofReal_injective hid).symm

end Anyon.UnitaryDual

namespace Anyon.UnitaryDual

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- The Fibonacci anyon has dimension other than `1`. -/
theorem dim_fibonacci_ne_one (p : UnitaryDual (Fib.obj complexDatum 1)) : p.dim ≠ 1 := fun h =>
  not_exists_int_FPdim_obj_one complexDatum ⟨1, by rw [← dim_eq_fpDim p, h, Int.cast_one]⟩

end Anyon.UnitaryDual
