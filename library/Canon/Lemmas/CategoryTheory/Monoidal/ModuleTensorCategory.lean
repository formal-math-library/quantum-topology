/-
Modules over a Noetherian commutative algebra as a tensor category in `Pr_c`.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrTensor.CommAlgebra
import Canon.Lemmas.PrTensor.ModuleCompact

/-!
# Modules over a commutative algebra in `Pr_c`

For a commutative algebra `R` over a field `k`, `LFPCat.ofAlgebra k R` is the `k`-linear category
of `R`-modules, which is compactly generated.  If `R` is Noetherian it is a tensor category in
`Pr_c` for the tensor product over `R`: the compact modules are the finitely generated ones.
-/

universe u

namespace CategoryTheory.LFPCat

open MonoidalCategory

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- The category of modules over a commutative algebra `R` over `k`, as a compactly generated
presentable category over `k`. -/
@[reducible] noncomputable def ofAlgebra : LFPCat.{u, u, u + 1} k :=
  @LFPCat.mk _ _ ⟨ModuleCat.{u} R⟩ (PrTensor.isLocallyFinitelyPresentable_moduleCat R)

/-- Modules over a Noetherian commutative algebra, with the tensor product over it, form a tensor
category in `Pr_c`. -/
theorem isTensorCategory_ofAlgebra [IsNoetherianRing R] :
    @LFPCat.IsTensorCategory k _ (ofAlgebra k R) inferInstance := by
  have := PrTensorLemmas.monoidalLinear_moduleCat_algebra k R
  refine
    { isBilinearCocontinuous_tensor :=
        ⟨fun X => ⟨?_, ?_,
            PrTensorLemmas.preservesColimits_tensorLeft_moduleCat_commRing X⟩,
          fun Y => ⟨?_, ?_,
            PrTensorLemmas.preservesColimits_tensorRight_moduleCat_commRing Y⟩⟩
      isFinitelyPresentable_tensorUnit :=
        (PrTensorLemmas.isFinitelyPresentable_iff_finite
          (ModuleCat.of R R)).2 (Module.Finite.self R)
      isFinitelyPresentable_tensorObj := fun {X Y} hX hY => ?_ }
  · exact (inferInstance : (tensorLeft (X : ModuleCat.{u} R)).Additive)
  · exact (inferInstance : (tensorLeft (X : ModuleCat.{u} R)).Linear k)
  · exact (inferInstance : (tensorRight (Y : ModuleCat.{u} R)).Additive)
  · exact (inferInstance : (tensorRight (Y : ModuleCat.{u} R)).Linear k)
  · have := (PrTensorLemmas.isFinitelyPresentable_iff_finite (X : ModuleCat.{u} R)).1 hX
    have := (PrTensorLemmas.isFinitelyPresentable_iff_finite (Y : ModuleCat.{u} R)).1 hY
    exact (PrTensorLemmas.isFinitelyPresentable_iff_finite ((X : ModuleCat.{u} R) ⊗ Y)).2
      (Module.Finite.tensorProduct R X Y)

end CategoryTheory.LFPCat
