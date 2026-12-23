import Canon.Algebra.Lie.Free
import Canon.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel


noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Submodule

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

def reesPowerSeries (V : Submodule R A) : Subalgebra R (PowerSeries A) where
  carrier := {f | ∀ n, PowerSeries.coeff n f ∈ V ^ n}
  mul_mem' {f g} hf hg n := by
    rw [PowerSeries.coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    exact mul_mem_mul (hf p.1) (hg p.2)
  add_mem' {f g} hf hg n := by rw [map_add]; exact add_mem (hf n) (hg n)
  algebraMap_mem' r n := by
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    split_ifs with h
    · subst h; rw [pow_zero]; exact algebraMap_mem r
    · exact zero_mem _

@[simp] theorem mem_reesPowerSeries {V : Submodule R A} {f : PowerSeries A} :
    f ∈ V.reesPowerSeries ↔ ∀ n, PowerSeries.coeff n f ∈ V ^ n := Iff.rfl

end Submodule

namespace FreeAlgebra

variable (R : Type*) [CommRing R] (X : Type*)
open scoped TensorProduct

abbrev powerSeriesCompletion : Subalgebra R (PowerSeries (FreeAlgebra R X)) :=
  (Submodule.span R (Set.range (ι R))).reesPowerSeries

theorem monomial_one_ι_mem_powerSeriesCompletion (x : X) :
    PowerSeries.monomial 1 (ι R x) ∈ powerSeriesCompletion R X := fun n => by
  rw [PowerSeries.coeff_monomial]
  split_ifs with h
  · subst h; rw [pow_one]; exact Submodule.subset_span (by simp)
  · exact zero_mem _

def toCompletion : FreeAlgebra R X →ₐ[R] powerSeriesCompletion R X :=
  lift R fun x => ⟨PowerSeries.monomial 1 (ι R x), monomial_one_ι_mem_powerSeriesCompletion R X x⟩

@[simp] theorem toCompletion_ι (x : X) :
    (toCompletion R X (ι R x) : PowerSeries (FreeAlgebra R X)) = PowerSeries.monomial 1 (ι R x) :=
  congrArg Subtype.val (lift_ι_apply _ _)

def diagonal : FreeAlgebra R X →ₐ[R] FreeAlgebra R X ⊗[R] FreeAlgebra R X :=
  lift R fun x => ι R x ⊗ₜ 1 + 1 ⊗ₜ ι R x

abbrev completedTensor : Subalgebra R (PowerSeries (FreeAlgebra R X ⊗[R] FreeAlgebra R X)) :=
  (Submodule.span R (Set.range (fun x => ι R x ⊗ₜ[R] (1 : FreeAlgebra R X)) ∪
    Set.range (fun x => (1 : FreeAlgebra R X) ⊗ₜ[R] ι R x))).reesPowerSeries

theorem mapAlgHom_diagonal_mem_completedTensor (f : powerSeriesCompletion R X) :
    ((PowerSeries.mapAlgHom (diagonal R X)).comp (powerSeriesCompletion R X).val) f ∈
      completedTensor R X := by
  refine Submodule.mem_reesPowerSeries.mpr fun n => ?_
  have hV : (Submodule.span R (Set.range (ι R))).map (diagonal R X).toLinearMap ≤
      Submodule.span R (Set.range (fun x => ι R x ⊗ₜ[R] (1 : FreeAlgebra R X)) ∪
        Set.range (fun x => (1 : FreeAlgebra R X) ⊗ₜ[R] ι R x)) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨x, rfl⟩
    simp only [AlgHom.toLinearMap_apply, diagonal, lift_ι_apply, Submodule.span_union]
    exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨x, rfl⟩))
  have hf := Submodule.mem_map_of_mem (f := (diagonal R X).toLinearMap) (f.2 n)
  rw [Submodule.map_pow] at hf
  simpa [PowerSeries.mapAlgHom_apply] using pow_le_pow_left' hV n hf

def completedDiagonal : powerSeriesCompletion R X →ₐ[R] completedTensor R X :=
  ((PowerSeries.mapAlgHom (diagonal R X)).comp (powerSeriesCompletion R X).val).codRestrict _
    (mapAlgHom_diagonal_mem_completedTensor R X)

end FreeAlgebra

namespace FreeLieAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

def completion : LieSubalgebra R (FreeAlgebra.powerSeriesCompletion R X) where
  carrier := {f | ∀ n, PowerSeries.coeff n (f : PowerSeries (FreeAlgebra R X)) ∈
    (lift R (FreeAlgebra.ι R) : FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range}
  add_mem' {f g} hf hg n := by simpa using add_mem (hf n) (hg n)
  zero_mem' n := by simp
  smul_mem' r f hf n := by simpa using LieSubalgebra.smul_mem _ r (hf n)
  lie_mem' {f g} hf hg n := by
    rw [LieRing.of_associative_ring_bracket, Subalgebra.coe_sub, Subalgebra.coe_mul,
      Subalgebra.coe_mul, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap (f := fun p => PowerSeries.coeff p.1
        (g : PowerSeries (FreeAlgebra R X)) * PowerSeries.coeff p.2 (f : PowerSeries _)),
      ← Finset.sum_sub_distrib]
    refine sum_mem fun p _ => ?_
    simpa only [Prod.fst_swap, Prod.snd_swap, LieRing.of_associative_ring_bracket] using
      LieSubalgebra.lie_mem _ (hf p.1) (hg p.2)

@[simp] theorem mem_completion {f : FreeAlgebra.powerSeriesCompletion R X} :
    f ∈ completion R X ↔
    ∀ n, PowerSeries.coeff n (f : PowerSeries (FreeAlgebra R X)) ∈
      (lift R (FreeAlgebra.ι R) : FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range := Iff.rfl

end FreeLieAlgebra

namespace FreeAlgebra.completion

variable {R : Type*} [CommRing R] {X : Type*}

variable (R X) in
def augmentationIdeal : TwoSidedIdeal (powerSeriesCompletion R X) :=
  TwoSidedIdeal.ker (PowerSeries.constantCoeff.comp (powerSeriesCompletion R X).val.toRingHom)

@[simp] theorem mem_augmentationIdeal {y : powerSeriesCompletion R X} : y ∈ augmentationIdeal R X ↔
    PowerSeries.constantCoeff (y : PowerSeries (FreeAlgebra R X)) = 0 := TwoSidedIdeal.mem_ker _

variable [Algebra ℚ R]

/-- The sum `∑ cₙ yⁿ` of a rational power series `c = ∑ cₙ tⁿ` at a series `y` of the augmentation
ideal: its term of degree `k` is the sum over `n ≤ k` of the terms of degree `k` of `cₙ yⁿ`, since
`yⁿ` has no term of degree below `n`.
Convention: the common part of the page's two series, not a third notion: `exp y` is `subst` at the series with coefficients `1/n!`, and `log (1 + y)` is `subst` at the series with `c₀ = 0`, `cₙ = (-1)^(n-1)/n`; any rational series `c` is allowed. -/
def subst (c : PowerSeries ℚ) (y : augmentationIdeal R X) : powerSeriesCompletion R X :=
  ⟨PowerSeries.mk fun k => ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k
      ((algebraMap ℚ R (PowerSeries.coeff n c) • (y : powerSeriesCompletion R X) ^ n :
        powerSeriesCompletion R X) :
        PowerSeries (FreeAlgebra R X)),
    Submodule.mem_reesPowerSeries.mpr fun k => by
      rw [PowerSeries.coeff_mk]
      exact Submodule.sum_mem _ fun n _ =>
        Submodule.mem_reesPowerSeries.mp (SetLike.coe_mem _) k⟩

def exp (y : augmentationIdeal R X) : powerSeriesCompletion R X :=
  subst (PowerSeries.exp ℚ) y

def log (u : {u : powerSeriesCompletion R X // u - 1 ∈ augmentationIdeal R X}) :
    powerSeriesCompletion R X :=
  subst (PowerSeries.mk fun n => if n = 0 then 0 else (-1) ^ (n - 1) / n) ⟨u.1 - 1, u.2⟩

end FreeAlgebra.completion

end
