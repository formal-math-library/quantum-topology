import Canon.Comodule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Pairings with coefficients

A bilinear form `B` between two vector spaces gives a bilinear form between their tensor products
with a commutative algebra `A`, natural in `A`. It is perfect when `B` is. A family spanning
`A ⊗ V` still spans after a change of algebra, and is a basis if it has `finrank V` members.
-/

noncomputable section

open TensorProduct

namespace ClassicalLanglands.SquareRoot

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  (B : V' →ₗ[k] V →ₗ[k] k) (A : Type*) [CommRing A] [Algebra k A]

/-- The `A`-bilinear form on `A ⊗ V'` and `A ⊗ V` given by `B`. -/
def pairTensor : A ⊗[k] V' →ₗ[A] A ⊗[k] V →ₗ[A] A :=
  LinearMap.liftBaseChange A
    ((LinearMap.liftBaseChangeEquiv A).toLinearMap.restrictScalars k ∘ₗ
      (Algebra.linearMap k A).compRight k ∘ₗ B)

@[simp]
theorem pairTensor_tmul (a b : A) (v' : V') (v : V) :
    pairTensor B A (a ⊗ₜ v') (b ⊗ₜ v) = a * b * algebraMap k A (B v' v) := by
  simp [pairTensor, mul_assoc]

variable {A} {A' : Type*} [CommRing A'] [Algebra k A'] (φ : A →ₐ[k] A')

/-- The pairing commutes with a change of algebra. -/
theorem pairTensor_rTensor (x : A ⊗[k] V') (y : A ⊗[k] V) :
    pairTensor B A' (φ.toLinearMap.rTensor V' x) (φ.toLinearMap.rTensor V y) =
      φ (pairTensor B A x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v' =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b v => simp

variable (A) {B}

/-- The pairing of a perfect form is perfect. -/
theorem bijective_pairTensor [FiniteDimensional k V] (hB : Function.Bijective B) :
    Function.Bijective (pairTensor B A) := by
  classical
  let b := Module.finBasis k V
  let b' : Module.Basis (Fin (Module.finrank k V)) k V' :=
    b.dualBasis.map (LinearEquiv.ofBijective B hB).symm
  have hb : ∀ i j, B (b' i) (b j) = if i = j then 1 else 0 := fun i j => by
    simp [b', LinearEquiv.apply_ofBijective_symm_apply, eq_comm, Finsupp.single_apply]
  have h : pairTensor B A = ((b'.baseChange A).equiv
      (b.baseChange A).dualBasis (Equiv.refl _)).toLinearMap := by
    refine (b'.baseChange A).ext fun i =>
      (b.baseChange A).ext fun j => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.dualBasis_apply_self]
    simp [hb, eq_comm]
  rw [h]
  exact LinearEquiv.bijective _

section Span

variable {ι : Type*} [Fintype ι]

/-- A spanning family of `A ⊗ V` spans after a change of algebra. -/
theorem span_rTensor_eq_top {A : Type*} [CommRing A] [Algebra k A] {A' : Type*} [CommRing A']
    [Algebra k A'] (φ : A →ₐ[k] A') {e : ι → A ⊗[k] V}
    (he : Submodule.span A (Set.range e) = ⊤) :
    Submodule.span A' (Set.range fun i => φ.toLinearMap.rTensor V (e i)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul a v =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun A |>.1
      (he ▸ Submodule.mem_top : (1 : A) ⊗ₜ[k] v ∈ Submodule.span A (Set.range e))
    have hsmul : ∀ (r : A) (z : A ⊗[k] V),
        φ.toLinearMap.rTensor V (r • z) = φ r • φ.toLinearMap.rTensor V z := fun r z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b w => simp [TensorProduct.smul_tmul']
      | add z z' hz hz' => simp [smul_add, hz, hz']
    have h : a ⊗ₜ[k] v = ∑ i, (a * φ (c i)) • φ.toLinearMap.rTensor V (e i) := by
      have := congrArg (φ.toLinearMap.rTensor V) hc
      simp only [map_sum, hsmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at this
      simp only [mul_smul, ← Finset.smul_sum, this, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact h ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable {A} [FiniteDimensional k V]

/-- A family of `finrank V` vectors spanning `A ⊗ V` is a basis. -/
theorem linearIndependent_of_span_eq_top {e : Fin (Module.finrank k V) → A ⊗[k] V}
    (he : Submodule.span A (Set.range e) = ⊤) : LinearIndependent A e := by
  let f := Fintype.linearCombination A e ∘ₗ
    (((Module.finBasis k V).baseChange A).equivFun).toLinearMap
  have hf : Function.Surjective f := by
    have : Function.Surjective (Fintype.linearCombination A e) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, he]
    exact this.comp (LinearEquiv.surjective _)
  have := Module.Finite.of_basis ((Module.finBasis k V).baseChange A)
  have hinj := OrzechProperty.injective_of_surjective_endomorphism f hf
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have : f (((Module.finBasis k V).baseChange A).equivFun.symm c) = f 0 := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_zero,
      Fintype.linearCombination_apply, hc]
  simpa using congrFun ((LinearEquiv.symm_apply_eq _).1 (hinj this)) i

end Span

end ClassicalLanglands.SquareRoot
