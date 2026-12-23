/-
Finite generation of base changes of modules: two elementary criteria.
-/
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Finite generation of base changes

Let `B` be an algebra over a commutative ring `A`.

* `TensorProduct.subsingleton_of_isUnit_algebraMap`: if an element of `A` whose image in `B` is
  invertible kills the `A`-module `S`, then `B ⊗ S` is zero.
* `Module.Finite.finite_of_baseChange_finsupp_quotient`: if `B` maps onto a field `F` and the ideal
  `J` of `A` goes to zero in `F`, then `B ⊗ (ι →₀ A ⧸ J)` can only be finitely generated over `B`
  when `ι` is finite.
* `Module.Finite.finite_of_finsupp_quotient`: for a proper ideal `J`, the module `ι →₀ A ⧸ J` can
  only be finitely generated over `A` when `ι` is finite.
-/

open TensorProduct

/-- If an element `p` of `A` whose image in the `A`-algebra `B` is invertible kills the `A`-module
`S`, then the base change `B ⊗ S` is zero. -/
theorem TensorProduct.subsingleton_of_isUnit_algebraMap {A B S : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup S] [Module A S] (p : A) (hp : IsUnit (algebraMap A B p))
    (h : ∀ s : S, p • s = 0) : Subsingleton (B ⊗[A] S) := by
  have key : ∀ z : B ⊗[A] S, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul d s =>
      obtain ⟨u, hu⟩ := hp
      have hd : d = p • ((↑u⁻¹ : B) * d) := by
        rw [_root_.Algebra.smul_def, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
      rw [hd, TensorProduct.smul_tmul, h, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- Let `B` be an `A`-algebra that maps onto a field `F`, and let `J` be an ideal of `A` whose
elements go to zero in `F`.  If the base change to `B` of the direct sum of copies of `A ⧸ J`
indexed by `ι` is finitely generated over `B`, then `ι` is finite. -/
theorem Module.Finite.finite_of_baseChange_finsupp_quotient {A B F ι : Type*} [CommRing A]
    [CommRing B] [Field F] [Algebra A B] [Algebra B F] [Algebra A F] [IsScalarTower A B F]
    (hs : Function.Surjective (algebraMap B F)) (J : Ideal A)
    (hJ : J ≤ RingHom.ker (algebraMap A F))
    [Module.Finite B (B ⊗[A] (ι →₀ A ⧸ J))] : Finite ι := by
  classical
  -- the `A`-linear map `A ⧸ J → F`
  have hJ' : J ≤ LinearMap.ker (Algebra.linearMap A F) := fun a ha => by
    rw [LinearMap.mem_ker, Algebra.linearMap_apply]
    exact hJ ha
  let φ : (A ⧸ J) →ₗ[A] F := Submodule.liftQ J (Algebra.linearMap A F) hJ'
  have hφ : φ 1 = 1 := by
    have h1 : φ (Submodule.Quotient.mk (1 : A)) = Algebra.linearMap A F 1 :=
      Submodule.liftQ_apply J (Algebra.linearMap A F) 1
    rw [Algebra.linearMap_apply, map_one] at h1
    exact h1
  let ψ : (ι →₀ A ⧸ J) →ₗ[A] (ι →₀ F) := Finsupp.mapRange.linearMap φ
  let L : B ⊗[A] (ι →₀ A ⧸ J) →ₗ[B] (ι →₀ F) := ψ.liftBaseChange B
  have hL : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, eq_top_iff]
    intro x _
    induction x using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | single i f =>
      obtain ⟨b, rfl⟩ := hs f
      have h1 : (Finsupp.single i (algebraMap B F b) : ι →₀ F) =
          b • ψ (Finsupp.single i 1) := by
        simp only [ψ, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hφ,
          Finsupp.smul_single, _root_.Algebra.smul_def, mul_one]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hB : Module.Finite B (ι →₀ F) := Module.Finite.of_surjective L hL
  have hF : Module.Finite F (ι →₀ F) := Module.Finite.of_restrictScalars_finite B F (ι →₀ F)
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := F) (ι := ι))

/-- For a proper ideal `J` of `A`, the direct sum of copies of `A ⧸ J` indexed by `ι` can only be
finitely generated over `A` when `ι` is finite. -/
theorem Module.Finite.finite_of_finsupp_quotient {A ι : Type*} [CommRing A] (J : Ideal A)
    (hJ : J ≠ ⊤) [Module.Finite A (ι →₀ A ⧸ J)] : Finite ι := by
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : Module.Finite (A ⧸ J) (ι →₀ A ⧸ J) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ J) (ι →₀ A ⧸ J)
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := A ⧸ J) (ι := ι))

/-- The element `p` kills every direct sum of copies of `A ⧸ (p)`. -/
theorem Finsupp.smul_quotient_span_singleton_eq_zero {A ι : Type*} [CommRing A] (p : A)
    (s : ι →₀ A ⧸ Ideal.span {p}) : p • s = 0 := by
  refine Finsupp.ext fun i => ?_
  rw [Finsupp.smul_apply, Finsupp.zero_apply]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (s i)
  rw [← ha, _root_.Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p)
