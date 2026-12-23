import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination


open CategoryTheory Opposite Simplicial

universe u

namespace AlgebraicTopology.CochainAgreement

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (X : TopCat.{u})

noncomputable def boundary (n : ℕ) :
    ((TopCat.toSSet.obj X) _⦋n + 1⦌ →₀ R) →ₗ[R] ((TopCat.toSSet.obj X) _⦋n⦌ →₀ R) :=
  Finsupp.linearCombination R fun σ => ∑ i : Fin (n + 2),
    ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ) 1

variable {R M X} in
noncomputable def e (n : ℕ) :
    ((TopCat.toSSet.obj X) _⦋n⦌ → M) ≃ₗ[R] (((TopCat.toSSet.obj X) _⦋n⦌ →₀ R) →ₗ[R] M) :=
  Finsupp.llift M R R _

local notation "∂" => boundary R X _

theorem e_apply (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → M) :
    e (R := R) n c = Finsupp.lift M R _ c :=
  rfl

theorem e_singularCochainCoboundary (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → M) :
    e (n+1) (singularCochainCoboundary R M X n c) = (-1)^n • (e n c) ∘ₗ ∂ := by
  ext σ
  simp only [e, singularCochainCoboundary, Int.reduceNeg, LinearMap.smul_apply,
    LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, map_zsmul, map_sum,
    LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, Finsupp.llift_apply,
    Finsupp.lift_apply, LinearMap.funLeft_apply, zero_smul, Finsupp.sum_single_index, one_smul,
    boundary, Finsupp.smul_single, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    mul_one, Finsupp.linearCombination_single]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem singularCoboundaries_le_singularCocycles (n : ℕ) :
    singularCoboundaries R M X n ≤ singularCocycles R M X n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨d, rfl⟩
    have h1 : (singularCochainComplex R M X).d m (m + 1) =
        ModuleCat.ofHom (singularCochainCoboundary R M X m) :=
      CochainComplex.of_d (fun n => (singularCochainObject R M X).obj ⦋n⦌)
        (fun n => ModuleCat.ofHom (singularCochainCoboundary R M X n)) m
    have h2 : (singularCochainComplex R M X).d (m + 1) (m + 1 + 1) =
        ModuleCat.ofHom (singularCochainCoboundary R M X (m + 1)) :=
      CochainComplex.of_d (fun n => (singularCochainObject R M X).obj ⦋n⦌)
        (fun n => ModuleCat.ofHom (singularCochainCoboundary R M X n)) (m + 1)
    have h := (singularCochainComplex R M X).d_comp_d m (m + 1) (m + 1 + 1)
    rw [h1, h2] at h
    exact LinearMap.mem_ker.2 (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) d)

end AlgebraicTopology.CochainAgreement
