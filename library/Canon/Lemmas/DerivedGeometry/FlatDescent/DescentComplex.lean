import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The complex of a descent datum

Let `S` be a faithfully flat module over a commutative ring `R`.  A cosimplicial `R`-module `X`
is a descent datum along `S` when there are isomorphisms `S ⊗ Xⁿ ≅ Xⁿ⁺¹` that carry each
coface `δ i` to `δ i.succ`: after tensoring with `S`, the datum is its own décalage, which the
codegeneracy `σ 0` contracts.  Therefore the alternating complex of `X` is exact in positive
degrees and the tensor product of `S` with the kernel of its first differential is `X⁰`.

## Main results

* `AlgebraicTopology.AlternatingCofaceMapComplex.IsDescentDatum.exact`: exactness in positive
  degrees.
* `AlgebraicTopology.AlternatingCofaceMapComplex.IsDescentDatum.bijective_lTensor_ker`:
  effectivity.
* `AlgebraicTopology.AlternatingCofaceMapComplex.IsDescentDatum.exact_of_bijective`: an
  augmentation that becomes an isomorphism after base change identifies its source with the
  kernel of the first differential.
-/

universe w v

open CategoryTheory Simplicial TensorProduct

namespace AlgebraicTopology.AlternatingCofaceMapComplex

section Decalage

variable {C : Type*} [Category* C] [Preadditive C] (X : CosimplicialObject C)

/-- The alternating sum of the cofaces other than `δ 0`, reindexed from zero. -/
def decD (n : ℕ) : X.obj ⦋n + 1⦌ ⟶ X.obj ⦋n + 2⦌ :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i.succ

/-- The codegeneracy `σ 0` contracts the décalage in positive degrees. -/
theorem decD_succ_comp_σ_zero (n : ℕ) :
    decD X (n + 1) ≫ X.σ 0 = 𝟙 _ - X.σ 0 ≫ decD X n := by
  simp only [decD, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul]
  rw [Fin.sum_univ_succ (n := n + 2), X.δ_comp_σ_succ, Fin.val_zero, pow_zero, one_smul,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul]
  congr 2
  exact X.δ_comp_σ_of_gt (i := i.succ) (j := 0) (Fin.succ_pos i)

/-- The codegeneracy `σ 0` contracts the décalage onto `δ 1` in degree zero. -/
theorem decD_zero_comp_σ_zero : decD X 0 ≫ X.σ 0 = 𝟙 _ - X.σ 0 ≫ X.δ 1 := by
  simp only [decD, Preadditive.sum_comp, Preadditive.zsmul_comp]
  rw [Fin.sum_univ_succ (n := 1), Fin.sum_univ_one, X.δ_comp_σ_succ, Fin.val_zero, pow_zero,
    one_smul, Fin.val_succ, Fin.val_zero, show ((-1 : ℤ) ^ (0 + 1)) = -1 from rfl, neg_smul, one_smul, sub_eq_add_neg]
  exact congrArg (fun φ => 𝟙 _ + -φ) (X.δ_comp_σ_of_gt (i := 1) (j := 0) Fin.zero_lt_one)

/-- The coface `δ 1` out of degree zero is a cycle of the décalage. -/
theorem δ_one_comp_decD : X.δ (1 : Fin 2) ≫ decD X 0 = 0 := by
  simp only [decD, Preadditive.comp_sum, Preadditive.comp_zsmul]
  rw [Fin.sum_univ_succ (n := 1), Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, Fin.val_zero, show ((-1 : ℤ) ^ (0 + 1)) = -1 from rfl, neg_smul, one_smul,
    add_neg_eq_zero]
  exact X.δ_comp_δ_self (i := 1)

end Decalage

variable {R : Type v} [CommRing R] {X : CosimplicialObject (ModuleCat.{w} R)}
  {S : Type*} [AddCommGroup S] [Module R S]

/-- A family of isomorphisms `S ⊗ Xⁿ ≅ Xⁿ⁺¹` carries every coface to the next one. -/
def IsDescentDatum (e : ∀ n : ℕ, S ⊗[R] (X.obj ⦋n⦌) ≃ₗ[R] (X.obj ⦋n + 1⦌)) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)) (y : S ⊗[R] (X.obj ⦋n⦌)),
    e (n + 1) ((X.δ i).hom.lTensor S y) = (X.δ i.succ).hom (e n y)

namespace IsDescentDatum

variable {e : ∀ n : ℕ, S ⊗[R] (X.obj ⦋n⦌) ≃ₗ[R] (X.obj ⦋n + 1⦌)}
  (he : IsDescentDatum e)
include he

/-- The isomorphisms of a descent datum carry the tensored differential to that of the
décalage. -/
theorem apply_lTensor_objD (n : ℕ) (y : S ⊗[R] (X.obj ⦋n⦌)) :
    e (n + 1) ((objD X n).hom.lTensor S y) = (decD X n).hom (e n y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul s x =>
    simp only [objD, decD, ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.lTensor_tmul,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (he n i (s ⊗ₜ x))

/-- The complex of a descent datum is exact in positive degrees after tensoring with the
module. -/
theorem lTensor_exact (n : ℕ) :
    Function.Exact ((objD X n).hom.lTensor S) ((objD X (n + 1)).hom.lTensor S) := by
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · refine ⟨(e n).symm ((X.σ 0).hom (e (n + 1) y)), (e (n + 1)).injective ?_⟩
    have h := ConcreteCategory.congr_hom (decD_succ_comp_σ_zero X n) (e (n + 1) y)
    have h' : (decD X (n + 1)).hom (e (n + 1) y) = 0 := by
      rw [← he.apply_lTensor_objD, hy, map_zero]
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.id_apply, h', map_zero] at h
    rw [he.apply_lTensor_objD, LinearEquiv.apply_symm_apply]
    exact (sub_eq_zero.1 h.symm).symm
  · rintro ⟨z, rfl⟩
    rw [← LinearMap.lTensor_comp_apply, ← ModuleCat.hom_comp, d_squared, ModuleCat.hom_zero,
      LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- The complex of a descent datum along a faithfully flat module is exact in positive
degrees. -/
theorem exact [Module.FaithfullyFlat R S] (n : ℕ) :
    Function.Exact (objD X n).hom (objD X (n + 1)).hom :=
  (Module.FaithfullyFlat.lTensor_exact_iff_exact R S _ _).1 (he.lTensor_exact n)

/-- Effectivity: the base change of the kernel of the first differential maps bijectively to
the degree zero term. -/
theorem bijective_lTensor_ker [Module.Flat R S] :
    Function.Bijective fun y : S ⊗[R] (LinearMap.ker (objD X 0).hom) =>
      (X.σ 0).hom (e 0 ((LinearMap.ker (objD X 0).hom).subtype.lTensor S y)) := by
  have hex := Module.Flat.lTensor_exact S
    (LinearMap.exact_subtype_ker_map (objD X 0).hom)
  have hcyc : ∀ z : S ⊗[R] (X.obj ⦋0⦌),
      (objD X 0).hom.lTensor S z = 0 ↔ (decD X 0).hom (e 0 z) = 0 := fun z => by
    rw [← he.apply_lTensor_objD, LinearEquiv.map_eq_zero_iff]
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · refine Module.Flat.lTensor_preserves_injective_linearMap (M := S) _
      (Submodule.injective_subtype _) ((e 0).injective ?_)
    have key : ∀ y, e 0 ((LinearMap.ker (objD X 0).hom).subtype.lTensor S y) = (X.δ 1).hom
        ((X.σ 0).hom (e 0 ((LinearMap.ker (objD X 0).hom).subtype.lTensor S y))) := fun y => by
      have h := ConcreteCategory.congr_hom (decD_zero_comp_σ_zero X)
        (e 0 ((LinearMap.ker (objD X 0).hom).subtype.lTensor S y))
      simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, LinearMap.comp_apply,
          LinearMap.sub_apply, LinearMap.id_apply,
        (hcyc _).1 ((hex _).2 ⟨y, rfl⟩), map_zero] at h
      exact sub_eq_zero.1 h.symm
    rw [key a, key b]
    exact congrArg _ hab
  · have hx : (objD X 0).hom.lTensor S ((e 0).symm ((X.δ 1).hom x)) = 0 := by
      rw [hcyc, LinearEquiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (δ_one_comp_decD X) x
    obtain ⟨y, hy⟩ := (hex _).1 hx
    refine ⟨y, ?_⟩
    dsimp only
    rw [hy, LinearEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := (0 : Fin 1))) x

/-- An augmentation that becomes an isomorphism after a flat base change identifies, after that
base change, its source with the kernel of the first differential. -/
theorem lTensor_exact_of_bijective [Module.Flat R S] {N : Type*} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] (X.obj ⦋0⦌)) (hf : (objD X 0).hom ∘ₗ f = 0)
    (hb : Function.Bijective fun y : S ⊗[R] N => (X.σ 0).hom (e 0 (f.lTensor S y))) :
    Function.Injective (f.lTensor S) ∧
      Function.Exact (f.lTensor S) ((objD X 0).hom.lTensor S) := by
  let f' : N →ₗ[R] LinearMap.ker (objD X 0).hom :=
    f.codRestrict _ fun x => LinearMap.congr_fun hf x
  have hf' : f = (LinearMap.ker (objD X 0).hom).subtype ∘ₗ f' := rfl
  have hbij : Function.Bijective (f'.lTensor S) := by
    rw [← Function.Bijective.of_comp_iff' he.bijective_lTensor_ker]
    simpa only [hf', LinearMap.lTensor_comp_apply, Function.comp_def] using hb
  rw [hf', LinearMap.lTensor_comp, LinearMap.coe_comp]
  exact ⟨(Module.Flat.lTensor_preserves_injective_linearMap (M := S) _
      (Submodule.injective_subtype _)).comp hbij.1,
    hbij.2.comp_exact_iff_exact.2
      (Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map (objD X 0).hom))⟩

/-- An augmentation that becomes an isomorphism after base change identifies its source with
the kernel of the first differential. -/
theorem exact_of_bijective [Module.FaithfullyFlat R S] {N : Type*} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] (X.obj ⦋0⦌)) (hf : (objD X 0).hom ∘ₗ f = 0)
    (hb : Function.Bijective fun y : S ⊗[R] N => (X.σ 0).hom (e 0 (f.lTensor S y))) :
    Function.Injective f ∧ Function.Exact f (objD X 0).hom :=
  (he.lTensor_exact_of_bijective f hf hb).imp
    (Module.FaithfullyFlat.lTensor_injective_iff_injective R S f).1
    (Module.FaithfullyFlat.lTensor_exact_iff_exact R S _ _).1

end IsDescentDatum

end AlgebraicTopology.AlternatingCofaceMapComplex
