/-
Chains bounding a multiple of a cycle, and the values of cochains on them.
-/
import Canon.Lemmas.SingularCohomology.Kronecker
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Chains bounding a multiple of a cycle

Let `a` be a singular cycle and let `F` be a singular chain whose boundary is `n · a`.  If an
integral cochain `η` is the coboundary of a rational cochain `γ`, then `η(F) = n · γ(a)`: the
rational number `η(F) / n` is the value of `γ` on `a`.  This is the passage between the linking
number by bounding chains and the linking number by the Bockstein homomorphism.

## Main results

* `AlgebraicTopology.singularChainEval_comp_addMonoidHom`: evaluation on chains commutes with a
  change of coefficients.
* `AlgebraicTopology.intCast_singularChainEval_eq_mul`: `η(F) = n · γ(x)` when `δγ = η` and
  `∂F = n · x`.
* `AlgebraicTopology.exists_d_eq_zsmul_iCycles`: a cycle whose class is killed by `n` has the
  multiple `n · a` a boundary.
* `AlgebraicTopology.zsmul_homologyπ_eq_zero_of_d_eq`: if `n · a` is a boundary, `n` kills the
  class of `a`.
* `AlgebraicTopology.zsmul_coe_singularChainEval_eq_zero`: in `ℚ/ℤ`, the value of `γ` on a cycle
  is killed by every integer that kills the class of the cycle.
-/

universe u v v'

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- Evaluation of cochains on integral chains commutes with a change of coefficients: for an
additive map `f : A → B`, the value of `f ∘ φ` on a chain is `f` of the value of `φ`. -/
theorem singularChainEval_comp_addMonoidHom {A : Type v} [AddCommGroup A] {B : Type v'}
    [AddCommGroup B] (f : A →+ B) {n : ℕ} (φ : singularCochain X A n)
    (x : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n) :
    singularChainEval ℤ n (fun σ => f (φ σ)) x = f (singularChainEval ℤ n φ x) := by
  have h : singularChainEval ℤ n (fun σ => f (φ σ)) =
      f.toIntLinearMap.comp (singularChainEval ℤ n φ) := by
    refine singularChain_linearMap_ext ℤ fun σ => ?_
    rw [LinearMap.comp_apply, singularChainEval_singularSimplexChain,
      singularChainEval_singularSimplexChain]
    rfl
  rw [h]
  rfl

/-- Let the integral cochain `η` be the coboundary of the rational cochain `γ`, and let `F` be a
chain with boundary `n · x`.  Then `η(F) = n · γ(x)`. -/
theorem intCast_singularChainEval_eq_mul {k : ℕ} (η : singularCochain X ℤ (k + 1))
    (γ : singularCochain X ℚ k) (hγ : ∀ σ, singularCoboundary ℤ X ℚ k γ σ = (η σ : ℚ))
    (F : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X (k + 1))
    (x : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X k) (n : ℤ)
    (hF : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (k + 1) k).hom F = n • x) :
    ((singularChainEval ℤ (k + 1) η F : ℤ) : ℚ) = n * singularChainEval ℤ k γ x := by
  have h1 := singularChainEval_d ℤ γ F
  rw [hF, map_zsmul, zsmul_eq_mul] at h1
  have h2 : singularCoboundary ℤ X ℚ k γ = fun σ => Int.castAddHom ℚ (η σ) := funext hγ
  rw [h1, h2, singularChainEval_comp_addMonoidHom]
  rfl

/-- If the integer `n` kills the homology class of a cycle `a`, then `n · a` is the boundary of
a chain. -/
theorem exists_d_eq_zsmul_iCycles {j : ℕ}
    (a : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles j) (n : ℤ)
    (h : n • ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ j).hom a = 0) :
    ∃ F : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X (j + 1),
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (j + 1) j).hom F =
        n • ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles j).hom a := by
  rw [← map_zsmul] at h
  obtain ⟨F, hF⟩ := HomologicalComplex.exists_toCycles_eq_of_homologyπ_eq_zero _ (j + 1) j
    (by simp) (n • a) h
  refine ⟨F, ?_⟩
  rw [← map_zsmul, ← hF, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    HomologicalComplex.toCycles_i]

/-- If `n · a` is the boundary of a chain, for a cycle `a`, then `n` kills the homology class of
`a`. -/
theorem zsmul_homologyπ_eq_zero_of_d_eq {j : ℕ}
    (a : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles j) (n : ℤ)
    (F : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X (j + 1))
    (hF : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (j + 1) j).hom F =
      n • ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles j).hom a) :
    n • ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ j).hom a = 0 := by
  have hinj : Function.Injective ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles j).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h1 : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).toCycles (j + 1) j).hom F = n • a := by
    apply hinj
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i, hF,
      map_zsmul]
  rw [← map_zsmul, ← h1, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    HomologicalComplex.toCycles_comp_homologyπ]
  rfl

/-- Let the integral cochain `η` be the coboundary of the rational cochain `γ`.  In `ℚ/ℤ`, the
value of `γ` on a cycle `a` is killed by every integer that kills the homology class of `a`. -/
theorem zsmul_coe_singularChainEval_eq_zero {k : ℕ} (η : singularCochain X ℤ (k + 1))
    (γ : singularCochain X ℚ k) (hγ : ∀ σ, singularCoboundary ℤ X ℚ k γ σ = (η σ : ℚ))
    (a : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles k) (m : ℤ)
    (h : m • ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ k).hom a = 0) :
    m • ((singularChainEval ℤ k γ
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles k).hom a) : ℚ) :
          AddCircle (1 : ℚ)) = 0 := by
  obtain ⟨G, hG⟩ := exists_d_eq_zsmul_iCycles a m h
  have h1 := intCast_singularChainEval_eq_mul η γ hγ G _ m hG
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← h1]
  exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨singularChainEval ℤ (k + 1) η G, by simp⟩

end AlgebraicTopology
