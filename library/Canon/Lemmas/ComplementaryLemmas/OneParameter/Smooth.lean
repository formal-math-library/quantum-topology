import Canon.Lemmas.ComplementaryLemmas.OneParameter.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Smooth functions on the units of a Banach algebra

A function on the units of a finite-dimensional real algebra is smooth if and only if it is smooth
along all products of one-parameter subgroups.  So the smooth structure can be read off from the
topological group alone.

## Main results

* `ComplementaryLemmas.contMDiff_iff_oneParameter`: smooth functions on the units.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The one-parameter subgroup with a given derivative at zero. -/
def expHom (B : A) : Multiplicative ℝ →ₜ* Aˣ where
  toFun t := ⟨NormedSpace.exp (t.toAdd • B), NormedSpace.exp (-(t.toAdd • B)), by
    have h := exp_neg_mul_exp (-(t.toAdd • B))
    rwa [neg_neg] at h, exp_neg_mul_exp _⟩
  map_one' := Units.ext (by
    change NormedSpace.exp ((0 : ℝ) • B) = 1
    rw [zero_smul, NormedSpace.exp_zero])
  map_mul' s t := Units.ext (by
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    change NormedSpace.exp ((s.toAdd + t.toAdd) • B) =
      NormedSpace.exp (s.toAdd • B) * NormedSpace.exp (t.toAdd • B)
    rw [add_smul, NormedSpace.exp_add_of_commute
      (((Commute.refl B).smul_left _).smul_right _)])
  continuous_toFun := by
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    have h : Continuous fun t : Multiplicative ℝ => t.toAdd • B :=
      continuous_toAdd.smul continuous_const
    exact Units.continuous_iff.2 ⟨NormedSpace.exp_continuous.comp h,
      NormedSpace.exp_continuous.comp h.neg⟩

theorem expHom_apply (B : A) (t : ℝ) :
    (expHom B (.ofAdd t) : A) = NormedSpace.exp (t • B) := rfl

/-- A product of one-parameter subgroups is smooth in all parameters together. -/
theorem contDiff_oneParameter_prod {n : ℕ} (X : Fin n → Multiplicative ℝ →ₜ* Aˣ) {m : ℕ∞ω} :
    ContDiff ℝ m fun t : Fin n → ℝ =>
      ((List.ofFn fun i => X i (.ofAdd (t i))).prod : Aˣ).val := by
  induction n with
  | zero => simpa using contDiff_const
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Units.val_mul]
    exact ((contDiff_oneParameter (X 0)).comp (contDiff_apply ℝ ℝ (0 : Fin (n + 1)))).mul
      ((ih fun i => X i.succ).comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ))

/-- The derivative at the origin of a product of one-parameter subgroups. -/
theorem hasFDerivAt_expHom_prod {n : ℕ} (E : Fin n → A) :
    HasFDerivAt (fun t : Fin n → ℝ =>
        ((List.ofFn fun i => expHom (E i) (.ofAdd (t i))).prod : Aˣ).val)
      (∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (E i)) 0 := by
  induction n with
  | zero => simpa using hasFDerivAt_const (1 : A) (0 : Fin 0 → ℝ)
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Units.val_mul]
    have h1 : HasFDerivAt (fun t : Fin (n + 1) → ℝ => (expHom (E 0) (.ofAdd (t 0)) : A))
        ((ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).smulRight (E 0)) 0 := by
      have h2 := hasDerivAt_exp_smul_const (E 0) (0 : ℝ)
      rw [zero_smul, NormedSpace.exp_zero, one_mul] at h2
      refine (HasFDerivAt.comp (0 : Fin (n + 1) → ℝ) (HasDerivAt.hasFDerivAt h2)
        (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
      ext t
      simp
    have h3 : HasFDerivAt (fun t : Fin (n + 1) → ℝ =>
        ((List.ofFn fun i => expHom (E i.succ) (.ofAdd (t i.succ))).prod : Aˣ).val)
        (∑ i : Fin n, (ContinuousLinearMap.proj i.succ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).smulRight
          (E i.succ)) 0 := by
      refine (HasFDerivAt.comp (0 : Fin (n + 1) → ℝ) (ih fun i => E i.succ)
        (ContinuousLinearMap.pi fun i : Fin n =>
          (ContinuousLinearMap.proj i.succ :
            (Fin (n + 1) → ℝ) →L[ℝ] ℝ)).hasFDerivAt).congr_fderiv ?_
      ext t
      simp
    refine (HasFDerivAt.mul' h1 h3).congr_fderiv ?_
    ext t
    simp [Fin.sum_univ_succ, add_comm]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function on the units is smooth if and only if it is given by a smooth function on the open
set of invertible elements. -/
theorem contMDiff_units_iff {f : Aˣ → V} {F : A → V} (hF : ∀ u : Aˣ, F u = f u) {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, V) m f ↔ ContDiffOn ℝ m F {a | IsUnit a} := by
  have hr : range (Units.val : Aˣ → A) = {a | IsUnit a} := rfl
  constructor
  · intro h
    have h1 := contMDiffOn_iff_contDiffOn.1 (h.comp_contMDiffOn
      (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, A)) (n := m) Units.isOpenEmbedding_val))
    rw [hr] at h1
    refine h1.congr fun a ha => ?_
    obtain ⟨u, rfl⟩ := ha
    rw [hF, Function.comp_apply, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  · intro h
    have h1 := h.contMDiffOn.comp_contMDiff Units.contMDiff_val fun u => u.isUnit
    rwa [show F ∘ Units.val = f from funext hF] at h1

/-- **Smooth functions on the units.**  A function on the units of a finite-dimensional real algebra
is smooth if and only if it is smooth along all products of one-parameter subgroups. -/
theorem contMDiff_iff_oneParameter [FiniteDimensional ℝ A] {f : Aˣ → V} :
    (∀ (n : ℕ) (X : Fin n → Multiplicative ℝ →ₜ* Aˣ) (g : Aˣ), ContDiff ℝ ∞
      fun t : Fin n → ℝ => f (g * (List.ofFn fun i => X i (.ofAdd (t i))).prod)) ↔
      ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, V) ∞ f := by
  constructor
  · intro h g
    let b := Module.finBasis ℝ A
    let ψ : (Fin (Module.finrank ℝ A) → ℝ) → Aˣ := fun t =>
      g * (List.ofFn fun i => expHom (b i) (.ofAdd (t i))).prod
    have hψ : ContDiff ℝ ∞ fun t => (ψ t : A) := contDiff_const.mul (contDiff_oneParameter_prod _)
    have h0 : (ψ 0 : A) = g := by
      have h1 : ∀ i, expHom (b i) (.ofAdd ((0 : Fin (Module.finrank ℝ A) → ℝ) i)) = 1 := fun i =>
        map_one (expHom (b i))
      simp only [ψ, h1, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
    let L : (Fin (Module.finrank ℝ A) → ℝ) ≃L[ℝ] A :=
      (b.equivFun.symm ≪≫ₗ DistribMulAction.toLinearEquiv ℝ A g).toContinuousLinearEquiv
    have hL : HasFDerivAt (fun t => (ψ t : A)) (L : (Fin (Module.finrank ℝ A) → ℝ) →L[ℝ] A) 0 := by
      refine (HasFDerivAt.const_mul (hasFDerivAt_expHom_prod b) (g : A)).congr_fderiv ?_
      ext t
      simp [L, Units.smul_def, Finset.mul_sum]
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have h1 : ContDiffAt ℝ ∞ (hψ.contDiffAt.localInverse hL hn) (g : A) := by
      have h2 := hψ.contDiffAt.to_localInverse hL hn
      rwa [h0] at h2
    have h2 : ∀ᶠ y in 𝓝 (g : A), (ψ (hψ.contDiffAt.localInverse hL hn y) : A) = y := by
      have h3 := (hψ.contDiffAt.hasStrictFDerivAt' hL hn).eventually_right_inverse
      rwa [h0] at h3
    have h3 : ContDiffAt ℝ ∞ (fun y => f (ψ (hψ.contDiffAt.localInverse hL hn y))) (g : A) :=
      (h _ _ g).contDiffAt.comp (g : A) h1
    refine (h3.contMDiffAt.comp g (Units.contMDiff_val g)).congr_of_eventuallyEq ?_
    filter_upwards [Units.continuous_val.continuousAt.eventually h2] with u hu
    exact congrArg f (Units.ext hu).symm
  · intro h n X g
    rw [← contMDiff_iff_contDiff]
    refine h.comp (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_)
    rw [contMDiff_iff_contDiff]
    exact contDiff_const.mul (contDiff_oneParameter_prod X)

end ComplementaryLemmas
