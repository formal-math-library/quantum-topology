import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Smooth maps with prescribed first derivatives at finitely many points

Perturbations of a map that move the values and the derivatives at several points independently
are supplied by a finite-dimensional space of polynomial maps: those of degree at most `2 * N` take
arbitrary values with arbitrary derivatives at any `N` distinct points.

## Main results

* `CobordismLow.exists_finite_jets_surjective`: such a space, parametrised linearly.
-/

open scoped ContDiff

namespace CobordismLow

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The functions that are constants plus continuous linear forms span this space. -/
def affineFunctions : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ {1} ⊔ LinearMap.range (LinearMap.ltoFun ℝ E ℝ ℝ ∘ₗ
    (ContinuousLinearMap.coeLM ℝ : StrongDual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ))

variable {E}

/-- A linear form is an affine function. -/
theorem coe_mem_affineFunctions (ℓ : StrongDual ℝ E) : (ℓ : E → ℝ) ∈ affineFunctions E :=
  Submodule.mem_sup_right ⟨ℓ, rfl⟩

/-- A constant is an affine function. -/
theorem const_mem_affineFunctions (c : ℝ) : (fun _ => c : E → ℝ) ∈ affineFunctions E := by
  have h := Submodule.smul_mem (affineFunctions E) c
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (1 : E → ℝ)))
  convert! h using 1
  funext x
  simp

/-- Products of affine functions are smooth. -/
theorem contDiff_of_mem_affineFunctions_pow {D : ℕ} {q : E → ℝ}
    (hq : q ∈ affineFunctions E ^ D) : ContDiff ℝ ∞ q := by
  have h1 : ∀ f ∈ affineFunctions E, ContDiff ℝ ∞ f := fun f hf => by
    obtain ⟨g, hg, g', ⟨ℓ, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
    show ContDiff ℝ ∞ (fun x => c • (1 : ℝ) + ℓ x)
    exact contDiff_const.add ℓ.contDiff
  induction hq using Submodule.pow_induction_on_left' with
  | algebraMap c => exact contDiff_const
  | add f g i hf hg hf' hg' => exact hf'.add hg'
  | mem_mul f hf i g hg hg' => exact (h1 f hf).mul hg'

/-- Shifting and scaling keeps a function affine. -/
theorem mul_sub_mem_affineFunctions (ℓ : StrongDual ℝ E) (c d : ℝ) :
    (fun x => c * (ℓ x - d) : E → ℝ) ∈ affineFunctions E :=
  Submodule.smul_mem _ c
    (Submodule.sub_mem _ (coe_mem_affineFunctions ℓ) (const_mem_affineFunctions d))

/-- For finitely many distinct points and one of them, some product of affine functions is one at
that point and vanishes to second order at the others. -/
theorem exists_doubleZeros {N : ℕ} (x : Fin N → E) (hx : Function.Injective x) (a : Fin N) :
    ∃ q ∈ affineFunctions E ^ (2 * N), q (x a) = 1 ∧
      ∀ b ≠ a, HasFDerivAt q (0 : E →L[ℝ] ℝ) (x b) ∧ q (x b) = 0 := by
  classical
  have sep : ∀ b, ∃ ℓ : E → ℝ, ℓ ∈ affineFunctions E ∧ ℓ (x a) = 1 ∧ (b ≠ a → ℓ (x b) = 0) := by
    intro b
    by_cases hb : b = a
    · exact ⟨fun _ => 1, const_mem_affineFunctions 1, rfl, fun h => absurd hb h⟩
    · obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ)
        (sub_ne_zero.2 fun h => hb (hx h) : x b - x a ≠ 0)
      refine ⟨_, mul_sub_mem_affineFunctions ℓ (ℓ (x a) - ℓ (x b))⁻¹ (ℓ (x b)),
        inv_mul_cancel₀ ?_, fun _ => by simp⟩
      intro h
      exact hℓ (by rw [map_sub]; linarith)
  choose ℓ hℓA hℓ1 hℓ0 using sep
  have hmem : ∀ b, ℓ b * ℓ b ∈ affineFunctions E ^ 2 := fun b => by
    rw [pow_two]
    exact Submodule.mul_mem_mul (hℓA b) (hℓA b)
  have h : ∀ s : Finset (Fin N), ∏ b ∈ s, ℓ b * ℓ b ∈ affineFunctions E ^ (2 * s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Submodule.one_eq_span, Submodule.mem_span_singleton_self]
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb,
        show 2 * (s.card + 1) = 2 + 2 * s.card by ring, pow_add]
      exact Submodule.mul_mem_mul (hmem b) ih
  refine ⟨∏ b, ℓ b * ℓ b, ?_, ?_, fun b hb => ?_⟩
  · simpa using h Finset.univ
  · simp [Finset.prod_apply, hℓ1]
  · have hd : DifferentiableAt ℝ (ℓ b) (x b) :=
      ((contDiff_of_mem_affineFunctions_pow (D := 1)
        (by rw [pow_one]; exact hℓA b)).differentiable (by simp)).differentiableAt
    have hsq : HasFDerivAt (fun y => ℓ b y * ℓ b y) (0 : E →L[ℝ] ℝ) (x b) := by
      have h2 := hd.hasFDerivAt.mul hd.hasFDerivAt
      rw [hℓ0 b hb, zero_smul, add_zero] at h2
      exact h2
    have hrest : DifferentiableAt ℝ (∏ c ∈ Finset.univ.erase b, ℓ c * ℓ c) (x b) :=
      ((contDiff_of_mem_affineFunctions_pow (h _)).differentiable (by simp)).differentiableAt
    have heq : (∏ c, ℓ c * ℓ c) = fun y =>
        (ℓ b y * ℓ b y) * (∏ c ∈ Finset.univ.erase b, ℓ c * ℓ c) y := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
      rfl
    rw [heq]
    refine ⟨?_, by simp [hℓ0 b hb]⟩
    have h3 := hsq.mul hrest.hasFDerivAt
    rw [show ℓ b (x b) * ℓ b (x b) = 0 by simp [hℓ0 b hb], zero_smul, smul_zero, add_zero] at h3
    exact h3

variable (E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F]

/-- There is a finite-dimensional space of smooth maps from `E` to `F`, parametrised linearly and
jointly smooth, some member of which has any given values and derivatives at any given `N`
distinct points. -/
theorem exists_finite_jets_surjective (N : ℕ) :
    ∃ (m : ℕ) (ev : (Fin m → ℝ) →ₗ[ℝ] E → F),
      ContDiff ℝ ∞ (fun z : (Fin m → ℝ) × E => ev z.1 z.2) ∧
      ∀ x : Fin N → E, Function.Injective x → ∀ (v : Fin N → F) (T : Fin N → E →L[ℝ] F),
        ∃ p, ∀ a, ev p (x a) = v a ∧ HasFDerivAt (ev p) (T a) (x a) := by
  let smulBil : (E → ℝ) →ₗ[ℝ] F →ₗ[ℝ] (E → F) :=
    LinearMap.mk₂ ℝ (fun q w => fun x => q x • w)
      (fun q q' w => funext fun x => add_smul _ _ _)
      (fun c q w => funext fun x => smul_assoc c (q x) w)
      (fun q w w' => funext fun x => smul_add _ _ _)
      fun c q w => funext fun x => smul_comm _ _ _
  let S : Submodule ℝ (E → F) :=
    Submodule.map₂ smulBil (affineFunctions E ^ (2 * N + 1)) ⊤
  have hAfg : (affineFunctions E).FG :=
    Submodule.FG.sup (Submodule.fg_span_singleton _) (Module.Finite.iff_fg.1 inferInstance)
  have hS : S.FG := Submodule.FG.map₂ _ (hAfg.pow _) Module.Finite.fg_top
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hS
  have hsmooth : ∀ f ∈ S, ContDiff ℝ ∞ f := fun f hf => by
    rw [show S = Submodule.span ℝ (Set.image2 (fun q w => smulBil q w) _ _) from
      Submodule.map₂_eq_span_image2 smulBil _ _] at hf
    refine Submodule.span_induction (p := fun f _ => ContDiff ℝ ∞ f) ?_ contDiff_const
      (fun f g _ _ hf hg => hf.add hg) (fun c f _ hf => ?_) hf
    swap
    · exact hf.const_smul c
    rintro _ ⟨q, hq, w, -, rfl⟩
    exact (contDiff_of_mem_affineFunctions_pow hq).smul contDiff_const
  refine ⟨m, Fintype.linearCombination ℝ g, ?_, fun x hx v T => ?_⟩
  · have h : (fun z : (Fin m → ℝ) × E => Fintype.linearCombination ℝ g z.1 z.2) =
        fun z => ∑ i, z.1 i • g i z.2 := by
      funext z
      simp [Fintype.linearCombination_apply, Finset.sum_apply]
    rw [h]
    refine ContDiff.sum fun i _ => ?_
    exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).smul
      ((hsmooth _ (hg ▸ Submodule.subset_span ⟨i, rfl⟩)).comp contDiff_snd)
  choose q hqA hq1 hq0 using fun a => exists_doubleZeros x hx a
  have hqd : ∀ a b, DifferentiableAt ℝ (q a) (x b) := fun a b =>
    ((contDiff_of_mem_affineFunctions_pow (hqA a)).differentiable (by simp)).differentiableAt
  let R : Fin N → E →L[ℝ] F := fun a => T a - (fderiv ℝ (q a) (x a)).smulRight (v a)
  let f : E → F := fun y => ∑ a, q a y • (v a + R a (y - x a))
  have hfS : f ∈ S := by
    let B := Module.finBasis ℝ F
    have hf : f = ∑ a, (smulBil (q a) (v a - R a (x a)) +
        ∑ j, smulBil (q a * fun y => B.coord j (R a y)) (B j)) := by
      funext y
      simp only [f, Finset.sum_apply, Pi.add_apply, smulBil, LinearMap.mk₂_apply, Pi.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [mul_smul, ← Finset.smul_sum, Module.Basis.coord_apply, B.sum_repr, ← smul_add,
        map_sub]
      congr 1
      abel
    rw [hf]
    refine Submodule.sum_mem _ fun a _ => Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
    · refine Submodule.apply_mem_map₂ _ ?_ Submodule.mem_top
      rw [pow_succ, ← mul_one (q a)]
      exact Submodule.mul_mem_mul (hqA a) (const_mem_affineFunctions 1)
    · refine Submodule.apply_mem_map₂ _ ?_ Submodule.mem_top
      rw [pow_succ]
      exact Submodule.mul_mem_mul (hqA a) (coe_mem_affineFunctions
        ((LinearMap.toContinuousLinearMap (B.coord j)).comp (R a)))
  obtain ⟨p, hp⟩ : ∃ p, Fintype.linearCombination ℝ g p = f := by
    rw [← LinearMap.mem_range, Fintype.range_linearCombination, hg]
    exact hfS
  refine ⟨p, fun b => hp ▸ ⟨?_, ?_⟩⟩
  · simp only [f]
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [(hq0 a b (Ne.symm ha)).2]) (by simp), hq1,
      one_smul, sub_self, map_zero, add_zero]
  · have hterm : ∀ a, HasFDerivAt (fun y => q a y • (v a + R a (y - x a)))
        (if a = b then T b else 0) (x b) := fun a => by
      have h := (hqd a b).hasFDerivAt.fun_smul
        (((R a).hasFDerivAt.comp (x b) ((hasFDerivAt_id (x b)).sub_const (x a))).const_add (v a))
      rcases eq_or_ne a b with rfl | hab
      · simpa [hq1, R] using h
      · simpa [hab, (hq0 a b hab.symm).2, (hq0 a b hab.symm).1.fderiv] using h
    have h4 := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => hterm a
    rw [Finset.sum_ite_eq' Finset.univ b fun _ => T b, if_pos (Finset.mem_univ b)] at h4
    exact h4

end CobordismLow
