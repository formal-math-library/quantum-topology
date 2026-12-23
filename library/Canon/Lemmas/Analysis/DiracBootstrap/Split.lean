/-
Quadratic systems of Dirac type in which every product has a factor bounded pointwise.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Embedding
import Canon.Lemmas.Analysis.DiracBootstrap.Quadratic

/-!
# Split quadratic systems of Dirac type

Let `P` be a map that commutes with the symbol of a system of Dirac type, and let the quadratic
term `c₂ (u, u)` depend on its first argument only through `P u`, while the part of it outside
`P` is quadratic in `P u` alone.  The Seiberg-Witten equations on a gauge slice are of this
shape, with `P` the projection to the spinors: `D ψ = a ψ` and `(d* a, d⁺ a) = q (ψ)`.  For
solutions with `u` bounded in square mean and `P u` bounded pointwise, the image is bounded in
square mean, so `u` has one derivative; then the part outside `P` has an image with one
derivative, so it has two and lies in `L⁸`; hence every order is bounded.

## Main results

* `DiracSystem.IsDiracSystemOn.isBddSobolev_of_split`: the bounds of every order.
-/

open MeasureTheory Set Module Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {α : Type*} {ι : Type*} [Fintype ι] {b : Module.Basis ι ℝ E}
  {a : ι → E → F →L[ℝ] F} {g : ι → ι → E → ℝ} {U : Set E}

namespace IsDiracSystemOn

variable (h : IsDiracSystemOn b a g U) (hE : finrank ℝ E = 4)
include h hE

/-- **Bootstrap of a split quadratic system.**  A family of solutions that is bounded in square
mean and whose part `P u` is bounded pointwise is bounded in every local Sobolev norm. -/
theorem isBddSobolev_of_split {u R : α → E → F} (hu : IsBddSobolev μ b U 0 u)
    (hR : ∀ k, IsBddSobolev μ b U k R) {P : F →L[ℝ] F}
    (hPa : ∀ i, ∀ x ∈ U, ∀ p, P (a i x p) = a i x (P p))
    (hPu : ∀ K, IsCompact K → K ⊆ U → ∃ M, ∀ n, ∀ x ∈ K, ‖P (u n x)‖ ≤ M)
    {c₁ : E → F →L[ℝ] F} {c₂ : E → F →L[ℝ] F →L[ℝ] F}
    (h₁ : ContDiffOn ℝ ∞ c₁ U) (h₂ : ContDiffOn ℝ ∞ c₂ U)
    (hleft : ∀ x ∈ U, ∀ p q, c₂ x p q = c₂ x (P p) q)
    (hrest : ∀ x ∈ U, ∀ p,
      c₂ x p p - P (c₂ x p p) = c₂ x (P p) (P p) - P (c₂ x (P p) (P p)))
    (heq : ∀ n, ∀ x ∈ U,
      applySystem b a (u n) x = R n x + c₁ x (u n x) + c₂ x (u n x) (u n x)) (k : ℕ) :
    IsBddSobolev μ b U k u := by
  have hus : ∀ n, ContDiffOn ℝ ∞ (u n) U := hu.1
  have hq : IsLocBdd μ 2 U fun n x => c₂ x (P (u n x)) (u n x) := by
    refine hu.2.of_norm_le (fun n => (h₂.continuousOn.clm_apply
      (P.continuous.comp_continuousOn (hu.2.1 n))).clm_apply (hu.2.1 n)) fun K hK hKU => ?_
    obtain ⟨M, hM⟩ := hPu K hK hKU
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (E := F →L[ℝ] F →L[ℝ] F)
      (h₂.continuousOn.mono hKU)
    refine ⟨C * M, fun n x hx => ((c₂ x).le_opNorm₂ _ _).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hC x hx) (hM n x hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hC x hx))) (norm_nonneg _)
  have h1 : IsBddSobolev μ b U 1 u :=
    h.isBddSobolev_one hu <| (((hR 0).2.add (hu.2.clm_apply h₁.continuousOn)).add hq).congr
      fun n x hx => by rw [heq n x hx, hleft x hx (u n x) (u n x)]
  -- the part outside `P`
  let Q : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - P
  have hQ : ∀ p, Q p = p - P p := fun p => rfl
  have hQs : ∀ n, ContDiffOn ℝ ∞ (fun x => Q (u n x)) U := fun n =>
    Q.contDiff.comp_contDiffOn (hus n)
  have hPu1 : IsBddSobolev μ b U 1 fun n x => P (u n x) :=
    h1.clm_apply h.isOpen (a := fun _ => P) contDiffOn_const
  have hB : ContDiffOn ℝ ∞ (fun x => (ContinuousLinearMap.compL ℝ F F F Q).comp (c₂ x)) U :=
    contDiffOn_const.clm_comp h₂
  have hw2 : IsBddSobolev μ b U 2 fun n x => Q (u n x) := by
    refine h.isBddSobolev_succ (h1.clm_apply h.isOpen (a := fun _ => Q) contDiffOn_const) ?_
    refine ((((hR 1).clm_apply h.isOpen (a := fun _ => Q) contDiffOn_const).add h.isOpen
      (h1.clm_apply h.isOpen (a := fun x => Q.comp (c₁ x)) (contDiffOn_const.clm_comp h₁))).add
      h.isOpen (isBddSobolev_one_bilinear_of_bound h.isOpen hPu1 hPu1 hPu hPu hB)).congr
        h.isOpen fun n x hx => ?_
    have hd : ∀ i, fderiv ℝ (fun y => Q (u n y)) x (b i) = Q (fderiv ℝ (u n) x (b i)) := fun i =>
      congrArg (fun L : E →L[ℝ] F => L (b i)) ((Q.hasFDerivAt.comp x
        (((hus n).differentiableOn (by simp)).differentiableAt
          (h.isOpen.mem_nhds hx)).hasFDerivAt).fderiv)
    have hQL : applySystem b a (fun y => Q (u n y)) x = Q (applySystem b a (u n) x) := by
      simp only [applySystem, hd, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hQ, map_sub, hPa i x hx]
    rw [hQL, heq n x hx, map_add, map_add]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, hQ, hrest x hx (u n x)]
  have hP8 : IsLocBdd μ 8 U fun n x => P (u n x) :=
    isLocBdd_of_bound (fun n => P.continuous.comp_continuousOn (hu.2.1 n)) hPu
  have hQ8 : IsLocBdd μ 8 U fun n x => Q (u n x) := hw2.isLocBdd_eight h.isOpen hE
  have hu8 : IsLocBdd μ 8 U u := by
    refine isLocBdd_of_le hu.2.1 fun K hK hKU => ?_
    obtain ⟨C, hC⟩ := hP8.2 K hK hKU
    obtain ⟨D, hD⟩ := hQ8.2 K hK hKU
    have i1 := fun n => (integrableOn_norm_pow (μ := μ) (hP8.1 n) 8 hK hKU).const_mul ((2 : ℝ) ^ 7)
    have i2 := fun n => (integrableOn_norm_pow (μ := μ) (hQ8.1 n) 8 hK hKU).const_mul ((2 : ℝ) ^ 7)
    refine ⟨fun n x => (2 : ℝ) ^ 7 * ‖P (u n x)‖ ^ 8 + (2 : ℝ) ^ 7 * ‖Q (u n x)‖ ^ 8,
      (2 : ℝ) ^ 7 * C + (2 : ℝ) ^ 7 * D, fun n =>
      ⟨Integrable.fun_add (i1 n) (i2 n), fun x _ => ?_, ?_⟩⟩
    · calc ‖u n x‖ ^ 8 = ‖P (u n x) + Q (u n x)‖ ^ 8 := by rw [hQ, add_sub_cancel]
        _ ≤ (‖P (u n x)‖ + ‖Q (u n x)‖) ^ 8 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 8
        _ ≤ (2 : ℝ) ^ 7 * (‖P (u n x)‖ ^ 8 + ‖Q (u n x)‖ ^ 8) :=
          add_pow_le (norm_nonneg _) (norm_nonneg _) 8
        _ = _ := mul_add _ _ _
    · rw [integral_add (i1 n) (i2 n), integral_const_mul, integral_const_mul]
      linarith [hC n, hD n]
  exact h.isBddSobolev_of_quadratic hE hus hu8 hR h₁ h₂ heq k

end IsDiracSystemOn

end DiracSystem
