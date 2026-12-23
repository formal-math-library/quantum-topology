/-
The error of linearising a smooth family in the parameter is bounded to every order.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.LocalBound
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linearisation of smooth families in the parameter

For a function `g` of a parameter and a point that is smooth on a product of open sets, the error
of linearisation in the parameter over a compact convex set of parameters, together with all its
derivatives in the point, is quadratically small in the increment.

## Main results

* `DiracSystem.exists_norm_linearisation_le`: the pointwise bound.
* `DiracSystem.isBddSobolev_linearisation`: the bound to every order.
-/

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type*} {v : ι → E}
  {V B : Set P} {W : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Restriction to the first factor does not increase the norm. -/
theorem norm_comp_inl_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : P × E →L[ℝ] G) : ‖A.comp (ContinuousLinearMap.inl ℝ P E)‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w => (A.le_opNorm _).trans_eq
    (by simp [Prod.norm_def])

omit [MeasurableSpace E] [BorelSpace E] in
/-- The error of linearising in the parameter is quadratic, uniformly on compact sets. -/
theorem exists_norm_linearisation_le (hV : IsOpen V) (hW : IsOpen W) {g : P × E → F}
    (hg : ContDiffOn ℝ ∞ g (V ×ˢ W)) (hB : IsCompact B) (hBc : Convex ℝ B) (hBV : B ⊆ V)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ B, ∀ q ∈ B, ∀ x ∈ K,
      ‖g (q, x) - g (p, x) - fderiv ℝ g (p, x) (q - p, 0)‖ ≤ C * ‖q - p‖ ^ 2 := by
  have hVW := hV.prod hW
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) (V ×ˢ W) := hg.fderiv_of_isOpen hVW le_rfl
  obtain ⟨M, hM⟩ := (hB.prod hK).exists_bound_of_continuousOn
    ((hd.fderiv_of_isOpen hVW (m := ∞) le_rfl).continuousOn.mono (prod_mono hBV hKW))
  refine ⟨max M 0, le_max_right _ _, fun p hp q hq x hx => ?_⟩
  set s := B ∩ Metric.closedBall p ‖q - p‖ with hs
  have hsc : Convex ℝ s := hBc.inter (convex_closedBall p _)
  have hps : p ∈ s := ⟨hp, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hqs : q ∈ s := ⟨hq, Metric.mem_closedBall.mpr (dist_eq_norm q p).le⟩
  have hmem : ∀ z ∈ s, (z, x) ∈ V ×ˢ W := fun z hz => ⟨hBV hz.1, hKW hx⟩
  have h1 : ∀ z ∈ s, ‖fderiv ℝ g (z, x) - fderiv ℝ g (p, x)‖ ≤ max M 0 * ‖q - p‖ := by
    intro z hz
    refine (hsc.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := max M 0)
      (f := fun w => fderiv ℝ g (w, x)) (fun w hw => (((hd.differentiableOn
        (by simp)).differentiableAt (hVW.mem_nhds (hmem w hw))).hasFDerivAt.comp w
        ((hasFDerivAt_id w).prodMk (hasFDerivAt_const x w))).hasFDerivWithinAt)
      (fun w hw => (norm_comp_inl_le _).trans ((hM (w, x) ⟨hw.1, hx⟩).trans (le_max_left _ _))) hps hz).trans
      (mul_le_mul_of_nonneg_left ((dist_eq_norm z p).symm.trans_le hz.2) (le_max_right _ _))
  have h2 := hsc.norm_image_sub_le_of_norm_hasFDerivWithin_le' (C := max M 0 * ‖q - p‖)
    (f := fun w => g (w, x))
    (φ := (fderiv ℝ g (p, x)).comp (ContinuousLinearMap.inl ℝ P E))
    (fun w hw => (((hg.differentiableOn (by simp)).differentiableAt
      (hVW.mem_nhds (hmem w hw))).hasFDerivAt.comp w
      ((hasFDerivAt_id w).prodMk (hasFDerivAt_const x w))).hasFDerivWithinAt)
    (fun w hw => (le_of_eq (congrArg norm (ContinuousLinearMap.sub_comp _ _ _).symm)).trans
      ((norm_comp_inl_le _).trans (h1 w hw))) hps hqs
  refine h2.trans_eq' (by simp) |>.trans_eq (by ring)

/-- **The error of linearising in the parameter, divided by the square of the increment, is
bounded to every order.** -/
theorem isBddSobolev_linearisation (hV : IsOpen V) (hW : IsOpen W) {g : P × E → F}
    (hg : ContDiffOn ℝ ∞ g (V ×ˢ W)) (hB : IsCompact B) (hBc : Convex ℝ B) (hBV : B ⊆ V)
    {α : Type*} {p q : α → P} (hp : ∀ n, p n ∈ B) (hq : ∀ n, q n ∈ B) {s : α → ℝ} {M : ℝ}
    (hs : ∀ n, |s n| * ‖q n - p n‖ ^ 2 ≤ M) (k : ℕ) :
    IsBddSobolev μ v W k fun n x =>
      s n • (g (q n, x) - g (p n, x) - fderiv ℝ g (p n, x) (q n - p n, 0)) := by
  have hVW := hV.prod hW
  have hline : ∀ {f : P × E → F},
      ContDiffOn ℝ ∞ f (V ×ˢ W) → ∀ r ∈ B, ContDiffOn ℝ ∞ (fun x => f (r, x)) W :=
    fun hf r hr => hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨hBV hr, hx⟩
  have hsm : ∀ {g : P × E → F}, ContDiffOn ℝ ∞ g (V ×ˢ W) → ∀ n, ContDiffOn ℝ ∞
      (fun x => s n • (g (q n, x) - g (p n, x) - fderiv ℝ g (p n, x) (q n - p n, 0))) W :=
    fun hg n => contDiffOn_const.smul (((hline hg _ (hq n)).sub (hline hg _ (hp n))).sub
      (hline (contDiffOn_fderiv_apply hVW hg _) _ (hp n)))
  have hbd : ∀ {g : P × E → F}, ContDiffOn ℝ ∞ g (V ×ˢ W) → IsLocBdd μ 2 W
      fun n x => s n • (g (q n, x) - g (p n, x) - fderiv ℝ g (p n, x) (q n - p n, 0)) :=
    fun hg => isLocBdd_of_bound (fun n => (hsm hg n).continuousOn) fun K hK hKW => by
      obtain ⟨C, hC0, hC⟩ := exists_norm_linearisation_le hV hW hg hB hBc hBV hK hKW
      refine ⟨C * M, fun n x hx => ?_⟩
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hC _ (hp n) _ (hq n) x hx) (abs_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hs n) hC0
  induction k generalizing g with
  | zero => exact ⟨hsm hg, hbd hg⟩
  | succ k ih =>
    refine ⟨⟨hsm hg, hbd hg⟩, fun i =>
      (ih (contDiffOn_fderiv_apply hVW hg (0, v i))).congr hW fun n x hx => ?_⟩
    have key : ∀ {f : P × E → F}, ContDiffOn ℝ ∞ f (V ×ˢ W) → ∀ r ∈ B,
        HasFDerivAt (fun y => f (r, y))
          ((fderiv ℝ f (r, x)).comp (ContinuousLinearMap.inr ℝ P E)) x := fun hf r hr =>
      ((hf.differentiableOn (by simp)).differentiableAt
        (hVW.mem_nhds ⟨hBV hr, hx⟩)).hasFDerivAt.comp x
        ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
    have h3 := (((key hg _ (hq n)).sub (key hg _ (hp n))).sub
      (key (contDiffOn_fderiv_apply hVW hg (q n - p n, 0)) _ (hp n))).const_smul (s n)
    refine Eq.trans ?_ (congrArg (fun A : E →L[ℝ] F => A (v i)) h3.fderiv).symm
    simp [fderiv_fderiv_apply_comm hVW hg (show (p n, x) ∈ V ×ˢ W from ⟨hBV (hp n), hx⟩)
      (q n - p n, 0) (0, v i)]

end DiracSystem
