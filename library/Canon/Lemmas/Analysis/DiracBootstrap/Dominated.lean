/-
Solutions of a system of Dirac type on a vector space that are dominated by a function.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Compactness
import Canon.Lemmas.Analysis.DiracBootstrap.Interior
import Canon.Lemmas.Analysis.DominatedPath

/-!
# Dominated solutions of systems of Dirac type

A system of Dirac type on a vector space with constant coefficients and a term without derivatives
bounds the derivatives of its solutions at a point by their square mean on a ball and by the
derivatives of the right hand sides there. So a family of solutions is dominated by a function that
changes by a bounded factor on balls if the right hand sides and the square means are.

## Main result

* `DiracSystem.isDominated_of_applySystem`
-/

open MeasureTheory Set Metric DominatedFamily
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DiracSystem

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F F' : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']
  {α : Type*} {ι : Type*} {v : ι → E} {U : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Families with bounded derivatives have derivatives along a vector with bounded derivatives. -/
theorem exists_norm_iteratedFDeriv_fderiv_le {f : α → E → F} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (h : ∀ k : ℕ, ∃ C, ∀ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C) (w : E) (k : ℕ) :
    ∃ C, ∀ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (fun x => fderiv ℝ (f n) x w) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h (k + 1)
  set L := ContinuousLinearMap.apply ℝ F w
  refine ⟨‖L‖ * C, fun n x hx => ?_⟩
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (f n)) := (hf n).fderiv_right (by simp)
  refine (L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ (f n)) h1.contDiffAt
    (by exact_mod_cast le_top)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  rw [norm_iteratedFDeriv_fderiv]
  exact hC n x hx

omit [FiniteDimensional ℝ E] in
/-- Families with bounded derivatives are bounded in every local Sobolev norm. -/
theorem isBddSobolev_of_forall_le {f : α → E → F} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (h : ∀ k : ℕ, ∃ C, ∀ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C) (k : ℕ) :
    IsBddSobolev μ v U k f := by
  induction k generalizing f with
  | zero =>
    exact ⟨fun n => (hf n).contDiffOn, isLocBdd_of_bound (fun n => (hf n).continuous.continuousOn)
      fun K _ hKU => (h 0).imp fun C hC n x hx => by simpa using hC n x (hKU hx)⟩
  | succ k ih =>
    exact ⟨⟨fun n => (hf n).contDiffOn, (ih hf h).isLocBdd⟩, fun i =>
      ih (fun n => contDiff_fderiv_apply (hf n) (v i))
        (exists_norm_iteratedFDeriv_fderiv_le hf h (v i))⟩

omit [FiniteDimensional ℝ E] in
/-- Bounded families of coefficients keep local boundedness. -/
theorem IsLocBdd.clm_apply_bounded {p : ℕ} {u : α → E → F} (hu : IsLocBdd μ p U u)
    {a : α → E → F →L[ℝ] F'} (ha : ∀ n, ContDiff ℝ ∞ (a n))
    (h : ∃ C, ∀ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ 0 (a n) x‖ ≤ C) :
    IsLocBdd μ p U fun n x => a n x (u n x) :=
  hu.of_norm_le (fun n => (ha n).continuous.continuousOn.clm_apply (hu.1 n))
    fun _ _ hKU => h.imp fun _ hC n x hx => ((a n x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by simpa using hC n x (hKU hx)) (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
/-- Coefficients with bounded derivatives keep families that are bounded in a local Sobolev norm. -/
theorem IsBddSobolev.clm_apply_bounded (hU : IsOpen U) {k : ℕ} {u : α → E → F}
    (hu : IsBddSobolev μ v U k u) {a : α → E → F →L[ℝ] F'} (ha : ∀ n, ContDiff ℝ ∞ (a n))
    (h : ∀ k : ℕ, ∃ C, ∀ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (a n) x‖ ≤ C) :
    IsBddSobolev μ v U k fun n x => a n x (u n x) := by
  induction k generalizing u a with
  | zero => exact ⟨fun n => (ha n).contDiffOn.clm_apply (hu.1 n), hu.2.clm_apply_bounded ha (h 0)⟩
  | succ k ih =>
    refine ⟨⟨fun n => (ha n).contDiffOn.clm_apply (hu.1.1 n), hu.1.2.clm_apply_bounded ha (h 0)⟩,
      fun i => ?_⟩
    exact ((ih hu.of_succ (a := fun n x => fderiv ℝ (a n) x (v i)) (fun n =>
      contDiff_fderiv_apply (ha n) (v i)) (exists_norm_iteratedFDeriv_fderiv_le ha h (v i))).add hU
        (ih (hu.2 i) ha h)).congr hU fun n x hx =>
          (fderiv_clm_apply_on hU (ha n).contDiffOn (hu.1.1 n) hx (v i)).symm

/-- **Solutions of a system of Dirac type** with bounded coefficients are dominated by a function if
their square means on balls of one radius are. -/
theorem isDominated_of_applySystem {κ : Type*} [Fintype κ] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (bas : Module.Basis κ ℝ E)
    {a : κ → H →L[ℝ] H} {g : κ → κ → ℝ}
    (hD : IsDiracSystemOn bas (fun i _ => a i) (fun i j _ => g i j) (ball 0 2))
    {b : E → ℝ} (hb0 : ∀ x, 0 < b x) {K : ℝ} (hbK : ∀ x, ∀ y ∈ ball (0 : E) 2, b (x + y) ≤ K * b x)
    {A : E → H →L[ℝ] H} (hA : IsDominated (fun _ => 1) fun _ : Unit => A) {x f : α → E → H}
    (hf : IsDominated b f) (hx : ∀ n, ContDiff ℝ ∞ (x n))
    (heq : ∀ n y, applySystem bas (fun i _ => a i) (x n) y = A y (x n y) + f n y) {C : ℝ}
    (hL : ∀ n y, ∫ w in ball y 2, ‖x n w‖ ^ 2 ∂μ ≤ C * b y ^ 2) : IsDominated b x := by
  have hU : IsOpen (ball (0 : E) 2) := isOpen_ball
  set u : α × E → E → H := fun n w => (b n.2)⁻¹ • x n.1 (n.2 + w)
  have hu : ∀ n, ContDiff ℝ ∞ (u n) := fun n =>
    contDiff_const.smul ((hx n.1).comp (contDiff_const.add contDiff_id))
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((hb0 _).le.trans (hbK 0 0 (mem_ball_self two_pos))) (hb0 0)
  have hit : ∀ (k : ℕ) {h : α → E → H} (_ : ∀ n, ContDiff ℝ ∞ (h n)) (n : α × E) (w : E),
      ‖iteratedFDeriv ℝ k (fun w => (b n.2)⁻¹ • h n.1 (n.2 + w)) w‖ =
        (b n.2)⁻¹ * ‖iteratedFDeriv ℝ k (h n.1) (n.2 + w)‖ := fun k h hh n w => by
    have h1 : ContDiff ℝ ∞ fun w => h n.1 (n.2 + w) :=
      (hh n.1).comp (contDiff_const.add contDiff_id)
    rw [iteratedFDeriv_const_smul_apply' (h1.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, norm_inv, Real.norm_of_nonneg (hb0 _).le, iteratedFDeriv_comp_add_left]
  have h0 : ∀ k, IsBddSobolev μ bas (ball 0 2) k fun (n : α × E) w =>
      (b n.2)⁻¹ • f n.1 (n.2 + w) := isBddSobolev_of_forall_le (fun n =>
    contDiff_const.smul ((hf.1 n.1).comp (contDiff_const.add contDiff_id))) fun k => by
      obtain ⟨C, hC⟩ := hf.2 k
      refine ⟨|C| * K, fun n w hw => ?_⟩
      rw [hit k hf.1, inv_mul_le_iff₀ (hb0 _)]
      refine (hC n.1 _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (hb0 _).le).trans ?_)
      rw [mul_comm (b n.2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbK _ w hw) (abs_nonneg C)
  have h1 : ∀ k, IsBddSobolev μ bas (ball 0 2) k u := fun k => by
    induction k with
    | zero =>
      refine ⟨fun n => (hu n).contDiffOn, fun n => (hu n).continuous.continuousOn, fun S _ hSU =>
        ⟨C, fun n => ?_⟩⟩
      have h1 : IntegrableOn (fun w => ‖u n w‖ ^ 2) (ball 0 2) μ :=
        ((hu n).continuous.norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : E) 2) |>.mono_set ball_subset_closedBall
      refine (setIntegral_mono_set h1 (ae_of_all _ fun w => by positivity)
        hSU.eventuallyLE).trans ?_
      have h2 := (measurePreserving_add_left μ n.2).setIntegral_preimage_emb
        (measurableEmbedding_addLeft n.2) (fun w => ‖x n.1 w‖ ^ 2) (ball n.2 2)
      rw [preimage_add_ball, sub_self] at h2
      simp only [u, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (hb0 _).le]
      rw [integral_const_mul, h2, inv_pow, inv_mul_le_iff₀ (by positivity [hb0 n.2]), mul_comm]
      exact hL n.1 n.2
    | succ k ih =>
      refine hD.isBddSobolev_succ ih ?_
      refine ((ih.clm_apply_bounded hU (a := fun n w => A (n.2 + w)) (fun n => (hA.1 ()).comp
        (contDiff_const.add contDiff_id)) fun k => (hA.2 k).imp fun C hC n w _ => ?_).add hU
          (h0 k)).congr hU fun n w _ => ?_
      · rw [iteratedFDeriv_comp_add_left]
        exact (hC () _).trans_eq (mul_one C)
      · have h2 : fderiv ℝ (u n) w = (b n.2)⁻¹ • fderiv ℝ (x n.1) (n.2 + w) := by
          rw [← fderiv_comp_add_left]
          exact fderiv_fun_const_smul (((hx n.1).comp
            (contDiff_const.add contDiff_id)).differentiable (by simp) w) _
        have h3 := heq n.1 (n.2 + w)
        simp only [applySystem] at h3
        simp only [applySystem, h2, smul_apply, map_smul, ← Finset.smul_sum, h3, smul_add, u]
  refine ⟨hx, fun k => ?_⟩
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le hU h1 (isCompact_singleton (x := (0 : E)))
    (singleton_subset_iff.2 (mem_ball_self two_pos)) k
  refine ⟨C, fun n y => ?_⟩
  have h2 := hC (n, y) 0 rfl
  rwa [hit k hx, inv_mul_le_iff₀ (hb0 _), mul_comm, add_zero] at h2

end DiracSystem
