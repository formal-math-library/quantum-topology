/-
Bounded solutions of the Cauchy-Riemann equation at a nondegenerate end of a cylinder.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopOperator
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CircleMeans
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.UniformLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Regularity

/-!
# Bounded solutions at a nondegenerate end

Let `A` be a loop of symmetric endomorphisms of the plane such that `i d/dt + A` has no kernel on
loops.  In a basis of eigenvectors the equation `∂ₛ f + i ∂ₜ f + A f = g` is one of functions of the
height, which have bounded solutions with a bound in the square mean over the circles.  Cauchy's
formula turns it into one in the supremum, and finite sums of modes converge to a solution.

## Main results

* `FarFloer.Taubes.exists_norm_le_of_loop_operator`: the supremum from square means.
* `FarFloer.Taubes.exists_bounded_solution_potential`: bounded solutions and their bound.
-/

open Filter Set Topology UniformSpace EmbeddedContact.Ends
open FarTopology.InstantonClosed.Cylinder
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarFloer.Taubes

variable {A : ℝ → ℂ →L[ℝ] ℂ} {f g : ℝ → ℝ → ℂ}

/-- The path of loops of a smooth function is differentiable. -/
theorem IsPeriodicField.hasDerivAt_loop (hf : IsPeriodicField f) (s : ℝ) :
    HasDerivAt hf.loop (hf.timeDerivative.loop s) s := by
  have h : ∀ {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f),
      IsPeriodicOn univ fun q : ℝ × ℝ => f q.1 q.2 := fun hf =>
    ⟨hf.smooth.contDiffOn, fun s t _ => hf.periodic s t⟩
  have e : ∀ {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) s,
      slice (fun q : ℝ × ℝ => f q.1 q.2) s = hf.loop s := fun hf s =>
    Subtype.ext (funext fun t => slice_apply (h hf) isOpen_univ (mem_univ s) t)
  have h1 := hasDerivAt_slice (h hf) isOpen_univ (mem_univ s)
  rw [funext (e hf), slice_congr (g := fun q : ℝ × ℝ => Taubes.timeDerivative f q.1 q.2) fun t =>
    (hf.hasDerivAt_fst s t).deriv.symm] at h1
  exact h1.congr_deriv (e hf.timeDerivative s)

/-- Sections of a smooth path of loops in the direction of a loop are smooth. -/
theorem IsPeriodicField.contDiff_inner_loop (hf : IsPeriodicField f) (e : loops) :
    ContDiff ℝ ∞ fun s => ⟪e, hf.loop s⟫ := by
  refine contDiff_infty.2 fun k => ?_
  have hd : ∀ {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) s,
      HasDerivAt (fun s => ⟪e, hf.loop s⟫) ⟪e, hf.timeDerivative.loop s⟫ s := fun hf s => by
    simpa using (hasDerivAt_const s e).inner ℝ (hf.hasDerivAt_loop s)
  induction k generalizing f with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hd hf s).continuousAt)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hd hf s).differentiableAt, by simp, ?_⟩
    rw [funext fun s => (hd hf s).deriv]
    exact ih hf.timeDerivative

/-- The image under the operator of an end. -/
theorem IsPeriodicField.cylinderOperator (hA : IsSymmetricLoop A) (hf : IsPeriodicField f) :
    IsPeriodicField (cylinderOperator (fun _ => A) f) :=
  ⟨hf.dbar.smooth.add ((hA.contDiff.comp contDiff_snd).clm_apply hf.smooth), fun s t => by
    have h := hf.dbar.periodic s t
    simp only [Taubes.cylinderOperator]
    rw [hA.periodic t, hf.periodic s t]
    exact congrArg (· + A t (f s t)) h⟩

/-- The equation as one of paths of loops. -/
theorem loop_timeDerivative (hA : IsSymmetricLoop A) (hf : IsPeriodicField f) (s : ℝ) :
    hf.timeDerivative.loop s =
      (hf.cylinderOperator hA).loop s + loopOperator hA (hf.loop s) := by
  refine Subtype.ext (funext fun t => ?_)
  change timeDerivative f s t = (timeDerivative f s t + Complex.I * deriv (f s) t + A t (f s t)) +
    (-Complex.I * deriv (f s) t - A t (f s t))
  ring

theorem loop_dbar (hA : IsSymmetricLoop A) (hf : IsPeriodicField f) (s : ℝ) :
    hf.dbar.loop s =
      (hf.cylinderOperator hA).loop s - loopProd hA.contDiff hA.periodic (hf.loop s) :=
  Subtype.ext (funext fun t => (add_sub_cancel_right (dbarField f s t) (A t (f s t))).symm)

/-- **The supremum from square means** of a smooth function and its image under the operator. -/
theorem exists_norm_le_of_loop_operator (hA : IsSymmetricLoop A) : ∃ K : ℝ, 0 < K ∧
    ∀ {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) {σ M : ℝ},
      (∀ s, |s - σ| ≤ 1 → ‖hf.loop s‖ ≤ M ∧ ‖(hf.cylinderOperator hA).loop s‖ ≤ M) →
        ∀ t, ‖f σ t‖ ≤ K * M := by
  obtain ⟨K, hK, h⟩ := exists_norm_le_of_loop
  obtain ⟨P, hP, hP'⟩ := exists_norm_loopProd_le hA.contDiff hA.periodic
  refine ⟨K * (1 + P), by positivity, fun {f} hf {σ M} hb t => ?_⟩
  rw [mul_assoc]
  refine h hf (fun s hs => ?_) t
  have h1 := (hb s hs).1
  have h2 := (norm_nonneg _).trans h1
  have h3 := mul_le_mul_of_nonneg_left h1 hP
  refine ⟨by nlinarith, ?_⟩
  rw [loop_dbar hA hf]
  refine (norm_sub_le _ _).trans ?_
  linarith [(hb s hs).2, hP' (hf.loop s)]

/-- On bounded parts of the cylinder the images of the loops under the powers of the operator are
bounded. -/
theorem exists_norm_loopOperator_le (hA : IsSymmetricLoop A) (hf : IsPeriodicField f) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s, |s| ≤ R → ‖loopOperator hA (hf.loop s)‖ ≤ C ∧
      ‖loopOperator hA (loopOperator hA (hf.loop s))‖ ≤ C := by
  have h : ∀ {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f), ∃ (g : ℝ → ℝ → ℂ) (hg : IsPeriodicField g),
      ∀ s, hg.loop s = loopOperator hA (hf.loop s) := fun {f} hf =>
    ⟨fun s t => -Complex.I * circleDerivative f s t - A t (f s t),
      ⟨(contDiff_const.mul hf.circleDerivative.smooth).sub
        ((hA.contDiff.comp contDiff_snd).clm_apply hf.smooth), fun s t => by
          rw [hf.circleDerivative.periodic s t, hA.periodic t, hf.periodic s t]⟩, fun s => rfl⟩
  obtain ⟨g, hg, hfg⟩ := h hf
  obtain ⟨k, hk, hgk⟩ := h hg
  obtain ⟨C, hC⟩ := hg.exists_bound R
  obtain ⟨C', hC'⟩ := hk.exists_bound R
  refine ⟨max 0 (max C C'), le_max_left _ _, fun s hs => ?_⟩
  rw [← hfg, ← hgk]
  constructor <;> refine norm_le_of_forall_le fun t => ?_
  · exact (hC s t hs).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC' s t hs).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### Modes -/

section Modes

variable {ι : Type} {b : HilbertBasis ι ℝ (Completion loops)} {e : ι → loops} {lam : ι → ℝ}
  (hA : IsSymmetricLoop A) (he : ∀ k, (e k : Completion loops) = b k)
  (hlam : ∀ k, loopOperator hA (e k) = lam k • e k)
include he hlam

/-- The operator multiplies the coefficients of a loop by the eigenvalues. -/
theorem inner_loopOperator (k : ι) (w : loops) :
    ⟪b k, (loopOperator hA w : loops)⟫ = lam k * ⟪b k, (w : Completion loops)⟫ := by
  rw [← he, Completion.inner_coe, Completion.inner_coe, ← isSymmetric_loopOperator hA, hlam,
    real_inner_smul_left]

/-- The part of a loop outside finitely many modes. -/
theorem norm_sub_sum_inner_le {F : Finset ι} {N : ℝ} (hN : 0 < N) (hF : ∀ k ∉ F, N ≤ |lam k|)
    (w : loops) : ‖w - ∑ k ∈ F, ⟪e k, w⟫ • e k‖ ≤ ‖loopOperator hA w‖ / N := by
  classical
  have e1 : ((w - ∑ k ∈ F, ⟪e k, w⟫ • e k : loops) : Completion loops) =
      (w : Completion loops) - cut b F w := by
    rw [Completion.coe_sub, cut_apply]
    congr 1
    have h := map_sum (Completion.toComplₗᵢ (𝕜 := ℝ) (E := loops)) (fun k => ⟪e k, w⟫ • e k) F
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smul, ← he, Completion.inner_coe]
    rfl
  rw [← Completion.norm_coe, e1]
  refine norm_le_of_sum_sq_le (b := b) (by positivity) fun G => ?_
  have h := sum_inner_sq_le (b := b) G (loopOperator hA w : Completion loops)
  rw [Completion.norm_coe] at h
  rw [div_pow, le_div_iff₀ (by positivity), Finset.sum_mul]
  refine (Finset.sum_le_sum fun k _ => ?_).trans h
  rw [inner_sub_right, inner_cut, inner_loopOperator hA he hlam, ← mul_pow]
  split_ifs with hk
  · rw [sub_self, zero_mul, zero_pow two_ne_zero]
    positivity
  · rw [sub_zero, ← sq_abs, ← sq_abs (lam k * _), abs_mul, abs_mul, abs_of_pos hN, mul_comm]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hF k hk) (abs_nonneg _)) 2

/-- The equation in the coefficients. -/
theorem IsPeriodicField.isSolution (hf : IsPeriodicField f) :
    IsSolution b (fun k => -lam k) (fun s => ((hf.cylinderOperator hA).loop s : loops))
      fun s => (hf.loop s : Completion loops) := fun k s => by
  have h1 := (hasDerivAt_const s (e k)).inner ℝ (hf.hasDerivAt_loop s)
  simp only [inner_zero_left, add_zero] at h1
  simp only [← he, Completion.inner_coe]
  refine h1.congr_deriv ?_
  have h2 := inner_loopOperator hA he hlam k (hf.loop s)
  rw [← he, Completion.inner_coe, Completion.inner_coe] at h2
  rw [loop_timeDerivative hA hf, inner_add_right, h2]
  ring

variable {μ : ℝ} (hμ : 0 < μ) (hgap : ∀ k, μ ≤ |lam k|)
  (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
include hμ hgap hfin

/-- A bounded path of loops as a bounded path in the completion. -/
private def IsPeriodicField.path (hf : IsPeriodicField f) {B : ℝ} (hB : ∀ s, ‖hf.loop s‖ ≤ B) :
    ℝ →ᵇ Completion loops :=
  .ofNormedAddCommGroup (fun s => (hf.loop s : Completion loops))
    ((Completion.continuous_coe loops).comp
      (continuous_iff_continuousAt.2 fun s => (hf.hasDerivAt_loop s).continuousAt)) B
    fun s => (Completion.norm_coe _).trans_le (hB s)

/-- Bounded solutions are bounded by the right hand side in the square mean. -/
theorem IsPeriodicField.norm_loop_le (hf : IsPeriodicField f) {B c : ℝ}
    (hB : ∀ s, ‖hf.loop s‖ ≤ B) (hc : ∀ s, ‖(hf.cylinderOperator hA).loop s‖ ≤ c) (s : ℝ) :
    ‖hf.loop s‖ ≤ 2 * c / μ := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have hgap' : ∀ k, μ ≤ |-lam k| := fun k => (hgap k).trans_eq (abs_neg _).symm
  obtain ⟨v, hv, hn⟩ := exists_isSolution (b := b) hμ hgap' (fun N => by simpa using hfin N)
    ((hf.cylinderOperator hA).path hc)
  have h1 : hf.path hB = v := IsSolution.ext hμ hgap' (hf.isSolution hA he hlam) hv
  rw [← Completion.norm_coe]
  refine ((hf.path hB).norm_coe_le_norm s).trans ?_
  rw [h1]
  refine hn.trans ?_
  gcongr
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hc0 _

/-- The finite sums of modes that approach a bounded solution. -/
theorem IsPeriodicField.exists_approx (hg : IsPeriodicField g) {B : ℝ}
    (hB : ∀ s, ‖hg.loop s‖ ≤ B) : ∃ (φ : ℕ → ℝ → ℝ → ℂ) (hφ : ∀ n, IsPeriodicField (φ n)) (C : ℝ),
      0 ≤ C ∧ (∀ n s, ‖(hφ n).loop s‖ ≤ C) ∧
      (∀ n m s, ‖(hφ n).loop s - (hφ m).loop s‖ ≤ C * (1 / (n + 1) + 1 / (m + 1))) ∧
      (∀ n s, ‖((hφ n).cylinderOperator hA).loop s‖ ≤ C) ∧
      ∀ n s, ‖hg.loop s - ((hφ n).cylinderOperator hA).loop s‖ ≤
          ‖loopOperator hA (hg.loop s)‖ / (n + 1) ∧
        ‖loopOperator hA (hg.loop s - ((hφ n).cylinderOperator hA).loop s)‖ ≤
          ‖loopOperator hA (loopOperator hA (hg.loop s))‖ / (n + 1) := by
  classical
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hgap' : ∀ k, μ ≤ |-lam k| := fun k => (hgap k).trans_eq (abs_neg _).symm
  have hfin' : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |-lam k| := fun N => by simpa using hfin N
  obtain ⟨v, hv, hn⟩ := exists_isSolution (b := b) hμ hgap' hfin' (hg.path hB)
  choose F hF using fun n : ℕ => hfin' (n + 1)
  set u : ι → ℝ → ℝ := fun k s => ⟪b k, v s⟫
  have hud : ∀ k s, HasDerivAt (u k) (⟪e k, hg.loop s⟫ + lam k * u k s) s := fun k s => by
    refine (hv k s).congr_deriv ?_
    have h1 : ⟪b k, hg.path hB s⟫ = ⟪e k, hg.loop s⟫ := by
      rw [← he]
      exact Completion.inner_coe _ _
    rw [h1]
    ring
  have hus : ∀ k, ContDiff ℝ ∞ (u k) := fun k => by
    refine contDiff_infty.2 fun n => ?_
    induction n with
    | zero =>
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hud k s).continuousAt)
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun s => (hud k s).differentiableAt, by simp, ?_⟩
      rw [funext fun s => (hud k s).deriv]
      exact (contDiff_infty.1 (hg.contDiff_inner_loop (e k)) n).add (contDiff_const.mul ih)
  set φ : ℕ → ℝ → ℝ → ℂ := fun n s t => ∑ k ∈ F n, u k s • (e k : ℝ → ℂ) t
  have hφ : ∀ n, IsPeriodicField (φ n) := fun n =>
    ⟨ContDiff.sum fun k _ => ((hus k).comp contDiff_fst).smul ((contDiff_loop (e k)).comp
      contDiff_snd), fun s t => by simp only [φ, periodic_loop (e _) t]⟩
  have hloop : ∀ n s, (hφ n).loop s = ∑ k ∈ F n, u k s • e k := fun n s =>
    Subtype.ext (funext fun t => by
      rw [Submodule.coe_sum, Finset.sum_apply]
      rfl)
  have hop : ∀ n s, ((hφ n).cylinderOperator hA).loop s = ∑ k ∈ F n, ⟪e k, hg.loop s⟫ • e k :=
    fun n s => by
    have h1 : HasDerivAt (hφ n).loop
        (∑ k ∈ F n, (⟪e k, hg.loop s⟫ + lam k * u k s) • e k) s := by
      rw [funext (hloop n)]
      exact HasDerivAt.fun_sum fun k _ => (hud k s).smul_const (e k)
    have h2 := loop_timeDerivative hA (hφ n) s
    rw [((hφ n).hasDerivAt_loop s).unique h1, hloop, map_sum] at h2
    rw [← sub_eq_iff_eq_add.2 h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hlam, smul_smul, ← sub_smul]
    congr 1
    ring
  have hcoe : ∀ (K : Finset ι) (c : ι → ℝ), ((∑ k ∈ K, c k • e k : loops) : Completion loops) =
      ∑ k ∈ K, c k • b k := fun K c => by
    refine (map_sum (Completion.toComplₗᵢ (𝕜 := ℝ) (E := loops)) (fun k => c k • e k) K).trans
      (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smul, ← he]
    rfl
  have hcut : ∀ (K : Finset ι) (x : Completion loops), ‖cut b K x‖ ≤ ‖x‖ := fun K x => by
    refine norm_le_of_sum_sq_le (b := b) (norm_nonneg _) fun G =>
      (Finset.sum_le_sum fun k _ => ?_).trans (sum_inner_sq_le (b := b) G x)
    rw [inner_cut]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]
      exact sq_nonneg _
  have hφv : ∀ n s, ((hφ n).loop s : Completion loops) = cut b (F n) (v s) := fun n s => by
    rw [hloop, hcoe, cut_apply]
  have hφg : ∀ n s, (((hφ n).cylinderOperator hA).loop s : Completion loops) =
      cut b (F n) (hg.loop s : Completion loops) := fun n s => by
    rw [hop, hcoe, cut_apply]
    simp only [← he, Completion.inner_coe]
  have hhigh : ∀ n s, ‖v s - cut b (F n) (v s)‖ ≤ 2 * B / (n + 1) := fun n s =>
    hv.norm_sub_cut_le (F n) (by positivity) (hF n) (hg.path hB).continuous
      (hg.path hB).norm_coe_le_norm (fun t => (norm_sub_cut_le_norm (b := b) (F n) _).trans
        ((Completion.norm_coe _).trans_le (hB t))) v.norm_coe_le_norm s
  refine ⟨φ, hφ, ‖v‖ + 2 * B, by positivity, fun n s => ?_, fun n m s => ?_, fun n s => ?_,
    fun n s => ?_⟩
  · rw [← Completion.norm_coe, hφv]
    exact (hcut _ _).trans ((v.norm_coe_le_norm s).trans (le_add_of_nonneg_right (by positivity)))
  · rw [← Completion.norm_coe, Completion.coe_sub, hφv, hφv,
      ← sub_sub_sub_cancel_left _ _ (v s)]
    refine (norm_sub_le _ _).trans ((add_le_add (hhigh m s) (hhigh n s)).trans ?_)
    rw [div_eq_mul_one_div, div_eq_mul_one_div (2 * B), ← mul_add, add_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg v)) (by positivity)
  · rw [← Completion.norm_coe, hφg]
    refine (hcut _ _).trans ((Completion.norm_coe _).trans_le ((hB s).trans ?_))
    linarith [norm_nonneg v]
  · have hF' : ∀ k ∉ F n, (n : ℝ) + 1 ≤ |lam k| := fun k hk => (hF n k hk).trans_eq (abs_neg _)
    have h1 : loopOperator hA (∑ k ∈ F n, ⟪e k, hg.loop s⟫ • e k) =
        ∑ k ∈ F n, ⟪e k, loopOperator hA (hg.loop s)⟫ • e k := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hlam, smul_smul, ← isSymmetric_loopOperator hA, hlam, real_inner_smul_left,
        mul_comm]
    rw [hop, map_sub, h1]
    exact ⟨norm_sub_sum_inner_le hA he hlam (by positivity) hF' _,
      norm_sub_sum_inner_le hA he hlam (by positivity) hF' _⟩

end Modes

/-- A difference of smooth functions, and its image under the operator. -/
theorem loop_cylinderOperator_sub (hA : IsSymmetricLoop A) (hf : IsPeriodicField f)
    (hg : IsPeriodicField g) : ∃ h : IsPeriodicField fun s t => f s t - g s t, ∀ s,
      h.loop s = hf.loop s - hg.loop s ∧ (h.cylinderOperator hA).loop s =
        (hf.cylinderOperator hA).loop s - (hg.cylinderOperator hA).loop s := by
  refine ⟨⟨hf.smooth.sub hg.smooth, fun s t => by rw [hf.periodic s t, hg.periodic s t]⟩,
    fun s => ⟨rfl, Subtype.ext (funext fun t => ?_)⟩⟩
  have h1 : deriv (fun s' => f s' t - g s' t) s = timeDerivative f s t - timeDerivative g s t :=
    ((hf.hasDerivAt_fst s t).differentiableAt.hasDerivAt.sub
      (hg.hasDerivAt_fst s t).differentiableAt.hasDerivAt).deriv
  have h2 : deriv (fun t => f s t - g s t) t = circleDerivative f s t - circleDerivative g s t :=
    ((hf.hasDerivAt_snd s t).differentiableAt.hasDerivAt.sub
      (hg.hasDerivAt_snd s t).differentiableAt.hasDerivAt).deriv
  change deriv (fun s' => f s' t - g s' t) s + Complex.I * deriv (fun t => f s t - g s t) t +
      A t (f s t - g s t) =
    (timeDerivative f s t + Complex.I * circleDerivative f s t + A t (f s t)) -
      (timeDerivative g s t + Complex.I * circleDerivative g s t + A t (g s t))
  rw [h1, h2, map_sub]
  ring

/-- **Bounded solutions** at a nondegenerate end: the operator has a bounded inverse in the
supremum. -/
theorem exists_bounded_solution_potential (hA : ContDiff ℝ ∞ A) (hp : Function.Periodic A 1)
    (hs : ∀ t v w, ⟪A t v, w⟫ = ⟪v, A t w⟫) (hn : IsNondegeneratePotential A) :
    ∃ C : ℝ, (∀ f, IsPeriodicField f → (∃ B : ℝ, ∀ s t, ‖f s t‖ ≤ B) → ∀ c : ℝ,
        (∀ s t, ‖cylinderOperator (fun _ => A) f s t‖ ≤ c) → ∀ s t, ‖f s t‖ ≤ C * c) ∧
      ∀ g, IsPeriodicField g → (∃ B : ℝ, ∀ s t, ‖g s t‖ ≤ B) →
        ∃ f, IsPeriodicField f ∧ (∃ B : ℝ, ∀ s t, ‖f s t‖ ≤ B) ∧
          cylinderOperator (fun _ => A) f = g := by
  have hL : IsSymmetricLoop A := ⟨hA, hp, hs⟩
  obtain ⟨ι, b, e, lam, he, hlam, hfin⟩ := exists_eigenBasis (regularOperator_loopOperator hL)
  have h0 : ∀ k, lam k ≠ 0 := fun k hk => by
    have h1 : (e k : ℝ → ℂ) = 0 := hn _ (differentiable_loop _) (periodic_loop _) fun t => by
      have h2 := congrFun (congrArg Subtype.val (hlam k)) t
      rw [hk, zero_smul, loopOperator_apply] at h2
      have h3 : -Complex.I * deriv (e k : ℝ → ℂ) t - A t ((e k : ℝ → ℂ) t) = 0 := h2
      linear_combination -h3
    refine b.orthonormal.ne_zero k ?_
    rw [← he, show e k = 0 from Subtype.ext h1]
    exact Completion.coe_zero
  obtain ⟨μ, hμ, hgap⟩ := exists_gap h0 hfin
  obtain ⟨K, hK, hK'⟩ := exists_norm_le_of_loop_operator hL
  refine ⟨K * (1 + 2 / μ), fun f hf ⟨B, hB⟩ c hc s t => ?_, fun g hg ⟨B, hB⟩ => ?_⟩
  · have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 0)
    have hc' : ∀ s, ‖(hf.cylinderOperator hL).loop s‖ ≤ c := fun s => norm_le_of_forall_le (hc s)
    rw [mul_assoc]
    have h1 : (1 + 2 / μ) * c = c + 2 * c / μ := by ring
    have h2 : 0 ≤ 2 * c / μ := by positivity
    refine hK' hf (fun r _ => ⟨(hf.norm_loop_le hL he hlam hμ hgap hfin
      (fun s => norm_le_of_forall_le (hB s)) hc' r).trans ?_, (hc' r).trans ?_⟩) t <;> linarith
  obtain ⟨φ, hφ, C, hC, hφC, hφs, hφL, hφg⟩ :=
    hg.exists_approx hL he hlam hμ hgap hfin fun s => norm_le_of_forall_le (hB s)
  obtain ⟨Q, hQ, hQ'⟩ := exists_norm_loopProd_le hA hp
  -- uniform convergence on bounded parts
  have hcauchy : ∀ R, ∃ D : ℝ, 0 ≤ D ∧ ∀ (n m : ℕ) s t, |s| ≤ R →
      ‖φ n s t - φ m s t‖ ≤ D * (1 / (n + 1) + 1 / (m + 1)) := fun R => by
    obtain ⟨P, hP, hP'⟩ := exists_norm_loopOperator_le hL hg (R + 1)
    refine ⟨K * (C + P), by positivity, fun n m s t hs => ?_⟩
    obtain ⟨h, hh⟩ := loop_cylinderOperator_sub hL (hφ n) (hφ m)
    rw [mul_assoc]
    refine hK' h (fun r hr => ?_) t
    have hr' : |r| ≤ R + 1 := by linarith [abs_sub_abs_le_abs_sub r s]
    have hx : (0 : ℝ) ≤ 1 / (n + 1) + 1 / (m + 1) := by positivity
    rw [(hh r).1, (hh r).2, add_mul]
    refine ⟨(hφs n m r).trans (le_add_of_nonneg_right (mul_nonneg hP hx)), ?_⟩
    rw [← sub_sub_sub_cancel_left _ _ (hg.loop r)]
    refine ((norm_sub_le _ _).trans (add_le_add (hφg m r).1 (hφg n r).1)).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hC hx))
    rw [mul_add, mul_one_div, mul_one_div, add_comm]
    gcongr
    exacts [(hP' r hr').1, (hP' r hr').1]
  have hone : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ s t, ∃ y, Tendsto (fun n => φ n s t) atTop (𝓝 y) := fun s t => by
    obtain ⟨D, hD, hD'⟩ := hcauchy |s|
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0
      (fun n : ℕ => D * (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1))) (fun n m N hn hm => ?_)
      (by simpa using (hone.add hone).const_mul D))
    rw [dist_eq_norm]
    refine (hD' n m s t le_rfl).trans ?_
    gcongr
  choose f hf using hlim
  have hunif : ∀ R, ∃ D : ℝ, ∀ (n : ℕ) s t, |s| ≤ R → ‖φ n s t - f s t‖ ≤ D * (1 / (n + 1)) :=
    fun R => by
    obtain ⟨D, hD, hD'⟩ := hcauchy R
    refine ⟨D, fun n s t hs => le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hf s t)).norm
      ?_ fun m => hD' n m s t hs⟩
    simpa using (hone.const_add (1 / ((n : ℝ) + 1))).const_mul D
  have hoper : ∀ R, ∃ D : ℝ, ∀ (n : ℕ) s t, |s| ≤ R →
      ‖cylinderOperator (fun _ => A) (φ n) s t - g s t‖ ≤ D * (1 / (n + 1)) := fun R => by
    obtain ⟨P, hP, hP'⟩ := exists_norm_loopOperator_le hL hg R
    refine ⟨2 * P + 2 * (P + Q * P), fun n s t hs => ?_⟩
    set y := hg.loop s - ((hφ n).cylinderOperator hL).loop s with hy
    have h1 : ‖(y : ℝ → ℂ) t‖ ≤ 2 * ‖y‖ + 2 * ‖loopDeriv y‖ := norm_apply_le y t
    have h2 : ‖y‖ ≤ P * (1 / (n + 1)) := (hφg n s).1.trans (by
      rw [mul_one_div]
      gcongr
      exact (hP' s hs).1)
    have h3 : ‖loopOperator hL y‖ ≤ P * (1 / (n + 1)) := (hφg n s).2.trans (by
      rw [mul_one_div]
      gcongr
      exact (hP' s hs).2)
    have h4 := norm_loopDeriv_le hL hQ' y
    have h5 := mul_le_mul_of_nonneg_left h2 hQ
    have h6 : cylinderOperator (fun _ => A) (φ n) s t - g s t = -(y : ℝ → ℂ) t :=
      (neg_sub (g s t) _).symm
    rw [h6, norm_neg]
    linarith
  have huniform : ∀ {F : ℕ → ℝ → ℝ → ℂ} {k : ℝ → ℝ → ℂ} {R D : ℝ},
      (∀ (n : ℕ) s t, |s| ≤ R → ‖F n s t - k s t‖ ≤ D * (1 / (n + 1))) →
        TendstoUniformlyOn (fun n (q : ℝ × ℝ) => F n q.1 q.2) (fun q => k q.1 q.2) atTop
          (Ioo (-R) R ×ˢ univ) := fun {F k R D} h => by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have h1 : Tendsto (fun n : ℕ => D * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hone.const_mul D
    filter_upwards [h1.eventually_lt_const hε] with n hn q hq
    rw [dist_comm, dist_eq_norm]
    exact (h n q.1 q.2 (abs_lt.2 hq.1).le).trans_lt hn
  have hloc : ∀ R, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) (Ioo (-R) R ×ˢ univ) ∧
      ∀ q ∈ Ioo (-R) R ×ˢ (univ : Set ℝ), cylinderOperator (fun _ => A) f q.1 q.2 = g q.1 q.2 :=
    fun R => by
    obtain ⟨D, hD⟩ := hunif R
    obtain ⟨D', hD'⟩ := hoper R
    exact contDiffOn_of_tendstoUniformlyOn (isOpen_Ioo.prod isOpen_univ)
      (hA.comp contDiff_snd).contDiffOn (fun n => (hφ n).smooth.contDiffOn) (huniform hD)
      (huniform hD') hg.smooth.contDiffOn
  have hmem : ∀ q : ℝ × ℝ, q ∈ Ioo (-(|q.1| + 1)) (|q.1| + 1) ×ˢ (univ : Set ℝ) := fun q =>
    ⟨abs_lt.1 (lt_add_one _), mem_univ _⟩
  refine ⟨f, ⟨contDiff_iff_contDiffAt.2 fun q => (hloc _).1.contDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hmem q)), fun s t => ?_⟩, ⟨K * (C + C), fun s t => ?_⟩,
    funext fun s => funext fun t => (hloc _).2 (s, t) (hmem (s, t))⟩
  · exact tendsto_nhds_unique (hf s (t + 1)) ((hf s t).congr fun n => ((hφ n).periodic s t).symm)
  · refine le_of_tendsto' (hf s t).norm fun n => hK' (hφ n) (fun r _ => ⟨(hφC n r).trans ?_,
      (hφL n r).trans ?_⟩) t <;> linarith

end FarFloer.Taubes
