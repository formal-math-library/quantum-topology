import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FibreCalculus
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Map
import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.CobordismLow.Structured.Proofs.Generic.Move
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Changing the last time by a function of the point

Adding a function of the point to the last time need not be injective.  When the point has a spare
coordinate, which vanishes, the last time is first copied into it; the function read from the
copy then does not depend on the last time, and adding it is injective.

## Main results

* `CobordismProgram.Maxima.exists_copyMove`: both steps as one move with a ramp.
-/

open Set Filter Canon Canon.Bordism
open CobordismLow.Generic (Move)
open CobordismGeneral.FramedFunctions (Coords)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Maxima

variable {N : ℕ}

/-- The coordinates with the last one put in place of the last time. -/
def pasteTime (N : ℕ) : Coords 2 (N + 1) →L[ℝ] Coords 2 (N + 1) :=
  let last : Coords 2 (N + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (Fin.last N)).comp (ContinuousLinearMap.fst ℝ _ _)
  let time : Coords 2 (N + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)
  ContinuousLinearMap.id ℝ _ + ContinuousLinearMap.prod
    (-(ContinuousLinearMap.single ℝ (fun _ ↦ ℝ) (Fin.last N)).comp last)
    ((ContinuousLinearMap.single ℝ (fun _ ↦ ℝ) 1).comp (last - time))

/-- The coordinates of a pasted point. -/
theorem pasteTime_apply (q : Coords 2 (N + 1)) :
    pasteTime N q = (q.1 - Pi.single (Fin.last N) (q.1 (Fin.last N)),
      q.2 + Pi.single 1 (q.1 (Fin.last N) - q.2 1)) := by
  simp [pasteTime, Prod.ext_iff, sub_eq_add_neg, Pi.single_add, Pi.single_neg]

variable {P : Type} [TopologicalSpace P]

/-- **The move with a ramp.** A function of compact support is added to the last time of the
points with vanishing spare coordinate and bounded last time by a move, which does nothing at
the value zero of the ramp. -/
theorem exists_copyMove {h : Coords 2 (N + 1) × P → ℝ} (hh : IsSmoothAlongFibres h univ)
    (hc : IsCompact (tsupport h)) (R : ℝ) :
    ∃ (F : Move 2 (N + 1) (P × ℝ)) (θ : ℝ → ℝ), (∀ ρ, θ ρ ∈ Icc (0 : ℝ) 1) ∧ θ 1 = 1 ∧
      (∀ q s, F.change (q, (s, 0)) = 0) ∧
      ∀ q s ρ, q.1 (Fin.last N) = 0 → |q.2 1| ≤ R →
        (F.change (q, (s, ρ))).2 = Pi.single 1 (θ ρ * h (q, s)) := by
  let u : ℝ → ℝ := fun ρ ↦ min 1 (max 0 (2 * ρ))
  let θ : ℝ → ℝ := fun ρ ↦ min 1 (max 0 (2 * ρ - 1))
  have hu : ∀ ρ, u ρ ∈ Icc (0 : ℝ) 1 := fun ρ ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hθ : ∀ ρ, θ ρ ∈ Icc (0 : ℝ) 1 := fun ρ ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let b : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let w : ℝ → ℝ := fun t ↦ t * b t
  have hw : ContDiff ℝ ∞ w := contDiff_id.mul b.contDiff
  have hwR : ∀ t, |t| ≤ R → w t = t := fun t ht ↦ by
    simp [w, b.one_of_mem_closedBall
      (show t ∈ Metric.closedBall 0 (|R| + 1) by simp; linarith [le_abs_self R])]
  obtain ⟨Cw, hCw⟩ := hw.continuous.bounded_above_of_compact_support
    (b.hasCompactSupport.mul_left (f := id))
  obtain ⟨Ch, hCh⟩ := (continuousOn_univ.1 hh.continuousOn).bounded_above_of_compact_support hc
  let ev : Coords 2 (N + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)
  let A := ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) ↦ ℝ) (Fin.last N)
  let B := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1
  let f : Coords 2 (N + 1) × (P × ℝ) → ℝ := fun q ↦ u q.2.2 * w (ev q.1)
  let M : Coords 2 (N + 1) × (P × ℝ) → Coords 2 (N + 1) := fun q ↦
    pasteTime N (q.1 + (A (f q), 0))
  let g : Coords 2 (N + 1) × (P × ℝ) → ℝ := fun q ↦ θ q.2.2 * h (M q, q.2.1)
  let change : Coords 2 (N + 1) × (P × ℝ) → Coords 2 (N + 1) := fun q ↦ (A (f q), B (g q))
  have hf : IsSmoothAlongFibres f univ := IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : Coords 2 (N + 1) × ℝ ↦ x.2 * w (ev x.1))
    (contDiff_snd.mul (hw.comp (ev.contDiff.comp contDiff_fst)))
    (show Continuous fun z : P × ℝ ↦ u z.2 by fun_prop) univ
  have hM : IsSmoothAlongFibres M univ :=
    ((IsSmoothAlongFibres.of_contDiff contDiff_id).add ((hf.comp_left A).prodMk
      (HigherBord.isSmoothAlongFibres_const (0 : Fin 2 → ℝ)))).comp_left (pasteTime N)
  have hg : IsSmoothAlongFibres g univ := HigherBord.isSmoothAlongFibres_smul isOpen_univ
    (IsSmoothAlongFibres.of_contDiff_param (g := fun x : Coords 2 (N + 1) × ℝ ↦ x.2) contDiff_snd
      (show Continuous fun z : P × ℝ ↦ θ z.2 by fun_prop) univ)
    (((hh.pullback (g := fun z : P × ℝ ↦ z.1) continuous_fst).mono (by simp)).comp hM
      isOpen_univ isOpen_univ (mapsTo_univ _ _))
  have hchange : IsSmoothAlongFibres change univ := (hf.comp_left A).prodMk (hg.comp_left B)
  refine ⟨{ change := change
            isSmoothAlongFibres := hchange
            injective := fun z x x' e ↦ ?_
            injective_fibreDeriv := fun q ↦ ?_
            bounded := ⟨|Cw| + |Ch|, fun q ↦ ?_⟩ }, θ, hθ, by norm_num [θ],
    fun q s ↦ ?_, fun q s ρ hq0 hqR ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
    simp only [Prod.fst_add, Prod.snd_add, change] at h₁ h₂
    have h₀ : x.2 0 = x'.2 0 := by simpa [B] using congrFun h₂ 0
    have hMM : M (x, z) = M (x', z) := by
      simp only [M, pasteTime_apply, Prod.fst_add, Prod.snd_add, add_zero]
      rw [h₁]
      refine Prod.ext rfl (funext fun i ↦ ?_)
      fin_cases i <;> simp [h₀]
    have ht : x.2 1 = x'.2 1 := by
      have := congrFun h₂ 1
      simpa [B, g, hMM] using this
    have hx2 : x.2 = x'.2 := funext fun i ↦ by
      fin_cases i
      exacts [h₀, ht]
    refine Prod.ext ?_ hx2
    simpa [f, ev, hx2] using h₁
  · refine (injective_iff_map_eq_zero
      (ContinuousLinearMap.id ℝ (Coords 2 (N + 1)) + fibreDeriv change q)).2 fun v hv ↦ ?_
    set Df := fibreDeriv f q
    have hfd := hf.hasFDerivAt (q := q) trivial
    have hMd : HasFDerivAt (fun e ↦ M (e, q.2)) ((pasteTime N).comp
        (ContinuousLinearMap.id ℝ _ + (A.comp Df).prod 0)) q.1 :=
      (pasteTime N).hasFDerivAt.comp q.1 ((hasFDerivAt_id q.1).add
        ((A.hasFDerivAt.comp q.1 hfd).prodMk (hasFDerivAt_const (0 : Fin 2 → ℝ) q.1)))
    have hgd : HasFDerivAt (fun e ↦ g (e, q.2)) (θ q.2.2 •
        (fibreDeriv h (M q, q.2.1)).comp ((pasteTime N).comp
          (ContinuousLinearMap.id ℝ _ + (A.comp Df).prod 0))) q.1 :=
      (((hh.hasFDerivAt (q := (M q, q.2.1)) trivial).comp (g := fun e ↦ h (e, q.2.1)) q.1
        hMd).const_mul (θ q.2.2))
    have hd : HasFDerivAt (fun e ↦ change (e, q.2)) _ q.1 :=
      (A.hasFDerivAt.comp q.1 hfd).prodMk (B.hasFDerivAt.comp q.1 hgd)
    rw [show fibreDeriv change q = _ from hd.fderiv] at hv
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
    simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, smul_apply, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
      Prod.snd_zero] at h₁ h₂
    have h₀ : v.2 0 = 0 := by simpa [B] using congrFun h₂ 0
    have hpaste : pasteTime N (v + (A (Df v), 0)) = 0 := by
      rw [pasteTime_apply, Prod.fst_add, Prod.snd_add, h₁, add_zero]
      refine Prod.ext (by simp) (funext fun i ↦ ?_)
      fin_cases i <;> simp [h₀]
    have ht : v.2 1 = 0 := by simpa [B, hpaste] using congrFun h₂ 1
    have hDf : Df v = 0 := by
      have := ((hw.differentiable (by simp) (ev q.1)).hasDerivAt.comp_hasFDerivAt q.1
        ev.hasFDerivAt).const_mul (u q.2.2)
      rw [show Df = _ from this.fderiv]
      simp [ev, ht]
    refine Prod.ext (by simpa [show fibreDeriv f q v = 0 from hDf] using h₁) (funext fun i ↦ ?_)
    fin_cases i
    exacts [h₀, ht]
  · refine max_le ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      refine le_trans ?_ (le_add_of_le_of_nonneg (le_abs_self Cw) (abs_nonneg Ch))
      by_cases hi : i = Fin.last N
      · subst hi
        simp only [change, A, ContinuousLinearMap.single_apply, Pi.single_eq_same, f, norm_mul,
          Real.norm_eq_abs, abs_of_nonneg (hu _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hu _).2).trans (hCw _)
      · simp only [change, A, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hi, norm_zero]
        exact (norm_nonneg _).trans (hCw 0)
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      refine le_trans ?_ (le_add_of_nonneg_of_le (abs_nonneg Cw) (le_abs_self Ch))
      fin_cases i
      · simpa [change, B] using (norm_nonneg _).trans (hCh (M q, q.2.1))
      · simp only [change, B, ContinuousLinearMap.single_apply, Pi.single_eq_same, g, norm_mul,
          Fin.mk_one, Real.norm_eq_abs, abs_of_nonneg (hθ _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hθ _).2).trans (hCh _)
  · simp [change, f, g, u, θ]
  · show B (g (q, (s, ρ))) = _
    rcases eq_or_ne (θ ρ) 0 with h0 | h0
    · simp [B, g, h0]
    · have hu1 : u ρ = 1 := by
        have hlt : (0 : ℝ) < 2 * ρ - 1 := by
          by_contra hle
          exact h0 (by simp [θ, max_eq_left (not_lt.1 hle)])
        exact min_eq_left (le_max_of_le_right (by linarith))
      have hMq : M (q, (s, ρ)) = q := by
        simp only [M, pasteTime_apply, f, hu1, one_mul, A, ev,
          ContinuousLinearMap.single_apply, Prod.fst_add, Prod.snd_add, add_zero,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply, hwR _ hqR, Pi.add_apply, Pi.single_eq_same, hq0,
          zero_add, Pi.zero_apply, add_sub_cancel_right, sub_self, Pi.single_zero]
      simp [B, g, hMq]

end CobordismProgram.Maxima
