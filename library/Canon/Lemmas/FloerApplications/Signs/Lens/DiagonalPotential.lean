/-
Signs of diagonal complex linear potentials from the values of their solutions on an edge.
-/
import Canon.Lemmas.FloerApplications.Signs.KernelSign
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting
import Canon.Lemmas.FloerAnalysis.Orientation.Model.BoundedSolution

/-!
# Diagonal potentials

A potential is diagonal if it multiplies each coordinate by a complex function.  If two such
potentials agree for large times, an exponential of a bounded solution of the inhomogeneous equation
carries one to the other, so that the value of one coordinate at one point of an edge frames both or
none.  Along a path of such potentials this border transports the orientation, so solutions are
oriented alike or oppositely as their values have the same or opposite signs.

## Main definitions

* `FarFloer.Signs.IsDiagonal`: diagonal potentials.

## Main results

* `FarFloer.Signs.sign_mul_eq_of_isDiagonal`: the signs of solutions from their values.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Continuation (evalBorder)
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b : Fin d → ℝ} {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The potential multiplies each coordinate by a complex function. -/
def IsDiagonal (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ∀ p ∈ strip, ∀ v, S p v = S p 1 * v

/-- The real part of one coordinate. -/
def coordRe (i : Fin d) : (Fin d → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

/-- Finite families of functions with bounded derivatives. -/
theorem hasBoundedDeriv_pi {g : Fin d → ℝ × ℝ → ℂ} (hg : ∀ k, HasBoundedDeriv (g k) strip) :
    HasBoundedDeriv (fun p k => g k p) strip := by
  have h : ∀ s : Finset (Fin d), HasBoundedDeriv
      (fun p => ∑ k ∈ s, (Pi.single k (g k p) : Fin d → ℂ)) strip := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using contDiffOn_const, fun n => ⟨0, fun p hp => ?_⟩⟩
      simp [iteratedFDerivWithin_fun_zero]
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact ((hg k).contDiff_comp (φ := fun z => (Pi.single k z : Fin d → ℂ))
        (ContinuousLinearMap.single ℝ (fun _ => ℂ) k).contDiff uniqueDiffOn_strip).add ih
        uniqueDiffOn_strip
  refine (h Finset.univ).congr fun p _ => ?_
  exact (Finset.univ_sum_single fun k => g k p).symm

/-- If two diagonal potentials agree for large times and the value of a coordinate at a point of an
edge frames one of them, it frames the other one. -/
theorem isModelFraming_of_isDiagonal (ha : IsGeneric a) (hb : IsGeneric b) (hS : IsPotential a b S)
    (hS' : ContDiffOn ℝ ∞ S' strip) (hd : IsDiagonal S) (hd' : IsDiagonal S') {R : ℝ}
    (hR : ∀ p ∈ strip, R < |p.2| → S' p = S p) {i : Fin d} {t : ℝ}
    (h : IsModelFraming (evalBorder (0, t) (coordRe i)) S) :
    IsModelFraming (evalBorder (0, t) (coordRe i)) S' := by
  have hc : ∀ {T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ T strip → ∀ k,
      ContDiffOn ℝ ∞ (fun p => T p 1 k) strip := fun hT k =>
    contDiffOn_pi.1 (hT.clm_apply contDiffOn_const) k
  choose g hg hg0 hgh using fun k => exists_bounded_solution
    (h := fun p => -Complex.I * (S' p 1 k - S p 1 k))
    (contDiffOn_const.mul ((hc hS' k).sub (hc hS.contDiffOn k))) (R := R)
    fun p hp hpR => by rw [hR p hp hpR, sub_self, mul_zero]
  let M := ContinuousLinearMap.mul ℝ (Fin d → ℂ)
  let e : ℂ → (Fin d → ℂ) → Fin d → ℂ := fun s z k => Complex.exp (s * (z k - g k (0, t)))
  have hE : ∀ s, ContDiff ℝ ∞ fun z => M (e s z) := fun s =>
    M.contDiff.comp (contDiff_pi.2 fun k => (contDiff_const.mul
      ((contDiff_apply ℝ ℂ k).sub contDiff_const)).cexp)
  have hG : ∀ s, HasBoundedDeriv (fun p => M (e s fun k => g k p)) strip := fun s =>
    (hasBoundedDeriv_pi hg).contDiff_comp (hE s) uniqueDiffOn_strip
  have hee : ∀ p v, M (e (-1) fun k => g k p) (M (e 1 fun k => g k p) v) = v ∧
      M (e 1 fun k => g k p) (M (e (-1) fun k => g k p) v) = v := fun p v => by
    constructor <;>
    · funext k
      simp only [M, e, ContinuousLinearMap.mul_apply', Pi.mul_apply, ← mul_assoc, ← Complex.exp_add]
      simp
  have hre : ∀ s : ℝ, ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors d,
      M (e s fun k => g k p) v ∈ realVectors d := fun s p _ hp v hv k => by
    have h1 : (s * (g k p - g k (0, t)) : ℂ).im = 0 := by
      have h2 : (g k p).im = 0 := by
        obtain ⟨x, y⟩ := p
        rcases hp with hp | hp <;> simp only at hp <;> subst hp
        exacts [(hg0 k y).1, (hg0 k y).2]
      simp [h2, (hg0 k t).1]
    have h3 := Complex.ext (z := s * (g k p - g k (0, t)))
      (w := ((s * (g k p - g k (0, t)) : ℂ).re : ℂ)) rfl (by simpa using h1)
    simp only [M, e, ContinuousLinearMap.mul_apply', Pi.mul_apply]
    rw [h3, ← Complex.ofReal_exp, Complex.im_ofReal_mul, hv k, mul_zero]
  let C := fieldChange (hG 1) (hG (-1)) (fun p _ v => hee p v) fun p hp he v hv =>
    ⟨by simpa using hre 1 p hp he v hv, by simpa using hre (-1) p hp he v hv⟩
  have hr := (stripModel d).realises a b S ha hb hS
  have hI : C.Intertwines (modelOperator S) (modelOperator S') := by
    refine ⟨hr.isLinearMap, fun u hu => hr.mapsTo ⟨u, hu⟩, fun u hu => ?_⟩
    have hconj := fieldOperator_fieldMul (A := fun _ => Gauge.mulI d) (A' := fun _ => Gauge.mulI d)
      (B := S) (B' := S') (G := fun p => M (e 1 fun k => g k p)) (ξ := u) (hG 1).1 hu.1.2.1
      (fun p _ v => by
        funext k
        simp only [M, Gauge.mulI_apply, ContinuousLinearMap.mul_apply', Pi.mul_apply, Pi.smul_apply,
          smul_eq_mul]
        ring) fun p hp v => by
        have hgd : ∀ k, HasFDerivWithinAt (g k) (fderivWithin ℝ (g k) strip p) strip p := fun k =>
          (((hg k).1 p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
        have hed : HasFDerivWithinAt (fun p => e 1 fun k => g k p)
            (ContinuousLinearMap.pi fun k => Complex.exp (1 * (g k p - g k (0, t))) •
              ((1 : ℂ) • fderivWithin ℝ (g k) strip p)) strip p :=
          hasFDerivWithinAt_pi.2 fun k => (((hgd k).sub_const _).const_mul 1).cexp
        have hGd := (M.hasFDerivAt.comp_hasFDerivWithinAt p hed).fderivWithin
          (uniqueDiffOn_strip p hp)
        rw [show fderivWithin ℝ (fun p => M (e 1 fun k => g k p)) strip p = _ from hGd,
          hd p hp (M _ v), hd' p hp v]
        funext k
        have hk := hgh k hp
        simp only [modeOperator, dsWithin, dtWithin] at hk
        simp [M, e] at hk ⊢
        linear_combination Complex.exp (g k p - g k (0, t)) * v k * Complex.I * hk +
          Complex.exp (g k p - g k (0, t)) * v k *
            (fderivWithin ℝ (g k) strip p (1, 0) + S p 1 k - S' p 1 k) * Complex.I_sq
    funext p
    exact (((congrArg (M (e (-1) fun k => g k p)) (congrFun hconj p)).trans (hee p _).1)).symm
  have hT := C.isFraming hI h
  have hb' : (evalBorder (0, t) (coordRe i)).transport C.out C.back =
      evalBorder (0, t) (coordRe i) := by
    refine congrArg₂ (fun ψ Q => (⟨0, 1, ψ, Q, 0⟩ : StripBorder d)) (funext fun j => j.elim0)
      (funext fun u => funext fun _ => ?_)
    show (e 1 (fun k => g k (0, t)) i * u (0, t) i).re = (u (0, t) i).re
    simp [e]
  exact hb' ▸ hT

/-- Two potentials with the same ends are close for large times. -/
theorem exists_norm_sub_le (hS : IsPotential a b S) (hS' : IsPotential a b S') {ε : ℝ}
    (hε : 0 < ε) : ∃ R, ∀ p ∈ strip, R ≤ |p.2| → ‖S' p - S p‖ ≤ ε := by
  obtain ⟨R₁, h₁⟩ := exists_norm_sub_le_of_convergesAtEnd hS.left (half_pos hε)
  obtain ⟨R₂, h₂⟩ := exists_norm_sub_le_of_convergesAtEnd hS'.left (half_pos hε)
  obtain ⟨R₃, h₃⟩ := exists_norm_sub_le_of_convergesAtEnd hS.right (half_pos hε)
  obtain ⟨R₄, h₄⟩ := exists_norm_sub_le_of_convergesAtEnd hS'.right (half_pos hε)
  refine ⟨max (max R₁ R₂) (max R₃ R₄), fun p hp hpR => ?_⟩
  have key : ∀ l : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ‖S p - l‖ ≤ ε / 2 → ‖S' p - l‖ ≤ ε / 2 →
      ‖S' p - S p‖ ≤ ε := fun l h h' => by
    rw [← sub_sub_sub_cancel_right (S' p) (S p) l]
    linarith [norm_sub_le (S' p - l) (S p - l)]
  rcases le_total 0 p.2 with h | h
  · rw [abs_of_nonneg h] at hpR
    exact key _ (h₃ p hp (by simpa using (le_max_left _ _).trans ((le_max_right _ _).trans hpR)))
      (h₄ p hp (by simpa using (le_max_right _ _).trans ((le_max_right _ _).trans hpR)))
  · rw [abs_of_nonpos h] at hpR
    exact key _ (h₁ p hp (by simpa using (le_max_left _ _).trans ((le_max_left _ _).trans hpR)))
      (h₂ p hp (by simpa using (le_max_right _ _).trans ((le_max_left _ _).trans hpR)))

/-- **One value orients all diagonal potentials.**  If the value of a coordinate at a point of an
edge frames two diagonal potentials with the same ends, it has the same sign for both. -/
theorem eq_of_isDiagonal
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (ha : IsGeneric a)
    (hb : IsGeneric b) (h : IsModelSign a b sgn) (hS : IsPotential a b S) (hS' : IsPotential a b S')
    (hd : IsDiagonal S) (hd' : IsDiagonal S') {i : Fin d} {t : ℝ}
    (hf : IsModelFraming (evalBorder (0, t) (coordRe i)) S)
    (hf' : IsModelFraming (evalBorder (0, t) (coordRe i)) S') :
    sgn S' (evalBorder (0, t) (coordRe i)) = sgn S (evalBorder (0, t) (coordRe i)) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨L, hL⟩ := χ.contDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    (n := ∞) (by simp)
  let c : ℝ → ℝ → ℝ := fun τ t => τ * χ ((1 - τ) * t)
  let T : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => S p + c τ p.2 • (S' p - S p)
  have hT0 : T 0 = S := funext fun p => by
    refine (congrArg (S p + ·) ?_).trans (add_zero _)
    exact (congrArg (· • (S' p - S p)) (zero_mul _)).trans (zero_smul ℝ (S' p - S p))
  have hT1 : T 1 = S' := funext fun p => by
    have : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp [T, c, this]
  have hTs : ∀ τ, ContDiffOn ℝ ∞ (T τ) strip := fun τ => hS.contDiffOn.add
    ((contDiff_const.mul (χ.contDiff.comp (contDiff_const.mul contDiff_snd))).contDiffOn.smul
      (hS'.contDiffOn.sub hS.contDiffOn))
  have hTd : ∀ τ, IsDiagonal (T τ) := fun τ p hp v => by
    show S p v + c τ p.2 • (S' p v - S p v) = (S p 1 + c τ p.2 • (S' p 1 - S p 1)) * v
    rw [hd p hp v, hd' p hp v, add_mul, smul_mul_assoc, sub_mul]
  have hc0 : ∀ τ < 1, ∀ t, 2 / (1 - τ) < |t| → c τ t = 0 := fun τ hτ t ht => by
    have h1 : 0 < 1 - τ := sub_pos.2 hτ
    have : χ ((1 - τ) * t) = 0 := χ.zero_of_le_dist (by
      rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos h1]
      exact ((div_lt_iff₀' h1).1 ht).le)
    simp [c, this]
  have hT : ∀ τ < 1, ∀ p, 2 / (1 - τ) < |p.2| → T τ p = S p := fun τ hτ p hp => by
    refine (congrArg (S p + ·) ?_).trans (add_zero _)
    exact (congrArg (· • (S' p - S p)) (hc0 τ hτ _ hp)).trans (zero_smul ℝ (S' p - S p))
  have hTP : ∀ τ ∈ uIcc (0 : ℝ) 1, IsPotential a b (T τ) := fun τ hτ => by
    rw [uIcc_of_le zero_le_one] at hτ
    rcases hτ.2.eq_or_lt with rfl | h1
    · rwa [hT1]
    · refine ⟨hTs τ,
        convergesAtEnd_congr_tail hS.left (R₀ := 2 / (1 - τ)) fun p _ hp => hT τ h1 p ?_,
        convergesAtEnd_congr_tail hS.right (R₀ := 2 / (1 - τ)) fun p _ hp => hT τ h1 p ?_⟩
      · exact hp.trans_le (by simpa using neg_le_abs p.2)
      · exact hp.trans_le (by simpa using le_abs_self p.2)
  have hTc : IsSupContinuous T (uIcc 0 1) := fun τ₀ hτ₀ ε hε => by
    obtain ⟨R, hR⟩ := exists_norm_sub_le hS hS' hε
    obtain ⟨C, hC⟩ := hS.exists_bound
    obtain ⟨C', hC'⟩ := hS'.exists_bound
    have hlim : Filter.Tendsto (fun τ => |τ - τ₀| * ((1 + L * |R|) * (|C'| + |C|))) (𝓝[uIcc 0 1] τ₀)
        (𝓝 0) := by
      have : ContinuousAt (fun τ => |τ - τ₀| * ((1 + L * |R|) * (|C'| + |C|))) τ₀ := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    rw [uIcc_of_le zero_le_one] at hτ₀ hlim ⊢
    filter_upwards [hlim.eventually (ge_mem_nhds hε), self_mem_nhdsWithin] with τ hτ hτI p hp
    have hc1 : ∀ σ ∈ Icc (0 : ℝ) 1, c σ p.2 ∈ Icc (0 : ℝ) 1 := fun σ hσ =>
      ⟨mul_nonneg hσ.1 χ.nonneg, mul_le_one₀ hσ.2 χ.nonneg χ.le_one⟩
    have e : T τ p - T τ₀ p = (c τ p.2 - c τ₀ p.2) • (S' p - S p) := by
      simp only [T]
      module
    rw [e, norm_smul, Real.norm_eq_abs]
    rcases le_total R |p.2| with h1 | h1
    · have h2 : |c τ p.2 - c τ₀ p.2| ≤ 1 := abs_sub_le_iff.2
        ⟨by linarith [(hc1 τ hτI).2, (hc1 τ₀ hτ₀).1], by linarith [(hc1 τ hτI).1, (hc1 τ₀ hτ₀).2]⟩
      exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans (hR p hp h1)
    · refine le_trans ?_ hτ
      have h2 : |χ ((1 - τ) * p.2) - χ ((1 - τ₀) * p.2)| ≤ L * (|τ - τ₀| * |R|) := by
        refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
        rw [Real.dist_eq, ← sub_mul, abs_mul, show 1 - τ - (1 - τ₀) = -(τ - τ₀) by ring, abs_neg]
        exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self R)) (abs_nonneg _)
      have h3 : |c τ p.2 - c τ₀ p.2| ≤ |τ - τ₀| * (1 + L * |R|) := by
        have e1 : c τ p.2 - c τ₀ p.2 = (τ - τ₀) * χ ((1 - τ) * p.2) +
            τ₀ * (χ ((1 - τ) * p.2) - χ ((1 - τ₀) * p.2)) := by
          simp only [c]
          ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (χ.nonneg' _), abs_of_nonneg hτ₀.1]
        nlinarith [mul_le_of_le_one_right (abs_nonneg (τ - τ₀)) (χ.le_one (x := (1 - τ) * p.2)),
          mul_le_of_le_one_left (abs_nonneg (χ ((1 - τ) * p.2) - χ ((1 - τ₀) * p.2))) hτ₀.2]
      rw [← mul_assoc]
      refine mul_le_mul h3 ?_ (norm_nonneg _) (by positivity)
      exact (norm_sub_le _ _).trans (add_le_add ((hC' p hp).trans (le_abs_self _))
        ((hC p hp).trans (le_abs_self _)))
  have hTf : ∀ τ ∈ uIcc (0 : ℝ) 1, IsModelFraming (evalBorder (0, t) (coordRe i)) (T τ) :=
    fun τ hτ => by
    rw [uIcc_of_le zero_le_one] at hτ
    rcases hτ.2.eq_or_lt with rfl | h1
    · rwa [hT1]
    · exact isModelFraming_of_isDiagonal ha hb hS (hTs τ) hd (hTd τ)
        (fun p _ hp => hT τ h1 p hp) hf
  have := h.eq_of_framing ha hb hTP hTc hTf
  rwa [hT0, hT1] at this

/-- A value that does not vanish on the kernel frames an operator with a one-dimensional kernel. -/
theorem isModelFraming_evalBorder (ha : IsGeneric a) (hb : IsGeneric b) (hS : IsPotential a b S)
    {f : StripBorder d} (hf : IsModelFraming f S) (hm : f.m = 0) (hn : f.n = 1)
    {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d) (hDv : modelOperator S v = 0) {i : Fin d}
    {t : ℝ} (ht : (v (0, t) i).re ≠ 0) : IsModelFraming (evalBorder (0, t) (coordRe i)) S := by
  have hr := (stripModel d).realises a b S ha hb hS
  refine FarFloer.Taubes.isFraming_of_injective (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    hr.isLinearMap hf (by rw [hm, hn]; rfl) (fun j => j.elim0)
    (fun _ => ⟨(0, t), coordRe i, ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, rfl⟩)
    (fun u _ w _ => funext fun _ => map_add (coordRe i) (u (0, t)) (w (0, t)))
    (fun c u _ => funext fun _ => map_smul (coordRe i) c (u (0, t))) ?_
  rintro ⟨u, c⟩ hu h0
  change Fin 0 → ℝ at c
  have hlin := hr.isLinearMap
  change (modelOperator S u + ∑ j : Fin 0, c j • _, (fun _ : Fin 1 => (u (0, t) i).re) +
    (0 : Matrix (Fin 1) (Fin 0) ℝ).mulVec c) = 0 at h0
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.zero_mulVec, add_zero] at h0
  have hDu : modelOperator S u = 0 := congrArg Prod.fst h0
  have hu0 : (u (0, t) i).re = 0 := congrFun (congrArg Prod.snd h0) 0
  let j : Fin f.n := ⟨0, by omega⟩
  have hj : ∀ k : Fin f.n, k = j := fun k => Fin.ext (by have := k.2; simp only [j]; omega)
  have hvj : f.Q v j ≠ 0 := fun h => ht (by
    rw [eq_zero_of_Q_eq_zero (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin hf hm hv hDv
      (funext fun k => by rw [hj k, h]; rfl)]
    rfl)
  set l := f.Q u j / f.Q v j
  have hlv : -l • v ∈ sectionSubmodule d := (sectionSubmodule d).smul_mem _ hv
  have hw : u + -l • v = 0 := by
    refine eq_zero_of_Q_eq_zero (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin hf hm
      ((sectionSubmodule d).add_mem hu hlv) ?_ (funext fun k => ?_)
    · have e1 := hlin.map_add ⟨u, hu⟩ ⟨_, hlv⟩
      have e2 := hlin.map_smul (-l) ⟨v, hv⟩
      exact e1.trans (by rw [show modelOperator S (-l • v) = _ from e2, hDu, hDv]; simp)
    · rw [hj k, hf.2.2.1 _ hu _ hlv, hf.2.2.2.1 _ v hv]
      simp [l, hvj]
  have hl : l = 0 := by
    have := congrArg (fun u : ℝ × ℝ → Fin d → ℂ => (u (0, t) i).re) hw
    simpa [hu0, ht] using this
  exact Prod.ext (by simpa [hl] using hw) (Subsingleton.elim (α := Fin 0 → ℝ) _ _)

/-- The sign of a border that is positive on a solution, from the value of the solution at a point
of an edge. -/
theorem eq_sign_mul {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign a b sgn) (ha : IsGeneric a) (hb : IsGeneric b) (hS : IsPotential a b S)
    {f : StripBorder d} (hf : IsModelFraming f S) (hm : f.m = 0) (hn : f.n = 1)
    {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d) (hDv : modelOperator S v = 0)
    (hfv : ∀ j, 0 < f.Q v j) {i : Fin d} {t : ℝ} (ht : (v (0, t) i).re ≠ 0) :
    sgn S f = (SignType.sign (v (0, t) i).re : ℤ) * sgn S (evalBorder (0, t) (coordRe i)) := by
  have he := isModelFraming_evalBorder ha hb hS hf hm hn hv hDv ht
  let j : Fin f.n := ⟨0, by omega⟩
  rw [h.mul_relSign S _ f hS he hf, mul_comm, modelRelSign]
  refine congrArg (· * _) ((relSign_eq_sign_of_kernel (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) ((stripModel d).realises a b S ha hb hS).isLinearMap he hf rfl rfl hm
    hn hv hDv (show Fin 1 from 0) j (hfv j).ne').trans ?_)
  show (SignType.sign ((f.Q v j)⁻¹ * (v (0, t) i).re) : ℤ) = _
  rw [sign_mul, sign_pos (inv_pos.2 (hfv j)), one_mul]

/-- **The signs of two diagonal potentials** with the same ends and one-dimensional kernels,
oriented by solutions, are in the ratio of the signs that a coordinate of the solutions has at
points of an edge. -/
theorem sign_mul_eq_of_isDiagonal
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (h : IsModelSign a b sgn)
    (ha : IsGeneric a) (hb : IsGeneric b) (hS : IsPotential a b S) (hS' : IsPotential a b S')
    (hd : IsDiagonal S) (hd' : IsDiagonal S') {f f' : StripBorder d} (hf : IsModelFraming f S)
    (hf' : IsModelFraming f' S') (hm : f.m = 0) (hn : f.n = 1) (hm' : f'.m = 0) (hn' : f'.n = 1)
    {v v' : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d) (hv' : v' ∈ stripSections d)
    (hDv : modelOperator S v = 0) (hDv' : modelOperator S' v' = 0) (hfv : ∀ j, 0 < f.Q v j)
    (hfv' : ∀ j, 0 < f'.Q v' j) {i : Fin d} {t t' : ℝ} (ht : (v (0, t) i).re ≠ 0)
    (ht' : (v' (0, t') i).re ≠ 0) : (SignType.sign (v' (0, t') i).re : ℤ) * sgn S' f' =
      SignType.sign (v (0, t) i).re * sgn S f := by
  have he := isModelFraming_evalBorder ha hb hS hf hm hn hv hDv ht
  have he' := isModelFraming_evalBorder ha hb hS' hf' hm' hn' hv' hDv' ht'
  have hsq : ∀ {r : ℝ}, r ≠ 0 → (SignType.sign r : ℤ) * SignType.sign r = 1 := fun hr => by
    rcases lt_or_gt_of_ne hr with h | h <;> simp [sign_neg, sign_pos, h]
  rw [eq_sign_mul h ha hb hS hf hm hn hv hDv hfv ht,
    eq_sign_mul h ha hb hS' hf' hm' hn' hv' hDv' hfv' ht', ← mul_assoc, ← mul_assoc, hsq ht,
    hsq ht', one_mul, one_mul, ← h.translate (stripModel d) ha hb (t - t') _ hS' he']
  have hb' : (evalBorder (0, t') (coordRe i)).transport (stripShift (t - t'))
      (stripShift (-(t - t'))) = evalBorder (d := d) (0, t) (coordRe i) := by
    refine congrArg₂ (fun ψ Q => (⟨0, 1, ψ, Q, 0⟩ : StripBorder d)) (funext fun j => j.elim0)
      (funext fun u => funext fun _ => ?_)
    simp [stripShift]
  have hT := IsModelFraming.translate ha hb hS' he' (t - t')
  rw [hb'] at hT ⊢
  exact eq_of_isDiagonal ha hb h hS (hS'.translate (t - t')) hd
    (fun p hp v => hd' (p.1, p.2 - (t - t')) ⟨hp.1, mem_univ _⟩ v) he hT

end FarFloer.Signs
