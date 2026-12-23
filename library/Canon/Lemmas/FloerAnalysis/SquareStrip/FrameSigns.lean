/-
Coherent signs of the normal forms in other frames.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CoherentSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameMaps
import Canon.Lemmas.FloerAnalysis.SquareStrip.PhaseTurns
import Canon.Lemmas.FloerAnalysis.SquareStrip.StillFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ClockSigns

/-!
# Signs in other frames

The normal forms of the Cauchy-Riemann operators along the strip have coherent signs, which are kept
by rotations of the first coordinate. If the frames move, with limits at the ends that depend on the
ends alone, then the signs are carried along, and the phases of the rotations may move, too.

## Main result

* `FloerAnalysis.Orientation.exists_frameSigns`: **coherent signs in other frames.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- Paths of changes of frame consist of changes of frame. -/
theorem IsFramePath.isFrameField {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsFramePath W l m) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : IsFrameField (W z) where
  hasBoundedDeriv := h.hasBoundedDeriv hz
  hasBoundedDeriv_inverse := hasBoundedDeriv_of_endLimits
    (contDiffOn_inverse (h.contDiffOn z hz) (h.isUnit z hz))
    ((h.right z hz).inverse fun s hs => (h.isUnit_end z hz s hs).2)
    ((h.left z hz).inverse fun s hs => (h.isUnit_end z hz s hs).1)
  isUnit hp := h.isUnit z hz _ hp
  commute hp := h.commute z hz _ hp
  mem_realVectors hp he _ hv := h.mem_realVectors z hz _ hp he _ hv

/-- Terms of continuous families of potentials are continuous. -/
private theorem continuous_terms {T : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hT : IsSupContinuous T (Icc 0 1))
    {B : unitInterval → ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hB : ∀ (z : unitInterval) t, IsSliceTerm (fun s => T z (s, t)) (B z t)) : Continuous B := by
  refine continuous_iff_continuousAt.2 fun z₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  set C := ‖(hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))‖ *
    ‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))‖ with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 := hT z₀ z₀.2 (ε / (2 * (C + 1))) (by positivity)
  have h2 : Tendsto (fun z : unitInterval => (z : ℝ)) (𝓝 z₀) (𝓝[Icc 0 1] (z₀ : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto z₀, .of_forall fun z => z.2⟩
  filter_upwards [h2.eventually h1] with z hz
  have h3 : ‖B z - B z₀‖ ≤ C * (ε / (2 * (C + 1))) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    refine (IsSliceTerm.norm_sub_le (hB z t) (hB z₀ t) (ε := ε / (2 * (C + 1))) (by positivity)
      fun s hs => hz (s, t) ⟨hs, mem_univ _⟩).trans_eq ?_
    rw [hC]
    ring
  refine (dist_eq_norm (B z) (B z₀)).trans_lt (h3.trans_lt ?_)
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- Fields and their terms. -/
private theorem isSupContinuous_field {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hW : IsSupContinuous W (Icc 0 1)) (hb : ∀ z ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ strip, ‖W z p‖ ≤ C) :
    IsSupContinuous (fun z p => Gauge.mulI d * W z p + squarePotential d (p.1, 0)) (Icc 0 1) :=
  ((isSupContinuous_const fun _ => Gauge.mulI d).mul hW
    (fun _ _ => ⟨‖Gauge.mulI d‖, fun _ _ => le_rfl⟩) hb).add
      (isSupContinuous_const fun p => squarePotential d (p.1, 0))

section Frames

variable {W S T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {M B B' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (h : IsFrameField W)
  (hM : IsFieldTerm W M) (hT : Intertwines T S W)
  (hS : ∀ u : sectionSubmodule d, modelOperator S u ∈ stripTargets d)
  (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t))
  (hB' : ∀ t, IsSliceTerm (fun s => T (s, t)) (B' t))
include h hM hT hS hB hB'

/-- Operators with clocks in other frames. -/
theorem IsFrameField.isInvertible_clockOperator {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] F}
    (hi : (clockOperator (stripGreen d) B θ).IsInvertible) :
    (clockOperator (stripGreen d) B' (θ ∘L fibreMul volume 2 M)).IsInvertible := by
  obtain ⟨V, hV, hV'⟩ := h.exists_equiv hM
  obtain ⟨N, hN⟩ := h.isInvertible_fibreMul hM
  obtain ⟨e, he⟩ := hi
  refine ⟨(V.trans e).trans (N.symm.prodCongr (.refl ℝ F)), ContinuousLinearMap.ext fun x => ?_⟩
  have h1 : e (V x) = clockOperator (stripGreen d) B θ (V x) := DFunLike.congr_fun he (V x)
  show (N.symm (e (V x)).1, (e (V x)).2) = _
  rw [h1]
  refine Prod.ext ((N.symm_apply_eq).2 ?_) (congrArg θ (hV x))
  exact (hV' hT hS hB hB' x).trans (DFunLike.congr_fun hN _).symm

/-- Operators in other frames. -/
theorem IsFrameField.isInvertible_greenOperator
    (hi : (greenOperator (stripGreen d) B).IsInvertible) :
    (greenOperator (stripGreen d) B').IsInvertible := by
  obtain ⟨V, hV, hV'⟩ := h.exists_equiv hM
  obtain ⟨N, hN⟩ := h.isInvertible_fibreMul hM
  obtain ⟨e, he⟩ := hi
  refine ⟨(V.trans e).trans N.symm, ContinuousLinearMap.ext fun x => ?_⟩
  have h1 : e (V x) = greenOperator (stripGreen d) B (V x) := DFunLike.congr_fun he (V x)
  show N.symm (e (V x)) = _
  rw [h1]
  exact (N.symm_apply_eq).2 ((hV' hT hS hB hB' x).trans (DFunLike.congr_fun hN _).symm)

end Frames

/-- The terms of potentials with a limit at an end converge. -/
theorem EndLimit.tendsto_terms {T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} (h : EndLimit T l σ)
    {B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hB : ∀ t, IsSliceTerm (fun s => T (s, t)) (B t))
    {β : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (hβ : IsSliceTerm l β) :
    Tendsto (fun t : ℝ => B (((σ : ℤ) : ℝ) * t)) atTop (𝓝 β) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set C := ‖(hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))‖ *
    ‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))‖ with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨R, hR⟩ := h.exists_norm_sub_le (ε := ε / (2 * (C + 1))) (by positivity)
  filter_upwards [eventually_ge_atTop R] with t ht
  rw [dist_eq_norm]
  refine (IsSliceTerm.norm_sub_le (hB _) hβ (ε := ε / (2 * (C + 1))) (by positivity) fun s hs =>
    hR (s, ((σ : ℤ) : ℝ) * t) ⟨hs, mem_univ _⟩ ?_).trans_lt ?_
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using ht
  · calc _ = C * (ε / (2 * (C + 1))) := by rw [hC]; ring
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

private theorem commute_diagI (a b : Fin d → ℝ) (s : ℝ) :
    Commute (diagI a) (TR.endRotation b s) := by
  ext v k
  simp [diagI, CR.diagTerm_apply]
  ring

/-- The potential at an end in frames which are turned. -/
private theorem frameEnd_turn {e a : Fin d → ℝ} {φ : ℝ → ℝ} {φ' s : ℝ}
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hs : s ∈ Icc (0 : ℝ) 1)
    (hl : DifferentiableWithinAt ℝ l (Icc 0 1) s) (hu : IsUnit (l s)) (hφ : HasDerivAt φ φ' s) :
    frameEnd (fun s => TR.endRotation e s * l s * TR.endRotation e (-φ s)) a s =
      TR.endRotation e (φ s) * frameEnd l (a + e) s * TR.endRotation e (-φ s) - φ' • diagI e := by
  have h1 (s : ℝ) : HasDerivAt (TR.endRotation e) (diagI e * TR.endRotation e s) s :=
    (TR.hasDerivAt_endRotation e s).congr_deriv (commute_diagI e e s).eq.symm
  have h2 := ((((h1 s).hasDerivWithinAt (s := Icc 0 1)).mul hl.hasDerivWithinAt).mul
    ((h1 (-φ s)).scomp s hφ.neg).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  have h3 (s : ℝ) : TR.endRotation e (-s) * TR.endRotation e s = 1 :=
    ContinuousLinearMap.ext (TR.endRotation_neg_apply e s)
  have h4 := h3 (-φ s)
  rw [neg_neg] at h4
  have h5 : Ring.inverse (TR.endRotation e s * l s * TR.endRotation e (-φ s)) =
      TR.endRotation e (φ s) * Ring.inverse (l s) * TR.endRotation e (-s) := by
    refine (left_inv_eq_right_inv ?_ (Ring.mul_inverse_cancel _ (((isUnit_endRotation e s).mul
      hu).mul (isUnit_endRotation e (-φ s))))).symm
    calc _ = TR.endRotation e (φ s) * (Ring.inverse (l s) * (TR.endRotation e (-s) *
          TR.endRotation e s) * l s) * TR.endRotation e (-φ s) := by simp only [mul_assoc]
      _ = 1 := by rw [h3, mul_one, Ring.inverse_mul_cancel _ hu, mul_one, h4]
  have h6 : diagI (a + e) = diagI a + diagI e := by
    rw [← sub_eq_iff_eq_add, diagI_sub, add_sub_cancel_right]
  rw [frameEnd, frameEnd, h5, h6, mul_assoc _ (TR.endRotation e (-s))]
  set A := TR.endRotation e s
  set B := TR.endRotation e (-φ s)
  set X := diagI e
  set Y := diagI a
  set D := derivWithin l (Icc 0 1) s
  have h7 : TR.endRotation e (-s) * ((X * A * l s + A * D) * B + A * l s * (-φ' • (X * B)) +
      Y * (A * l s * B)) = (D + (Y + X) * l s) * B - φ' • (l s * X * B) := by
    have h8 : X * A = A * X := (commute_diagI e e s).eq
    have h9 : Y * A = A * Y := (commute_diagI a e s).eq
    calc _ = TR.endRotation e (-s) * A * ((D + (Y + X) * l s) * B - φ' • (l s * X * B)) := by
          rw [← mul_assoc Y, ← mul_assoc Y, h8, h9]
          simp only [mul_smul_comm, neg_smul, mul_neg]
          noncomm_ring
      _ = _ := by rw [h3, one_mul]
  refine (congrArg (fun T => TR.endRotation e (φ s) * Ring.inverse (l s) *
    (TR.endRotation e (-s) * (T + Y * (A * l s * B)))) h2).trans ?_
  refine (congrArg (TR.endRotation e (φ s) * Ring.inverse (l s) * ·) h7).trans ?_
  have h10 : TR.endRotation e (φ s) * Ring.inverse (l s) * (l s * X * B) = X := by
    calc _ = TR.endRotation e (φ s) * (Ring.inverse (l s) * l s) * (X * B) := by
          simp only [mul_assoc]
      _ = X := by
        rw [Ring.inverse_mul_cancel _ hu, mul_one, (commute_diagI e e (-φ s)).eq, ← mul_assoc, h4,
          one_mul]
  rw [mul_sub, mul_smul_comm, h10]
  simp only [mul_assoc]

/-- **Coherent signs in other frames.** The limits of the frames at the ends of the strip depend on
the ends alone.  The ends `(x, k)` are turned `k` times, and so are their frames, with the phase
`φ`. -/
theorem exists_frameSigns {𝓧 : Type*} {a : 𝓧 → Fin d → ℝ} (ha : ∀ x, IsGeneric (a x))
    {Γ : 𝓧 × ℤ → ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hΓ : ∀ s, IsFramePath (fun z p => Γ s z p.1) (Γ s) (Γ s))
    (hΓ0 : ∀ s, ∀ x ∈ Icc (0 : ℝ) 1, Γ s 0 x = 1) {φ φ' : unitInterval → ℝ →ᵇ ℝ}
    (hφc : Continuous φ) (hφc' : Continuous φ') (hφ : ∀ z s, HasDerivAt (φ z) (φ' z s) s)
    (hφ0 : ∀ z, TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) (φ z 0) = 1)
    (hφ1 : ∀ z, TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) (φ z 1) = 1)
    (hΓφ : ∀ x k (z : unitInterval), ∀ s ∈ Icc (0 : ℝ) 1, Γ (x, k + 1) z s =
      TR.endRotation (shiftEnd (-1) 0) s * Γ (x, k) z s *
        TR.endRotation (shiftEnd (-1) 0) (-φ z s))
    {β β' : 𝓧 × ℤ → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hβ : ∀ s, IsSliceTerm (fun _ => diagI (shiftEnd s.2 (a s.1))) (β s))
    (hβ' : ∀ s, IsSliceTerm (frameEnd (Γ s 1) (shiftEnd s.2 (a s.1))) (β' s))
    {τ : 𝓧 × ℤ → 𝓧 × ℤ → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))}
    (h : IsTurnedLine (one_mul (1 : ℝ)) (stripGreen d) β (phaseTurn (shiftEnd (-1) 0) (φ 0))
      (phaseTerm (shiftEnd (-1) 0) (φ 0) (φ' 0)) τ) :
    ∃ τ', IsTurnedLine (one_mul (1 : ℝ)) (stripGreen d) β' (phaseTurn (shiftEnd (-1) 0) (φ 1))
        (phaseTerm (shiftEnd (-1) 0) (φ 1) (φ' 1)) τ' ∧
      ∀ {s t n} {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {S T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {M B B' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
        {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin n → ℝ},
        IsFramePath W (Γ s) (Γ t) → (∀ p ∈ strip, W 0 p = 1) →
        IsPotential (shiftEnd s.2 (a s.1)) (shiftEnd t.2 (a t.1)) S →
        Intertwines T S (W 1) → (∀ x, IsSliceTerm (fun s => S (s, x)) (B x)) →
        (∀ x, IsSliceTerm (fun s => T (s, x)) (B' x)) → IsFieldTerm (W 1) M →
        (clockOperator (stripGreen d) B θ).IsInvertible →
          τ' s t (clockOperator (stripGreen d) B' (θ ∘L fibreMul volume 2 M) ∘L
            .fst ℝ _ (Fin 0 → ℝ)) =
              τ s t (clockOperator (stripGreen d) B θ ∘L .fst ℝ _ (Fin 0 → ℝ)) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmem {a b : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
      {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S)
      (u : sectionSubmodule d) : modelOperator S u ∈ stripTargets d :=
    ((stripModel d).realises a b S ha hb hS).mapsTo u
  have ha' (s : 𝓧 × ℤ) : IsGeneric (shiftEnd s.2 (a s.1)) := (ha s.1).shiftEnd s.2
  -- the moving ends
  have hT (s : 𝓧 × ℤ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :=
    (hΓ s).intertwines_frameEnd hz (shiftEnd s.2 (a s.1))
  have hsup (s : 𝓧 × ℤ) : IsSupContinuous
      (fun z p => frameEnd (Γ s z) (shiftEnd s.2 (a s.1)) p.1) (Icc 0 1) :=
    (hΓ s).isSupContinuous_potential (isPotential_diagI (shiftEnd s.2 (a s.1))) (hT s)
  have hterm (s : 𝓧 × ℤ) (z : unitInterval) :
      ∃ b : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1,
        ∀ t, IsSliceTerm (fun x => frameEnd (Γ s z) (shiftEnd s.2 (a s.1)) x) (b t) := by
    have h2 : ContinuousOn (fun p : ℝ × ℝ => frameEnd (Γ s z) (shiftEnd s.2 (a s.1)) p.1) strip :=
      ((hT s z z.2).contDiffOn_potential ((hΓ s).isUnit z z.2) contDiffOn_const).continuousOn
    have h3 : ContinuousOn (frameEnd (Γ s z) (shiftEnd s.2 (a s.1))) (Icc 0 1) :=
      h2.comp (f := fun x : ℝ => (x, (0 : ℝ))) (by fun_prop) fun x hx => ⟨hx, mem_univ _⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h3
    have h4 : ∀ p ∈ strip, ‖frameEnd (Γ s z) (shiftEnd s.2 (a s.1)) p.1‖ ≤ C :=
      fun p hp => hC p.1 hp.1
    obtain ⟨b, hb⟩ := exists_isSliceTerm h2 h4
    exact ⟨b, hb⟩
  choose b hb using hterm
  have hbc (s : 𝓧 × ℤ) : Continuous (b s) := continuous_terms (hsup s) (hb s)
  have hb0 (s : 𝓧 × ℤ) : b s 0 0 = β s := by
    refine IsSliceTerm.eq (hb s 0 0) (hβ s) fun x hx => ?_
    have h2 : derivWithin (Γ s 0) (Icc 0 1) x = 0 :=
      (derivWithin_congr (hΓ0 s) (hΓ0 s x hx)).trans
        (congrFun (derivWithin_const _ (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) x)
    rw [Icc.coe_zero, frameEnd, h2, hΓ0 s x hx, Ring.inverse_one, one_mul, mul_one, zero_add]
  have hb1 (s : 𝓧 × ℤ) : b s 1 0 = β' s  :=
    IsSliceTerm.eq (hb s 1 0) (hβ' s) fun x hx => rfl
  have hturn (z : unitInterval) (x : 𝓧) (k : ℤ) : b (x, k + 1) z 0 =
      turnedLimit (phaseTurn (shiftEnd (-1) 0) (φ z))
        (phaseTerm (shiftEnd (-1) 0) (φ z) (φ' z)) (b (x, k) z 0) := by
    refine IsSliceTerm.eq (hb (x, k + 1) z 0)
      (IsSliceTerm.turnedLimit (hb (x, k) z 0) (shiftEnd (-1) 0) (φ z) (φ' z)) fun s hs => ?_
    have h2 := hΓφ x k z
    have h3 : shiftEnd (k + 1) (a x) + shiftEnd (-1) 0 = shiftEnd k (a x) := by
      rw [← shiftEnd_eq_add, shiftEnd_add, show -1 + (k + 1) = k by ring]
    rw [frameEnd, h2 s hs, derivWithin_congr h2 (h2 s hs), ← h3]
    exact frameEnd_turn hs (((hΓ (x, k)).right z z.2).contDiffOn_limit.differentiableOn (by simp) s
      hs) ((hΓ (x, k)).isUnit_end z z.2 s hs).1 (hφ z s)
  have hv (z : unitInterval) : IsTurn (stripGreen d)
      (constTurn (phaseTurn (shiftEnd (-1) 0) (φ z))).1
        (.const ℝ (phaseTerm (shiftEnd (-1) 0) (φ z) (φ' z))) :=
    isTurn_phaseTurn one_pos subset_rfl (hφ z) (hφ0 z) (hφ1 z)
  have hvc : Continuous fun z =>
      phaseTurn (α := 0) (β := 1) (shiftEnd (-1) (0 : Fin d → ℝ)) (φ z) :=
    (continuous_phaseTurn _).comp hφc
  have hwc : Continuous fun z =>
      phaseTerm (α := 0) (β := 1) (shiftEnd (-1) (0 : Fin d → ℝ)) (φ z) (φ' z) := by
    have h2 := (continuous_phaseTerm (α := 0) (β := 1) (shiftEnd (-1) (0 : Fin d → ℝ))).comp
      (hφc.prodMk hφc')
    exact h2
  have hi (x : 𝓧) (z : unitInterval) :
      (greenOperator (stripGreen d) (.const ℝ (b (x, 0) z 0))).IsInvertible := by
    obtain ⟨M, hM⟩ := exists_isFieldTerm ((hΓ (x, 0)).isFrameField z.2).hasBoundedDeriv
    exact ((hΓ (x, 0)).isFrameField z.2).isInvertible_greenOperator (B := .const ℝ (β (x, 0)))
      (B' := .const ℝ (b (x, 0) z 0)) hM (hT (x, 0) z z.2)
        (hmem (ha' (x, 0)) (ha' (x, 0)) (isPotential_diagI (shiftEnd 0 (a x))))
        (fun _ => hβ (x, 0)) (fun _ => hb (x, 0) z 0)
        (IsSliceTerm.isInvertible (hβ (x, 0)) (ha' (x, 0)))
  have h0 : IsTurnedLine (one_mul (1 : ℝ)) (stripGreen d) (fun s => b s 0 0)
      (phaseTurn (shiftEnd (-1) 0) (φ 0)) (phaseTerm (shiftEnd (-1) 0) (φ 0) (φ' 0)) τ := by
    simpa only [hb0] using h
  obtain ⟨τ', h2, h3⟩ := h0.exists_movedClock (R := fun _ : unitInterval => stripGreen d)
    (β := fun z s => b s z 0) (v := fun z => phaseTurn (shiftEnd (-1) 0) (φ z))
    (w := fun z => phaseTerm (shiftEnd (-1) 0) (φ z) (φ' z)) continuous_const
    (fun _ => isGreen_interval) hv hvc hwc hturn (fun x => by fun_prop) hi
  refine ⟨τ', by simpa only [hb1] using h2,
    fun {s t n W S T M B B' θ} hW hW0 hS hTS hB hB' hM hi => ?_⟩
  -- the moving operators
  have hf (z : unitInterval) := hW.isFrameField z.2
  have hsup' := hW.isSupContinuous_potential hS (T := fun z => framePotential (W z) S) fun z hz =>
    (hW.isFrameField hz).intertwines
  have hex (z : unitInterval) :
      ∃ b : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1,
        ∀ t, IsSliceTerm (fun x => framePotential (W z) S (x, t)) (b t) := by
    obtain ⟨C, hC⟩ := hS.exists_bound
    obtain ⟨C', hC'⟩ := (hf z).exists_bound hC
    obtain ⟨b, hb⟩ := exists_isSliceTerm ((hf z).intertwines.contDiffOn_potential
      (fun _ hp => (hf z).isUnit hp) hS.contDiffOn).continuousOn hC'
    exact ⟨b, hb⟩
  choose c hc using hex
  choose N hN using fun z => exists_isFieldTerm (hf z).hasBoundedDeriv
  have hcc : Continuous c := continuous_terms hsup' hc
  have hNc : Continuous N := continuous_terms (isSupContinuous_field hW.isSupContinuousC1.1
    fun z hz => by
      obtain ⟨C, hC⟩ := (hW.hasBoundedDeriv hz).2 0
      exact ⟨C, fun p hp => by simpa using hC p hp⟩) hN
  have hlim (z : unitInterval) := hW.endLimit_potential (T := fun z => framePotential (W z) S) hS
    z.2 (hf z).intertwines
  have h4 := h3 (s := s) (t := t) (b := c) (c := fun z => θ ∘L fibreMul volume 2 (N z)) hcc
    (continuous_const.clm_comp ((fibreMul volume 2).continuous.comp hNc))
    (fun z => by
      refine (((hlim z).1.tendsto_terms (hc z) (hb s z 0)).comp tendsto_neg_atBot_atTop).congr
        fun t => ?_
      simp)
    (fun z => by
      refine ((hlim z).2.tendsto_terms (hc z) (hb t z 0)).congr fun t => ?_
      simp)
    fun z => (hf z).isInvertible_clockOperator (hN z) (hf z).intertwines
      (hmem (ha' s) (ha' t) hS) hB (hc z) hi
  -- the ends of the path
  have h5 : c 1 = B' := BoundedContinuousFunction.ext fun x =>
    IsSliceTerm.eq (hc 1 x) (hB' x) fun r hr =>
      (hTS.eq_inverse_mul ⟨hr, mem_univ x⟩ (hW.isUnit 1 h1 _ ⟨hr, mem_univ x⟩)).symm
  have h6 : N 1 = M := BoundedContinuousFunction.ext fun x =>
    IsSliceTerm.eq (hN 1 x) (hM x) fun r hr => rfl
  have h7 : c 0 = B := BoundedContinuousFunction.ext fun x =>
    IsSliceTerm.eq (hc 0 x) (hB x) fun r hr => by
      have hp : (r, x) ∈ strip := ⟨hr, mem_univ x⟩
      have h8 (v : ℝ × ℝ) : fderivWithin ℝ (W 0) strip (r, x) v = 0 := by
        rw [fderivWithin_congr (f := fun _ => (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) hW0 (hW0 _ hp),
          fderivWithin_const_apply, zero_apply]
      rw [Icc.coe_zero, framePotential, dbarField, h8, h8, hW0 _ hp, Ring.inverse_one, one_mul,
        mul_one, mul_zero, zero_add, zero_add]
  have h8 : fibreMul volume 2 (N 0) = .id ℝ (SquarePaths (IntervalFunctions d 0 1)) := by
    refine DFunLike.coe_injective (denseRange_stripPath.equalizer (by fun_prop) (by fun_prop)
      (funext fun f => ?_))
    refine ((hN 0).fibreMul_stripPath (hf 0).hasBoundedDeriv f).trans (congrArg stripPath
      (Subtype.ext (funext fun p => ?_)))
    by_cases hp : p ∈ strip
    · exact DFunLike.congr_fun (hW0 p hp) ((f : ℝ × ℝ → Fin d → ℂ) p)
    · exact ((targetMul _ _).2.1 p hp).trans (f.2.1 p hp).symm
  rw [h5, h6, h7, h8, ContinuousLinearMap.comp_id] at h4
  exact h4

end FloerAnalysis.Orientation
