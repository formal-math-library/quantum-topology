/-
Static changes of frame as turns of the values of paths.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.LimitPaths
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameChanges
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalCommutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedTurns

/-!
# Static changes of frame

A frame of the trivial bundle over the strip which does not depend on the time acts on the values of
square integrable paths.  It commutes with the inverse of the Green operator up to the derivative of
the frame, so it is a turn of the values.

## Main definitions

* `FloerAnalysis.Orientation.IsFrameMul l g`: the map `g` of the values multiplies by `l`.
* `FloerAnalysis.Orientation.IsFrameTurn l g c`: the map `g` multiplies by the frames `l`, and `c`
  by their derivative.
* `FloerAnalysis.Orientation.FramesTurnSigns l β τ s t s' t'`: the frames `l` carry the signs of the
  operators with the ends `s` and `t` to those with the ends `s'` and `t'`.

## Main results

* `FloerAnalysis.Orientation.IsFrameTurn.comp_eq`: the terms of potentials in other frames.
* `FloerAnalysis.Orientation.IsFramePath.exists_isFrameTurn`: paths of frames give paths of maps.
* `FloerAnalysis.Orientation.IsFrameTurn.isTurn`: **static changes of frame** are turns.
-/

open scoped BoundedContinuousFunction ContDiff
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

section Mul

variable {α β : ℝ} {g g' c : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
  {l l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The map `g` of functions on the interval is multiplication by `l`. -/
def IsFrameMul (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (g : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β) : Prop :=
  ∀ ⦃f : IntervalFunctions d α β⦄ ⦃v : ℝ → Fin d → ℂ⦄,
    f =ᵐ[volume.restrict (Icc α β)] (fun s => hermitian d (v s)) →
      g f =ᵐ[volume.restrict (Icc α β)] fun s => hermitian d (l s (v s))

theorem eq_hermitian (f : IntervalFunctions d α β) :
    f =ᵐ[volume.restrict (Icc α β)] fun s => hermitian d ((hermitian d).symm (f s)) :=
  .of_forall fun _ => ((hermitian d).apply_symm_apply _).symm

theorem IsFrameMul.unique (h : IsFrameMul l g) (h' : IsFrameMul l g') : g = g' :=
  ContinuousLinearMap.ext fun f => Lp.ext ((h (eq_hermitian f)).trans (h' (eq_hermitian f)).symm)

theorem IsFrameMul.comp_eq_id (h : IsFrameMul l g) (h' : IsFrameMul l' g')
    (hl : ∀ s ∈ Icc α β, l s * l' s = 1) : g ∘L g' = .id ℝ _ := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [h (h' (eq_hermitian f)), ae_restrict_mem measurableSet_Icc] with s h1 hs
  refine h1.trans ((congrArg (hermitian d) (DFunLike.congr_fun (hl s hs) _)).trans ?_)
  exact (hermitian d).apply_symm_apply _

/-- Products of decaying functions, as paths. -/
theorem IsFrameMul.compLpL_stripPath {g : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (h : IsFrameMul l g) {f f' : targetSubmodule d}
    (hf : ∀ p ∈ strip, (f' : ℝ × ℝ → Fin d → ℂ) p = l p.1 ((f : ℝ × ℝ → Fin d → ℂ) p)) :
    g.compLpL 2 volume (stripPath f) = stripPath f' := by
  refine Lp.ext ?_
  filter_upwards [g.coeFn_compLpL (p := 2) (stripPath f), coeFn_stripPath f, coeFn_stripPath f']
    with t h1 h2 h3
  rw [h1, h2, h3]
  refine Lp.ext ((h (coeFn_stripSlice f t)).trans ?_)
  filter_upwards [coeFn_stripSlice f' t, ae_restrict_mem measurableSet_Icc] with s h4 hs
  rw [h4, hf (s, t) ⟨hs, mem_univ t⟩]

/-- The map `g` of functions on the interval is multiplication by the frames `l`, and `c` is
multiplication by `-i l'`. -/
structure IsFrameTurn (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (g c : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β) : Prop where
  isFrameMul : IsFrameMul l g
  isFrameMul_deriv : IsFrameMul (fun s => -(Gauge.mulI d * derivWithin l (Icc α β) s)) c

/-- The frames `l` carry the ends `s` and `t` to `s'` and `t'`, and the signs of the operators with
the ends `s` and `t` to those of the operators with the ends `s'` and `t'`. -/
def FramesTurnSigns {𝓛 : Type*} (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (β : 𝓛 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1)
    (τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))) (s t s' t' : 𝓛) : Prop :=
  ∀ ⦃g c⦄, IsFrameTurn l g c → g ∘L β s = c + β s' ∘L g ∧ g ∘L β t = c + β t' ∘L g ∧
    TurnsSigns (timeGreen (intervalInverse 0 1)) g c
      (greenHull 1 (timeGreen (intervalInverse 0 1)) (β s) (β t)) (τ s t) (τ s' t')

/-- **The terms of potentials** in other frames. -/
theorem IsFrameTurn.comp_eq {g c : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (h : IsFrameTurn l g c)
    (hI : ∀ s ∈ Icc (0 : ℝ) 1, Commute (l s) (Gauge.mulI d))
    {V V' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {β β' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (hV : IsSliceTerm V β)
    (hV' : IsSliceTerm V' β') (hl : ∀ s ∈ Icc (0 : ℝ) 1,
      l s * V' s = derivWithin l (Icc 0 1) s + V s * l s) : g ∘L β' = c + β ∘L g := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have h1 := eq_hermitian f
  filter_upwards [h.isFrameMul (hV' h1), Lp.coeFn_add (c f) (β (g f)), h.isFrameMul_deriv h1,
    hV (h.isFrameMul h1), ae_restrict_mem measurableSet_Icc] with s h2 h3 h4 h5 hs
  refine h2.trans (Eq.trans ?_ h3.symm)
  rw [Pi.add_apply, h4, h5, ← map_add]
  refine congrArg (hermitian d) ?_
  set v := (hermitian d).symm (f s)
  have h6 (v : Fin d → ℂ) : l s (Complex.I • v) = Complex.I • l s v :=
    DFunLike.congr_fun (hI s hs) v
  have h7 : l s (V' s v) = derivWithin l (Icc 0 1) s v + V s (l s v) :=
    DFunLike.congr_fun (hl s hs) v
  have h8 (r : ℝ) (v : Fin d → ℂ) : l s ((r : ℂ) • v) = (r : ℂ) • l s v := (l s).map_smul r v
  change l s (-(Complex.I • (V' s v - squarePotential d (s, 0) v))) =
    -(Complex.I • derivWithin l (Icc 0 1) s v) +
      -(Complex.I • (V s (l s v) - squarePotential d (s, 0) (l s v)))
  rw [map_neg, h6, map_sub, h7, squarePotential_apply, squarePotential_apply, h8, h6]
  module

end Mul

variable {l : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {g c : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
  (h : IsFramePath (fun σ p => l σ p.1) l l)
include h

/-- **Paths of static frames** give paths of maps of the values. -/
theorem IsFramePath.exists_isFrameTurn :
    ∃ g c : unitInterval → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1,
      Continuous g ∧ Continuous c ∧ ∀ z : unitInterval, IsFrameTurn (l z) (g z) (c z) := by
  have hb {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : ∃ C, ∀ p ∈ strip, ‖l σ p.1‖ ≤ C := by
    obtain ⟨C, hC⟩ := (h.hasBoundedDeriv hσ).2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  have hl (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (l σ) (Icc 0 1) :=
    (h.left σ hσ).contDiffOn_limit
  have hl' (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) :
      ContinuousOn (derivWithin (l σ) (Icc 0 1)) (Icc 0 1) :=
    (hl σ hσ).continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) (by simp)
  have h0 := isSupContinuous_const (K := Icc (0 : ℝ) 1) fun _ => squarePotential d 0
  have h1 : IsSupContinuous (fun σ p => Gauge.mulI d * l σ p.1 + squarePotential d 0) (Icc 0 1) :=
    ((isSupContinuous_const fun _ => Gauge.mulI d).mul h.isSupContinuousC1.1
      (fun _ _ => ⟨_, fun _ _ => le_rfl⟩) fun σ hσ => hb hσ).add h0
  have h2 : IsSupContinuous (fun σ p => derivWithin (l σ) (Icc 0 1) p.1 + squarePotential d 0)
      (Icc 0 1) := by
    refine IsSupContinuous.add (fun σ hσ ε hε => ?_) h0
    filter_upwards [h.isSupContinuousC1.2 (1, 0) σ hσ ε hε, self_mem_nhdsWithin]
      with σ' h2 hσ' p hp
    have h3 := h2 p hp
    rwa [fderivWithin_comp_fst (hl σ' hσ') hp, fderivWithin_comp_fst (hl σ hσ) hp, one_smul,
      one_smul] at h3
  obtain ⟨G, hG, hG'⟩ := Orientation.exists_continuous_isSliceTerm h1 (fun σ hσ =>
    (continuousOn_const.mul (h.contDiffOn σ hσ).continuousOn).add continuousOn_const) fun σ hσ => by
      obtain ⟨C, hC⟩ := hb hσ
      refine ⟨‖Gauge.mulI d‖ * C + ‖squarePotential d 0‖, fun p hp => (norm_add_le _ _).trans
        (add_le_add_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _))) _)⟩
  obtain ⟨C, hC, hC'⟩ := Orientation.exists_continuous_isSliceTerm h2 (fun σ hσ =>
    ((hl' σ hσ).comp continuousOn_fst fun p hp => hp.1).add continuousOn_const) fun σ hσ => by
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hl' σ hσ)
      exact ⟨K + ‖squarePotential d 0‖, fun p hp => (norm_add_le _ _).trans
        (add_le_add_left (hK p.1 hp.1) _)⟩
  refine ⟨fun z => G z 0, fun z => C z 0, (continuous_eval_const (0 : ℝ)).comp hG,
    (continuous_eval_const (0 : ℝ)).comp hC, fun z => ⟨fun f v hf => (hG' z 0 hf).trans ?_,
      fun f v hf => (hC' z 0 hf).trans ?_⟩⟩
  · refine .of_forall fun s => congrArg (hermitian d) ?_
    change -(Complex.I • (Complex.I • l z s (v s) + squarePotential d 0 (v s) -
      squarePotential d 0 (v s))) = _
    rw [add_sub_cancel_right, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · refine .of_forall fun s => congrArg (hermitian d) ?_
    change -(Complex.I • (derivWithin (l z) (Icc 0 1) s (v s) + squarePotential d 0 (v s) -
      squarePotential d 0 (v s))) = _
    rw [add_sub_cancel_right]
    rfl

variable {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hg : IsFrameTurn (l σ) g c)
include hσ hg

/-- The commutator of the frames and the Green operator. -/
private theorem IsFrameTurn.hasCommutator :
    HasCommutator (timeGreen (intervalInverse 0 1)) (timeGreen (intervalInverse 0 1)) g c := by
  obtain ⟨T, hT⟩ := h.exists_intertwines (squarePotential d)
  obtain ⟨B, hB, hB'⟩ := h.exists_continuous_isSliceTerm (isPotential_diagI _) hT
  intro f
  refine (denseRange_squareEmb d).induction_on (p := fun f => g.compLpL 2 volume
    (timeGreen (intervalInverse 0 1) f) - timeGreen (intervalInverse 0 1) (g.compLpL 2 volume f) =
      timeGreen (intervalInverse 0 1) (c.compLpL 2 volume (timeGreen (intervalInverse 0 1) f))) f
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  obtain ⟨v, hv⟩ := h.exists_section hσ u
  have h1 : squareEmb d v = g.compLpL 2 volume (squareEmb d u) +
      c.compLpL 2 volume (sectionPath d u) := by
    obtain ⟨f, hf, h1⟩ := h.exists_modelOperator_eq hσ (hT σ hσ) hv
      (g := ((stripModel d).realises _ _ (squarePotential d) isGeneric_intervalMass
        isGeneric_intervalMass (isPotential_diagI _)).toLinearMap v) rfl
    have h2 : squareEmb d v = g.compLpL 2 volume (squareTarget d f) := by
      refine (hg.isFrameMul.compLpL_stripPath fun p hp => ?_).symm
      change -(Complex.I • _) = l σ p.1 (-(Complex.I • (f : ℝ × ℝ → Fin d → ℂ) p))
      rw [h1 p hp, map_neg]
      exact congrArg Neg.neg (DFunLike.congr_fun (h.commute σ hσ p hp) _).symm
    have h3 (t : ℝ) : g ∘L B ⟨σ, hσ⟩ t = c := by
      have h3 := hg.comp_eq (V := fun s => squarePotential d (s, t)) (β := 0)
        (fun s hs => h.commute σ hσ (s, t) ⟨hs, mem_univ t⟩) (fun {f v} _ => ?_) (hB' ⟨σ, hσ⟩ t)
          fun s hs => ?_
      · rwa [ContinuousLinearMap.zero_comp, add_zero] at h3
      · refine (Lp.coeFn_zero _ _ _).trans (.of_forall fun s => ?_)
        simp [squarePotential]
      · have h4 := (hT σ hσ).eq (s, t) ⟨hs, mem_univ t⟩
        have h5 := fderivWithin_comp_fst (h.left σ hσ).contDiffOn_limit (p := (s, t))
          ⟨hs, mem_univ t⟩
        rw [dbarField, h5, (h5 (0, 1)).trans (zero_smul ℝ (derivWithin (l σ) (Icc 0 1) s)),
          one_smul, mul_zero, add_zero] at h4
        exact h4.symm
    rw [h2, ← greenOperator_squareEmb (hB' ⟨σ, hσ⟩) hf]
    change g.compLpL 2 volume (squareEmb d u + fibreMul volume 2 (B ⟨σ, hσ⟩)
      (timeGreen (intervalInverse 0 1) (squareEmb d u))) = _
    rw [map_add, timeGreen_squareEmb]
    congr 1
    refine Lp.ext ?_
    filter_upwards [g.coeFn_compLpL (p := 2) (fibreMul volume 2 (B ⟨σ, hσ⟩) (sectionPath d u)),
      coeFn_fibreMul (B ⟨σ, hσ⟩) (sectionPath d u), c.coeFn_compLpL (p := 2) (sectionPath d u)]
      with t h4 h5 h6
    rw [h4, h5, h6]
    exact DFunLike.congr_fun (h3 t) _
  have h2 : g.compLpL 2 volume (sectionPath d u) = sectionPath d v :=
    hg.isFrameMul.compLpL_stripPath hv
  rw [timeGreen_squareEmb, h2, ← timeGreen_squareEmb, h1, map_add, add_sub_cancel_left]

/-- **Static changes of frame** are turns of the values. -/
theorem IsFrameTurn.isTurn :
    IsTurn (timeGreen (intervalInverse 0 1)) (.const ℝ g) (.const ℝ c) := by
  have h1 : IsFramePath (fun _ p => Ring.inverse (l σ p.1)) (fun _ s => Ring.inverse (l σ s))
    fun _ s => Ring.inverse (l σ s) := h.inverse hσ
  obtain ⟨g', c', -, -, h2⟩ :=
    IsFramePath.exists_isFrameTurn (l := fun _ s => Ring.inverse (l σ s)) h1
  have h3 := hg.hasCommutator h hσ
  have h4 := (h2 0).hasCommutator (l := fun _ s => Ring.inverse (l σ s)) h1
    (left_mem_Icc.2 zero_le_one)
  have hu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : IsUnit (l σ s) := (h.isUnit_end σ hσ s hs).1
  have h5 := hg.isFrameMul.comp_eq_id (h2 0).isFrameMul fun s hs =>
    Ring.mul_inverse_cancel _ (hu s hs)
  have h6 := (h2 0).isFrameMul.comp_eq_id hg.isFrameMul fun s hs =>
    Ring.inverse_mul_cancel _ (hu s hs)
  have h7 {g c : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (h : HasCommutator
      (timeGreen (intervalInverse 0 1)) (timeGreen (intervalInverse 0 1)) g c)
      (f : SquarePaths (IntervalFunctions d 0 1)) : fibreMul volume 2 (.const ℝ g)
        (timeGreen (intervalInverse 0 1) f) = timeGreen (intervalInverse 0 1)
          (fibreMul volume 2 (.const ℝ g) f + fibreMul volume 2 (.const ℝ c)
            (timeGreen (intervalInverse 0 1) f)) := by
    rw [fibreMul_const, fibreMul_const, fibreMul_const, map_add, ← h f, add_sub_cancel]
  refine ⟨h7 h3, .const ℝ (g' 0), .const ℝ (c' 0), fun _ => h5, fun _ => h6, fun _ => ?_, h7 h4⟩
  have h8 := injective_intervalInverse (d := d) zero_lt_one
  have h9 := isSymmetric_intervalInverse (d := d) zero_lt_one (subset_rfl (a := Icc (0 : ℝ) 1))
  have h10 := h3.comp h4
  rw [h5] at h10
  refine (add_comm _ _).trans (h10.eq (denseRange_timeGreen h9 h8) (injective_timeGreen h9 h8)
    fun f => ?_)
  have h11 (f : SquarePaths (IntervalFunctions d 0 1)) :
      (ContinuousLinearMap.id ℝ (IntervalFunctions d 0 1)).compLpL 2 volume f = f :=
    Lp.ext ((ContinuousLinearMap.id ℝ _).coeFn_compLpL f)
  have h12 : fibreMul volume 2 (.const ℝ (0 : IntervalFunctions d 0 1 →L[ℝ] _)) =
      (0 : PathOperator (IntervalFunctions d 0 1)) := map_zero _
  rw [h11, h11, sub_self, ← fibreMul_const, h12, zero_apply, map_zero]

end FloerAnalysis.Orientation
