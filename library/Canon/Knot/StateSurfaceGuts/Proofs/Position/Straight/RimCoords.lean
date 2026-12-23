/-
Coordinates of a slab at a point of a rim, and motions carried along charts.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.Bands
import Canon.Lemmas.KhovanovRozansky.IsotopyCalculus
import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinates at a point of a rim

At a point of the unit circle the product of the plane with the line has smooth coordinates made
of the height, the angle and the depth under the circle; in the slab they are a closed
half-space.  A motion of the model of a chart with compact support in its target is one of the
space of the chart, and a motion of the boundary plane of the half-space is damped into it.

## Main definitions

* `SkeinStructure.Guts.rimPolar`: the coordinates in the product of the plane with the line.

## Main results

* `SkeinStructure.Guts.exists_rim_chart`: the coordinates in the slab.
* `SkeinStructure.Guts.exists_chart_isotopy`: a motion carried along a chart.
* `SkeinStructure.Guts.exists_damped_isotopy`: a motion of the boundary plane damped.
-/

open Set Filter Topology Metric
open scoped ContDiff unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- The point of the slab at a height, an angle and a depth under the point `u` of the rim. -/
def rimInverse (u : ℂ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (u * (((1 - p.2 : ℝ) : ℂ) * Complex.exp ((p.1.im : ℂ) * Complex.I)), p.1.re)

/-- Height, angle and depth about the point `u` of the unit circle. -/
def rimPolar (u : ℂ) (hu : u ≠ 0) : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) where
  toFun q := ((q.2 : ℂ) + ((q.1 / u).arg : ℂ) * Complex.I, 1 - ‖q.1 / u‖)
  invFun := rimInverse u
  source := {q | 0 < (q.1 / u).re}
  target := {p | |p.1.im| < Real.pi / 2 ∧ p.2 < 1}
  map_source' q hq := by
    have h0 : q.1 / u ≠ 0 := fun h => by simp [h] at hq
    refine ⟨?_, by simpa using norm_pos_iff.2 h0⟩
    simpa using Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hq)
  map_target' p hp := by
    show 0 < (u * _ / u).re
    rw [mul_div_cancel_left₀ _ hu]
    simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_pos (by linarith [hp.2]) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hp.1))
  left_inv' q hq := by
    refine Prod.ext ?_ (by simp [rimInverse])
    simp only [rimInverse, sub_sub_cancel]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    rw [Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ hu]
  right_inv' p hp := by
    have h1 : 0 < 1 - p.2 := by linarith [hp.2]
    have hpi := abs_lt.1 hp.1
    simp only [rimInverse, mul_div_cancel_left₀ _ hu]
    refine Prod.ext ?_ ?_
    · rw [Complex.arg_real_mul _ h1, Complex.arg_exp_mul_I,
        (toIocMod_eq_self _).2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
      exact Complex.re_add_im p.1
    · simp [abs_of_pos h1, -Complex.ofReal_sub]
  open_source := isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_fst.div_const _))
  open_target := (isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
    (isOpen_lt continuous_snd continuous_const)
  continuousOn_toFun := by
    refine ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const)).prodMk
      (continuous_const.sub (continuous_fst.div_const _).norm).continuousOn
    exact fun q hq => ((Complex.continuousAt_arg (.inl hq)).comp (x := q)
      (f := fun q : ℂ × ℝ => q.1 / u) (continuous_fst.div_const u).continuousAt).continuousWithinAt
  continuousOn_invFun := Continuous.continuousOn (by unfold rimInverse; fun_prop)

theorem rimPolar_apply (u : ℂ) (hu : u ≠ 0) (q : ℂ × ℝ) :
    rimPolar u hu q = ((q.2 : ℂ) + ((q.1 / u).arg : ℂ) * Complex.I, 1 - ‖q.1 / u‖) :=
  rfl

/-- The coordinates at a point of the circle are smooth. -/
theorem contDiffOn_rimPolar (u : ℂ) (hu : u ≠ 0) :
    ContDiffOn ℝ ∞ (rimPolar u hu) (rimPolar u hu).source ∧
      ContDiffOn ℝ ∞ (rimPolar u hu).symm (rimPolar u hu).target := by
  have hfst : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => q.1 / u) (rimPolar u hu).source :=
    (contDiff_fst.div_const u).contDiffOn
  refine ⟨ContDiffOn.prodMk (ContDiffOn.add
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn ?_).mul contDiffOn_const)) ?_, ?_⟩
  · have hlog : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => Complex.log (q.1 / u)) (rimPolar u hu).source :=
      fun q hq => (((Complex.contDiffAt_log (n := ∞) (.inl hq)).restrict_scalars ℝ).comp q
        (contDiff_fst.div_const u).contDiffAt).contDiffWithinAt
    exact (Complex.imCLM.contDiff.comp_contDiffOn hlog).congr fun q _ =>
      (Complex.log_im _).symm
  · exact contDiffOn_const.sub (hfst.norm ℝ fun q hq h => by
      have : (q.1 / u).re = 0 := by simp [h]
      exact (ne_of_gt hq) this)
  · refine ContDiff.contDiffOn (ContDiff.prodMk (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_snd)).mul
        ((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp
          ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_fst)).mul
            contDiff_const)))) (Complex.reCLM.contDiff.comp contDiff_fst))

/-- The slab as a half-space near a point of a rim. -/
theorem exists_rim_chart {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ Φ : OpenPartialHomeomorph SlabModel UpperSpace,
      Φ.source = {q : SlabModel | 0 < ((q.1 : ℂ) / u).re} ∧
      Φ.target = {p : UpperSpace | |p.1.im| < Real.pi / 2 ∧ (p.2 : ℝ) < 1} ∧
      (∀ q ∈ Φ.source, ((Φ q).1, ((Φ q).2 : ℝ)) =
        rimPolar u (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)) ((q.1 : ℂ), q.2)) ∧
      ∀ p ∈ Φ.target, (((Φ.symm p).1 : ℂ), (Φ.symm p).2) = rimInverse u (p.1, p.2) := by
  classical
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  set R := rimPolar u hu0
  have hdepth : ∀ q : SlabModel, 0 ≤ 1 - ‖(q.1 : ℂ) / u‖ := fun q => by
    rw [norm_div, hu, div_one]
    linarith [mem_closedBall_zero_iff.1 q.1.2]
  have hnorm : ∀ p : UpperSpace, (p.2 : ℝ) < 1 → ‖(rimInverse u (p.1, (p.2 : ℝ))).1‖ ≤ 1 :=
    fun p hp => by
      simp only [rimInverse, norm_mul, hu, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        mul_one, one_mul, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]
      linarith [p.2.2.out]
  set z : UpperSpace → closedBall (0 : ℂ) 1 := fun p =>
    if h : ‖(rimInverse u (p.1, (p.2 : ℝ))).1‖ ≤ 1 then ⟨_, mem_closedBall_zero_iff.2 h⟩
    else ⟨0, mem_closedBall_self zero_le_one⟩
  have hz : ∀ p : UpperSpace, (p.2 : ℝ) < 1 → (z p : ℂ) = (rimInverse u (p.1, (p.2 : ℝ))).1 :=
    fun p hp => by simp [z, hnorm p hp]
  have hcopy : Continuous fun q : SlabModel => ((q.1 : ℂ), q.2) := by fun_prop
  have hlift : Continuous fun p : UpperSpace => (p.1, (p.2 : ℝ)) := by fun_prop
  let Φ : OpenPartialHomeomorph SlabModel UpperSpace :=
    { toFun := fun q => ((R ((q.1 : ℂ), q.2)).1, ⟨max (R ((q.1 : ℂ), q.2)).2 0,
        mem_Ici.2 (le_max_right _ _)⟩)
      invFun := fun p => (z p, p.1.re)
      source := {q | 0 < ((q.1 : ℂ) / u).re}
      target := {p | |p.1.im| < Real.pi / 2 ∧ (p.2 : ℝ) < 1}
      map_source' := fun q hq => by
        obtain ⟨h1, h2⟩ := R.map_source (x := ((q.1 : ℂ), q.2)) hq
        exact ⟨h1, by
          show max (R ((q.1 : ℂ), q.2)).2 0 < 1
          exact max_lt h2 one_pos⟩
      map_target' := fun p hp => by
        show 0 < ((z p : ℂ) / u).re
        rw [hz p hp.2]
        exact R.map_target (x := (p.1, (p.2 : ℝ))) hp
      left_inv' := fun q hq => by
        have hT := R.map_source (x := ((q.1 : ℂ), q.2)) hq
        have hl := R.left_inv (x := ((q.1 : ℂ), q.2)) hq
        have h2 : max (R ((q.1 : ℂ), q.2)).2 0 = (R ((q.1 : ℂ), q.2)).2 := max_eq_left (hdepth q)
        refine Prod.ext (Subtype.ext ?_) ?_
        · show ((z _ : closedBall (0 : ℂ) 1) : ℂ) = _
          rw [hz _ (by show max _ _ < (1 : ℝ); rw [h2]; exact hT.2)]
          show (rimInverse u ((R _).1, max (R ((q.1 : ℂ), q.2)).2 0)).1 = _
          rw [h2]
          exact congrArg Prod.fst hl
        · have h3 := congrArg Prod.snd hl
          exact h3
      right_inv' := fun p hp => by
        have hr := R.right_inv (x := (p.1, (p.2 : ℝ))) hp
        have he : (((z p : closedBall (0 : ℂ) 1) : ℂ), p.1.re) = rimInverse u (p.1, (p.2 : ℝ)) :=
          Prod.ext (hz p hp.2) rfl
        have hr2 : R (((z p : closedBall (0 : ℂ) 1) : ℂ), p.1.re) = (p.1, (p.2 : ℝ)) := by
          rw [he]
          exact hr
        refine Prod.ext (show (R (((z p : closedBall (0 : ℂ) 1) : ℂ), p.1.re)).1 = p.1 by rw [hr2])
          (Subtype.ext ?_)
        show max (R (((z p : closedBall (0 : ℂ) 1) : ℂ), p.1.re)).2 0 = _
        rw [hr2]
        exact max_eq_left p.2.2
      open_source := R.open_source.preimage hcopy
      open_target := R.open_target.preimage hlift
      continuousOn_toFun := by
        have h := R.continuousOn.comp hcopy.continuousOn
          (t := R.source) (s := {q : SlabModel | 0 < ((q.1 : ℂ) / u).re}) fun q hq => hq
        refine (continuous_fst.comp_continuousOn h).prodMk ?_
        exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
          ((continuous_snd.max continuous_const).comp_continuousOn h)
      continuousOn_invFun := by
        refine ContinuousOn.prodMk ?_ (by fun_prop)
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
        exact (Continuous.continuousOn (by unfold rimInverse; fun_prop :
          Continuous fun p : UpperSpace => (rimInverse u (p.1, (p.2 : ℝ))).1)).congr
            fun p hp => hz p hp.2 }
  refine ⟨Φ, rfl, rfl, fun q hq => ?_, fun p hp => Prod.ext (hz p hp.2) rfl⟩
  exact Prod.ext rfl (max_eq_left (hdepth q))

/-- A motion of the model of a chart with compact support in the target is a motion of the space
of the chart, and so is its inverse. -/
theorem exists_chart_isotopy {M E : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace E]
    [T2Space E] (Φ : OpenPartialHomeomorph M E) {g : I → E ≃ₜ E}
    (hg : Continuous fun p : I × E => g p.1 p.2) (hg0 : g 0 = Homeomorph.refl E) {C : Set E}
    (hC : IsCompact C) (hCt : C ⊆ Φ.target) (hout : ∀ t, ∀ p ∉ C, g t p = p) :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ t, ∀ x ∈ Φ.source, H t x ∈ Φ.source ∧ Φ (H t x) = g t (Φ x)) ∧
      ∀ t, ∀ x ∉ Φ.symm '' C, H t x = x := by
  classical
  have hout' : ∀ t, ∀ p ∉ C, (g t).symm p = p := fun t p hp =>
    (g t).injective (by rw [(g t).apply_symm_apply, hout t p hp])
  have hin : ∀ f : E ≃ₜ E, (∀ p ∉ C, f p = p) → ∀ p ∈ C, f p ∈ C := fun f hf p hp => by
    by_contra h
    exact h ((f.injective (hf _ h)).symm ▸ hp)
  have hmaps : ∀ f : E ≃ₜ E, (∀ p ∉ C, f p = p) → ∀ p ∈ Φ.target, f p ∈ Φ.target :=
    fun f hf p hp => by
      by_cases h : p ∈ C
      exacts [hCt (hin f hf p h), (hf p h).symm ▸ hp]
  set act : (E → E) → M → M := fun f x => if x ∈ Φ.source then Φ.symm (f (Φ x)) else x with hact
  have hinv : ∀ f : E ≃ₜ E, (∀ p ∉ C, f p = p) → ∀ x, act f.symm (act f x) = x := fun f hf x => by
    by_cases hx : x ∈ Φ.source
    · have h := hmaps f hf _ (Φ.map_source hx)
      simp [hact, hx, Φ.map_target h, Φ.right_inv h, Φ.left_inv hx]
    · simp [hact, hx]
  have hc : ∀ f : E ≃ₜ E, (∀ p ∉ C, f p = p) → Continuous (act f) := fun f hf =>
    (Φ.continuous_extend_id hC hCt (T := Unit) (G := fun _ => f) (f.continuous.comp continuous_snd)
      (fun _ => hf) fun _ => hin f hf).comp (continuous_const.prodMk continuous_id : Continuous
        fun x : M => ((), x))
  let H : I → M ≃ₜ M := fun t =>
    { toFun := act (g t)
      invFun := act (g t).symm
      left_inv := hinv _ (hout t)
      right_inv := fun x => by simpa using hinv _ (hout' t) x
      continuous_toFun := hc _ (hout t)
      continuous_invFun := hc _ (hout' t) }
  refine ⟨H, Φ.continuous_extend_id hC hCt hg hout fun t => hin _ (hout t),
    Homeomorph.ext fun x => ?_, fun t x hx => ?_, fun t x hx => ?_⟩
  · show act (g 0) x = x
    by_cases hx : x ∈ Φ.source <;> simp [hact, hx, hg0]
  · have h := hmaps _ (hout t) _ (Φ.map_source hx)
    show act (g t) x ∈ Φ.source ∧ Φ (act (g t) x) = _
    simp [hact, hx, Φ.map_target h, Φ.right_inv h]
  · show act (g t) x = x
    by_cases hxs : x ∈ Φ.source
    · have hC' : Φ x ∉ C := fun h => hx ⟨Φ x, h, Φ.left_inv hxs⟩
      simp [hact, hxs, hout t _ hC']
    · simp [hact, hxs]

/-- A motion of the boundary plane with compact support, damped into the half-space: at full
strength on the boundary and still beyond a given depth. -/
theorem exists_damped_isotopy {k : I → ℂ ≃ₜ ℂ} (hk : Continuous fun p : I × ℂ => k p.1 p.2)
    (hk0 : k 0 = Homeomorph.refl ℂ) {C : Set ℂ} (hC : IsCompact C)
    (hout : ∀ t, ∀ a ∉ C, k t a = a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : I → UpperSpace ≃ₜ UpperSpace) (s : I → ℝ → I),
      Continuous (fun p : I × UpperSpace => g p.1 p.2) ∧ g 0 = Homeomorph.refl UpperSpace ∧
      (∀ t p, g t p = (k (s t p.2) p.1, p.2)) ∧ (∀ t, s t 0 = t) ∧
      ∀ t, ∀ p : UpperSpace, p ∉ C ×ˢ ((fun b : Ici (0 : ℝ) => (b : ℝ)) ⁻¹' Icc 0 δ) →
        g t p = p := by
  set s : I → ℝ → I := fun t b =>
    projIcc 0 1 zero_le_one ((t : ℝ) * (1 - b / δ)) with hs
  have hsc : Continuous fun p : I × ℝ => s p.1 p.2 :=
    continuous_projIcc.comp (by fun_prop)
  have hs0 : ∀ b, s 0 b = 0 := fun b => by simp [hs, projIcc_left]
  have hsδ : ∀ t b, δ < b → s t b = 0 := fun t b hb => by
    have : (1 - b / δ) < 0 := by rw [sub_neg, one_lt_div hδ]; exact hb
    exact projIcc_of_le_left zero_le_one (mul_nonpos_of_nonneg_of_nonpos t.2.1 this.le)
  obtain ⟨R, hR⟩ := hC.isBounded.subset_ball 0
  have hinv : Continuous fun p : I × ℂ => (k p.1).symm p.2 :=
    KhovanovRozansky.IsotopyCalculus.continuous_symm_of_fixes k hk (U := ball 0 R)
      (B := closedBall 0 R) isOpen_ball (isCompact_closedBall 0 R) ball_subset_closedBall
      fun t q hq => hout t q fun h => hq (hR h)
  have hsc' : ∀ t, Continuous fun p : UpperSpace => s t p.2 := fun t =>
    hsc.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  refine ⟨fun t => ⟨⟨fun p => (k (s t p.2) p.1, p.2), fun p => ((k (s t p.2)).symm p.1, p.2),
    fun p => by simp, fun p => by simp⟩, (hk.comp ((hsc' t).prodMk continuous_fst)).prodMk
    continuous_snd, (hinv.comp ((hsc' t).prodMk continuous_fst)).prodMk continuous_snd⟩, s,
    (hk.comp ((hsc.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd)))).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd), Homeomorph.ext fun p => ?_, fun t p => rfl,
    fun t => by simp [hs], fun t p hp => ?_⟩
  · show (k (s 0 p.2) p.1, p.2) = p
    rw [hs0, hk0]
    rfl
  · show (k (s t p.2) p.1, p.2) = p
    rw [mem_prod, not_and_or, mem_preimage, mem_Icc, not_and_or] at hp
    rcases hp with h | h | h
    · rw [hout _ _ h]
    · exact absurd p.2.2.out h
    · rw [hsδ t _ (not_le.1 h), hk0]
      rfl

end SkeinStructure.Guts

end
