/-
Isolated points of a continuous solution in the plane are removable.
-/
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FloerAnalysis.REG.Interior
import Canon.Lemmas.FloerAnalysis.REG.Removal.Gluing

/-!
# Removable points in the plane

A continuous map of the plane that solves `∂u/∂s + C (z, u) ∂u/∂t = 0` off one point is smooth there
and solves the equation there.  The pair of `u (z₀ + z)` and `u (z₀ + flipS z)` is smooth inside a
half rectangle and both agree on its edge, so the pair is smooth up to the edge.

## Main results

* `FloerAnalysis.contDiffAt_of_forall_ne`.
-/

open Set Metric Filter
open scoped ContDiff Topology

namespace FloerAnalysis

/-- **Removable points.**  See the description of the file. -/
theorem contDiffAt_of_forall_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : (ℝ × ℝ) × E → E →L[ℝ] E} {u : ℝ × ℝ → E} {z₀ : ℝ × ℝ} {r : ℝ}
    {O : Set E} (hr : 0 < r) (hO : IsOpen O) (hC : ContDiffOn ℝ ∞ C (closedBall z₀ r ×ˢ O))
    (hsq : ∀ x ∈ closedBall z₀ r ×ˢ O, ∀ w, C x (C x w) = -w)
    (hu : ContinuousOn u (closedBall z₀ r)) (huO : MapsTo u (closedBall z₀ r) O)
    (hsol : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → ContDiffAt ℝ ∞ u z ∧
      fderiv ℝ u z (1, 0) + C (z, u z) (fderiv ℝ u z (0, 1)) = 0) :
    ContDiffAt ℝ ∞ u z₀ ∧ fderiv ℝ u z₀ (1, 0) + C (z₀, u z₀) (fderiv ℝ u z₀ (0, 1)) = 0 := by
  have hflip : ∀ {ζ : ℝ × ℝ}, ζ ∈ closedRect r r →
      z₀ + ζ ∈ closedBall z₀ r ∧ z₀ + flipS ζ ∈ closedBall z₀ r := fun {ζ} hζ => by
    have h : ‖ζ‖ ≤ r := max_le (abs_le.2 ⟨by linarith [hζ.1.1], hζ.1.2⟩) (abs_le.2 hζ.2)
    simpa [dist_eq_norm, norm_flipS_apply] using h
  have hne : ∀ {ζ : ℝ × ℝ}, ζ ∈ openRect r r → z₀ + ζ ≠ z₀ ∧ z₀ + flipS ζ ≠ z₀ := fun {ζ} hζ => by
    have h : 0 < ζ.1 := hζ.1.1
    constructor <;> intro he <;> have := congrArg Prod.fst he <;>
      simp [flipS_apply] at this <;> linarith
  set A : (ℝ × ℝ) × E × E → E × E →L[ℝ] E × E :=
    doubledCoeff (fun _ : Unit => C) ((), z₀) with hA
  have hAd : ContDiffOn ℝ ∞ A (closedRect r r ×ˢ O ×ˢ O) := by
    have h₁ : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × E × E => C (z₀ + x.1, x.2.1))
        (closedRect r r ×ˢ O ×ˢ O) :=
      hC.comp ((contDiff_const.add contDiff_fst).prodMk
        (contDiff_fst.comp contDiff_snd)).contDiffOn fun x hx => ⟨(hflip hx.1).1, hx.2.1⟩
    have h₂ : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × E × E => -C (z₀ + flipS x.1, x.2.2))
        (closedRect r r ×ˢ O ×ˢ O) :=
      (hC.comp ((contDiff_const.add (flipS.contDiff.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn fun x hx => ⟨(hflip hx.1).2, hx.2.2⟩).neg
    exact ((ContinuousLinearMap.prodMapL ℝ E E E E).contDiff.comp_contDiffOn (h₁.prodMk h₂)).congr
      fun x _ => by simp [hA, doubledCoeff]
  have hAsq : ∀ x ∈ closedRect r r ×ˢ O ×ˢ O, ∀ w, A x (A x w) = -w := fun x hx w => by
    refine Prod.ext (hsq _ ⟨(hflip hx.1).1, hx.2.1⟩ w.1) ?_
    simpa [hA, doubledCoeff] using hsq _ ⟨(hflip hx.1).2, hx.2.2⟩ w.2
  have hz₀ : z₀ ∈ closedBall z₀ r := mem_closedBall_self hr.le
  have hinj : ∀ w, (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) w = 0 →
      (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
        (A ((0, 0), doubledMap (fun _ : Unit => u) ((), z₀) (0, 0)) w) = 0 → w = 0 := by
    intro w h1 h2
    have h0 : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := rfl
    simp only [hA, doubledCoeff, doubledMap, h0, map_zero, add_zero, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd, neg_apply,
      sub_neg_eq_add] at h1 h2
    rw [sub_eq_zero] at h1
    rw [← h1, ← two_smul ℝ, smul_eq_zero] at h2
    have h3 := congrArg (C (z₀, u z₀)) (h2.resolve_left two_ne_zero)
    rw [hsq _ ⟨hz₀, huO hz₀⟩, map_zero, neg_eq_zero] at h3
    exact Prod.ext h3 (h1.symm.trans h3)
  have hderiv : ∀ ζ ∈ openRect r r, HasFDerivAt (doubledMap (fun _ : Unit => u) ((), z₀))
      ((fderiv ℝ u (z₀ + ζ)).prod ((fderiv ℝ u (z₀ + flipS ζ)).comp flipS)) ζ := fun ζ hζ => by
    have hf := hflip (openRect_subset_closedRect hζ)
    have h1 := hasFDerivAt_comp_translate (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (z := ζ) (c := z₀)
      (u := u) ((hsol _ hf.1 (hne hζ).1).1.differentiableAt (by simp))
    have h2 := hasFDerivAt_comp_translate flipS (z := ζ) (c := z₀) (u := u)
      ((hsol _ hf.2 (hne hζ).2).1.differentiableAt (by simp))
    exact HasFDerivAt.prodMk (by simpa using h1) h2
  obtain ⟨r', hr', hsm⟩ := exists_contDiffOn_closedRect
    (P := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
    (hO.prod hO) hr hr (A := A) (B := 0)
    (u := doubledMap (fun _ : Unit => u) ((), z₀)) hAd contDiffOn_const hAsq hinj
    ((hu.comp (by fun_prop) fun ζ hζ => (hflip hζ).1).prodMk
      (hu.comp (by fun_prop) fun ζ hζ => (hflip hζ).2))
    (fun ζ hζ => ⟨huO (hflip hζ).1, huO (hflip hζ).2⟩)
    (fun ζ hζ => by
      have hf := hflip (openRect_subset_closedRect hζ)
      exact (ContDiffAt.prodMk
        ((hsol _ hf.1 (hne hζ).1).1.comp ζ (contDiffAt_const.add contDiffAt_id))
        ((hsol _ hf.2 (hne hζ).2).1.comp ζ
          (contDiffAt_const.add flipS.contDiff.contDiffAt))).contDiffWithinAt)
    (fun ζ hζ => by
      have hf := hflip (openRect_subset_closedRect hζ)
      have hf1 : flipS ((1, 0) : ℝ × ℝ) = -(1, 0) := by simp [flipS_apply]
      have hf2 : flipS ((0, 1) : ℝ × ℝ) = (0, 1) := by simp [flipS_apply]
      simp only [dirDeriv]
      rw [(hderiv ζ hζ).fderiv]
      simp only [hA, doubledCoeff, doubledMap, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
        Prod.mk_add_mk, neg_apply, hf1, hf2, map_neg, Pi.zero_apply]
      rw [← neg_add, (hsol _ hf.1 (hne hζ).1).2, (hsol _ hf.2 (hne hζ).2).2, neg_zero]
      rfl)
    (fun t _ => by simp [doubledMap, flipS_apply])
  set Q := ball z₀ (min r r') with hQ
  have hQr : Q ⊆ closedBall z₀ r :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  have hcoord : ∀ w ∈ Q, |w.1 - z₀.1| ≤ r' ∧ |w.2 - z₀.2| ≤ r' := fun w hw => by
    have h := (mem_ball.1 hw).le.trans (min_le_right r r')
    rwa [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h
  have hQsm : ContDiffOn ℝ ∞ u Q := by
    refine contDiffOn_of_halves isOpen_ball (mem_ball_self (lt_min hr hr'))
      (fun w hw => (hsol w (hQr hw.1) hw.2).1.contDiffWithinAt) ?_ ?_
    · refine (contDiff_fst.comp_contDiffOn (hsm.comp
        (contDiff_id.sub (contDiff_const (c := z₀))).contDiffOn
        (s := Q ∩ Ici z₀.1 ×ˢ univ) fun w hw => ⟨⟨sub_nonneg.2 hw.2.1,
          (le_abs_self _).trans (hcoord w hw.1).1⟩, abs_le.1 (hcoord w hw.1).2⟩)).congr
        fun w _ => ?_
      simp [doubledMap]
    · refine (contDiff_snd.comp_contDiffOn (hsm.comp (flipS.contDiff.comp
        (contDiff_id.sub (contDiff_const (c := z₀)))).contDiffOn
          (s := Q ∩ Iic z₀.1 ×ˢ univ) fun w hw => ?_)
        ).congr fun w _ => ?_
      · obtain ⟨hw1, hw2⟩ := hcoord w hw.1
        have hle : w.1 ≤ z₀.1 := hw.2.1
        have hw1' := (abs_le.1 hw1).1
        simp only [Function.comp_apply, id, flipS_apply, Prod.fst_sub, Prod.snd_sub]
        exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hw2⟩
      · have hfl : ∀ x : ℝ × ℝ, flipS (flipS x) = x := fun x => by
          ext <;> simp [flipS_apply]
        simp [doubledMap, hfl]
  have hQ0 : Q ∈ 𝓝 z₀ := ball_mem_nhds _ (lt_min hr hr')
  refine ⟨hQsm.contDiffAt hQ0, ?_⟩
  have hF : ContinuousAt (fun w => fderiv ℝ u w (1, 0) + C (w, u w) (fderiv ℝ u w (0, 1))) z₀ := by
    have hD1 := (hQsm.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt hQ0
    have hCc : ContinuousAt (fun w => C (w, u w)) z₀ := ContinuousOn.continuousAt
      (hC.continuousOn.comp (continuousOn_id.prodMk hQsm.continuousOn) fun w hw =>
        ⟨hQr hw, huO (hQr hw)⟩) hQ0
    exact (hD1.clm_apply continuousAt_const).add
      (hCc.clm_apply (hD1.clm_apply continuousAt_const))
  refine tendsto_nhds_unique (hF.tendsto.mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hQ0, self_mem_nhdsWithin] with w hw hw'
  exact (hsol w (hQr hw) hw').2.symm

end FloerAnalysis
