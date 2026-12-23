/-
An insertion splits off a normal insertion at one of its zeros.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Carry
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NoZero
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NormalZero
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.ZeroLine

/-!
# Splitting off one zero

An insertion with zeros `p 0, p 1, …` is an insertion with the zeros `p 1, …` after the normal
insertion at `p 0` after a change of frame.

## Main results

* `FloerAnalysis.Orientation.eq_of_comp`: the equation of a left factor.
* `FloerAnalysis.Orientation.IsInsertion.exists_factor`: the splitting.
-/

open Set Filter Topology HeegaardFloer
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- When a product and its right factor intertwine at a point where the right factor is
invertible, the left factor intertwines there. -/
theorem eq_of_comp {S S₁ S₂ L N C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ}
    (hq : q ∈ strip) (hL : ContDiffOn ℝ ∞ L strip) (hN : ContDiffOn ℝ ∞ N strip)
    (hLc : Commute (L q) (Gauge.mulI d)) (he : EqOn C (fun x => L x * N x) strip)
    (hu : IsUnit (N q)) (eN : dbarField N q + S₁ q * N q = N q * S q)
    (eC : dbarField C q + S₂ q * C q = C q * S q) :
    dbarField L q + S₂ q * L q = L q * S₁ q := by
  have hd : dbarField C q = dbarField (fun x => L x * N x) q := by
    simp only [dbarField, fderivWithin_congr he (he hq)]
  rw [hd, dbarField_mul hq hL hN hLc, he hq, mul_assoc (L q), ← eN, mul_add] at eC
  refine hu.mul_left_injective ?_
  show (dbarField L q + S₂ q * L q) * N q = L q * S₁ q * N q
  rw [← sub_eq_zero] at eC ⊢
  rw [← eC]
  noncomm_ring

/-- Smooth fields have smooth `∂̄`. -/
theorem contDiffOn_dbarField {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : ContDiffOn ℝ ∞ M strip) : ContDiffOn ℝ ∞ (dbarField M) strip :=
  ((hM.fderivWithin uniqueDiffOn_strip le_rfl).clm_apply contDiffOn_const).add
    (contDiffOn_const.clm_comp
      ((hM.fderivWithin uniqueDiffOn_strip le_rfl).clm_apply contDiffOn_const))

variable [NeZero d]

/-- The field made from `M G` near the zero that goes with the first column. -/
def reducedField (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r : ℂ) (f : Fin d → ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  B * (1 - firstEntry d 1) +
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) 0).smulRight f).restrictScalars ℝ
      * firstEntry d r

/-- The reduced field applied. -/
theorem reducedField_apply (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r : ℂ) (f y : Fin d → ℂ) :
    reducedField B r f y = B (y - Pi.single 0 (y 0)) + (r * y 0) • f := by
  have h1 : firstEntry d 1 y = Pi.single 0 (y 0) := funext fun k => by
    rw [firstEntry_apply, one_mul, Pi.single_apply]
  show B (y - firstEntry d 1 y) + firstEntry d r y 0 • f = _
  rw [h1, firstEntry_apply, if_pos rfl]

/-- It is complex linear. -/
theorem commute_reducedField {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : Commute B (Gauge.mulI d)) (r : ℂ) (f : Fin d → ℂ) :
    Commute (reducedField B r f) (Gauge.mulI d) :=
  commute_mulI_iff.2 fun y => by
    rw [reducedField_apply, reducedField_apply, Pi.smul_apply, Pi.single_smul', ← smul_sub,
      map_complex_smul hB, smul_add, smul_eq_mul, smul_smul]
    ring_nf

namespace IsInsertion

variable {n : ℕ} {a b : Fin d → ℝ} {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : Fin (n + 1) → ℝ × ℝ} {v : Fin (n + 1) → (Fin d → ℂ) →L[ℝ] ℂ}

set_option maxHeartbeats 800000 in
-- three insertions are built at once
/-- **Splitting off one zero.** -/
theorem exists_factor (h : IsInsertion a b S S' M p v) :
    ∃ (H A S₀ S₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (v₁ : (Fin d → ℂ) →L[ℝ] ℂ),
      IsInsertion a b S S₀ H (Fin.elim0 : Fin 0 → ℝ × ℝ) Fin.elim0 ∧
      IsInsertion a b S₀ S₁ (normalField d (p 0)) (fun _ : Fin 1 => p 0) (fun _ => v₁) ∧
      IsInsertion a (shiftEnd ((1 : ℕ) : ℤ) b) S₁ S' A (p ∘ Fin.succ) (v ∘ Fin.succ) ∧
      (∀ q ∈ strip, M q = A q * (normalField d (p 0) q * H q)) ∧
      ∀ w, v 0 w = v₁ (Ring.inverse (A (p 0)) w) := by
  obtain ⟨f, w, r, hwc, hrc, hf, hr, hseg, hline⟩ := h.exists_zeroLine 0
  set p₀ := p 0 with hp₀
  have hp : p₀.1 ∈ Ioo (0 : ℝ) 1 := (h.interior 0).1
  obtain ⟨hps, hnhds⟩ := h.mem_strip 0
  obtain ⟨G, hG, hGw⟩ := exists_change_column hwc hp hseg
  set H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => Ring.inverse (G q)
  have hH : IsChange H := hG.inverse
  set S₀ := changePotential H S
  have hS₀ : IsPotential a b S₀ := hH.isPotential h.potential
  set D := normalField d p₀
  have hn₁ := isInsertion_normal a b hp
  have hDu : ∀ q ∈ strip, q ≠ p₀ → IsUnit (D q) := fun q hq hne =>
    hn₁.isUnit hq fun ⟨_, e⟩ => hne e.symm
  set MG : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => M q * G q
  have hMGc : ∀ q ∈ strip, Commute (MG q) (Gauge.mulI d) := fun q hq =>
    (h.commute hq).mul_left (hG.commute q hq)
  have hMGs : ContDiffOn ℝ ∞ MG strip := h.contDiffOn.clm_comp hG.contDiffOn
  have hMH : EqOn M (fun q => MG q * H q) strip := fun q hq => by
    show M q = M q * G q * Ring.inverse (G q)
    rw [mul_assoc, Ring.mul_inverse_cancel _ (hG.isUnit q hq), mul_one]
  have hMG : ∀ q ∈ strip, dbarField MG q + S' q * MG q = MG q * S₀ q := fun q hq =>
    eq_of_comp hq hMGs hH.contDiffOn (hMGc q hq) hMH (hH.isUnit q hq)
      ((intertwines_changePotential hH.contDiffOn hH.commute hH.isUnit).eq q hq)
      (h.intertwines.eq q hq)
  -- the left factor
  have hloc : ∀ᶠ q in 𝓝 p₀, q ∈ strip ∧ reducedField (MG q) (r q) f * D q = MG q := by
    filter_upwards [hline, hGw, hnhds] with q e eG hq
    refine ⟨hq, ContinuousLinearMap.ext fun y => ?_⟩
    show reducedField (MG q) (r q) f (D q y) = MG q y
    have h0 : MG q (Pi.single 0 1) = (zeroFunction p₀ q * r q) • f := by
      show M q (G q (Pi.single 0 1)) = _
      rw [eG, e]
    have h1 : D q y - Pi.single 0 (D q y 0) = y - y 0 • Pi.single 0 1 := funext fun k => by
      simp only [D, Pi.sub_apply, Pi.smul_apply, normalField_apply, Pi.single_apply, smul_eq_mul]
      split <;> simp [*]
    rw [reducedField_apply, h1, map_sub, map_complex_smul (hMGc q hq), h0, normalField_apply,
      if_pos rfl, smul_smul, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    ring_nf
    simp
  classical
  set A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    if q = p₀ then reducedField (MG p₀) (r p₀) f else MG q * Ring.inverse (D q) with hA
  have hA0 : A p₀ = reducedField (MG p₀) (r p₀) f := if_pos rfl
  have hA1 : ∀ q, q ≠ p₀ → A q = MG q * Ring.inverse (D q) := fun q hq => if_neg hq
  have hAD : ∀ q ∈ strip, A q * D q = MG q := fun q hq => by
    by_cases hne : q = p₀
    · rw [hne, hA0]
      exact hloc.self_of_nhds.2
    · rw [hA1 q hne, mul_assoc, Ring.inverse_mul_cancel _ (hDu q hq hne), mul_one]
  have hAloc : A =ᶠ[𝓝 p₀] fun q => reducedField (MG q) (r q) f := by
    filter_upwards [hloc] with q hq
    by_cases hne : q = p₀
    · rw [hne, hA0]
    · exact (hDu q hq.1 hne).mul_left_injective ((hAD q hq.1).trans hq.2.symm)
  have hAc : ∀ q ∈ strip, Commute (A q) (Gauge.mulI d) := fun q hq => by
    by_cases hne : q = p₀
    · rw [hne, hA0]
      exact commute_reducedField (hMGc _ hps) _ _
    · rw [hA1 q hne]
      exact (hMGc q hq).mul_left (commute_inverse (hn₁.commute hq) (hDu q hq hne))
  have hAs : ContDiffOn ℝ ∞ A strip := fun q hq => by
    by_cases hne : q = p₀
    · subst hne
      have hsm : ContDiffWithinAt ℝ ∞ (fun x => reducedField (MG x) (r x) f) strip p₀ :=
        ((hMGs p₀ hps).clm_comp contDiffWithinAt_const).add
          (contDiffWithinAt_const.clm_comp ((firstEntry d).contDiff.comp hrc).contDiffWithinAt)
      exact hsm.congr_of_eventuallyEq (hAloc.filter_mono nhdsWithin_le_nhds) hA0
    · obtain ⟨u, hu⟩ := hDu q hq hne
      have hsm : ContDiffWithinAt ℝ ∞ (fun x => MG x * Ring.inverse (D x)) strip q :=
        (hMGs q hq).clm_comp ((hu ▸ u.contDiffAt_ringInverse).comp_contDiffWithinAt q
          (hn₁.contDiffOn q hq))
      exact hsm.congr_of_eventuallyEq (((eventually_ne_nhds hne).mono fun x hx => hA1 x hx)
        |>.filter_mono nhdsWithin_le_nhds) (hA1 q hne)
  have hAu : IsUnit (A p₀) := by
    refine ContinuousLinearMap.isUnit_iff_bijective.2 ?_
    have hsurj : Function.Surjective (A p₀) := fun u => by
      obtain ⟨x, hx⟩ := (h.eq_zero_iff 0 (u - v 0 u • f)).1 (by
        rw [map_sub, h.apply_smul, hf, mul_one, sub_self])
      set z := Ring.inverse (G p₀) x
      have hz : MG p₀ z = u - v 0 u • f := by
        show M p₀ (G p₀ (Ring.inverse (G p₀) x)) = _
        rw [← hx]
        exact congrArg _ (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit _ hps)) x)
      have he : MG p₀ (Pi.single 0 1) = 0 := by
        show M p₀ (G p₀ (Pi.single 0 1)) = 0
        rw [hGw.self_of_nhds, hline.self_of_nhds,
          (zeroFunction_eq_zero_iff hp ⟨hp.1.le, hp.2.le⟩).2 rfl, zero_mul, zero_smul]
      refine ⟨z + (v 0 u / r p₀ - z 0) • Pi.single 0 1, ?_⟩
      have hy : (z + (v 0 u / r p₀ - z 0) • (Pi.single 0 1 : Fin d → ℂ)) 0 = v 0 u / r p₀ := by
        simp
      rw [hA0, reducedField_apply, hy, map_sub, map_add, map_complex_smul (hMGc _ hps), he,
        smul_zero, add_zero, show (Pi.single 0 (v 0 u / r p₀) : Fin d → ℂ) =
          (v 0 u / r p₀) • Pi.single 0 1 by rw [← Pi.single_smul', smul_eq_mul, mul_one],
        map_complex_smul (hMGc _ hps), he, smul_zero, sub_zero, hz, mul_div_cancel₀ _ hr,
        sub_add_cancel]
    exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  set v₁ : (Fin d → ℂ) →L[ℝ] ℂ := (v 0).comp (A p₀)
  have hv₁ : ∀ y, v₁ y = r p₀ * y 0 := fun y => by
    show v 0 (A p₀ y) = _
    rw [hA0, reducedField_apply, map_add,
      show v 0 (MG p₀ (y - Pi.single 0 (y 0))) = 0 from (h.eq_zero_iff 0 _).2 ⟨_, rfl⟩, zero_add,
      h.apply_smul, hf, mul_one]
  -- the potential in between
  set S₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    if q = p₀ then Ring.inverse (A p₀) * (dbarField A p₀ + S' p₀ * A p₀)
    else changePotential D S₀ q with hS₁
  have hAeq : ∀ q ∈ strip, dbarField A q + S' q * A q = A q * S₁ q := fun q hq => by
    by_cases hne : q = p₀
    · rw [hne, show S₁ p₀ = _ from if_pos rfl, ← mul_assoc, Ring.mul_inverse_cancel _ hAu, one_mul]
    · refine eq_of_comp hq hAs hn₁.contDiffOn (hAc q hq) (fun x hx => (hAD x hx).symm)
        (hDu q hq hne) ?_ (hMG q hq)
      rw [show S₁ q = _ from if_neg hne, changePotential, mul_assoc,
        Ring.inverse_mul_cancel _ (hDu q hq hne), mul_one, add_sub_cancel]
  have hDeq : ∀ q ∈ strip, dbarField D q + S₁ q * D q = D q * S₀ q := fun q hq => by
    by_cases hne : q = p₀
    · have e := hMG q hq
      have hd : dbarField MG q = dbarField (fun x => A x * D x) q := by
        simp only [dbarField, fderivWithin_congr (fun x hx => (hAD x hx).symm) (hAD q hq).symm]
      rw [hd, dbarField_mul hq hAs hn₁.contDiffOn (hAc q hq), ← hAD q hq] at e
      refine (hne.symm ▸ hAu : IsUnit (A q)).mul_right_injective ?_
      show A q * (dbarField D q + S₁ q * D q) = A q * (D q * S₀ q)
      rw [mul_add, ← mul_assoc (A q) (S₁ q), ← hAeq q hq, ← mul_assoc (A q) (D q), ← e]
      noncomm_ring
    · rw [show S₁ q = _ from if_neg hne, changePotential, mul_assoc,
        Ring.inverse_mul_cancel _ (hDu q hq hne), mul_one, add_sub_cancel]
  have hS₁s : ContDiffOn ℝ ∞ S₁ strip := fun q hq => by
    by_cases hne : q = p₀
    · subst hne
      obtain ⟨u, hu⟩ := hAu
      have hi : ContDiffWithinAt ℝ ∞ (fun x => Ring.inverse (A x)) strip p₀ :=
        (hu ▸ u.contDiffAt_ringInverse).comp_contDiffWithinAt p₀ (hAs p₀ hps)
      refine (hi.mul ((contDiffOn_dbarField hAs p₀ hps).add
        ((h.potential'.contDiffOn p₀ hps).mul (hAs p₀ hps)))).congr_of_eventuallyEq ?_ (if_pos rfl)
      filter_upwards [self_mem_nhdsWithin,
        (hAs p₀ hps).continuousWithinAt.eventually (Units.isOpen.mem_nhds ⟨u, hu⟩)] with x hx hxu
      rw [hAeq x hx, ← mul_assoc, Ring.inverse_mul_cancel _ hxu, one_mul]
    · obtain ⟨u, hu⟩ := hDu q hq hne
      have hi : ContDiffWithinAt ℝ ∞ (fun x => Ring.inverse (D x)) strip q :=
        (hu ▸ contDiffAt_ringInverse ℝ u).comp_contDiffWithinAt q (hn₁.contDiffOn q hq)
      have hsm : ContDiffWithinAt ℝ ∞ (changePotential D S₀) strip q :=
        (((hn₁.contDiffOn q hq).clm_comp (hS₀.contDiffOn q hq)).sub
          (contDiffOn_dbarField hn₁.contDiffOn q hq)).clm_comp hi
      exact hsm.congr_of_eventuallyEq (((eventually_ne_nhds hne).mono fun x hx => if_neg hx)
        |>.filter_mono nhdsWithin_le_nhds) (if_neg hne)
  have hlate : ∀ (σ : ℤˣ) (q : ℝ × ℝ), |p₀.2| + 1 ≤ ((σ : ℤ) : ℝ) * q.2 → q ≠ p₀ := by
    intro σ q hq e
    rw [e] at hq
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hq <;>
      linarith [le_abs_self p₀.2, neg_le_abs p₀.2]
  have hend : ∀ (σ : ℤˣ) (m : ℤ), EndLimit D (zeroRotation d m) σ →
      ∀ e, EndLimit S₀ (fun _ => diagI e) σ → EndLimit S₁ (fun _ => diagI (shiftEnd m e)) σ :=
    fun σ m hD e hS => (endLimit_changePotential hD hS).congr (T₀ := |p₀.2| + 1)
      fun q _ hq => if_neg (hlate σ q hq)
  have hS₁p : IsPotential a (shiftEnd ((1 : ℕ) : ℤ) b) S₁ :=
    isPotential_of_endLimits hS₁s
      ((hend (-1) 0 hn₁.endLimit_left a hS₀.endLimit_left).congr_limit fun _ _ => by
        rw [shiftEnd_zero])
      (hend 1 _ hn₁.endLimit_right b hS₀.endLimit_right)
  have hAend : ∀ (σ : ℤˣ) (i j : ℤ), EndLimit M (zeroRotation d i) σ →
      EndLimit D (zeroRotation d j) σ → EndLimit A (zeroRotation d (i - j)) σ :=
    fun σ i j hM hD => (((hM.mul (hG.endLimit σ)).mul
      (hD.inverse fun s _ => isUnit_zeroRotation j s)).congr (T₀ := |p₀.2| + 1)
        fun q _ hq => hA1 q (hlate σ q hq)).congr_limit fun s _ => by
      simp only [mul_one, inverse_zeroRotation, zeroRotation_mul, ← sub_eq_add_neg]
  have hp₀succ : ∀ k : Fin n, p k.succ ≠ p₀ := fun k e =>
    Fin.succ_ne_zero k (h.injective e)
  have hrange : ∀ k : Fin n, range (A (p k.succ)) = range (M (p k.succ)) := fun k => by
    have hq := (h.mem_strip k.succ).1
    rw [hA1 _ (hp₀succ k)]
    show range (⇑(M (p k.succ)) ∘ ⇑(G (p k.succ)) ∘
      ⇑(Ring.inverse (D (p k.succ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) = _
    refine Function.Surjective.range_comp ?_ _
    exact (ContinuousLinearMap.isUnit_iff_bijective.1 (hG.isUnit _ hq)).2.comp
      (ContinuousLinearMap.isUnit_iff_bijective.1 (hDu _ hq (hp₀succ k)).ringInverse).2
  refine ⟨H, A, S₀, S₁, v₁, isInsertion_of_isChange hH h.potential _ _, ?_, ?_, ?_, fun w => ?_⟩
  · exact
      { hn₁ with
        potential := hS₀
        potential' := hS₁p
        surjective := fun _ z => ⟨Pi.single 0 (z / r p₀), by
          rw [hv₁, Pi.single_eq_same, mul_div_cancel₀ _ hr]⟩
        eq_zero_iff := fun k w => by
          rw [← hn₁.eq_zero_iff k w, hv₁]
          exact mul_eq_zero_iff_left hr
        simpleZero := fun k => by
          obtain ⟨w, h1, h2, h3⟩ := hn₁.simpleZero k
          refine ⟨w, h1, ?_, ?_⟩
          · rw [hv₁]; exact mul_ne_zero hr h2
          · rw [hv₁, hv₁]
            exact (congrArg (r p₀ * ·) h3).trans (mul_left_comm _ _ _)
        apply_smul_I := fun _ w => by
          rw [hv₁, hv₁, Pi.smul_apply, smul_eq_mul]
          ring
        operator_comp := fun ξ hξ =>
          (Intertwines.mk hn₁.contDiffOn (fun q hq => hn₁.commute hq) hDeq).operator_comp
            (hξ.1.2.1.differentiableOn (by simp)) }
  · exact
      { potential := hS₁p
        potential' := by
          rw [shiftEnd_shiftEnd]
          exact h.potential'
        contDiffOn := hAs
        map_smul_I := fun q hq => commute_mulI_iff.1 (hAc q hq)
        edges := fun t => by
          have key : ∀ c : ℝ, c = 0 ∨ c = 1 → M (c, t) = ContinuousLinearMap.id ℝ _ →
              A (c, t) = ContinuousLinearMap.id ℝ _ := fun c hc hM => by
            have hq : ((c, t) : ℝ × ℝ) ∈ strip :=
              ⟨by rcases hc with rfl | rfl <;> simp, mem_univ _⟩
            have hne : ((c, t) : ℝ × ℝ) ≠ p₀ := fun e => by
              rcases hc with rfl | rfl
              · exact hp.1.ne (congrArg Prod.fst e)
              · exact hp.2.ne' (congrArg Prod.fst e)
            rw [hA1 _ hne]
            simp only [MG, D, hG.edge _ hq hc, normalField_edge hp (q := (c, t)) hc,
              hM, Ring.inverse_one, mul_one]
          exact ⟨key 0 (Or.inl rfl) (h.edges t).1, key 1 (Or.inr rfl) (h.edges t).2⟩
        left := ((hAend (-1) 0 0 h.endLimit_left hn₁.endLimit_left).congr_limit fun s _ => by
          rw [sub_zero, zeroRotation_zero]; rfl).convergesAtEnd
        right := ((hAend 1 _ _ h.endLimit_right hn₁.endLimit_right).congr_limit fun s _ => by
          rw [show ((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (n : ℤ) by push_cast; ring]).convergesAtEnd
        injective := h.injective.comp (Fin.succ_injective n)
        interior := fun k => h.interior k.succ
        bijective := fun q hq hnot => by
          by_cases hne : q = p₀
          · rw [hne]
            exact ContinuousLinearMap.isUnit_iff_bijective.1 hAu
          · rw [hA1 q hne]
            have hq' : q ∉ range p := by
              rintro ⟨k, rfl⟩
              induction k using Fin.cases with
              | zero => exact hne rfl
              | succ k => exact hnot ⟨k, rfl⟩
            exact ContinuousLinearMap.isUnit_iff_bijective.1
              (((h.isUnit hq hq').mul (hG.isUnit q hq)).mul (hDu q hq hne).ringInverse)
        surjective := fun k => h.surjective k.succ
        eq_zero_iff := fun k w => by
          show v k.succ w = 0 ↔ w ∈ range (A (p k.succ))
          rw [hrange k]
          exact h.eq_zero_iff k.succ w
        simpleZero := fun k => by
          set q := p k.succ
          have hq := (h.mem_strip k.succ).1
          obtain ⟨u, hu, hu₁, hu₂⟩ := h.simpleZero k.succ
          set x := H q u
          have hx : G q x = u :=
            DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit _ hq)) u
          have hAy : A q (D q x) = M q u :=
            (DFunLike.congr_fun (hAD q hq) x).trans (congrArg (M q) hx)
          have e : ∀ z : ℝ × ℝ, v k.succ (fderivWithin ℝ A strip q z (D q x)) =
              v k.succ (fderivWithin ℝ M strip q z u) := fun z => by
            have hu' := uniqueDiffOn_strip q hq
            have e0 := DFunLike.congr_fun (DFunLike.congr_fun (fderivWithin_congr
              (𝕜 := ℝ) (f := MG) (f₁ := fun y => A y * D y) hAD (hAD q hq)) z) x
            simp only [MG] at e0
            rw [fderivWithin_fun_mul' hu' ((hAs q hq).differentiableWithinAt (by simp))
                ((hn₁.contDiffOn q hq).differentiableWithinAt (by simp)),
              fderivWithin_fun_mul' hu' ((h.contDiffOn q hq).differentiableWithinAt (by simp))
                ((hG.contDiffOn q hq).differentiableWithinAt (by simp))] at e0
            change A q (fderivWithin ℝ D strip q z x) + fderivWithin ℝ A strip q z (D q x) =
              M q (fderivWithin ℝ G strip q z x) + fderivWithin ℝ M strip q z (G q x) at e0
            have e1 := congrArg (v k.succ) e0
            rw [map_add, map_add, hx, (h.eq_zero_iff k.succ _).2 (hrange k ▸ ⟨_, rfl⟩),
              (h.eq_zero_iff k.succ _).2 ⟨_, rfl⟩, zero_add, zero_add] at e1
            exact e1
          refine ⟨D q x, hAy.trans hu, ?_, ?_⟩
          · show v k.succ (fderivWithin ℝ A strip q (1, 0) (D q x)) ≠ 0
            rw [e]; exact hu₁
          · show v k.succ (fderivWithin ℝ A strip q (0, 1) (D q x)) =
              Complex.I * v k.succ (fderivWithin ℝ A strip q (1, 0) (D q x))
            rw [e, e]; exact hu₂
        apply_smul_I := fun k => h.apply_smul_I k.succ
        operator_comp := fun ξ hξ => (Intertwines.mk hAs hAc hAeq).operator_comp
          (hξ.1.2.1.differentiableOn (by simp)) }
  · intro q hq
    rw [← mul_assoc, hAD q hq]
    exact hMH hq
  · show v 0 w = v 0 (A p₀ (Ring.inverse (A p₀) w))
    exact congrArg _ (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hAu) w).symm

end IsInsertion

end FloerAnalysis.Orientation
