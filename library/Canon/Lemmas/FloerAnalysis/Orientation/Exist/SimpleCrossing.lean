/-
The orientation of a path of Fredholm operators whose kernel passes a line.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RealisedSigns
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# Simple crossings

A path of Fredholm operators of index zero passes an operator whose kernel is a line, and moves the
value on the line along a vector that is not in the range.  Then the operators before and after are
bijective, and the path changes the orientation.

## Main result

* `FloerAnalysis.Orientation.Realisation.eventually_transportSign_neg`: **the sign changes**.
-/

open Filter Set SingularInstanton SkeinCount Topology
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- **Simple crossings.**  The operators `D r` of a path are bijective for small `r ≠ 0`, and the
orientation changes its sign at `r = 0`, if the kernel of `D 0` is a line spanned by `κ` and
`D r κ = r ψ` for a vector `ψ` that is not in the range of `D 0`. -/
theorem eventually_transportSign_neg (R : Realisation U0 T0 Q0 W E) {D : ℝ → U → T}
    {L : ℝ → W →L[ℝ] E} (hR : ∀ r, R.Realises (D r) (L r)) (hL : ∀ r, IsFredholm (L r))
    (hi : ∀ r, (L r).toLinearMap.index = 0) (hc : Continuous L) {κ : U} (hκ : κ ∈ U0) (hκ0 : κ ≠ 0)
    (hker : ∀ w ∈ U0, D 0 w = 0 → ∃ c : ℝ, w = c • κ) {ψ : T} (hψ : ∀ r : ℝ, D r κ = r • ψ)
    (hψ' : ∀ w ∈ U0, D 0 w ≠ ψ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (noBorder : Border U T).IsFraming (D r) U0 T0 Q0 ∧
      (noBorder : Border U T).IsFraming (D (-r)) U0 T0 Q0 ∧
      TransportSign (fun t => D ((1 - 2 * t) * r)) U0 T0 Q0 noBorder noBorder (-1) := by
  have hψT : ψ ∈ T0 := by
    have h := (hR 1).mapsTo ⟨κ, hκ⟩
    rwa [hψ, one_smul] at h
  obtain ⟨q, hq, hqκ⟩ : ∃ q ∈ Q0, q κ ≠ 0 := by
    by_contra! h
    exact hκ0 (congrArg Subtype.val (R.forms_separate ⟨κ, hκ⟩ h))
  obtain ⟨l, hl⟩ := R.exists_form q hq
  let A (r : ℝ) : U0 →ₗ[ℝ] T := (hR r).isLinearMap.mk' _
  have hA (r : ℝ) (u : U0) : A r u = D r u := rfl
  -- one border for all operators
  have h0 : (singleBorder ψ q).IsFraming (D 0) U0 T0 Q0 := by
    refine R.isFraming_of_injective (hR 0) (hL 0) (fun _ => hψT) (fun _ => hq) (by rw [hi]; rfl)
      fun u hu (p : Fin 1 → ℝ) hp => ?_
    obtain ⟨h1, h2⟩ : D 0 u + p 0 • ψ = 0 ∧ q u = 0 := (extend_single_iff (f := 0) (y := 0)).1 hp
    have h3 : p 0 = 0 := by
      by_contra h3
      refine hψ' _ (U0.smul_mem (-(p 0)⁻¹) hu) ?_
      have h4 := (A 0).map_smul (-(p 0)⁻¹) ⟨u, hu⟩
      refine h4.trans ?_
      rw [hA, eq_neg_of_add_eq_zero_left h1, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ h3]
    rw [h3, zero_smul, add_zero] at h1
    obtain ⟨c, rfl⟩ := hker u hu h1
    have h4 : q (c • κ) = c * q κ := by
      have h5 := hl (c • ⟨κ, hκ⟩)
      rwa [map_smul, map_smul, ← hl] at h5
    have h5 : c = 0 := by
      simpa [h4, hqκ] using h2
    exact ⟨by rw [h5, zero_smul], funext fun i => by rw [Subsingleton.elim i 0, h3]; rfl⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (nhdsWithin_univ (0 : ℝ) ▸
    R.eventually_isFraming (fun r _ => hR r) (fun r _ => hL r) hc.continuousOn (mem_univ 0) h0)
  have hn (x : ℝ) (hx : x ≠ 0) (hx' : (singleBorder ψ q).IsFraming (D x) U0 T0 Q0) :
      (noBorder : Border U T).IsFraming (D x) U0 T0 Q0 ∧
        relSign (D x) (U0 : Set U) T0 Q0 (singleBorder ψ q) noBorder =
          -(SignType.sign (x⁻¹ * q κ) : ℤ) := by
    have h1 : (noBorder : Border U T).IsFraming (D x) U0 T0 Q0 := by
      refine R.isFraming_of_injective (hR x) (hL x) (fun j => j.elim0) (fun j => j.elim0)
        (by rw [hi]; rfl) fun u hu p hp => ⟨?_, funext fun j => j.elim0⟩
      have h2 : D x u = 0 := by
        have h3 : D x u + ∑ j : Fin 0, _ = 0 := congrArg Prod.fst hp
        simpa using h3
      let w : U0 := ⟨u, hu⟩ - (q u / q κ) • ⟨κ, hκ⟩
      have h3 : D x w + (q u / q κ * x) • ψ = 0 := by
        rw [← hA, map_sub, map_smul, hA, hA, h2, hψ, smul_smul, zero_sub, neg_add_cancel]
      have h4 : q w = 0 := by
        rw [hl, map_sub, map_sub, map_smul, map_smul, ← hl, ← hl, smul_eq_mul,
          div_mul_cancel₀ _ hqκ, sub_self]
      have h5 : q (0 : U0) = 0 := by rw [hl, map_zero, map_zero]
      have h6 := (hx'.2.2.2.2 0 T0.zero_mem 0).unique
        (y₁ := (w.1, fun _ : Fin 1 => q u / q κ * x)) (y₂ := (0, fun _ : Fin 1 => 0))
        ⟨w.2, extend_single_iff.2 ⟨h3, h4⟩⟩
        ⟨U0.zero_mem, extend_single_iff.2 ⟨?_, h5⟩⟩
      · have h7 : q u / q κ = 0 := by
          simpa [hx] using congrFun (congrArg Prod.snd h6) (0 : Fin 1)
        have h8 : w.1 = 0 := congrArg Prod.fst h6
        simpa [w, h7] using h8
      · rw [zero_smul, add_zero]
        exact (A x).map_zero
    refine ⟨h1, ?_⟩
    have h2 : D x (x⁻¹ • κ) = ψ := by
      have h3 := (A x).map_smul x⁻¹ ⟨κ, hκ⟩
      rw [hA, hA, hψ, inv_smul_smul₀ hx] at h3
      exact h3
    have h3 : q (x⁻¹ • κ) = x⁻¹ * q κ := by
      have h5 := hl (x⁻¹ • ⟨κ, hκ⟩)
      rwa [map_smul, map_smul, ← hl] at h5
    rw [relSign_singleBorder (hR x).isLinearMap hx' h1 (U0.smul_mem _ hκ) h2, h3]
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hb' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (singleBorder ψ q).IsFraming (D ((1 - 2 * t) * r)) U0 T0 Q0 := by
    refine hb ?_
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr.1]
    refine (mul_le_of_le_one_left hr.1.le (abs_le.2 ⟨?_, ?_⟩)).trans_lt hr.2 <;>
      linarith [ht.1, ht.2]
  have h1 := hb' 0 (left_mem_Icc.2 zero_le_one)
  have h2 := hb' 1 (right_mem_Icc.2 zero_le_one)
  rw [show (1 - 2 * 0) * r = r by ring] at h1
  rw [show (1 - 2 * 1) * r = -r by ring] at h2
  obtain ⟨h3, h4⟩ := hn r hr.1.ne' h1
  obtain ⟨h5, h6⟩ := hn (-r) (neg_ne_zero.2 hr.1.ne') h2
  refine ⟨h3, h5, ?_⟩
  have h7 := FarFloer.Taubes.transportSign_of_framing (D := fun t => D ((1 - 2 * t) * r))
    (f0 := noBorder) (f1 := noBorder) (fun t _ => R.isLinearOn (hR _)) hb' fun f hf y =>
      R.continuousOn_solve (fun t _ => hR _) (fun t _ => hL _)
        (hc.comp (by fun_prop : Continuous fun t : ℝ => (1 - 2 * t) * r)).continuousOn hb' f hf y
  rw [show (1 - 2 * 0) * r = r by ring, show (1 - 2 * 1) * r = -r by ring,
    relSign_comm (hR r).isLinearMap, h4, h6, neg_mul_neg, inv_neg, neg_mul, Left.sign_neg] at h7
  rcases lt_or_gt_of_ne (mul_ne_zero (inv_ne_zero hr.1.ne') hqκ) with h8 | h8
  · simpa [sign_neg h8] using h7
  · simpa [sign_pos h8] using h7

end FloerAnalysis.Orientation.Realisation
