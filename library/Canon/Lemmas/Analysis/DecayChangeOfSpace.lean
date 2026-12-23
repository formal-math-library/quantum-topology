/-
Exponential decay over a set of times under changes of the space variable.
-/
import Canon.Lemmas.Analysis.DecayOverTimes
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Exponential decay and changes of the space variable

Exponential decay of a map of a time and a point of space is local in space, and it is kept by a
smooth map of space.

## Main results

* `SmoothDecay.DecaysOver.of_locally`: decay is local in space.
* `SmoothDecay.DecaysOver.comp_space`: maps of space.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace SmoothDecay.DecaysOver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : Set E} {R : Set F} {O T : Set ℝ} {δ : ℝ} {f : ℝ × E → V}

/-- **Decay is local in space.** -/
theorem of_locally [LocallyCompactSpace E]
    (h : ∀ x ∈ Q, ∃ R, IsOpen R ∧ x ∈ R ∧ DecaysOver R T δ f) : DecaysOver Q T δ f :=
  fun C hCQ hC k => by
    refine hC.induction_on (p := fun s => ∃ c : ℝ, ∀ t ∈ T, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * Real.exp (-δ * |t|)) ⟨0, by simp⟩
      (fun s s' hs ⟨c, hc⟩ => ⟨c, fun t ht x hx => hc t ht x (hs hx)⟩) ?_ fun x hx => ?_
    · rintro s s' ⟨c, hc⟩ ⟨c', hc'⟩
      refine ⟨max c c', fun t ht x hx => ?_⟩
      rcases hx with hx | hx
      · exact (hc t ht x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · exact (hc' t ht x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · obtain ⟨R, hR, hxR, hd⟩ := h x (hCQ hx)
      obtain ⟨K, hK, hxK, hKR⟩ := exists_compact_subset hR hxR
      exact ⟨K, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxK), hd K hKR hK k⟩

/-- The derivatives of a smooth map of space are bounded for all times. -/
theorem exists_bound_map_space [FiniteDimensional ℝ F] (hR : IsOpen R) {φ : F → E}
    (hφ : ContDiffOn ℝ ∞ φ R) {C : Set F} (hCR : C ⊆ R) (hC : IsCompact C) (k : ℕ) :
    ∃ c, ∀ t : ℝ, ∀ x ∈ C, ‖iteratedFDeriv ℝ (k + 1) (Prod.map id φ) (t, x)‖ ≤ c := by
  have hG : ContDiffOn ℝ ∞ (fun x => (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ φ x)) R :=
    (ContinuousLinearMap.prodMapL ℝ ℝ ℝ F E).contDiff.comp_contDiffOn
      (contDiffOn_const.prodMk (hφ.fderiv_of_isOpen hR le_rfl))
  obtain ⟨c, hc⟩ := (DecaysOver.of_space (T := univ) hR hG).congr isOpen_univ subset_rfl hR
    (g := fderiv ℝ (Prod.map id φ)) (fun p hp => (hasFDerivAt_id p.1).prodMap p
      ((hφ.contDiffAt (hR.mem_nhds hp.2)).differentiableAt (by simp)).hasFDerivAt |>.fderiv)
        C hCR hC k
  refine ⟨c, fun t x hx => ?_⟩
  rw [← norm_iteratedFDeriv_fderiv]
  simpa using hc t trivial x hx

/-- **A smooth map of space keeps decay.** -/
theorem comp_space [FiniteDimensional ℝ F] (hO : IsOpen O) (hT : T ⊆ O) (hQ : IsOpen Q)
    (h : DecaysOver Q T δ f) (hf : ContDiffOn ℝ ∞ f (O ×ˢ Q)) (hR : IsOpen R) {φ : F → E}
    (hφ : ContDiffOn ℝ ∞ φ R) (hm : MapsTo φ R Q) :
    DecaysOver R T δ fun p => f (p.1, φ p.2) := fun C hCR hC k => by
  choose c hc0 hc using fun i => h.exists_nonneg ((image_mono hCR).trans hm.image_subset)
    (hC.image_of_continuousOn (hφ.continuousOn.mono hCR)) i
  choose d hd using exists_bound_map_space hR hφ hCR hC
  set a : ℝ := ∑ i ∈ Finset.range (k + 1), c i
  set b : ℝ := 1 + ∑ i ∈ Finset.range k, |d i|
  have hb : 1 ≤ b := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine ⟨k.factorial * a * b ^ k, fun t ht x hx => ?_⟩
  have hOR : IsOpen (O ×ˢ R) := hO.prod hR
  have hOQ : IsOpen (O ×ˢ Q) := hO.prod hQ
  have hp : (t, x) ∈ O ×ˢ R := ⟨hT ht, hCR hx⟩
  have hΦ : MapsTo (Prod.map id φ) (O ×ˢ R) (O ×ˢ Q) := fun p hp => ⟨hp.1, hm hp.2⟩
  have hs : ContDiffOn ℝ ∞ (Prod.map id φ : ℝ × F → ℝ × E) (O ×ˢ R) :=
    contDiffOn_fst.prodMk (hφ.comp contDiffOn_snd fun p hp => hp.2)
  have h1 := norm_iteratedFDerivWithin_comp_le (n := k) hf hs (by exact_mod_cast le_top)
    hOQ.uniqueDiffOn hOR.uniqueDiffOn hΦ hp (C := a * Real.exp (-δ * |t|)) (D := b)
      (fun i hi => ?_) fun i hi hik => ?_
  · rw [iteratedFDerivWithin_of_isOpen _ hOR hp] at h1
    exact h1.trans_eq (by ring)
  · rw [iteratedFDerivWithin_of_isOpen _ hOQ (hΦ hp)]
    exact (hc i t ht _ (mem_image_of_mem φ hx)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := c) (fun i _ => hc0 i) (Finset.mem_range.2 (by omega)))
        (Real.exp_pos _).le)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [iteratedFDerivWithin_of_isOpen _ hOR hp]
    refine (hd i t x hx).trans ((le_abs_self _).trans (le_trans ?_ (le_self_pow₀ hb (by omega))))
    exact (Finset.single_le_sum (f := fun i => |d i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))).trans (le_add_of_nonneg_left zero_le_one)

end SmoothDecay.DecaysOver

end
