/-
Smooth isotopies which slide small neighbourhoods of points by translations.
-/
import Canon.Lemmas.Analysis.BumpTranslation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Connected.Clopen

/-!
# Sliding points by translations

For two points `a`, `b` of a connected open set `W` of a finite-dimensional real vector space a
smooth isotopy, supported in a compact part of `W`, ends at a diffeomorphism which is the
translation by `b - a` near `a`.

## Main statements

* `PointSlide.exists_isotopy`: the isotopy.
-/

open scoped ContDiff Topology
open Metric Set Filter

noncomputable section

namespace PointSlide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Sliding a point.**  A smooth isotopy of the space, supported in a compact subset of the
connected open set `W`, starts at the identity and ends at a diffeomorphism which is the
translation by `b - a` near `a`. -/
theorem exists_isotopy {W : Set E} (hW : IsOpen W) (hc : IsPreconnected W) {a b : E} (ha : a ∈ W)
    (hb : b ∈ W) :
    ∃ h : ℝ → E ≃ₜ E, ContDiff ℝ ∞ (fun p : ℝ × E => h p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => (h p.1).symm p.2) ∧
      (∃ K ⊆ W, IsCompact K ∧ ∀ t, ∀ z, z ∉ K → h t z = z) ∧
      (∀ t ≤ 0, ∀ z, h t z = z) ∧ ∀ᶠ z in 𝓝 a, h 1 z = z + (b - a) := by
  refine hc.induction₂' (fun a b => ∃ h : ℝ → E ≃ₜ E,
      ContDiff ℝ ∞ (fun p : ℝ × E => h p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => (h p.1).symm p.2) ∧
      (∃ K ⊆ W, IsCompact K ∧ ∀ t, ∀ z, z ∉ K → h t z = z) ∧
      (∀ t ≤ 0, ∀ z, h t z = z) ∧ ∀ᶠ z in 𝓝 a, h 1 z = z + (b - a)) ?_ ?_ ha hb
  · intro x hx
    obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW x hx
    set r := R / 4
    have hr : 0 < r := by positivity
    obtain ⟨ε, T, hε, hT, hT', hTid, hTtr, hT0⟩ := BumpTranslation.exists_family x hr
    have hK : closedBall x (2 * r) ⊆ W :=
      (closedBall_subset_ball (by simp only [r]; linarith)).trans hRW
    have main : ∀ p q : E, p ∈ ball x r → ‖q - p‖ ≤ ε → ∃ h : ℝ → E ≃ₜ E,
        ContDiff ℝ ∞ (fun p : ℝ × E => h p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × E => (h p.1).symm p.2) ∧
        (∃ K ⊆ W, IsCompact K ∧ ∀ t, ∀ z, z ∉ K → h t z = z) ∧
        (∀ t ≤ 0, ∀ z, h t z = z) ∧ ∀ᶠ z in 𝓝 p, h 1 z = z + (q - p) := by
      intro p q hp hpq
      have hs : ContDiff ℝ ∞ fun u : ℝ × E => (Real.smoothTransition u.1 • (q - p), u.2) :=
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const).prodMk contDiff_snd
      refine ⟨fun t => T (Real.smoothTransition t • (q - p)), hT.comp hs, hT'.comp hs,
        ⟨closedBall x (2 * r), hK, isCompact_closedBall _ _, fun t z hz =>
          hTid _ z fun h => hz (ball_subset_closedBall h)⟩, fun t ht z => ?_, ?_⟩
      · simp only [Real.smoothTransition.zero_of_nonpos ht, zero_smul, hT0]
      · filter_upwards [isOpen_ball.mem_nhds hp] with z hz
        simp only [Real.smoothTransition.one, one_smul]
        exact hTtr _ hpq z (ball_subset_closedBall hz)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (lt_min hr hε))] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    exact ⟨main x y (mem_ball_self hr) (hy.le.trans (min_le_right _ _)),
      main y x (mem_ball_iff_norm.2 (hy.trans_le (min_le_left _ _)))
        (by rw [norm_sub_rev]; exact hy.le.trans (min_le_right _ _))⟩
  · rintro x y z - - - ⟨f, hf, hf', ⟨K, hKW, hK, hfK⟩, hf0, hf1⟩
      ⟨g, hg, hg', ⟨L, hLW, hL, hgL⟩, hg0, hg1⟩
    let σ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
    let τ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
    have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp (by fun_prop)
    refine ⟨fun t => (f (σ t)).trans (g (τ t)), ?_, ?_, ⟨K ∪ L, union_subset hKW hLW, hK.union hL,
      fun t w hw => ?_⟩, fun t ht w => ?_, ?_⟩
    · exact hg.comp ((hτ.comp contDiff_fst).prodMk
        (hf.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)))
    · exact hf'.comp ((hσ.comp contDiff_fst).prodMk
        (hg'.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)))
    · show g (τ t) (f (σ t) w) = w
      rw [hfK _ w fun h => hw (Or.inl h), hgL _ w fun h => hw (Or.inr h)]
    · show g (τ t) (f (σ t) w) = w
      rw [hf0 _ (le_of_eq (Real.smoothTransition.zero_of_nonpos (by linarith))),
        hg0 _ (le_of_eq (Real.smoothTransition.zero_of_nonpos (by linarith)))]
    · have h1 : Tendsto (fun w => w + (y - x)) (𝓝 x) (𝓝 y) :=
        (continuous_id.add continuous_const).tendsto' _ _ (by simp)
      filter_upwards [hf1, h1.eventually hg1] with w hw hw'
      show g (τ 1) (f (σ 1) w) = w + (z - x)
      rw [show σ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num),
        show τ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num), hw, hw']
      abel

end PointSlide
