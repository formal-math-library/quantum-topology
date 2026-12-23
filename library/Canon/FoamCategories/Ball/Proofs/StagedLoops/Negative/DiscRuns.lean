/-
The runs of closed curves over a small disc about one of their points.
-/
import Canon.Lemmas.FloerLinks.MoveStep.ArcPair
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Runs over a small disc

Closed curves of the plane that pass a point at finitely many parameters, and are immersed there,
meet every small closed disc about the point in one interval about each of these parameters, with
only the two ends on the circle.

## Main results

* `FloerLinks.Sweep.exists_discRuns`: **the runs over a small disc.**
-/

noncomputable section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
open Diagram (SameParam)
open FloerLinks.MoveStep (OnArcs InArcs)

namespace FloerLinks.Sweep

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- An immersed curve goes away from a point through which it passes. -/
theorem exists_monotone_dist {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f) {c : Plane} {τ : ℝ}
    (hτ : f τ = c) (hd : deriv f τ ≠ 0) :
    ∃ δ > 0, StrictAntiOn (fun u => dist (f u) c) (Icc (τ - δ) τ) ∧
      StrictMonoOn (fun u => dist (f u) c) (Icc τ (τ + δ)) := by
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  set g : ℝ → ℝ := fun u => ⟪f u - c, deriv f u⟫ with hg
  have hgs : ContDiff ℝ ∞ g := (hf.sub contDiff_const).inner ℝ hf'
  have hgτ : HasDerivAt g ⟪deriv f τ, deriv f τ⟫ τ := by
    have h := ((hf.differentiable (by simp) τ).hasDerivAt.sub_const c).inner ℝ
      (hf'.differentiable (by simp) τ).hasDerivAt
    simpa [hg, hτ] using h
  have hpos : 0 < deriv g τ := by
    rw [hgτ.deriv, real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (((contDiff_infty_iff_deriv.1 hgs).2.continuous.tendsto τ).eventually_const_lt hpos)
  have hsign : StrictMonoOn g (Icc (τ - δ / 2) (τ + δ / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hgs.continuous.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hsq : ∀ u, HasDerivAt (fun u => ‖f u - c‖ ^ 2) (2 * g u) u := fun u =>
    ((hf.differentiable (by simp) u).hasDerivAt.sub_const c).norm_sq
  have h0 : g τ = 0 := by simp [hg, hτ]
  have hmono : StrictMonoOn (fun u => ‖f u - c‖ ^ 2) (Icc τ (τ + δ / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u _ => (hsq u).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hsq u).deriv]
    have := hsign ⟨by linarith, le_add_of_nonneg_right (div_nonneg hδ.le zero_le_two)⟩
        ⟨by linarith [hu.1], hu.2.le⟩ hu.1
    exact mul_pos zero_lt_two (h0.symm.trans_lt this)
  have hanti : StrictAntiOn (fun u => ‖f u - c‖ ^ 2) (Icc (τ - δ / 2) τ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u _ => (hsq u).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hsq u).deriv]
    have := hsign ⟨hu.1.le, le_add_of_le_of_nonneg hu.2.le (div_nonneg hδ.le zero_le_two)⟩
        ⟨sub_le_self _ (div_nonneg hδ.le zero_le_two), by linarith⟩ hu.2
    exact mul_neg_of_pos_of_neg zero_lt_two (this.trans_eq h0)
  refine ⟨δ / 2, half_pos hδ, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · simpa [dist_eq_norm] using (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hanti hx hy hxy)
  · simpa [dist_eq_norm] using (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hmono hx hy hxy)

/-- Over a small disc an immersed curve has an interval about the parameter of the centre. -/
theorem exists_chord {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f) {c : Plane} {τ : ℝ} (hτ : f τ = c)
    (hd : deriv f τ ≠ 0) {w : ℝ} (hw : 0 < w) :
    ∃ w' R₁, 0 < w' ∧ w' ≤ w ∧ 0 < R₁ ∧ ∀ R, 0 < R → R < R₁ → ∃ lo hi,
      τ - w' < lo ∧ lo < τ ∧ τ < hi ∧ hi < τ + w' ∧ ∀ u ∈ Icc (τ - w') (τ + w'),
        (dist (f u) c ≤ R ↔ u ∈ Icc lo hi) ∧ (dist (f u) c < R ↔ u ∈ Ioo lo hi) := by
  obtain ⟨δ, hδ, hanti, hmono⟩ := exists_monotone_dist hf hτ hd
  set w' := min w δ
  have hw' : 0 < w' := lt_min hw hδ
  have hA := hanti.mono (Icc_subset_Icc (show τ - δ ≤ τ - w' from sub_le_sub le_rfl
      (min_le_right w δ)) le_rfl)
  have hM := hmono.mono (Icc_subset_Icc le_rfl (show τ + w' ≤ τ + δ from add_le_add le_rfl
      (min_le_right w δ)))
  set F : ℝ → ℝ := fun u => dist (f u) c
  have hF : Continuous F := hf.continuous.dist continuous_const
  have hF0 : F τ = 0 := by simp [F, hτ]
  have hl : 0 < F (τ - w') := hF0 ▸ hA (left_mem_Icc.2 (sub_le_self _ hw'.le))
    (right_mem_Icc.2 (sub_le_self _ hw'.le)) (sub_lt_self _ hw')
  have hr : 0 < F (τ + w') := hF0 ▸ hM (left_mem_Icc.2 (le_add_of_nonneg_right hw'.le))
    (right_mem_Icc.2 (le_add_of_nonneg_right hw'.le)) (lt_add_of_pos_right _ hw')
  refine ⟨w', min (F (τ - w')) (F (τ + w')), hw', min_le_left _ _, lt_min hl hr,
    fun R hR hR₁ => ?_⟩
  obtain ⟨lo, hlo, elo⟩ := intermediate_value_Ioo' (show τ - w' ≤ τ from sub_le_self _ hw'.le)
      hF.continuousOn
    (show R ∈ Ioo (F τ) (F (τ - w')) from ⟨hF0.symm ▸ hR, hR₁.trans_le (min_le_left _ _)⟩)
  obtain ⟨hi, hhi, ehi⟩ := intermediate_value_Ioo (show τ ≤ τ + w' from le_add_of_nonneg_right
      hw'.le) hF.continuousOn
    (show R ∈ Ioo (F τ) (F (τ + w')) from ⟨hF0.symm ▸ hR, hR₁.trans_le (min_le_right _ _)⟩)
  refine ⟨lo, hi, hlo.1, hlo.2, hhi.1, hhi.2, fun u hu => ?_⟩
  show (F u ≤ R ↔ _) ∧ (F u < R ↔ _)
  rcases le_total u τ with h | h
  · have hu' : u ∈ Icc (τ - w') τ := ⟨hu.1, h⟩
    have hlo' := Ioo_subset_Icc_self hlo
    rw [← elo, hA.le_iff_ge hu' hlo', hA.lt_iff_gt hu' hlo', mem_Icc, mem_Ioo]
    exact ⟨⟨fun e => ⟨e, h.trans hhi.1.le⟩, And.left⟩,
      ⟨fun e => ⟨e, h.trans_lt hhi.1⟩, And.left⟩⟩
  · have hu' : u ∈ Icc τ (τ + w') := ⟨h, hu.2⟩
    have hhi' := Ioo_subset_Icc_self hhi
    rw [← ehi, hM.le_iff_le hu' hhi', hM.lt_iff_lt hu' hhi', mem_Icc, mem_Ioo]
    exact ⟨⟨fun e => ⟨hlo.2.le.trans h, e⟩, And.right⟩,
      ⟨fun e => ⟨hlo.2.trans_le h, e⟩, And.right⟩⟩

/-- **The runs over a small disc.**  Closed curves that pass `c` exactly at the parameters
`(I q, τ q)`, immersed there, meet every small closed disc about `c` in an interval within `w` of
each of these parameters, with only the ends on the circle. -/
theorem exists_discRuns {n : ℕ} {κ : Type*} [Finite κ] {f : Fin n → ℝ → Plane}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hper : ∀ j, Function.Periodic (f j) (2 * Real.pi))
    {I : κ → Fin n} {τ : κ → ℝ} {c : Plane} (hc : ∀ q, f (I q) (τ q) = c)
    (hd : ∀ q, deriv (f (I q)) (τ q) ≠ 0)
    (honly : ∀ j u, f j u = c → ∃ q, SameParam j (I q) u (τ q)) {w : ℝ} (hw : 0 < w) :
    ∃ R₁ > 0, ∀ R, 0 < R → R < R₁ → ∃ lo hi : κ → ℝ,
      (∀ q, τ q - w < lo q ∧ lo q < τ q ∧ τ q < hi q ∧ hi q < τ q + w) ∧
      ∀ j u, (dist (f j u) c ≤ R ↔ OnArcs I lo hi j u) ∧
        (dist (f j u) c < R ↔ InArcs I lo hi j u) := by
  choose w' R' hw' hw'w hR' hchord using fun q => exists_chord (hf (I q)) (hc q) (hd q) hw
  -- off the windows the curves keep away from the centre
  set near : Fin n → Set ℝ := fun j =>
    {u | ∃ q, j = I q ∧ ∃ k : ℤ, |u + k * (2 * Real.pi) - τ q| < w' q}
  have hopen : ∀ j, IsOpen (near j) := fun j => by
    have : near j = ⋃ q, ⋃ (_ : j = I q), ⋃ k : ℤ,
        {u : ℝ | |u + k * (2 * Real.pi) - τ q| < w' q} := by
      ext u
      simp [near]
    rw [this]
    exact isOpen_iUnion fun q => isOpen_iUnion fun _ => isOpen_iUnion fun k =>
      isOpen_lt (by fun_prop) continuous_const
  have hfar : ∀ j, ∀ᶠ R in 𝓝 (0 : ℝ), ∀ u ∈ Icc 0 (2 * Real.pi) \ near j,
      R < dist (f j u) c := fun j => by
    refine (isCompact_Icc.diff (hopen j)).eventually_forall_of_forall_eventually fun u hu => ?_
    have hne : (0 : ℝ) < dist (f j u) c := dist_pos.2 fun e => by
      obtain ⟨q, hq, k, hk⟩ := honly j u e
      refine hu.2 ⟨q, hq, -k, ?_⟩
      rw [show u + ((-k : ℤ) : ℝ) * (2 * Real.pi) - τ q = 0 by push_cast; linarith, abs_zero]
      exact hw' q
    exact (isOpen_lt continuous_fst (((hf j).continuous.comp continuous_snd).dist
      continuous_const)).mem_nhds (x := ((0 : ℝ), u)) hne
  obtain ⟨R₀, hR₀, hall⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 hfar).and
      (eventually_all.2 fun q => eventually_lt_nhds (hR' q)))
  refine ⟨R₀, hR₀, fun R hR hR₁ => ?_⟩
  obtain ⟨hfarR, hsmall⟩ := hall (show dist R 0 < R₀ by rwa [Real.dist_eq, sub_zero, abs_of_pos hR])
  choose lo hi hlo hlo' hhi hhi' hiff using fun q => hchord q R hR (hsmall q)
  have hwin : ∀ j u, dist (f j u) c ≤ R →
      ∃ q, j = I q ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc (τ q - w' q) (τ q + w' q) := by
    intro j u hu
    set m := toIcoDiv Real.two_pi_pos 0 u
    have hm : u + ((-m : ℤ) : ℝ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
      have h := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 u
      rw [zsmul_eq_mul] at h
      push_cast
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    by_contra hnot
    have hn : u + ((-m : ℤ) : ℝ) * (2 * Real.pi) ∉ near j := by
      rintro ⟨q, hq, k, hk⟩
      refine hnot ⟨q, hq, k - m, ?_⟩
      rw [abs_lt] at hk
      push_cast at hk ⊢
      constructor <;> linarith [hk.1, hk.2]
    have h := hfarR j _ ⟨hm, hn⟩
    rw [(hper j).int_mul (-m) u] at h
    exact hu.not_gt h
  refine ⟨lo, hi, fun q => ⟨(sub_le_sub le_rfl (hw'w q)).trans_lt (hlo q), hlo' q, hhi q,
    (hhi' q).trans_le (add_le_add le_rfl (hw'w q))⟩, fun j u =>
        ⟨⟨fun hu => ?_, ?_⟩, ⟨fun hu => ?_, ?_⟩⟩⟩
  · obtain ⟨q, rfl, k, hk⟩ := hwin j u hu
    exact ⟨q, rfl, k, (hiff q _ hk).1.1 (by rwa [(hper _).int_mul k u])⟩
  · rintro ⟨q, rfl, k, hk⟩
    rw [← (hper _).int_mul k u]
    exact (hiff q _ ⟨(hlo q).le.trans hk.1, hk.2.trans (hhi' q).le⟩).1.2 hk
  · obtain ⟨q, rfl, k, hk⟩ := hwin j u hu.le
    exact ⟨q, rfl, k, (hiff q _ hk).2.1 (by rwa [(hper _).int_mul k u])⟩
  · rintro ⟨q, rfl, k, hk⟩
    rw [← (hper _).int_mul k u]
    exact (hiff q _ ⟨((hlo q).trans hk.1).le, (hk.2.trans (hhi' q)).le⟩).2.2 hk

end FloerLinks.Sweep

end
