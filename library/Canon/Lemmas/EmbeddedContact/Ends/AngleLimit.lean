/-
The angle of a holomorphic half-cylinder near the cylinder over a closed orbit converges.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LongCylinders

/-!
# The angle of a half-cylinder

The distance of a holomorphic half-cylinder from the closed orbit tends to zero, and its angle
varies little on long cylinders far out. If the orbit is nondegenerate, then the middle of a long
cylinder is exponentially close to a translation of the cylinder over the orbit. So the angle varies
little on the whole half-cylinder, and it converges.

## Main result

* `EmbeddedContact.Ends.IsTubeStructure.exists_tendsto_angle`: the limit.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- **The angle of a holomorphic half-cylinder converges** if the half-cylinder tends to the one
over the orbit and the angle varies little on long cylinders far out. -/
theorem IsTubeStructure.exists_tendsto_angle (hK : IsTubeStructure K)
    (hn : Injective (loopOperator hK.isSymmetricLoop)) {u : ℝ × ℝ → ℝ × ℝ × ℂ} {s₀ : ℝ}
    (hu : ContDiffOn ℝ ∞ u {z | s₀ < z.1})
    (hol : ∀ z, s₀ < z.1 → fderiv ℝ u z (1, 0) + K (u z).2 (fderiv ℝ u z (0, 1)) = 0)
    (hadd : ∀ s t, s₀ < s → u (s, t + 1) = u (s, t) + (0, 1, 0))
    (h0 : Tendsto (fun z => (u z).2.2) (comap Prod.fst atTop) (𝓝 0))
    (hv : ∀ L, ∀ ε > 0, ∀ᶠ S in atTop, ∀ z z' : ℝ × ℝ, S < z.1 → S < z'.1 → |z.1 - z'.1| ≤ L →
      |((u z).2.1 - z.2) - ((u z').2.1 - z'.2)| ≤ ε) :
    ∃ θ, Tendsto (fun z => (u z).2.1 - z.2) (comap Prod.fst atTop) (𝓝 θ) := by
  obtain ⟨ε, hε, δ, hδ, h⟩ := exists_norm_iteratedFDeriv_le hK hn
  obtain ⟨C, hC⟩ := h 0
  set φ : ℝ × ℝ → ℝ := fun z => (u z).2.1 - z.2 with hφ
  have hu0 : ∀ᶠ S in atTop, ∀ z : ℝ × ℝ, S < z.1 → ‖(u z).2.2‖ ≤ ε := by
    obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_comap.1 ((tendsto_zero_iff_norm_tendsto_zero.1
      h0).eventually (ge_mem_nhds hε)))
    filter_upwards [eventually_ge_atTop S] with S' hS' z hz
    exact hS z.1 (hS'.trans hz.le) z rfl
  -- the middle of a long cylinder
  have key (c R φ₀ : ℝ) (h1 : s₀ ≤ c - R) (h2 : ∀ z : ℝ × ℝ, |z.1 - c| < R →
      |φ z - φ₀| ≤ ε ∧ ‖(u z).2.2‖ ≤ ε) : ∃ m, ∀ (z : ℝ × ℝ) (l : ℝ), 1 ≤ l → |z.1 - c| ≤ R - l →
      |φ z - m| ≤ |C| * Real.exp (-δ * l) := by
    have h3 (z : ℝ × ℝ) (hz : |z.1| < R) : s₀ < (z + (c, -φ₀)).1 := by
      have := (abs_lt.1 hz).1
      dsimp
      linarith
    obtain ⟨a₀, θ₀, h4⟩ := hC R (fun z => u (z + (c, -φ₀)))
      (hu.comp (contDiff_id.add contDiff_const).contDiffOn h3) (fun z hz => by
        rw [fderiv_comp_add_right]
        exact hol _ (h3 z hz)) (fun s t hs => by
        rw [← hadd _ _ (h3 (s, t) hs)]
        congr 2
        simp
        ring) (fun z hz => by
        have h5 := h2 (z + (c, -φ₀)) (by simpa using hz)
        refine ⟨le_of_eq_of_le (congrArg _ ?_) h5.1, h5.2⟩
        simp [φ]
        ring)
    refine ⟨φ₀ + θ₀, fun z l hl hz => ?_⟩
    have h5 := h4 (z - (c, -φ₀)) (by simpa using hz.trans (by linarith))
    rw [norm_iteratedFDeriv_zero, sub_add_cancel] at h5
    refine (le_of_eq_of_le (congrArg _ ?_) ((norm_fst_le _).trans ((norm_snd_le _).trans h5))).trans
      (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C))
    · simp [φ]
      ring
    · simp only [Prod.fst_sub]
      nlinarith
  have hlarge (η : ℝ) (hη : 0 < η) : ∃ l : ℝ, 1 ≤ l ∧ |C| * Real.exp (-δ * l) ≤ η := by
    have h1 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul |C|)
    rw [mul_zero] at h1
    simpa using ((eventually_ge_atTop 1).and (h1.eventually (ge_mem_nhds hη))).exists
  obtain ⟨l, hl1, hl⟩ := hlarge (ε / 4) (by positivity)
  obtain ⟨S, hS0, hS1, hS2⟩ := ((eventually_ge_atTop s₀).and (hu0.and
    (hv (2 * l + 2) (ε / 4) (by positivity)))).exists
  have hvar (n : ℕ) (z z' : ℝ × ℝ) (hz : S < z.1) (hz' : S < z'.1) (hn : |z.1 - z'.1| ≤ n) :
      |φ z - φ z'| ≤ ε := by
    induction n generalizing z z' with
    | zero => exact (hS2 z z' hz hz' (hn.trans (by norm_num; linarith))).trans (by linarith)
    | succ n ih =>
      by_cases h1 : |z.1 - z'.1| ≤ 2 * l + 2
      · exact (hS2 z z' hz hz' h1).trans (by linarith)
      wlog hle : z.1 ≤ z'.1 generalizing z z'
      · rw [abs_sub_comm]
        exact this z' z hz' hz (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (not_le.1 hle).le
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h1 hn
      push_cast at hn
      obtain ⟨m, hm⟩ := key ((z.1 + z'.1) / 2) ((z'.1 - z.1 - 1) / 2)
        (φ ((z.1 + z'.1) / 2, 0)) (by linarith) fun y hy => by
          have h2 := abs_lt.1 hy
          have h3 : S < y.1 := by linarith
          exact ⟨ih _ _ h3 (by dsimp; linarith) (hy.le.trans (by linarith)), hS1 y h3⟩
      have h2 := hS2 z (z.1 + 1 / 2 + l, 0) hz (by dsimp; linarith)
        (by rw [abs_le]; constructor <;> dsimp <;> linarith)
      have h3 := hS2 z' (z'.1 - 1 / 2 - l, 0) hz' (by dsimp; linarith)
        (by rw [abs_le]; constructor <;> dsimp <;> linarith)
      have h4 := hm (z.1 + 1 / 2 + l, 0) l hl1
        (by rw [abs_le]; constructor <;> dsimp <;> linarith)
      have h5 := hm (z'.1 - 1 / 2 - l, 0) l hl1
        (by rw [abs_le]; constructor <;> dsimp <;> linarith)
      rw [abs_le] at h2 h3 h4 h5 ⊢
      constructor <;> linarith
  have hvar' (z z' : ℝ × ℝ) (hz : S < z.1) (hz' : S < z'.1) : |φ z - φ z'| ≤ ε :=
    (exists_nat_ge _).elim fun n hn => hvar n z z' hz hz' hn
  have : (comap (Prod.fst : ℝ × ℝ → ℝ) atTop).NeBot := atTop_neBot.comap_of_surj Prod.fst_surjective
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun η hη => ?_⟩)
  obtain ⟨l', hl1', hl'⟩ := hlarge (η / 3) (by positivity)
  refine ⟨φ '' {z | S + l' < z.1}, image_mem_map (preimage_mem_comap (Ioi_mem_atTop _)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change S + l' < x.1 at hx
  change S + l' < y.1 at hy
  have h1 := le_max_left x.1 y.1
  have h2 := le_max_right x.1 y.1
  obtain ⟨m, hm⟩ := key ((S + (max x.1 y.1 + l')) / 2) ((max x.1 y.1 + l' - S) / 2)
    (φ ((S + (max x.1 y.1 + l')) / 2, 0)) (by linarith) fun z hz => by
      have h3 : S < z.1 := by linarith [(abs_lt.1 hz).1]
      exact ⟨hvar' _ _ h3 (by dsimp; linarith), hS1 z h3⟩
  have h4 := hm x l' hl1' (by rw [abs_le]; constructor <;> linarith)
  have h5 := hm y l' hl1' (by rw [abs_le]; constructor <;> linarith)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_sub_le _ m _) ?_
  rw [abs_sub_comm m]
  linarith

end EmbeddedContact.Ends
