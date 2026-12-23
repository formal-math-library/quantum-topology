/-
Bounds on differential operators on the line by derivatives.
-/
import Canon.FieldTheory.BV.Models.LineLaplacian
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Differential operators on the line are bounded by derivatives

An operator of order at most `r` on the line takes at a point a value bounded, uniformly on
compact sets, by the first `r` derivatives of its argument there.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Finset

noncomputable section

namespace BVTheory.Models

variable {N : ℕ}

theorem contMDiff_coord_smul {u : Line → Fin N → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ u) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ (coord • u) :=
  contMDiff_iff_contDiff.2 (contDiff_coord.smul (contMDiff_iff_contDiff.1 hu))

/-- The quotient of `w a - w a₀` by `a - a₀`. -/
theorem exists_slope {w : ℝ → Fin N → ℝ} (hw : ContDiff ℝ ∞ w) (a₀ : ℝ) :
    ∃ q : ℝ → Fin N → ℝ, ContDiff ℝ ∞ q ∧ ∀ a, w a - w a₀ = (a - a₀) • q a := by
  have hw' : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.1 hw).2
  refine ⟨fun a => ∫ s in (0 : ℝ)..1, deriv w (a₀ + (a - a₀) * s), ?_, fun a => ?_⟩
  · exact contDiff_intervalIntegral_of_contDiff
      (hw'.comp (contDiff_const.add ((contDiff_fst.sub contDiff_const).mul contDiff_snd)))
  · show _ = (a - a₀) • _
    rw [intervalIntegral.smul_integral_comp_add_mul]
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hw.differentiable (by simp) x)
      (hw'.continuous.intervalIntegrable _ _)]

/-- The derivatives of the quotient at the base point are those of the function. -/
theorem iteratedDeriv_slope {w q : ℝ → Fin N → ℝ} (hq : ContDiff ℝ ∞ q) {a₀ : ℝ}
    (h : ∀ a, w a - w a₀ = (a - a₀) • q a) (m : ℕ) :
    iteratedDeriv (m + 1) w a₀ = ((m : ℝ) + 1) • iteratedDeriv m q a₀ := by
  have key : ∀ (m : ℕ) (a : ℝ), iteratedDeriv (m + 1) w a =
      (a - a₀) • iteratedDeriv (m + 1) q a + ((m : ℝ) + 1) • iteratedDeriv m q a := by
    have hd : ∀ j : ℕ, Differentiable ℝ (iteratedDeriv j q) := fun j =>
      hq.differentiable_iteratedDeriv j (by exact WithTop.coe_lt_coe.2 (ENat.natCast_lt_top j))
    intro m
    induction m with
    | zero =>
      intro a
      have e : w = fun a => (a - a₀) • q a + w a₀ :=
        funext fun a => by rw [← h a]; abel
      simp only [zero_add, iteratedDeriv_one, iteratedDeriv_zero, CharP.cast_eq_zero, one_smul]
      conv_lhs => rw [e]
      exact ((((hasDerivAt_id a).sub_const a₀).smul (hq.differentiable (by simp) a).hasDerivAt).add_const
        _).deriv.trans (by simp)
    | succ m ih =>
      intro a
      rw [iteratedDeriv_succ, funext ih]
      refine ((((hasDerivAt_id a).sub_const a₀).smul (hd (m + 1) a).hasDerivAt).add
        ((hd m a).hasDerivAt.const_smul ((m : ℝ) + 1))).deriv.trans ?_
      simp only [id, one_smul, ← iteratedDeriv_succ, Nat.cast_succ]
      module
  simpa using key m a₀

/-- The value of an operator at a point is bounded by the value of its argument there and the
value of its commutator with the coordinate on the slope. -/
theorem exists_bound_const {r : ℕ} {L : (Line → Fin N → ℝ) → Line → ℝ}
    (hL : IsDiffOpOfOrder (𝓡 1) r L) {C : Set Line} (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Line → Fin N → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ v → ∀ x ∈ C,
      ∃ u : Line → Fin N → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ u ∧
        |L v x| ≤ B * ‖v x‖ + |commutator coord L u x| ∧
        ∀ m : ℕ, iteratedDeriv (m + 1) (fun a => v (linePoint a)) (coord x) =
          ((m : ℝ) + 1) • iteratedDeriv m (fun a => u (linePoint a)) (coord x) := by
  let e : Fin N → Line → Fin N → ℝ := fun b _ => Pi.single b 1
  have he : ∀ b, ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ (e b) := fun b => contMDiff_const
  choose B hB using fun b => hC.exists_bound_of_continuousOn
    (hL.contMDiff_apply _ (he b)).continuous.continuousOn
  refine ⟨∑ b, |B b|, Finset.sum_nonneg fun b _ => abs_nonneg _, fun v hv x hx => ?_⟩
  have hw : ContDiff ℝ ∞ fun a => v (linePoint a) :=
    (contMDiff_iff_contDiff.1 hv).comp contDiff_linePoint
  obtain ⟨q, hq, hs⟩ := exists_slope hw (coord x)
  have hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ fun y => q (coord y) :=
    contMDiff_iff_contDiff.2 (hq.comp contDiff_coord)
  refine ⟨fun y => q (coord y), hu, ?_, fun m => by
    simp only [coord_linePoint]
    exact iteratedDeriv_slope hq hs m⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ coord := contMDiff_iff_contDiff.2 contDiff_coord
  let K : Line → Fin N → ℝ := fun _ => v x
  let u : Line → Fin N → ℝ := fun y => q (coord y)
  have hv' : v = (coord • u + (-coord x) • u) + K := funext fun y => by
    have := hs (coord y)
    simp only [linePoint_coord] at this
    simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', K, u]
    rw [← add_smul, ← sub_eq_add_neg, ← this, sub_add_cancel]
  have hcu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ (coord • u) := contMDiff_coord_smul hu
  have hcx : ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ ((-coord x) • u) :=
    contMDiff_iff_contDiff.2 ((contMDiff_iff_contDiff.1 hu).const_smul (-coord x))
  have hK : L K = ∑ b, v x b • L (e b) := by
    have : ∀ t : Finset (Fin N), L (fun _ => ∑ b ∈ t, v x b • (Pi.single b 1 : Fin N → ℝ)) =
        ∑ b ∈ t, v x b • L (e b) := by
      intro t
      induction t using Finset.cons_induction with
      | empty =>
        have h0 := hL.map_smul 0 (fun _ => (0 : Fin N → ℝ)) contMDiff_const
        simp only [zero_smul] at h0
        simp only [Finset.sum_empty]
        exact h0
      | cons b t hb ih =>
        simp only [Finset.sum_cons]
        rw [← ih, ← hL.map_smul _ _ (he b)]
        exact hL.map_add (v x b • e b) (fun _ => ∑ b ∈ t, v x b • (Pi.single b 1 : Fin N → ℝ))
          (show ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ fun _ : Line =>
            v x b • (Pi.single b 1 : Fin N → ℝ) from contMDiff_const) contMDiff_const
    have h2 := this Finset.univ
    rwa [← pi_eq_sum_univ' (v x)] at h2
  have hval : L v x = commutator coord L u x + ∑ b, v x b * L (e b) x := by
    conv_lhs => rw [hv', hL.map_add _ _ (hcu.add hcx) contMDiff_const,
      hL.map_add _ _ hcu hcx, hL.map_smul _ _ hu, hK]
    simp [commutator]
    ring
  rw [hval, add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul ((hB b x hx).trans (le_abs_self _)) (norm_le_pi_norm (v x) b) (abs_nonneg _)
    (abs_nonneg _)

/-- An operator of order at most `r` on the line is bounded on a compact set by the first `r`
derivatives. -/
theorem exists_bound_isDiffOpOfOrder {r : ℕ} {L : (Line → Fin N → ℝ) → Line → ℝ}
    (hL : IsDiffOpOfOrder (𝓡 1) r L) {C : Set Line} (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Line → Fin N → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ v → ∀ x ∈ C,
      |L v x| ≤ B * ∑ m ∈ range (r + 1), ‖iteratedDeriv m (fun a => v (linePoint a)) (coord x)‖ := by
  induction r generalizing L with
  | zero =>
    obtain ⟨B, hB, h⟩ := exists_bound_const hL hC
    refine ⟨B, hB, fun v hv x hx => ?_⟩
    obtain ⟨u, hu, he⟩ := h v hv x hx
    have hz := congrFun (hL.iteratedCommutator_eq_zero [coord] rfl
      (by simpa using contMDiff_iff_contDiff.2 contDiff_coord) u hu) x
    simp only [iteratedCommutator, List.foldr_cons, List.foldr_nil] at hz
    rw [show commutator coord L u x = 0 from hz, abs_zero, add_zero] at he
    simpa [linePoint_coord] using he.1
  | succ r ih =>
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ coord := contMDiff_iff_contDiff.2 contDiff_coord
    obtain ⟨B, hB, h⟩ := exists_bound_const hL hC
    obtain ⟨B', hB', h'⟩ := ih (L := commutator coord L)
      { contMDiff_apply := fun u hu => (hL.contMDiff_apply _ (contMDiff_coord_smul hu)).sub
          (contMDiff_iff_contDiff.2 (contDiff_coord.smul
            (contMDiff_iff_contDiff.1 (hL.contMDiff_apply _ hu))))
        map_add := fun u v hu hv => by
          simp only [commutator, smul_add, hL.map_add _ _ (contMDiff_coord_smul hu) (contMDiff_coord_smul hv),
            hL.map_add _ _ hu hv]
          abel
        map_smul := fun c u hu => by
          simp only [commutator, smul_comm coord c, hL.map_smul c _ (contMDiff_coord_smul hu),
            hL.map_smul c _ hu, smul_sub]
        iteratedCommutator_eq_zero := fun fs hl hfs u hu => by
          have := hL.iteratedCommutator_eq_zero (fs ++ [coord]) (by simp [hl])
            (fun f hf => by
              rcases List.mem_append.1 hf with hf | hf
              · exact hfs f hf
              · rw [List.mem_singleton.1 hf]; exact hc) u hu
          simpa [iteratedCommutator, List.foldr_append] using this }
    refine ⟨B + B', add_nonneg hB hB', fun v hv x hx => ?_⟩
    obtain ⟨u, hu, he, hd⟩ := h v hv x hx
    refine he.trans ?_
    rw [Finset.sum_range_succ' _ (r + 1), add_mul]
    have hb : ‖v x‖ = ‖iteratedDeriv 0 (fun a => v (linePoint a)) (coord x)‖ := by
      simp [linePoint_coord]
    have hle : ∀ m, ‖iteratedDeriv m (fun a => u (linePoint a)) (coord x)‖ ≤
        ‖iteratedDeriv (m + 1) (fun a => v (linePoint a)) (coord x)‖ := fun m => by
      rw [hd m, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
    have hs := Finset.sum_le_sum fun m (_ : m ∈ range (r + 1)) => hle m
    have := (h' u hu x hx).trans (mul_le_mul_of_nonneg_left hs hB')
    have hn : 0 ≤ ∑ m ∈ range (r + 1),
        ‖iteratedDeriv (m + 1) (fun a => v (linePoint a)) (coord x)‖ :=
      Finset.sum_nonneg fun m _ => norm_nonneg _
    rw [hb]
    nlinarith [norm_nonneg (iteratedDeriv 0 (fun a => v (linePoint a)) (coord x))]

end BVTheory.Models
