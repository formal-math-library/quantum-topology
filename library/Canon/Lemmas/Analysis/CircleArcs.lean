/-
Arcs of the circle and height functions that are monotone along given arcs.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Compact

/-!
# Height functions that are monotone along arcs of circles

The circles are `ℝ` modulo `2π`.  An arc `[a, b]` of length less than `2π` is described by a
cosine inequality, which makes neighbourhoods of arcs and cut-off functions easy to write down.
The main result, `CircleArc.exists_layered_height`, modifies given smooth periodic functions on
finitely many circles along finitely many pairwise disjoint arcs, so that on each arc the new
function is strictly monotone with nonvanishing derivative and stays within `1 / 4` of a prescribed
level, while the values at finitely many points outside the arcs are kept.

## Main results

* `CircleArc.exists_int_mem_Icc_iff_cos`: the cosine description of an arc.
* `CircleArc.bump`: a smooth periodic function which is strictly increasing on a given arc.
* `CircleArc.exists_layered_height`: the modification of height functions along arcs.
-/

open scoped ContDiff Topology

namespace CircleArc

/-- A real number `u` lies, modulo `2π`, on the arc `[a, b]` of length less than `2π` exactly if
the cosine of its distance from the midpoint of the arc is at least the cosine of half the length
of the arc. -/
theorem exists_int_mem_Icc_iff_cos {a b u : ℝ} (hab : a ≤ b) (hb : b < a + 2 * Real.pi) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc a b) ↔
      Real.cos ((b - a) / 2) ≤ Real.cos (u - (a + b) / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hw0 : 0 ≤ (b - a) / 2 := by linarith
  have hwpi : (b - a) / 2 < Real.pi := by linarith
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have h1 : Real.cos (u - (a + b) / 2) = Real.cos (|u + k * (2 * Real.pi) - (a + b) / 2|) := by
      rw [Real.cos_abs]
      have : u + k * (2 * Real.pi) - (a + b) / 2 = u - (a + b) / 2 + k * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [h1]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwpi.le
    rw [abs_le]
    constructor <;> linarith
  · intro h
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    -- reduce `u - (a + b) / 2` to the interval `(-π, π]`
    set θ := u - (a + b) / 2 - toIocDiv hp (-Real.pi) (u - (a + b) / 2) • (2 * Real.pi) with hθ
    have hmem : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      sub_toIocDiv_zsmul_mem_Ioc hp (-Real.pi) (u - (a + b) / 2)
    have hcos : Real.cos θ = Real.cos (u - (a + b) / 2) := by
      rw [hθ, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi]
    have habs : |θ| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hmem.1, hmem.2]
    have hle : |θ| ≤ (b - a) / 2 := by
      by_contra hc
      have hlt : (b - a) / 2 < |θ| := not_le.1 hc
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hw0 habs hlt
      rw [Real.cos_abs, hcos] at this
      linarith
    rw [abs_le] at hle
    have hk : u + ((-toIocDiv hp (-Real.pi) (u - (a + b) / 2) : ℤ) : ℝ) * (2 * Real.pi) =
        θ + (a + b) / 2 := by
      rw [hθ, zsmul_eq_mul]
      push_cast
      ring
    refine ⟨-toIocDiv hp (-Real.pi) (u - (a + b) / 2), ?_, ?_⟩
    · rw [hk]
      linarith [hle.1]
    · rw [hk]
      linarith [hle.2]

/-- A smooth `2π`-periodic function of an angle that is strictly increasing on the arc
`[-w, w]`, `0 ≤ w < π`, and bounded by `1 / 4`: the function
`(δ / 4) * sin φ / (1 + δ + cos φ)` with `δ = (1 + cos w) / 2`. -/
noncomputable def bump (w φ : ℝ) : ℝ :=
  (1 + Real.cos w) / 8 * Real.sin φ / (1 + (1 + Real.cos w) / 2 + Real.cos φ)

/-- The cosine of an angle in `[0, π)` is greater than `-1`. -/
theorem neg_one_lt_cos {w : ℝ} (hw0 : 0 ≤ w) (hw : w < Real.pi) : -1 < Real.cos w := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hw0 le_rfl hw
  rwa [Real.cos_pi] at this

/-- The denominator in the definition of `bump` is positive. -/
theorem bump_denom_pos {w : ℝ} (hw0 : 0 ≤ w) (hw : w < Real.pi) (φ : ℝ) :
    0 < 1 + (1 + Real.cos w) / 2 + Real.cos φ := by
  have h1 := neg_one_lt_cos hw0 hw
  have h2 := Real.neg_one_le_cos φ
  linarith

/-- The function `bump w` is smooth. -/
theorem contDiff_bump {w : ℝ} (hw0 : 0 ≤ w) (hw : w < Real.pi) : ContDiff ℝ ∞ (bump w) := by
  unfold bump
  exact ContDiff.div (contDiff_const.mul Real.contDiff_sin)
    (contDiff_const.add Real.contDiff_cos) fun φ => (bump_denom_pos hw0 hw φ).ne'

/-- The function `bump w` is `2π`-periodic. -/
theorem periodic_bump (w : ℝ) : Function.Periodic (bump w) (2 * Real.pi) := by
  intro φ
  simp only [bump, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The function `bump w` is bounded by `1 / 4`. -/
theorem abs_bump_le {w : ℝ} (hw0 : 0 ≤ w) (hw : w < Real.pi) (φ : ℝ) : |bump w φ| ≤ 1 / 4 := by
  have h1 := neg_one_lt_cos hw0 hw
  have hd := bump_denom_pos hw0 hw φ
  have h2 := Real.neg_one_le_cos φ
  have hs := Real.abs_sin_le_one φ
  unfold bump
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul,
    abs_of_pos (by linarith : 0 < (1 + Real.cos w) / 8)]
  have : (1 + Real.cos w) / 8 * |Real.sin φ| ≤ (1 + Real.cos w) / 8 * 1 :=
    mul_le_mul_of_nonneg_left hs (by linarith)
  nlinarith

/-- The derivative of `bump w`. -/
theorem hasDerivAt_bump {w : ℝ} (hw0 : 0 ≤ w) (hw : w < Real.pi) (φ : ℝ) :
    HasDerivAt (bump w)
      ((1 + Real.cos w) / 8 * (1 + (1 + (1 + Real.cos w) / 2) * Real.cos φ) /
        (1 + (1 + Real.cos w) / 2 + Real.cos φ) ^ 2) φ := by
  have hd := (bump_denom_pos hw0 hw φ).ne'
  have h1 : HasDerivAt (fun φ => (1 + Real.cos w) / 8 * Real.sin φ)
      ((1 + Real.cos w) / 8 * Real.cos φ) φ := (Real.hasDerivAt_sin φ).const_mul _
  have h2 : HasDerivAt (fun φ => 1 + (1 + Real.cos w) / 2 + Real.cos φ) (-Real.sin φ) φ :=
    (Real.hasDerivAt_cos φ).const_add _
  refine (h1.div h2 hd).congr_deriv ?_
  congr 1
  linear_combination ((1 + Real.cos w) / 8) * Real.sin_sq_add_cos_sq φ

/-- The derivative of `bump w` is positive on the arc `[-w, w]` and its translates. -/
theorem deriv_bump_pos {w : ℝ} (hw0 : 0 ≤ w) (hw : w < Real.pi) {φ : ℝ}
    (hφ : Real.cos w ≤ Real.cos φ) : 0 < deriv (bump w) φ := by
  rw [(hasDerivAt_bump hw0 hw φ).deriv]
  have h1 := neg_one_lt_cos hw0 hw
  have hd := bump_denom_pos hw0 hw φ
  apply div_pos _ (pow_pos hd 2)
  apply mul_pos (by linarith)
  have h3 : 0 < 1 + (1 + (1 + Real.cos w) / 2) * Real.cos w := by nlinarith
  have h4 : (1 + (1 + Real.cos w) / 2) * Real.cos w ≤ (1 + (1 + Real.cos w) / 2) * Real.cos φ :=
    mul_le_mul_of_nonneg_left hφ (by linarith)
  linarith

/-- The function `bump w` is strictly increasing on `[-w, w]`. -/
theorem strictMonoOn_bump {w : ℝ} (hw0 : 0 ≤ w) (hw : w < Real.pi) :
    StrictMonoOn (bump w) (Set.Icc (-w) w) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_bump hw0 hw).continuous.continuousOn
    fun φ hφ => deriv_bump_pos hw0 hw ?_
  rw [interior_Icc] at hφ
  rw [← Real.cos_abs φ]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hw.le
  rw [abs_le]
  exact ⟨hφ.1.le, hφ.2.le⟩

/-- A smooth `2π`-periodic cut-off function around the point `m` of the circle: it vanishes where
`cos (u - m) ≤ b` and is equal to `1` where `a ≤ cos (u - m)`. -/
noncomputable def cutoff (m a b u : ℝ) : ℝ :=
  Real.smoothTransition ((Real.cos (u - m) - b) / (a - b))

/-- The cut-off function is smooth. -/
theorem contDiff_cutoff (m a b : ℝ) : ContDiff ℝ ∞ (cutoff m a b) := by
  unfold cutoff
  exact Real.smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)

/-- The cut-off function is `2π`-periodic. -/
theorem periodic_cutoff (m a b : ℝ) : Function.Periodic (cutoff m a b) (2 * Real.pi) := by
  intro u
  unfold cutoff
  rw [show u + 2 * Real.pi - m = u - m + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- The cut-off function vanishes where `cos (u - m) ≤ b`. -/
theorem cutoff_eq_zero {m a b u : ℝ} (hab : b < a) (h : Real.cos (u - m) ≤ b) :
    cutoff m a b u = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The cut-off function is equal to `1` where `a ≤ cos (u - m)`. -/
theorem cutoff_eq_one {m a b u : ℝ} (hab : b < a) (h : a ≤ Real.cos (u - m)) :
    cutoff m a b u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- A continuous function which is smaller than `C` at every point of a compact set is bounded on
this set by a constant smaller than `C`. -/
theorem exists_lt_forall_le_of_isCompact {s : Set ℝ} (hs : IsCompact s) {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (h : ∀ u ∈ s, f u < C) : ∃ β < C, ∀ u ∈ s, f u ≤ β := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨C - 1, by linarith, fun u hu => absurd hu (Set.notMem_empty u)⟩
  · obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn hne hf.continuousOn
    exact ⟨f x, h x hx, fun u hu => hmax hu⟩

/-- **Height functions that are monotone along arcs.**  Let `z₀ j` be smooth `2π`-periodic
functions on `n` circles, and let finitely many arcs be given: the arc `κ` is the arc
`[lo κ, hi κ]`, of length less than `2π`, of the circle `comp κ`, and different arcs of one circle
are disjoint.  Let moreover `Q j` be sets of points of the circles, finite modulo `2π`, outside
the arcs.  Then there are smooth `2π`-periodic functions `z j` which agree with `z₀ j` on `Q j`,
have nonvanishing derivative on the arcs, stay within `1 / 4` of a prescribed number `level κ` on
the arc `κ`, and are strictly decreasing along the arc `κ` if `down κ` holds and strictly
increasing otherwise. -/
theorem exists_layered_height {n q : ℕ} (z₀ : Fin n → ℝ → ℝ)
    (hz₀ : ∀ j, ContDiff ℝ ∞ (z₀ j)) (hper : ∀ j, Function.Periodic (z₀ j) (2 * Real.pi))
    (comp : Fin q → Fin n) (lo hi level : Fin q → ℝ) (down : Fin q → Prop)
    (hlo : ∀ κ, lo κ ≤ hi κ) (hhi : ∀ κ, hi κ < lo κ + 2 * Real.pi)
    (hdisj : ∀ κ μ, κ ≠ μ → comp κ = comp μ → ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ k : ℤ,
      u + k * (2 * Real.pi) ∉ Set.Icc (lo μ) (hi μ))
    (Q : Fin n → Set ℝ) (hQfin : ∀ j, (Q j ∩ Set.Ico 0 (2 * Real.pi)).Finite)
    (hQper : ∀ j, ∀ u ∈ Q j, ∀ k : ℤ, u + k * (2 * Real.pi) ∈ Q j)
    (hQ : ∀ κ, ∀ u ∈ Q (comp κ), u ∉ Set.Icc (lo κ) (hi κ)) :
    ∃ z : Fin n → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (z j)) ∧
      (∀ j, Function.Periodic (z j) (2 * Real.pi)) ∧
      (∀ j, ∀ u ∈ Q j, z j u = z₀ j u) ∧
      (∀ κ u, (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (lo κ) (hi κ)) →
        deriv (z (comp κ)) u ≠ 0) ∧
      (∀ κ, ∀ u ∈ Set.Icc (lo κ) (hi κ), |z (comp κ) u - level κ| ≤ 1 / 4) ∧
      ∀ κ, ∀ u ∈ Set.Icc (lo κ) (hi κ), ∀ v ∈ Set.Icc (lo κ) (hi κ), u < v →
        (down κ → z (comp κ) v < z (comp κ) u) ∧ (¬ down κ → z (comp κ) u < z (comp κ) v) := by
  classical
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  -- midpoints and half-lengths of the arcs
  set m : Fin q → ℝ := fun κ => (lo κ + hi κ) / 2 with hm
  set w : Fin q → ℝ := fun κ => (hi κ - lo κ) / 2 with hw
  have hw0 : ∀ κ, 0 ≤ w κ := fun κ => by simp only [hw]; linarith [hlo κ]
  have hwpi : ∀ κ, w κ < Real.pi := fun κ => by simp only [hw]; linarith [hhi κ]
  have harc : ∀ κ u, (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (lo κ) (hi κ)) ↔
      Real.cos (w κ) ≤ Real.cos (u - m κ) := fun κ u =>
    exists_int_mem_Icc_iff_cos (hlo κ) (hhi κ)
  have hcont : ∀ κ, Continuous fun u => Real.cos (u - m κ) := fun κ =>
    Real.continuous_cos.comp (continuous_id.sub continuous_const)
  -- thresholds separating each arc from the set `Q` and from the other arcs
  have hβ : ∀ κ, ∃ β < Real.cos (w κ), (∀ u ∈ Q (comp κ), Real.cos (u - m κ) ≤ β) ∧
      ∀ μ, μ ≠ κ → comp μ = comp κ → ∀ u, Real.cos (w μ) ≤ Real.cos (u - m μ) →
        Real.cos (u - m κ) ≤ β := by
    intro κ
    have hcomp : IsCompact ((Q (comp κ) ∩ Set.Ico 0 (2 * Real.pi)) ∪
        ⋃ μ : {μ : Fin q // μ ≠ κ ∧ comp μ = comp κ}, Set.Icc (lo μ) (hi μ)) :=
      (hQfin (comp κ)).isCompact.union (isCompact_iUnion fun μ => isCompact_Icc)
    obtain ⟨β, hβ1, hβ2⟩ := exists_lt_forall_le_of_isCompact hcomp (hcont κ)
      (C := Real.cos (w κ)) (by
        rintro u (⟨hu, -⟩ | hu)
        · by_contra hc
          obtain ⟨k, hk⟩ := (harc κ u).2 (not_lt.1 hc)
          exact hQ κ _ (hQper _ u hu k) hk
        · obtain ⟨⟨μ, hμ, hc⟩, hu⟩ := Set.mem_iUnion.1 hu
          by_contra hcon
          obtain ⟨k, hk⟩ := (harc κ u).2 (not_lt.1 hcon)
          exact hdisj μ κ hμ hc u hu k hk)
    refine ⟨β, hβ1, ?_, ?_⟩
    · intro u hu
      have hmem := sub_toIcoDiv_zsmul_mem_Ico hp 0 u
      rw [zero_add, zsmul_eq_mul] at hmem
      have hQ' : u - (toIcoDiv hp 0 u : ℝ) * (2 * Real.pi) ∈ Q (comp κ) := by
        have := hQper _ u hu (-toIcoDiv hp 0 u)
        push_cast at this
        rwa [neg_mul, ← sub_eq_add_neg] at this
      have h1 := hβ2 _ (Or.inl ⟨hQ', hmem⟩)
      have h2 : Real.cos (u - (toIcoDiv hp 0 u : ℝ) * (2 * Real.pi) - m κ) =
          Real.cos (u - m κ) := by
        rw [show u - (toIcoDiv hp 0 u : ℝ) * (2 * Real.pi) - m κ =
          u - m κ - (toIcoDiv hp 0 u : ℝ) * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
      rw [← h2]
      exact h1
    · intro μ hμ hc u hu
      obtain ⟨k, hk⟩ := (harc μ u).2 hu
      have h1 := hβ2 _ (Or.inr (Set.mem_iUnion.2 ⟨⟨μ, hμ, hc⟩, hk⟩))
      have h2 : Real.cos (u + k * (2 * Real.pi) - m κ) = Real.cos (u - m κ) := by
        rw [show u + (k : ℝ) * (2 * Real.pi) - m κ = u - m κ + (k : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      rw [← h2]
      exact h1
  choose β hβ1 hβ2 hβ3 using hβ
  set b : Fin q → ℝ := fun κ => (β κ + Real.cos (w κ)) / 2 with hb
  set a : Fin q → ℝ := fun κ => (b κ + Real.cos (w κ)) / 2 with ha
  have hβb : ∀ κ, β κ < b κ := fun κ => by simp only [hb]; linarith [hβ1 κ]
  have hba : ∀ κ, b κ < a κ := fun κ => by simp only [ha, hb]; linarith [hβ1 κ]
  have haw : ∀ κ, a κ < Real.cos (w κ) := fun κ => by simp only [ha, hb]; linarith [hβ1 κ]
  -- the new heights along the arcs
  set sgn : Fin q → ℝ := fun κ => if down κ then -1 else 1 with hsgn
  set g : Fin q → ℝ → ℝ := fun κ u => level κ + sgn κ * bump (w κ) (u - m κ) with hg
  have hgsmooth : ∀ κ, ContDiff ℝ ∞ (g κ) := fun κ =>
    contDiff_const.add (contDiff_const.mul
      ((contDiff_bump (hw0 κ) (hwpi κ)).comp (contDiff_id.sub contDiff_const)))
  have hgper : ∀ κ, Function.Periodic (g κ) (2 * Real.pi) := by
    intro κ u
    simp only [hg]
    rw [show u + 2 * Real.pi - m κ = u - m κ + 2 * Real.pi by ring, periodic_bump]
  set z : Fin n → ℝ → ℝ := fun j u => z₀ j u +
    ∑ κ, if comp κ = j then cutoff (m κ) (a κ) (b κ) u * (g κ u - z₀ j u) else 0 with hz
  -- near the arc `κ` the new height is `g κ`
  have hznear : ∀ κ u, Real.cos (w κ) ≤ Real.cos (u - m κ) → z (comp κ) =ᶠ[𝓝 u] g κ := by
    intro κ u hu
    have h1 : ∀ᶠ v in 𝓝 u, a κ < Real.cos (v - m κ) :=
      (hcont κ).continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le (haw κ) hu))
    have h2 : ∀ᶠ v in 𝓝 u, ∀ μ, μ ≠ κ → comp μ = comp κ → Real.cos (v - m μ) < b μ := by
      rw [Filter.eventually_all]
      intro μ
      by_cases hμ : μ ≠ κ ∧ comp μ = comp κ
      · have hlt : Real.cos (u - m μ) < b μ :=
          lt_of_le_of_lt (hβ3 μ κ hμ.1.symm hμ.2.symm u hu) (hβb μ)
        filter_upwards [(hcont μ).continuousAt.eventually (gt_mem_nhds hlt)] with v hv _ _
          using hv
      · exact Filter.Eventually.of_forall fun v h1 h2 => absurd ⟨h1, h2⟩ hμ
    filter_upwards [h1, h2] with v hv1 hv2
    simp only [hz]
    rw [Finset.sum_eq_single κ]
    · rw [if_pos rfl, cutoff_eq_one (hba κ) hv1.le]
      ring
    · intro μ _ hμ
      split_ifs with hc
      · rw [cutoff_eq_zero (hba μ) (hv2 μ hμ hc).le, zero_mul]
      · rfl
    · intro h
      exact absurd (Finset.mem_univ κ) h
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine (hz₀ j).add (ContDiff.sum fun κ _ => ?_)
    split_ifs
    · exact (contDiff_cutoff _ _ _).mul ((hgsmooth κ).sub (hz₀ j))
    · exact contDiff_const
  · intro j u
    simp only [hz]
    rw [hper j u]
    congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [periodic_cutoff, hgper κ u]
  · intro j u hu
    simp only [hz]
    rw [Finset.sum_eq_zero, add_zero]
    intro κ _
    split_ifs with hc
    · subst hc
      rw [cutoff_eq_zero (hba κ) ((hβ2 κ u hu).trans (hβb κ).le), zero_mul]
    · rfl
  · intro κ u hu
    have hu' := (harc κ u).1 hu
    rw [(hznear κ u hu').deriv_eq]
    have hd : HasDerivAt (g κ) (sgn κ * deriv (bump (w κ)) (u - m κ)) u := by
      have hb := ((contDiff_bump (hw0 κ) (hwpi κ)).differentiable (by simp) (u - m κ)).hasDerivAt
      exact ((hb.comp_sub_const u (m κ)).const_mul (sgn κ)).const_add (level κ)
    rw [hd.deriv]
    apply mul_ne_zero
    · simp only [hsgn]
      split_ifs <;> norm_num
    · exact (deriv_bump_pos (hw0 κ) (hwpi κ) hu').ne'
  · intro κ u hu
    have hu' := (harc κ u).1 ⟨0, by simpa using hu⟩
    rw [(hznear κ u hu').eq_of_nhds]
    simp only [hg]
    rw [add_sub_cancel_left, abs_mul]
    have h1 : |sgn κ| = 1 := by
      simp only [hsgn]
      split_ifs <;> simp
    rw [h1, one_mul]
    exact abs_bump_le (hw0 κ) (hwpi κ) _
  · intro κ u hu v hv huv
    have hu' := (harc κ u).1 ⟨0, by simpa using hu⟩
    have hv' := (harc κ v).1 ⟨0, by simpa using hv⟩
    rw [(hznear κ u hu').eq_of_nhds, (hznear κ v hv').eq_of_nhds]
    have hmono : bump (w κ) (u - m κ) < bump (w κ) (v - m κ) :=
      strictMonoOn_bump (hw0 κ) (hwpi κ)
        ⟨by simp only [hm, hw]; linarith [hu.1], by simp only [hm, hw]; linarith [hu.2]⟩
        ⟨by simp only [hm, hw]; linarith [hv.1], by simp only [hm, hw]; linarith [hv.2]⟩
        (by linarith)
    simp only [hg]
    constructor
    · intro hd
      simp only [hsgn, if_pos hd]
      linarith
    · intro hd
      simp only [hsgn, if_neg hd]
      linarith

end CircleArc
