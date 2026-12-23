/-
Numbers fitting the charts of a graph among stacked circles exist.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.ChartData

/-!
# Fitting numbers

For a small scale a node stays near the axes of its slot up to its lines, so short of the discs;
the twist of a band is the one that turns its two lines by half turns opposite to each other, and
it stays away from `±1` for slow times.

## Main results

* `GraphLink.exists_scale`: the scale of the nodes.
* `GraphLink.exists_isChartData`: the speed and the twists.
-/

noncomputable section

open Set Function
open scoped Real

namespace Manifold3.GraphLink

open Canon.UnknotTube (V)
open Canon.Clasper (nodeTurn)
open Clasper (slotRot)
open Clasper.GraphLink (breadth_pos)
open Clasper.ModelBridge (breadth reach step step_nonneg step_le_one step_eq_zero step_eq_one)

variable {N d : ℕ}

/-- A point in its coordinates along, across and over a plane. -/
theorem nodeTurn_eq_slotPoint (j : Fin 3) (r : V) :
    nodeTurn j r = slotPoint j (r 0) (r 1) (r 2) := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [nodeTurn, slotPoint, show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl,
      show (1 : Fin 3) - 2 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]

/-- A half piece is within the radius `5`. -/
theorem norm_le_of_mem_nodeHalf {ζ : ℂ} (h : ζ ∈ nodeHalf) : ‖ζ‖ ≤ 5 := by
  rcases h.1 with hn | ⟨i, hi, hi'⟩
  · linarith
  · have e : ‖(starRingEnd ℂ) (Clasper.slotDir i) * ζ‖ = ‖ζ‖ := by
      rw [norm_mul, Complex.norm_conj,
        show ‖Clasper.slotDir i‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
    rw [← e]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg hi]
    linarith [h.2 i]

/-- **The scale.** Short of the lines a small node stays outside the cylinder through the
circles, and its times stay bounded. -/
theorem exists_scale :
    ∃ k ε M : ℝ, 0 < k ∧ k ≤ 1 / 10 ∧ ε ≤ 1 / 16 ∧ 6 * k ≤ ε ∧
      (∀ j a b h, -3 ≤ a → |b| ≤ ε → |h| ≤ ε →
        (a ≤ 11 / 5 → slotMap (slotPoint j a b h) 1 < 0) ∧
          (a ≤ 10 / 3 → |slotMap (slotPoint j a b h) 2 - 1 / 2| ≤ M)) ∧
      ∀ p ∈ halfSet 0, (∀ j, slotX j p.2 < 51 / 20) →
        slotMap (nodePoint k p) 1 < 0 ∧ |slotMap (nodePoint k p) 2 - 1 / 2| ≤ M := by
  obtain ⟨ε, M, hε, hε', htube⟩ := exists_axis_tube
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : ℂ) 5)).exists_bound_of_continuousOn
    contDiff_starPoint.continuous.continuousOn
  set C' := max C 0 + 4
  have hC' : 4 ≤ C' := le_add_of_nonneg_left (le_max_right _ _)
  set k := min (1 / 10) (min (ε / 6) (ε / C'))
  have hk : 0 < k := lt_min (by norm_num) (lt_min (by linarith) (div_pos hε (by linarith)))
  have hk1 : k ≤ 1 / 10 := min_le_left _ _
  have hk6 : 6 * k ≤ ε := by
    have : k ≤ ε / 6 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hkC : k * C' ≤ ε := by
    rw [← le_div_iff₀ (by linarith)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨k, ε, M, hk, hk1, hε', hk6, htube, fun p hp hx => ?_⟩
  have hsmall : ∀ q : V, (∀ i, |q i| ≤ ε) → ∀ j, slotMap (nodeTurn j q) 1 < 0 ∧
      |slotMap (nodeTurn j q) 2 - 1 / 2| ≤ M := fun q hq j => by
    rw [nodeTurn_eq_slotPoint]
    obtain ⟨a₁, a₂⟩ := abs_le.1 (hq 0)
    obtain ⟨h1, h2⟩ := htube j (q 0) (q 1) (q 2) (by linarith) (hq 1) (hq 2)
    exact ⟨h1 (by linarith), h2 (by linarith)⟩
  have hh : |p.1| ≤ 1 := by
    rcases hp.2 with h | ⟨h, -⟩ <;> linarith
  have hn := norm_le_of_mem_nodeHalf hp.1
  have hsp : ∀ z : ℝ × ℂ, |z.1| ≤ 1 → ‖z.2‖ ≤ 5 → ∀ i, |starPoint z i| ≤ C' - 4 :=
    fun z h1 h2 i => by
      rw [show C' - 4 = max C 0 by simp [C']]
      exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (starPoint z) i)).trans
        ((hC z ⟨abs_le.1 h1, mem_closedBall_zero_iff.2 h2⟩).trans (le_max_left _ _))
  by_cases hin : ∀ j, slotX j p.2 ≤ 251 / 100
  · rw [nodePoint_eq_smul k hin, show k • starPoint p = nodeTurn 0 (k • starPoint p) from by
      ext i; simp [nodeTurn]]
    refine hsmall _ (fun i => ?_) 0
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left ((hsp p hh hn i).trans (by linarith)) hk.le).trans hkC
  push Not at hin
  obtain ⟨j, hj⟩ := hin
  set x := slotX j p.2 with hxdef
  set y := slotY j p.2
  have hy : |y| ≤ 11 / 5 := by
    rcases hp.1.1 with hball | ⟨i, hi, hi'⟩
    · have e : x ^ 2 + y ^ 2 = ‖p.2‖ ^ 2 := by
        have hn' : ‖(starRingEnd ℂ) (Clasper.slotDir j) * p.2‖ = ‖p.2‖ := by
          rw [norm_mul, Complex.norm_conj,
            show ‖Clasper.slotDir j‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
        rw [← hn', Complex.sq_norm, Complex.normSq_apply, hxdef]
        simp only [slotX, y, slotY]
        ring
      exact abs_le_of_sq_le_sq (by nlinarith [norm_nonneg p.2]) (by norm_num)
    · rcases eq_or_ne j i with rfl | hne
      · exact hi'
      · have := slotX_le_of_ne hne (ζ := p.2) (le_trans hi' (by norm_num : (11 : ℝ) / 5 ≤ 12 / 5))
        have : 0 ≤ slotX i p.2 := hi
        linarith
  obtain ⟨y₁, y₂⟩ := abs_le.1 hy
  have ep : p = slotRot j (p.1, ⟨x, y⟩) := Prod.ext rfl (slotDir_mul_slot j p.2).symm
  have hxj : x < 51 / 20 := hx j
  have hr := Clasper.ModelBridge.reach_bounds
  have hb := breadth_pos
  have hy2 : |y / (2 * breadth)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * breadth), div_le_one (by linarith)]
    simp only [breadth]; linarith
  rcases le_or_gt x (127 / 50) with hlow | hhigh
  · rw [ep, nodePoint_slotRot k j (h := p.1) (z := ⟨x, y⟩) (show -(1 / 2 : ℝ) ≤ x by linarith)
      (hy.trans (by norm_num))]
    refine hsmall _ (fun i => ?_) j
    have hz : ‖(⟨x, y⟩ : ℂ)‖ ≤ 5 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg (show (0 : ℝ) ≤ x by linarith)]
      linarith
    have h1 := hsp (p.1, ⟨x, y⟩) hh hz i
    have hL : |liftStep x * (k * (x / (3 * reach) + y / (2 * breadth)))| ≤ k * 2 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ liftStep x from step_nonneg), abs_mul, abs_of_pos hk]
      have h3 : |x / (3 * reach) + y / (2 * breadth)| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        have : |x / (3 * reach)| ≤ 1 := by
          rw [abs_le]
          constructor
          · have := div_nonneg (show (0 : ℝ) ≤ x by linarith)
              (show (0 : ℝ) ≤ 3 * reach by linarith)
            linarith
          · rw [div_le_one (by linarith)]; linarith
        linarith
      exact (mul_le_of_le_one_left (by positivity) step_le_one).trans
        (mul_le_mul_of_nonneg_left h3 hk.le)
    have hA : |alongShift j k x y| ≤ k * 2 := by
      rw [alongShift, show growStep x = 0 from step_eq_zero (by norm_num) hlow, zero_mul, add_zero,
        abs_mul, abs_of_nonneg (show 0 ≤ straightStep x from step_nonneg), abs_mul, abs_of_pos hk]
      have h3 : |1 - y / (2 * breadth)| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
      exact (mul_le_of_le_one_left (by positivity) step_le_one).trans
        (mul_le_mul_of_nonneg_left h3 hk.le)
    have hS : |bandShift j k x y i| ≤ k * 4 := by
      fin_cases i <;> simp [bandShift, -abs_mul]
      · linarith [abs_add_le (liftStep x * (k * (x / (3 * reach) + y / (2 * breadth))))
          (alongShift j k x y)]
      · linarith
      · linarith
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hk]
    nlinarith [mul_le_mul_of_nonneg_left h1 hk.le]
  · have h0 : p.1 = 0 := by
      rcases hp.2 with h | ⟨-, -, h⟩
      · simpa using h
      · have : x ≤ 253 / 100 := h j
        linarith
    rw [ep, h0, nodePoint_surface k j (by linarith) (hy.trans (by norm_num))]
    set g := growStep x
    have hg : 0 ≤ g ∧ g ≤ 1 := ⟨step_nonneg, step_le_one⟩
    set a := k * (x / reach + y / (2 * breadth)) + alongShift j k x y
    have ha : a = (1 - g) * (k * (x / reach + 1)) + g * bandAlong j x := by
      simp only [a, alongShift]
      rw [show straightStep x = 1 from step_eq_one (by norm_num) hhigh.le]
      ring
    have hσ : (0 : ℝ) < ![1, 2, 2] j := by fin_cases j <;> norm_num
    have hU : 0 ≤ k * (x / reach + 1) ∧ k * (x / reach + 1) < 7 / 3 := by
      have h1 : 0 ≤ x / reach := div_nonneg (by linarith) (by linarith)
      have h2 : x / reach ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact ⟨by positivity, by nlinarith⟩
    have hB : 0 ≤ bandAlong j x ∧ bandAlong j x < 7 / 3 := by
      have hu : 10 * (x - 51 / 20) / ![1, 2, 2] j < 0 := div_neg_of_neg_of_pos (by linarith) hσ
      have hl : -1 ≤ 10 * (x - 51 / 20) / ![1, 2, 2] j := by
        have : (1 : ℝ) ≤ ![1, 2, 2] j := by fin_cases j <;> norm_num
        rw [le_div_iff₀ hσ]; linarith
      rw [bandAlong]
      exact ⟨by linarith, by linarith⟩
    have haI : a ∈ Ico (0 : ℝ) (7 / 3) := by
      rw [ha]
      exact convex_Ico (0 : ℝ) (7 / 3) hU hB (sub_nonneg.2 hg.2) hg.1 (sub_add_cancel 1 g)
    have hby : |k * (y / breadth)| ≤ ε := by
      rw [abs_mul, abs_of_pos hk, abs_div, abs_of_pos hb]
      have h3 : |y| / breadth ≤ 6 := by rw [div_le_iff₀ hb]; simp only [breadth]; linarith
      nlinarith
    obtain ⟨h1, h2⟩ := htube j a (k * (y / breadth)) 0 (by linarith [haI.1]) hby
      (by simpa using hε.le)
    refine ⟨?_, h2 (by linarith [haI.2])⟩
    rcases le_or_gt a (11 / 5) with h3 | h3
    · exact h1 h3
    · rw [slotMap_slotPoint (by norm_num) h3.le (fun _ => by linarith [haI.2])
        fun _ => (le_abs_self _).trans (hby.trans (hε'.trans (by norm_num)))]
      have : ![1, 2, 2] j * (a - 7 / 3) < 0 := mul_neg_of_pos_of_neg hσ (by linarith [haI.2])
      simpa [slotTarget] using this

/-- **The speed and the twists.** -/
theorem exists_isChartData (Λ : SlotLayout d N) (fw : Fin d → Bool) {k ε M : ℝ} (hk : 0 < k)
    (hk1 : k ≤ 1 / 10) (hε : ε ≤ 1 / 16) (hk6 : 6 * k ≤ ε)
    (htube : ∀ j a b h, -3 ≤ a → |b| ≤ ε → |h| ≤ ε →
      (a ≤ 11 / 5 → slotMap (slotPoint j a b h) 1 < 0) ∧
        (a ≤ 10 / 3 → |slotMap (slotPoint j a b h) 2 - 1 / 2| ≤ M))
    (hnode : ∀ p ∈ halfSet 0, (∀ j, slotX j p.2 < 51 / 20) →
      slotMap (nodePoint k p) 1 < 0 ∧ |slotMap (nodePoint k p) 2 - 1 / 2| ≤ M) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioc 0 c₀, ∃ β, IsChartData Λ fw k c ε β := by
  have hpi := Real.pi_pos
  set e : ℝ := π / 4 - π / (4 * ((d : ℝ) + 1))
  have he : 0 ≤ e ∧ e < π / 4 := by
    have h1 : 0 < π / (4 * ((d : ℝ) + 1)) := by positivity
    have h2 : π / (4 * ((d : ℝ) + 1)) ≤ π / 4 :=
      div_le_div_of_nonneg_left hpi.le (by norm_num) (by
        linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    exact ⟨by simp only [e]; linarith, by simp only [e]; linarith⟩
  set B := Real.tan e
  have hB : 0 ≤ B ∧ B < 1 := ⟨Real.tan_nonneg_of_nonneg_of_le_pi_div_two he.1 (by linarith [he.2]),
    Real.tan_pi_div_four ▸ Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two he.1 (by linarith) he.2⟩
  have hM1 : (0 : ℝ) < |M| + 1 := by positivity
  refine ⟨min (1 / 4) (min (1 / (4 * (|M| + 1))) ((1 - B) / (10 * (1 + B)))),
    lt_min (by norm_num) (lt_min (by positivity) (div_pos (by linarith [hB.2])
      (by linarith [hB.1]))), fun c hc => ?_⟩
  have hc4 : c ≤ 1 / 4 := hc.2.trans (min_le_left _ _)
  have hcM : c * |M| < 1 / 2 := by
    have := hc.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [hc.1]
  have hcB : c * (10 * (1 + B)) ≤ 1 - B := by
    have := hc.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by linarith [hB.1])] at this
  let ang : Fin d × Fin 3 → ℝ := fun a => lineAngle a.1 (fw a.1) c a.2
  let mate : Fin d × Fin 3 → Fin d × Fin 3 := fun a =>
    Λ.place ((Λ.place.symm a).1, !(Λ.place.symm a).2)
  let Δ : Fin d × Fin 3 → ℝ := fun a => toIcoMod Real.two_pi_pos 0 (ang (mate a) - ang a)
  have hΔ : ∀ a, π / ((d : ℝ) + 1) ≤ Δ a ∧ Δ a ≤ 2 * π - π / ((d : ℝ) + 1) := fun a => by
    have hd : (0 : ℝ) < d := by exact_mod_cast a.1.pos
    have hne : (mate a).1 ≠ a.1 := by
      have := Λ.fst_place_not_ne (Λ.place.symm a).1 (Λ.place.symm a).2
      rwa [Equiv.apply_symm_apply] at this
    have hst : ∀ b j, |dirSign b * (c * (slotTime j - 1 / 2))| ≤ 1 / 4 := fun b j => by
      rw [abs_mul, abs_dirSign, one_mul, abs_mul, abs_of_pos hc.1]
      refine (mul_le_mul hc4 (?_ : |slotTime j - 1 / 2| ≤ 1) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
      fin_cases j <;> norm_num [slotTime]
    obtain ⟨u1, u2⟩ := abs_le.1 (hst (fw a.1) a.2)
    obtain ⟨w1, w2⟩ := abs_le.1 (hst (fw (mate a).1) (mate a).2)
    set m : ℝ := ((mate a).1 : ℕ) - (a.1 : ℕ)
    set δ := dirSign (fw (mate a).1) * (c * (slotTime (mate a).2 - 1 / 2)) -
      dirSign (fw a.1) * (c * (slotTime a.2 - 1 / 2))
    have hX : ang (mate a) - ang a = 2 * π * ((m + δ) / d) := by
      simp only [ang, lineAngle, slotClock, m, δ]; ring
    have hm : 1 ≤ m ∧ m ≤ d - 1 ∨ 1 ≤ -m ∧ -m ≤ d - 1 := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · refine Or.inr ⟨?_, ?_⟩
        · have : (((mate a).1 : ℕ) : ℝ) + 1 ≤ (a.1 : ℕ) := by exact_mod_cast h
          simp only [m]; linarith
        · have : ((a.1 : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast a.1.isLt
          have : (0 : ℝ) ≤ ((mate a).1 : ℕ) := Nat.cast_nonneg _
          simp only [m]; linarith
      · refine Or.inl ⟨?_, ?_⟩
        · have : ((a.1 : ℕ) : ℝ) + 1 ≤ ((mate a).1 : ℕ) := by exact_mod_cast h
          simp only [m]; linarith
        · have : (((mate a).1 : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast (mate a).1.isLt
          have : (0 : ℝ) ≤ (a.1 : ℕ) := Nat.cast_nonneg _
          simp only [m]; linarith
    obtain ⟨z, r, hr, hr1, hr2⟩ : ∃ (z : ℤ) (r : ℝ), (m + δ) / d = r + z ∧
        1 / (2 * ((d : ℝ) + 1)) ≤ r ∧ r ≤ 1 - 1 / (2 * ((d : ℝ) + 1)) := by
      have hlow : 1 / (2 * ((d : ℝ) + 1)) ≤ 1 / (2 * d) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have key : ∀ r, (1 : ℝ) / 2 ≤ r * d → r * d ≤ d - 1 / 2 →
          1 / (2 * ((d : ℝ) + 1)) ≤ r ∧ r ≤ 1 - 1 / (2 * ((d : ℝ) + 1)) := fun r h1 h2 => by
        have e1 : 1 / (2 * (d : ℝ)) ≤ r := by rw [div_le_iff₀ (by linarith)]; linarith
        have e2 : 1 / (2 * (d : ℝ)) ≤ 1 - r := by rw [div_le_iff₀ (by linarith)]; linarith
        exact ⟨by linarith, by linarith⟩
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨0, (m + δ) / d, by simp, key _ ?_ ?_⟩ <;>
          rw [div_mul_cancel₀ _ hd.ne'] <;> simp only [δ] <;> linarith
      · refine ⟨-1, (m + δ) / d + 1, by simp, key _ ?_ ?_⟩ <;>
          rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] <;> simp only [δ] <;> linarith
    have hpos : 0 < 1 / (2 * ((d : ℝ) + 1)) := by positivity
    have hΔeq : Δ a = 2 * π * r := by
      refine (toIcoMod_eq_iff Real.two_pi_pos).2
        ⟨⟨mul_nonneg Real.two_pi_pos.le (by linarith), by
          have := mul_lt_mul_of_pos_left (show r < 1 by linarith) Real.two_pi_pos
          linarith⟩, z, ?_⟩
      rw [hX, hr, zsmul_eq_mul]
      ring
    rw [hΔeq]
    have e1 : π / ((d : ℝ) + 1) = 2 * π * (1 / (2 * ((d : ℝ) + 1))) := by field_simp
    rw [e1]
    exact ⟨mul_le_mul_of_nonneg_left hr1 Real.two_pi_pos.le,
      by nlinarith [mul_le_mul_of_nonneg_left hr2 Real.two_pi_pos.le]⟩
  let β : Fin d × Fin 3 → ℝ := fun a => Real.tan ((π - Δ a) / 4)
  have hposd : 0 < π / ((d : ℝ) + 1) := by positivity
  have harg : ∀ a, -e ≤ (π - Δ a) / 4 ∧ (π - Δ a) / 4 ≤ e := fun a => by
    have e1 : π / (4 * ((d : ℝ) + 1)) = π / ((d : ℝ) + 1) / 4 := by field_simp
    obtain ⟨a1, a2⟩ := hΔ a
    simp only [e, e1]
    constructor <;> linarith
  have hβB : ∀ a, |β a| ≤ B := fun a => by
    have hmono := Real.strictMonoOn_tan.monotoneOn
    have hmem : ∀ x, -e ≤ x → x ≤ e → x ∈ Ioo (-(π / 2)) (π / 2) := fun x h1 h2 =>
      ⟨by linarith [he.2], by linarith [he.2]⟩
    obtain ⟨h1, h2⟩ := harg a
    refine abs_le.2 ⟨?_, hmono (hmem _ h1 h2) (hmem _ (by linarith [he.1]) le_rfl) h2⟩
    rw [← Real.tan_neg]
    exact hmono (hmem _ le_rfl (by linarith [he.1])) (hmem _ h1 h2) h1
  have hat : ∀ a, Real.arctan (β a) = (π - Δ a) / 4 := fun a =>
    Real.arctan_tan (by linarith [(harg a).1, he.2]) (by linarith [(harg a).2, he.2])
  have hmate : ∀ p b, mate (Λ.place (p, b)) = Λ.place (p, !b) := fun p b => by simp [mate]
  refine ⟨β, ⟨hk, hk1, hε, hk6, hc.1, hc4, fun a => (hβB a).trans_lt hB.2, fun a => ?_,
    fun p b => ?_, fun p b => ?_, fun j a b h h1 h2 h3 => ⟨(htube j a b h h1 h2 h3).1, fun h4 => ?_⟩,
    fun p hp hx => ⟨(hnode p hp hx).1, ?_⟩⟩⟩
  · have hb := breadth_pos
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast a.1.pos
    have hl : |bandRate d (fw a.1) k c a.2| ≤ π / 5 * c := by
      rw [bandRate, abs_div, abs_of_pos (show (0 : ℝ) < 5 * breadth * d by positivity),
        div_le_iff₀ (by positivity), abs_mul (2 * π), abs_mul (dirSign _ * c), abs_mul (dirSign _),
        abs_dirSign, one_mul, abs_mul (lineSign _),
        abs_of_pos hc.1, abs_of_pos hk, abs_of_pos Real.two_pi_pos,
        show |lineSign a.2| = 1 by
          obtain ⟨v, j⟩ := a; fin_cases j <;> simp [lineSign], one_mul]
      have h1 : 2 * k ≤ breadth * d := by
        have : (1 : ℝ) ≤ breadth := by norm_num [breadth]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hpi.le hc.1.le)]
    have hs : |bandSpeed (β a) (bandRate d (fw a.1) k c a.2)| ≤
        π / 5 * c * ((1 + B) / (1 - B)) := by
      have hb1 := (hβB a).trans_lt hB.2
      rw [bandSpeed, abs_div, abs_mul, abs_of_pos (sub_pos.2 hb1),
        abs_of_pos (show 0 < 1 + |β a| by positivity), mul_div_assoc]
      refine mul_le_mul hl ?_ (div_nonneg (by positivity) (sub_nonneg.2 hb1.le))
        (mul_nonneg (div_nonneg hpi.le (by norm_num)) hc.1.le)
      exact div_le_div₀ (by linarith [hB.1]) (by linarith [hβB a]) (by linarith [hB.2])
        (by linarith [hβB a])
    have hq : c * ((1 + B) / (1 - B)) ≤ 1 / 10 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith [hB.2])]
      linarith
    nlinarith
  · have key : Δ (Λ.place (p, !b)) = 2 * π - Δ (Λ.place (p, b)) := by
      obtain ⟨a1, a2⟩ := hΔ (Λ.place (p, b))
      have hz := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0
        (ang (mate (Λ.place (p, b))) - ang (Λ.place (p, b)))
      set z := toIcoDiv Real.two_pi_pos 0 (ang (mate (Λ.place (p, b))) - ang (Λ.place (p, b)))
      change Δ (Λ.place (p, b)) + z • (2 * π) = _ at hz
      rw [hmate] at hz
      refine (toIcoMod_eq_iff Real.two_pi_pos).2 ⟨⟨by linarith, by linarith⟩, -z - 1, ?_⟩
      rw [hmate, Bool.not_not]
      simp only [zsmul_eq_mul] at hz ⊢
      push_cast
      linarith
    simp only [β, key]
    rw [show (π - (2 * π - Δ (Λ.place (p, b)))) / 4 = -((π - Δ (Λ.place (p, b))) / 4) by ring,
      Real.tan_neg]
  · have hz := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0
      (ang (mate (Λ.place (p, b))) - ang (Λ.place (p, b)))
    set z := toIcoDiv Real.two_pi_pos 0 (ang (mate (Λ.place (p, b))) - ang (Λ.place (p, b)))
    change Δ (Λ.place (p, b)) + z • (2 * π) = _ at hz
    rw [hmate, zsmul_eq_mul] at hz
    show Complex.exp ((ang (Λ.place (p, !b)) : ℝ) * Complex.I) = _
    rw [hat, show ang (Λ.place (p, !b)) =
      ang (Λ.place (p, b)) + -4 * ((π - Δ (Λ.place (p, b))) / 4) + π + z * (2 * π) by linarith]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc (z : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one,
      add_mul, Complex.exp_add, Complex.exp_pi_mul_I, add_mul, Complex.exp_add, mul_neg_one]
  · rw [abs_mul, abs_of_pos hc.1]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc.1.le) hcM
    exact ((htube j a b h h1 h2 h3).2 h4).trans (le_abs_self M)
  · rw [abs_mul, abs_of_pos hc.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hnode p hp hx).2.trans (le_abs_self M))
      hc.1.le) hcM

end Manifold3.GraphLink
