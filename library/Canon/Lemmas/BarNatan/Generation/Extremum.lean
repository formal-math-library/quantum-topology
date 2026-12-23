/-
Births and deaths of circles, given as zero sets of functions.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.BarNatan.Generation.Elementary
import Canon.Lemmas.BarNatan.SupportedHomeo
import Mathlib.Topology.UrysohnsLemma

/-!
# Elementary births and deaths

Over a round disc the elementary birth is a dome: a wall over a circle up to the level `1 / 3`, and
above it the graph of a function of the distance from the centre.  A homeomorphism that moves the
points of the cylinder vertically makes the dome flat, so an elementary birth is the birth of a
circle in a flat disc.

## Main results

* `BarNatan.DiskCob3.exists_homeomorph_of_levels`: homeomorphisms of the cylinder that move the
  points vertically.
* `BarNatan.DiskCob3.exists_homMk_eq_birth`, `BarNatan.DiskCob3.exists_homMk_eq_death`: an
  elementary birth or death of a circle is the birth or death of the boundary of a disc.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

variable {B : Set ℂ} {S T : DiskCob3 B} {C : Set (ℂ × ℝ)} {a r : ℂ}

/-- Let `κ` be a continuous family of increasing maps of the interval onto itself.  There is a
homeomorphism that moves all points vertically, those over the closed subset `D` of the open disc by
the maps of the family, and fixes the points off the open cylinder. -/
theorem exists_homeomorph_of_levels {κ : ℂ × ℝ → ℝ} (hκ : Continuous κ)
    (hmono : ∀ z, StrictMonoOn (fun t => κ (z, t)) (Icc 0 1)) (h0 : ∀ z, κ (z, 0) = 0)
    (h1 : ∀ z, κ (z, 1) = 1) {D : Set ℂ} (hD : IsClosed D) (hD' : D ⊆ ball 0 1) :
    ∃ h : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), (∀ p ∉ openCylinder, h p = p) ∧ (∀ p, (h p).1 = p.1) ∧
      ∀ z ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, h (z, t) = (z, κ (z, t)) := by
  obtain ⟨n, hn0, hn1, hn⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_ball (x := (0 : ℂ)) (ε := 1)).isClosed_compl hD
    (disjoint_compl_left_iff_subset.2 hD')
  let u : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hu : ∀ t, u t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hu' : ∀ t ∈ Icc (0 : ℝ) 1, u t = t := fun t ht =>
    (max_eq_right (le_min zero_le_one ht.1)).trans (min_eq_right ht.2)
  let k : ℂ × ℝ → ℝ := fun p => p.2 + n p.1 * (κ (p.1, u p.2) - u p.2)
  have hk : Continuous k := by fun_prop
  have hfix : ∀ p ∉ openCylinder, k p = p.2 := by
    rintro ⟨z, t⟩ hp
    change t + n z * (κ (z, u t) - u t) = t
    rw [mem_openCylinder, not_and_or, not_and_or, not_lt, not_lt, not_lt] at hp
    rcases hp with hz | ht | ht
    · rw [hn0 fun hz' => hz.not_gt (mem_ball_zero_iff.1 hz'), Pi.zero_apply, zero_mul, add_zero]
    · have : u t = 0 := max_eq_left ((min_le_right _ _).trans ht)
      rw [this, h0, sub_self, mul_zero, add_zero]
    · have : u t = 1 := (max_eq_right (le_min zero_le_one (zero_le_one.trans ht))).trans
        (min_eq_left ht)
      rw [this, h1, sub_self, mul_zero, add_zero]
  have hstrict : ∀ z, StrictMono fun t => k (z, t) := by
    intro z s t hst
    change s + n z * (κ (z, u s) - u s) < t + n z * (κ (z, u t) - u t)
    have h1 : u s ≤ u t := max_le_max le_rfl (min_le_min le_rfl hst.le)
    have h2 : u t ≤ u s + (t - s) := by
      refine max_le (by linarith [(hu s).1]) ?_
      have h3 : min 1 s ≤ u s := le_max_right _ _
      rcases min_choice 1 s with h4 | h4 <;> rw [h4] at h3
      · linarith [min_le_left 1 t]
      · linarith [min_le_right 1 t]
    rcases h1.eq_or_lt with h3 | h3
    · rw [h3]
      linarith
    · have h4 : κ (z, u s) < κ (z, u t) := hmono z (hu s) (hu t) h3
      rcases (hn z).1.eq_or_lt with h5 | h5
      · rw [← h5]
        linarith
      · nlinarith [mul_pos h5 (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 (hn z).2) (sub_nonneg.2 h1)]
  have hbij : Function.Bijective fun p : ℂ × ℝ => (p.1, k p) := by
    constructor
    · rintro ⟨z, s⟩ ⟨w, t⟩ h
      obtain rfl : z = w := congrArg Prod.fst h
      exact Prod.ext rfl ((hstrict z).injective (congrArg Prod.snd h))
    · rintro ⟨z, y⟩
      by_cases hy : (z, y) ∈ openCylinder
      · have hy' := (mem_openCylinder.1 hy).2
        have hk' : Continuous fun t => k (z, t) := by fun_prop
        have e0 : k (z, 0) = 0 := hfix _ fun h => lt_irrefl _ (mem_openCylinder.1 h).2.1
        have e1 : k (z, 1) = 1 := hfix _ fun h => lt_irrefl _ (mem_openCylinder.1 h).2.2
        obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hk'.continuousOn
          ⟨e0.trans_le hy'.1.le, hy'.2.le.trans_eq e1.symm⟩
        exact ⟨(z, t), Prod.ext rfl ht⟩
      · exact ⟨(z, y), Prod.ext rfl (hfix _ hy)⟩
  refine ⟨(IsHomeomorph.of_eq_off_isCompact (continuous_fst.prodMk hk) hbij
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    fun p hp => Prod.ext rfl (hfix p fun h => hp (openCylinder_subset h))).homeomorph,
    fun p hp => Prod.ext rfl (hfix p hp), fun _ => rfl, fun z hz t ht => Prod.ext rfl ?_⟩
  change t + n z * (κ (z, u t) - u t) = κ (z, t)
  rw [hn1 hz, hu' t ht, Pi.one_apply, one_mul, add_sub_cancel]

/-- The increasing function of the interval that takes the level at which `ramp 1 (-1)` is `m` to
the level `1 / 2`. -/
def domeLevel (m t : ℝ) : ℝ :=
  1 / 2 + (m - ramp 1 (-1) t) / 6 + (1 + m / 2) * min 0 (t - 1 / 3) +
    (1 - m / 2) * max 0 (t - 2 / 3)

theorem ramp_le_one (t : ℝ) : ramp 1 (-1) t ≤ 1 := by
  unfold ramp
  linarith [Real.smoothTransition.nonneg (3 * t - 1)]

variable {m t : ℝ}

theorem strictMono_domeLevel (h0 : 0 ≤ m) (h1 : m ≤ 1) : StrictMono (domeLevel m) := by
  intro s t hst
  have h2 := Real.smoothTransition.monotone (show 3 * s - 1 ≤ 3 * t - 1 by linarith)
  have h3 : min 0 (s - 1 / 3) ≤ min 0 (t - 1 / 3) := min_le_min le_rfl (by linarith)
  have h4 : max 0 (s - 2 / 3) ≤ max 0 (t - 2 / 3) := max_le_max le_rfl (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + m / 2 by linarith)
  have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - m / 2 by linarith)
  unfold domeLevel ramp
  rcases lt_or_ge s (1 / 3) with hs | hs
  · have : min 0 (s - 1 / 3) < min 0 (t - 1 / 3) := by
      rw [min_eq_right (by linarith)]
      exact lt_min (by linarith) (by linarith)
    linarith [mul_lt_mul_of_pos_left this (show 0 < 1 + m / 2 by linarith)]
  rcases lt_or_ge (2 / 3) t with ht | ht
  · have : max 0 (s - 2 / 3) < max 0 (t - 2 / 3) := by
      rw [max_eq_right (a := 0) (b := t - 2 / 3) (by linarith)]
      exact max_lt (by linarith) (by linarith)
    linarith [mul_lt_mul_of_pos_left this (show 0 < 1 - m / 2 by linarith)]
  linarith [Real.smoothTransition_lt_of_lt (x := 3 * s - 1) (y := 3 * t - 1) (by linarith)
    (by linarith) (by linarith)]

theorem domeLevel_zero (m : ℝ) : domeLevel m 0 = 0 := by
  rw [domeLevel, ramp_of_le (by norm_num), min_eq_right (by norm_num), max_eq_left (by norm_num)]
  ring

theorem domeLevel_one (m : ℝ) : domeLevel m 1 = 1 := by
  rw [domeLevel, ramp_of_ge (by norm_num), min_eq_left (by norm_num), max_eq_right (by norm_num)]
  ring

theorem domeLevel_eq_half_iff (h0 : 0 ≤ m) (h1 : m < 1) :
    domeLevel m t = 1 / 2 ↔ ramp 1 (-1) t = m := by
  unfold domeLevel
  rcases le_or_gt t (1 / 3) with h | h
  · rw [ramp_of_le h, min_eq_right (by linarith), max_eq_left (by linarith)]
    refine iff_of_false (fun h' => ?_) h1.ne'
    nlinarith [mul_nonneg (show 0 ≤ 1 + m / 2 by linarith) (sub_nonneg.2 h)]
  rcases le_or_gt (2 / 3) t with h' | h'
  · rw [ramp_of_ge h', min_eq_left (by linarith), max_eq_right (by linarith)]
    refine iff_of_false (fun h2 => ?_) (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ 1 - m / 2 by linarith) (sub_nonneg.2 h')]
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  constructor <;> intro h <;> linarith

theorem domeLevel_one_le_half_iff : domeLevel 1 t ≤ 1 / 2 ↔ ramp 1 (-1) t = 1 := by
  unfold domeLevel
  rcases le_or_gt t (1 / 3) with h | h
  · rw [ramp_of_le h, min_eq_right (by linarith), max_eq_left (by linarith)]
    exact iff_of_true (by linarith) rfl
  · rw [min_eq_left (by linarith)]
    have h1 := le_max_left 0 (t - 2 / 3)
    have h2 := Real.smoothTransition.pos_of_pos (x := 3 * t - 1) (by linarith)
    unfold ramp
    constructor <;> intro h <;> linarith

/-- The radius of the circle on which `extremumFun 1` vanishes. -/
theorem exists_radius :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, Real.smoothTransition (1 - 2 * ρ ^ 2) = ρ ^ 2 := by
  have hc : Continuous fun x : ℝ => x ^ 2 - Real.smoothTransition (1 - 2 * x ^ 2) := by
    have := Real.smoothTransition.continuous
    fun_prop
  obtain ⟨ρ, hρ, h⟩ : ∃ ρ ∈ Icc (0 : ℝ) 1, ρ ^ 2 - Real.smoothTransition (1 - 2 * ρ ^ 2) = 0 := by
    refine intermediate_value_Icc zero_le_one hc.continuousOn ⟨?_, ?_⟩
    · rw [Real.smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    · rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
      norm_num
  refine ⟨ρ, ⟨hρ.1.lt_of_ne ?_, hρ.2.lt_of_ne ?_⟩, by linarith⟩
  · rintro rfl
    rw [Real.smoothTransition.one_of_one_le (by norm_num)] at h
    norm_num at h
  · rintro rfl
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)] at h
    norm_num at h

/-- An elementary birth of a circle is the birth of the boundary of a round disc. -/
theorem exists_homMk_eq_birth (hC : IsCobordism S T C)
    (h : IsPiece a r (fun p => extremumFun (ramp 1 (-1) p.2) p.1) S.curve C) :
    ∃ D, ∃ hD : AddsDisc S T D, homMk C hC = hD.birth := by
  have hr : 0 < ‖r‖ := norm_pos_iff.2 h.ne_zero
  obtain ⟨ρ, hρ, hρ'⟩ := exists_radius
  have hrρ : 0 < ‖r‖ * ρ := mul_pos hr hρ.1
  have hr1 : ‖r‖ * ρ < ‖r‖ := mul_lt_of_lt_one_right hr hρ.2
  have hfr : frontier (closedBall a (‖r‖ * ρ)) = sphere a (‖r‖ * ρ) := frontier_closedBall _ hrρ.ne'
  have hβ : ∀ w : ℂ, ‖w‖ ≤ ρ → ρ ^ 2 ≤ Real.smoothTransition (1 - 2 * ‖w‖ ^ 2) := fun w hw => by
    rw [← hρ']
    exact Real.smoothTransition.monotone
      (by linarith [pow_le_pow_left₀ (norm_nonneg w) hw 2])
  have hβ' : ∀ w : ℂ, ρ < ‖w‖ → Real.smoothTransition (1 - 2 * ‖w‖ ^ 2) < ‖w‖ ^ 2 := fun w hw => by
    have h1 := pow_lt_pow_left₀ hw hρ.1.le two_ne_zero
    refine lt_of_le_of_lt ?_ h1
    rw [← hρ']
    exact Real.smoothTransition.monotone (by linarith)
  have hw : ∀ z, ∃ w, z = a + r * w ∧ dist z a = ‖r‖ * ‖w‖ := fun z => by
    refine ⟨r⁻¹ * (z - a), ?_, ?_⟩
    · rw [mul_inv_cancel_left₀ h.ne_zero, add_sub_cancel]
    · rw [← norm_mul, mul_inv_cancel_left₀ h.ne_zero, dist_eq_norm]
  have hin : ∀ w t, ‖w‖ ≤ 1 → t ∈ Icc (0 : ℝ) 1 → ((a + r * w, t) ∈ C ↔
      ‖w‖ ^ 2 = ramp 1 (-1) t * Real.smoothTransition (1 - 2 * ‖w‖ ^ 2)) := fun w t hw ht =>
    (h.inside w t hw ht).trans sub_eq_zero
  have htop : ∀ z, (z, (1 : ℝ)) ∈ C ↔ z ∈ S.curve := by
    obtain ⟨ε, hε, h⟩ := hC.exists_top
    exact fun z => h z 1 (by linarith) le_rfl
  have hbot : ∀ z, (z, (0 : ℝ)) ∈ C ↔ z ∈ T.curve := by
    obtain ⟨ε, hε, h⟩ := hC.exists_bottom
    exact fun z => h z 0 le_rfl hε
  have hS : ∀ w, ‖w‖ ≤ 1 → a + r * w ∉ S.curve := by
    intro w hw hz
    rw [← htop, hin w 1 hw ⟨zero_le_one, le_rfl⟩, ramp_of_ge (by norm_num)] at hz
    have h1 := Real.smoothTransition.nonneg (1 - 2 * ‖w‖ ^ 2)
    have h2 : ‖w‖ ^ 2 = 0 := by linarith [sq_nonneg ‖w‖]
    rw [h2, Real.smoothTransition.one_of_one_le (by norm_num)] at hz
    norm_num at hz
  have hD : AddsDisc S T (closedBall a (‖r‖ * ρ)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨(Homeomorph.smulOfNeZero (‖r‖ * ρ) hrρ.ne').trans (Homeomorph.addLeft a), ?_⟩
      exact (image_comp (fun z => a + z) (fun z => (‖r‖ * ρ) • z) _).trans
        (affinity_unitClosedBall hrρ.le a)
    · refine closedBall_subset_ball' ?_
      rw [dist_zero_right]
      linarith [h.norm_add_norm_lt_one]
    · refine disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨w, rfl, hw⟩ := hw z
      rw [mem_closedBall, hw, mul_le_mul_iff_right₀ hr] at hz'
      exact hS w (hz'.trans hρ.2.le) hz
    · ext z
      rw [← hbot, hfr, mem_union, mem_sphere]
      rcases le_or_gt ‖r‖ (dist z a) with hz | hz
      · rw [h.outside z 0 (dist_eq_norm z a ▸ hz) ⟨le_rfl, zero_le_one⟩]
        exact (or_iff_left fun h' => by linarith).symm
      · obtain ⟨w, rfl, hw⟩ := hw z
        rw [hw, mul_lt_iff_lt_one_right hr] at hz
        rw [hin w 0 hz.le ⟨le_rfl, zero_le_one⟩, ramp_of_le (by norm_num), one_mul, hw,
          or_iff_right (hS w hz.le), mul_right_inj' hr.ne']
        refine ⟨fun h' => ?_, fun h' => by rw [h', hρ']⟩
        rcases lt_trichotomy ‖w‖ ρ with h1 | h1 | h1
        · linarith [hβ w h1.le, pow_lt_pow_left₀ h1 (norm_nonneg w) two_ne_zero]
        · exact h1
        · linarith [hβ' w h1]
  let m : ℂ → ℝ := fun z => min 1 ((dist z a / ‖r‖) ^ 2 /
    max (Real.smoothTransition (1 - 2 * (dist z a / ‖r‖) ^ 2)) (ρ ^ 2))
  have hm0 : ∀ z, 0 ≤ m z := fun z => le_min zero_le_one (div_nonneg (sq_nonneg _)
    ((sq_nonneg ρ).trans (le_max_right _ _)))
  have hm1 : ∀ z, m z ≤ 1 := fun z => min_le_left _ _
  have hm : Continuous m := by
    have := Real.smoothTransition.continuous
    refine continuous_const.min (Continuous.div (by fun_prop) (by fun_prop) fun z => ?_)
    exact (lt_max_of_lt_right (pow_pos hρ.1 2)).ne'
  have hκ : Continuous fun p : ℂ × ℝ => domeLevel (m p.1) p.2 := by
    have := (contDiff_ramp 1 (-1)).continuous
    unfold domeLevel
    fun_prop
  obtain ⟨g, hg, hg1, hgD⟩ := exists_homeomorph_of_levels hκ
    (fun z => (strictMono_domeLevel (hm0 z) (hm1 z)).strictMonoOn _) (fun z => domeLevel_zero _)
    (fun z => domeLevel_one _) isClosed_closedBall hD.subset
  refine ⟨_, hD, homMk_eq_homMk.2 (isotopic_iff.2 ⟨g, hg, ?_⟩)⟩
  have key : ∀ p, p ∈ C ↔ g p ∈ birthSurface S.curve (closedBall a (‖r‖ * ρ)) := by
    rintro ⟨z, t⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    swap
    · have hp : (z, t) ∉ solidCylinder := fun h' => ht h'.2
      rw [hg _ fun h' => hp (openCylinder_subset h')]
      exact iff_of_false (fun h' => hp (hC.subset_solidCylinder h')) fun h' =>
        hp (hD.isCobordism_birth.subset_solidCylinder h')
    by_cases hz : z ∈ closedBall a (‖r‖ * ρ)
    · rw [hgD z hz t ht]
      obtain ⟨w, rfl, hw⟩ := hw z
      have hz' := hz
      rw [mem_closedBall, hw, mul_le_mul_iff_right₀ hr] at hz'
      have hwS := hS w (hz'.trans hρ.2.le)
      have hβw := hβ w hz'
      have hpos : 0 < Real.smoothTransition (1 - 2 * ‖w‖ ^ 2) := (pow_pos hρ.1 2).trans_le hβw
      have hmw : m (a + r * w) = ‖w‖ ^ 2 / Real.smoothTransition (1 - 2 * ‖w‖ ^ 2) := by
        simp only [m, hw, mul_div_cancel_left₀ _ hr.ne', max_eq_left hβw]
        refine min_eq_right ((div_le_one hpos).2 ?_)
        exact (pow_le_pow_left₀ (norm_nonneg w) hz' 2).trans hβw
      have hmem : ∀ l, (a + r * w, l) ∈ birthSurface S.curve (closedBall a (‖r‖ * ρ)) ↔
          (‖w‖ = ρ ∧ l ∈ Icc 0 (1 / 2)) ∨ l = 1 / 2 := fun l => by
        refine (or_iff_right fun h' => hwS h'.1).trans (or_congr (and_congr_left' ?_)
          (and_iff_right hz))
        rw [hfr, mem_sphere, hw, mul_right_inj' hr.ne']
      rw [hin w t (hz'.trans hρ.2.le) ht, hmem, ← div_eq_iff hpos.ne', ← hmw]
      rcases hz'.eq_or_lt with h1 | h1
      · rw [show m (a + r * w) = 1 by rw [hmw, h1, hρ', div_self (pow_pos hρ.1 2).ne'], eq_comm,
          ← domeLevel_one_le_half_iff]
        have h0 : 0 ≤ domeLevel 1 t := (domeLevel_zero 1).ge.trans
          ((strictMono_domeLevel zero_le_one le_rfl).monotone ht.1)
        exact ⟨fun h' => Or.inl ⟨h1, h0, h'⟩, fun h' => h'.elim (fun h' => h'.2.2) le_of_eq⟩
      · have h2 : m (a + r * w) < 1 := by
          rw [hmw, div_lt_one hpos]
          exact (pow_lt_pow_left₀ h1 (norm_nonneg w) two_ne_zero).trans_le hβw
        rw [or_iff_right fun h' => h1.ne h'.1, domeLevel_eq_half_iff (hm0 _) h2, eq_comm]
    · have hl : (g (z, t)).2 ∈ Icc (0 : ℝ) 1 := by
        by_cases hp : (z, t) ∈ openCylinder
        · exact (openCylinder_subset (apply_mem_openCylinder hg hp)).2
        · rwa [hg _ hp]
      have e : g (z, t) = (z, (g (z, t)).2) := Prod.ext (hg1 _) rfl
      rw [e]
      refine Iff.trans ?_ (or_iff_left fun h' => ?_).symm
      · refine Iff.trans ?_ (and_iff_left hl).symm
        rcases le_or_gt ‖r‖ (dist z a) with h1 | h1
        · exact h.outside z t (dist_eq_norm z a ▸ h1) ht
        · obtain ⟨w, rfl, hw⟩ := hw z
          rw [mem_closedBall, hw, mul_le_mul_iff_right₀ hr, not_le] at hz
          rw [hw, mul_lt_iff_lt_one_right hr] at h1
          rw [hin w t h1.le ht]
          refine iff_of_false (fun h' => ?_) (hS w h1.le)
          have h2 := mul_le_mul_of_nonneg_right (ramp_le_one t)
            (Real.smoothTransition.nonneg (1 - 2 * ‖w‖ ^ 2))
          linarith [hβ' w hz]
      · exact hz (h'.elim (fun h' => hD.frontier_subset h'.1) fun h' => h'.1)
  rw [show C = g ⁻¹' birthSurface S.curve (closedBall a (‖r‖ * ρ)) from Set.ext key,
    g.image_preimage]

/-- An elementary death of a circle is the death of the boundary of a round disc. -/
theorem exists_homMk_eq_death (hC : IsCobordism S T C)
    (h : IsPiece a r (fun p => extremumFun (ramp (-1) 1 p.2) p.1) S.curve C) :
    ∃ D, ∃ hD : AddsDisc T S D, homMk C hC = hD.death := by
  have hflip : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hbot : ∀ z, (z, (0 : ℝ)) ∈ C ↔ z ∈ T.curve := by
    obtain ⟨ε, hε, h⟩ := hC.exists_bottom
    exact fun z => h z 0 le_rfl hε
  have h' : IsPiece a r (fun p => extremumFun (ramp 1 (-1) p.2) p.1) T.curve (flip ⁻¹' C) := by
    refine ⟨h.ne_zero, h.norm_add_norm_lt_one, fun z t hz ht => ?_, fun z t hz ht => ?_⟩
    · rw [mem_preimage, flip_apply, h.inside z _ hz (hflip ht)]
      have : ramp (-1) 1 (1 - t) = ramp 1 (-1) t := by
        rw [ramp, ramp, show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring,
          Real.smoothTransition_one_sub]
        ring
      simp only [this]
    · rw [mem_preimage, flip_apply, h.outside z _ hz (hflip ht), ← hbot,
        h.outside z 0 hz ⟨le_rfl, zero_le_one⟩]
  obtain ⟨D, hD, e⟩ := exists_homMk_eq_birth hC.reverse h'
  exact ⟨D, hD, by rw [← hD.reverse_birth, ← e, ← reverse_homMk hC, reverse_reverse]⟩

end BarNatan.DiskCob3
