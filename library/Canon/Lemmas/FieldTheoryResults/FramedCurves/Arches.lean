/-
Planar arcs with one turning point.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.FieldTheoryResults.FramedCurves.StraightLines
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Order.Monotone.Union

/-!
# Planar arcs with one turning point

Two arcs that come down from the top of the cube, turn once and go up again are isotopic.

## Main definitions

* `FieldTheoryResults.FramedCurves.IsArch c u`: the curve `c` is such an arc, with its turning point at `u`.

## Main results

* `FieldTheoryResults.FramedCurves.IsArch.isIsotopic`
-/

open Set Filter Topology Function
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ}

/-- The ends of an arc at the top of the cube. -/
def archEnds : Unit × Bool ≃ Fin 0 ⊕ Fin 2 where
  toFun z := .inr (bif z.2 then 1 else 0)
  invFun := Sum.elim (fun r => r.elim0) fun r => ((), decide (r = 1))
  left_inv := by decide
  right_inv := by decide

/-- The planar curve `c` comes down from the top of the cube until the time `u` and goes up
again. -/
structure IsBend (c : ℝ → EuclideanSpace ℝ (Fin (k + 2))) (u : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ c
  mem_Ioo t (l : Fin (k + 1)) : c t l.castSucc ∈ Ioo (0 : ℝ) 1
  depth_eq t (j : Fin k) : c t (depth j) = 1 / 2
  inside : ∀ t ∈ Ioo (0 : ℝ) 1, c t height ∈ Ioo (0 : ℝ) 1
  exists_eq ε : ∃ m > 0, ∀ v ≥ 0, c (beyond ε v) = place (c (beyond ε 0) row) (1 + m * v)
  turn_mem : u ∈ Ioo (0 : ℝ) 1
  falls : ∀ t < u, deriv (fun t => c t height) t < 0
  rises : ∀ t > u, 0 < deriv (fun t => c t height) t

/-- The planar curve `c` comes down from the top of the cube until the time `u` and goes up again on
the right. -/
structure IsArch (c : ℝ → EuclideanSpace ℝ (Fin (k + 2))) (u : ℝ) : Prop extends IsBend c u where
  row_lt : c 0 row < c 1 row
  turns : 0 < deriv (fun t => c t row) u
  row_lt_row : ∀ t < u, ∀ t' > u, c t height = c t' height → c t row < c t' row

variable {s s' : Bool} {c d : ℝ → EuclideanSpace ℝ (Fin (k + 2))} {u v : ℝ}

theorem deriv_apply (hc : ContDiff ℝ ∞ c) (t : ℝ) (l : Fin (k + 2)) :
    deriv c t l = deriv (fun t => c t l) t :=
  ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (hc.differentiable (by simp) t).hasDerivAt).deriv.symm

namespace IsBend

variable (h : IsBend c u)
include h

theorem continuous_apply (l : Fin (k + 2)) : Continuous fun t => c t l :=
  (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).continuous.comp
    h.contDiff.continuous

theorem strictAntiOn : StrictAntiOn (fun t => c t height) (Iic u) :=
  strictAntiOn_of_deriv_neg (convex_Iic u) (h.continuous_apply _).continuousOn fun t ht =>
    h.falls t (by simpa using ht)

theorem strictMonoOn : StrictMonoOn (fun t => c t height) (Ici u) :=
  strictMonoOn_of_deriv_pos (convex_Ici u) (h.continuous_apply _).continuousOn fun t ht =>
    h.rises t (by simpa using ht)

/-- There is a parameter with opposite values at the points of the same height. -/
theorem exists_orderIso : ∃ ψ : ℝ ≃o ℝ, ψ 0 = u ∧ ∀ w, c (ψ w) height = c u height + |w| := by
  let η : ℝ → ℝ := fun t => if t ≤ u then c u height - c t height else c t height - c u height
  have h0 : ∀ {t}, t ≤ u → η t = c u height - c t height := fun ht => if_pos ht
  have h1 : ∀ {t}, u ≤ t → η t = c t height - c u height := fun ht => by
    rcases ht.eq_or_lt with rfl | ht
    · simp [η]
    · exact if_neg ht.not_ge
  have hmono : StrictMono η := by
    refine StrictMonoOn.Iic_union_Ici (a := u) (fun t ht t' ht' htt => ?_) fun t ht t' ht' htt => ?_
    · rw [h0 ht, h0 ht']
      exact sub_lt_sub_left (h.strictAntiOn ht ht' htt) _
    · rw [h1 ht, h1 ht']
      exact sub_lt_sub_right (h.strictMonoOn ht ht' htt) _
  have hc : Continuous η := by
    refine Continuous.if_le (continuous_const.sub (h.continuous_apply _))
      ((h.continuous_apply _).sub continuous_const) continuous_id continuous_const fun t ht => ?_
    simp [show t = u from ht]
  have hu := (h.inside u h.turn_mem).2
  have hsurj : Surjective η := fun w => by
    obtain ⟨m, hm, h2⟩ := h.exists_eq false
    obtain ⟨m', hm', h3⟩ := h.exists_eq true
    refine mem_range_of_exists_le_of_exists_ge hc ⟨beyond false (|w| / m), ?_⟩
      ⟨beyond true (|w| / m'), ?_⟩
    · have h4 : 0 ≤ |w| / m := by positivity
      have h5 := neg_abs_le w
      rw [h0 (t := beyond false (|w| / m)) ((neg_nonpos.2 h4).trans h.turn_mem.1.le), h2 _ h4,
        place_height, mul_div_cancel₀ _ hm.ne']
      linarith
    · have h4 : 0 ≤ |w| / m' := by positivity
      have h5 := le_abs_self w
      rw [h1 (t := beyond true (|w| / m')) (h.turn_mem.2.le.trans (le_add_of_nonneg_right h4)),
        h3 _ h4, place_height, mul_div_cancel₀ _ hm'.ne']
      linarith
  let ψ := (hmono.orderIsoOfSurjective η hsurj).symm
  have hψ : ∀ w, η (ψ w) = w := (hmono.orderIsoOfSurjective η hsurj).apply_symm_apply
  refine ⟨ψ, hmono.injective ?_, fun w => ?_⟩
  · rw [hψ, h0 le_rfl, sub_self]
  · have h2 := hψ w
    rcases le_total (ψ w) u with h3 | h3
    · have h4 : c u height ≤ c (ψ w) height := h.strictAntiOn.antitoneOn h3 self_mem_Iic h3
      rw [h0 h3] at h2
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h4 : c u height ≤ c (ψ w) height := h.strictMonoOn.monotoneOn self_mem_Ici h3 h3
      rw [h1 h3] at h2
      rw [abs_of_nonneg (by linarith)]
      linarith

theorem height_beyond_zero (ε : Bool) : c (beyond ε 0) height = 1 := by
  obtain ⟨m, -, h1⟩ := h.exists_eq ε
  rw [h1 0 le_rfl, place_height, mul_zero, add_zero]

/-- **The branches of a planar arc** do not cross each other. -/
theorem isArch (hinj : Injective c) (hd : deriv c u ≠ 0) (hr : c 0 row < c 1 row) : IsArch c u := by
  obtain ⟨ψ, hψ0, hψ⟩ := h.exists_orderIso
  have hup : ∀ t ≥ u, ψ (c t height - c u height) = t := fun t ht => by
    have h1 : 0 ≤ c t height - c u height :=
      sub_nonneg.2 (h.strictMonoOn.monotoneOn self_mem_Ici ht ht)
    refine h.strictMonoOn.injOn (hψ0.ge.trans (ψ.monotone h1)) ht ?_
    simp only [hψ, abs_of_nonneg h1, add_sub_cancel]
  have hdown : ∀ t ≤ u, ψ (-(c t height - c u height)) = t := fun t ht => by
    have h1 : 0 ≤ c t height - c u height :=
      sub_nonneg.2 (h.strictAntiOn.antitoneOn ht self_mem_Iic ht)
    refine h.strictAntiOn.injOn ((ψ.monotone (neg_nonpos.2 h1)).trans hψ0.le) ht ?_
    simp only [hψ, abs_neg, abs_of_nonneg h1, add_sub_cancel]
  have hR : Continuous fun t => c t row := h.continuous_apply _
  have hG : ∀ w > 0, c (ψ (-w)) row < c (ψ w) row := fun w hw => by
    by_contra hle
    have h0 : c u height < 1 := (h.inside u h.turn_mem).2
    have h1 : c (ψ (-(1 - c u height))) row < c (ψ (1 - c u height)) row := by
      have h2 := hdown 0 h.turn_mem.1.le
      have h3 := hup 1 h.turn_mem.2.le
      rw [show (0 : ℝ) = beyond false 0 by simp, h.height_beyond_zero] at h2
      rw [show (1 : ℝ) = beyond true 0 by simp, h.height_beyond_zero] at h3
      rw [h2, h3]
      simpa using hr
    obtain ⟨w', hw', heq⟩ := isPreconnected_Ioi.intermediate_value₂
      (mem_Ioi.2 hw) (mem_Ioi.2 (sub_pos.2 h0)) (hR.comp ψ.continuous).continuousOn
      (hR.comp (ψ.continuous.comp continuous_neg)).continuousOn (not_lt.1 hle) h1.le
    have h2 : ψ w' = ψ (-w') := hinj (ext_coords (by rw [hψ, hψ, abs_neg]) heq fun j => by
      rw [h.depth_eq, h.depth_eq])
    linarith [ψ.injective h2, mem_Ioi.1 hw']
  refine ⟨h, hr, ?_, fun t ht t' ht' heq => ?_⟩
  · have hmin : IsLocalMin (fun t => c t height) u := .of_forall fun t => by
      obtain ⟨w, rfl⟩ := ψ.surjective t
      simp only [hψ, le_add_iff_nonneg_right, abs_nonneg]
    have hne : deriv (fun t => c t row) u ≠ 0 := fun h0 => hd (ext_coords
      ((deriv_apply h.contDiff u _).trans hmin.deriv_eq_zero)
      ((deriv_apply h.contDiff u _).trans h0)
      fun j => (deriv_apply h.contDiff u _).trans (by simp [h.depth_eq]))
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hne.symm
    have h1 := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun t => c t row - c u row)
      (x₀ := u) (by rwa [deriv_sub_const]) (sub_self _)
    have h2 := (ψ.continuous.tendsto' 0 u hψ0).eventually h1
    have h3 := ((ψ.continuous.comp continuous_neg).tendsto' 0 u (by simpa using hψ0)).eventually h1
    obtain ⟨w, ⟨h4, h5⟩, hw⟩ := (((h2.and h3).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h6 := hψ0 ▸ ψ.strictMono (mem_Ioi.1 hw)
    have h7 := hψ0 ▸ ψ.strictMono (neg_neg_iff_pos.2 (mem_Ioi.1 hw))
    rw [sign_neg (sub_neg.2 h6), sign_eq_neg_one_iff] at h4
    rw [comp_apply, sign_pos (sub_pos.2 h7), sign_eq_one_iff] at h5
    linarith [hG w hw]
  · have h1 := hG (c t' height - c u height)
      (sub_pos.2 (h.strictMonoOn self_mem_Ici (le_of_lt ht') ht'))
    rwa [hup t' (le_of_lt ht'), ← heq, hdown t (le_of_lt ht)] at h1

/-- The curve in the other direction. -/
theorem reverse : IsBend (fun t => c (1 - t)) (1 - u) where
  contDiff := h.contDiff.comp (contDiff_const.sub contDiff_id)
  mem_Ioo t := h.mem_Ioo _
  depth_eq t := h.depth_eq _
  inside t ht := h.inside _ ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
  exists_eq ε := by
    have h1 : ∀ v, 1 - beyond ε v = beyond (!ε) v := fun v => by cases ε <;> simp
    simpa only [h1] using h.exists_eq (!ε)
  turn_mem := ⟨sub_pos.2 h.turn_mem.2, sub_lt_self _ h.turn_mem.1⟩
  falls t ht := by
    rw [deriv_comp_const_sub (f := fun t => c t height), neg_lt_zero]
    exact h.rises _ (lt_sub_comm.1 ht)
  rises t ht := by
    rw [deriv_comp_const_sub (f := fun t => c t height), neg_pos]
    exact h.falls _ (sub_lt_comm.1 ht)

/-- A planar arc goes from the left to the right in one of its two directions. -/
theorem exists_isArch (hinj : Injective c) (hd : deriv c u ≠ 0) :
    ∃ d v, IsArch d v ∧ range d = range c := by
  rcases lt_trichotomy (c 0 row) (c 1 row) with hr | hr | hr
  · exact ⟨c, u, h.isArch hinj hd hr, rfl⟩
  · have h1 : c (beyond false 0) = c (beyond true 0) := ext_coords
      (by rw [h.height_beyond_zero, h.height_beyond_zero]) (by simpa using hr) fun j => by
        rw [h.depth_eq, h.depth_eq]
    exact absurd (injective_beyond_zero (hinj h1)) (by simp)
  · refine ⟨_, _, h.reverse.isArch (hinj.comp sub_right_injective) ?_ (by simpa using hr), ?_⟩
    · rw [deriv_comp_const_sub, sub_sub_cancel]
      exact neg_ne_zero.2 hd
    · exact (Equiv.subLeft (1 : ℝ)).surjective.range_comp c

end IsBend

theorem smoothTransition_lt {t t' : ℝ} (h : t < t') (h1 : t < 1) (h0 : 0 < t') :
    Real.smoothTransition t < Real.smoothTransition t' := by
  rcases le_or_gt t 0 with h2 | h2
  · rw [Real.smoothTransition.zero_of_nonpos h2]
    exact Real.smoothTransition.pos_of_pos h0
  · rcases le_or_gt 1 t' with h3 | h3
    · rw [Real.smoothTransition.one_of_one_le h3]
      exact Real.smoothTransition.lt_one_of_lt_one h1
    · exact Real.smoothTransition_lt_of_lt h2.le h3.le h

/-- The curve `c`, with a row that grows from one end to the other. -/
def spread (c : ℝ → EuclideanSpace ℝ (Fin (k + 2))) (t : ℝ) : EuclideanSpace ℝ (Fin (k + 2)) :=
  place (c 0 row + Real.smoothTransition t * (c 1 row - c 0 row)) (c t height)

namespace IsArch

theorem spread_row (t : ℝ) :
    spread c t row = c 0 row + Real.smoothTransition t * (c 1 row - c 0 row) := place_row _ _

theorem spread_height (t : ℝ) : spread c t height = c t height := place_height _ _

theorem spread_row_lt (h : IsArch c u) {t t' : ℝ} (htt : t < t') (ht : t < 1) (ht' : 0 < t') :
    spread c t row < spread c t' row := by
  rw [spread_row, spread_row]
  have := mul_lt_mul_of_pos_right (smoothTransition_lt htt ht ht') (sub_pos.2 h.row_lt)
  linarith

theorem deriv_spread_row_pos (h : IsArch c u) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (fun t => spread c t row) t := by
  simp only [spread_row]
  rw [deriv_const_add, deriv_mul_const
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t)]
  exact mul_pos (FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos ht.1 ht.2)
    (sub_pos.2 h.row_lt)

theorem spread (h : IsArch c u) : IsArch (spread c) u where
  contDiff := by
    have h1 : ContDiff ℝ ∞ fun t => c t height := (EuclideanSpace.proj height :
      EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).contDiff.comp h.contDiff
    have h2 : FramedCurves.spread c = fun t => place 0 0 +
        (c 0 row + Real.smoothTransition t * (c 1 row - c 0 row)) • along k + c t height • up k :=
      funext fun t => place_eq _ _
    have h3 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    rw [h2]
    fun_prop
  mem_Ioo t l := by
    induction l using Fin.lastCases with
    | last =>
      change FramedCurves.spread c t row ∈ _
      rw [spread_row]
      exact (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem (h.mem_Ioo 0 (Fin.last k))
        (h.mem_Ioo 1 (Fin.last k)) ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    | cast l =>
      change FramedCurves.spread c t (depth l) ∈ _
      rw [FramedCurves.spread, place_depth]
      norm_num
  depth_eq t j := place_depth _ _ j
  inside t ht := by
    rw [spread_height]
    exact h.inside t ht
  exists_eq ε := by
    obtain ⟨m, hm, h1⟩ := h.exists_eq ε
    refine ⟨m, hm, fun v hv => ?_⟩
    have h2 : Real.smoothTransition (beyond ε v) = Real.smoothTransition (beyond ε 0) := by
      cases ε
      · rw [beyond_false, beyond_false, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hv),
          Real.smoothTransition.zero_of_nonpos (by simp)]
      · rw [beyond_true, beyond_true, Real.smoothTransition.one_of_one_le (by simpa using hv),
          Real.smoothTransition.one_of_one_le (by simp)]
    rw [spread_row, ← h2, FramedCurves.spread, h1 v hv, place_height]
  row_lt := by simpa [spread_row] using h.row_lt
  turn_mem := h.turn_mem
  falls := by simpa only [spread_height] using h.falls
  rises := by simpa only [spread_height] using h.rises
  turns := h.deriv_spread_row_pos h.turn_mem
  row_lt_row _ ht _ ht' _ :=
    h.spread_row_lt (ht.trans ht') (ht.trans h.turn_mem.2) (h.turn_mem.1.trans ht')

theorem hasEnds (h : IsArch c u) : HasEnds (a := []) (b := [s, s']) archEnds
    (Sum.elim (fun r => r.elim0) fun r => place ((![c 0 row, c 1 row] : Fin 2 → ℝ) r) 1)
      fun _ : Unit ⊕ Empty => c where
  bottom r := r.elim0
  top r := by
    rw [Sum.elim_inr, place_height]
    norm_num
  depth_eq := by
    rintro (r | r) j
    · exact r.elim0
    · exact place_depth _ _ j
  strictMono_bottom r := r.elim0
  strictMono_top := by
    have h1 : StrictMono ![c 0 row, c 1 row] := by
      simpa [Fin.strictMono_iff_lt_succ] using h.row_lt
    simpa using h1
  beyond_eq i ε := by
    obtain ⟨m, hm, h1⟩ := h.exists_eq ε
    refine ⟨m, hm, fun v hv => (h1 v hv).trans ?_⟩
    rw [place_add]
    cases ε
    · simp [archEnds, outward]
    · simp [archEnds, outward]
  arc_inside _ := h.inside
  circle_inside i := i.elim
  mem_Ioo _ := h.mem_Ioo

theorem eq_or_lt (h : IsArch c u) {t t' : ℝ} (heq : c t height = c t' height) :
    t = t' ∨ t < u ∧ u < t' ∨ t' < u ∧ u < t := by
  have key : ∀ {t t'}, c t height = c t' height → t ≤ u → u < t' → t < u := fun heq ht ht' =>
    lt_of_le_of_ne ht fun h3 => by
      subst h3
      exact (h.strictMonoOn self_mem_Ici ht'.le ht').ne heq
  rcases le_or_gt t u with ht | ht <;> rcases le_or_gt t' u with ht' | ht'
  · exact .inl (h.strictAntiOn.injOn ht ht' heq)
  · exact .inr (.inl ⟨key heq ht ht', ht'⟩)
  · exact .inr (.inr ⟨key heq.symm ht' ht, ht⟩)
  · exact .inl (h.strictMonoOn.injOn ht.le ht'.le heq)

/-- The first step: the row grows. -/
theorem isDirect_spread (h : IsArch c u) :
    IsDirect (fun _ : Unit ⊕ Empty => c) fun _ => FramedCurves.spread c where
  turned_ne i t _ r hr h0 := by
    obtain ⟨h1, h2⟩ := turned_eq_zero_iff.1 h0
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, deriv_apply h.contDiff,
      deriv_apply h.spread.contDiff, spread_height, sub_self, mul_zero, add_zero] at h1 h2
    rcases lt_trichotomy t u with h3 | rfl | h3
    · exact (h.falls t h3).ne h1
    · exact ((convex_Ioi (0 : ℝ)).add_smul_sub_mem h.turns h.spread.turns hr).ne' h2
    · exact (h.rises t h3).ne' h1
  eq_of_eq i j t ht t' r hr heq := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) heq
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, spread_height,
      sub_self, mul_zero, add_zero] at h1 h2
    have key : ∀ {t t'}, t < u → u < t' → c t height = c t' height →
        c t row + r * (FramedCurves.spread c t row - c t row) <
          c t' row + r * (FramedCurves.spread c t' row - c t' row) := fun ht ht' h3 => by
      have h4 := (convex_Ioi (0 : ℝ)).add_smul_sub_mem
        (mem_Ioi.2 (sub_pos.2 (h.row_lt_row _ ht _ ht' h3)))
        (mem_Ioi.2 (sub_pos.2 (h.spread.row_lt_row _ ht _ ht' (by simpa only [spread_height]))))
        hr
      simp only [smul_eq_mul, mem_Ioi] at h4
      linarith
    refine ⟨rfl, (h.eq_or_lt h1).resolve_right ?_⟩
    rintro (h3 | h3)
    · exact (key h3.1 h3.2 h1).ne h2
    · exact (key h3.1 h3.2 h1.symm).ne' h2

/-- The second step: the heights change. -/
theorem isDirect_spread_spread (h : IsArch c u) (h' : IsArch d v) :
    IsDirect (fun _ : Unit ⊕ Empty => FramedCurves.spread c) fun _ => FramedCurves.spread d where
  turned_ne i t ht r hr h0 := by
    have h2 := (turned_eq_zero_iff.1 h0).2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      deriv_apply h.spread.contDiff, deriv_apply h'.spread.contDiff] at h2
    exact ((convex_Ioi (0 : ℝ)).add_smul_sub_mem (h.deriv_spread_row_pos ht)
      (h'.deriv_spread_row_pos ht) hr).ne' h2
  eq_of_eq i j t ht t' r hr heq := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) heq
    have key : ∀ {t t' : ℝ}, t < t' → t < 1 → 0 < t' →
        FramedCurves.spread c t row +
            r * (FramedCurves.spread d t row - FramedCurves.spread c t row) <
          FramedCurves.spread c t' row +
            r * (FramedCurves.spread d t' row - FramedCurves.spread c t' row) :=
      fun h2 h3 h4 => by
      have h5 := (convex_Ioi (0 : ℝ)).add_smul_sub_mem
        (mem_Ioi.2 (sub_pos.2 (h.spread_row_lt h2 h3 h4)))
        (mem_Ioi.2 (sub_pos.2 (h'.spread_row_lt h2 h3 h4))) hr
      simp only [smul_eq_mul, mem_Ioi] at h5
      linarith
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy t t' with h2 | h2 | h2
    · exact absurd h1 (key h2 ht.2 (ht.1.trans h2)).ne
    · exact h2
    · exact absurd h1 (key h2 (h2.trans ht.2) ht.1).ne'

variable {M N : FramedCurves k [] [s, s']}

/-- **Planar arcs with one turning point** are isotopic. -/
theorem isIsotopic (h : IsArch c u) (h' : IsArch d v) (hM : M.carrier = range c)
    (hB : M.IsBlackboard) (hN : N.carrier = range d) (hB' : N.IsBlackboard) : M.IsIsotopic N := by
  have hU : ∀ c : ℝ → EuclideanSpace ℝ (Fin (k + 2)), ⋃ _ : Unit ⊕ Empty, range c = range c :=
    fun c => iUnion_const _
  obtain ⟨M', hM', hMc, h1⟩ := h.isDirect_spread.exists_isBlackboard (fun _ => h.contDiff)
    (fun _ => h.spread.contDiff) h.hasEnds h.spread.hasEnds (hM.trans (hU c).symm) hB
  obtain ⟨N', hN', hNd, h2⟩ := h'.isDirect_spread.exists_isBlackboard (fun _ => h'.contDiff)
    (fun _ => h'.spread.contDiff) h'.hasEnds h'.spread.hasEnds (hN.trans (hU d).symm) hB'
  exact (h1.trans ((h.isDirect_spread_spread h').isIsotopic (fun _ => h.spread.contDiff)
    (fun _ => h'.spread.contDiff) h.spread.hasEnds h'.spread.hasEnds hMc hM' hNd hN')).trans h2.symm

end IsArch

end FieldTheoryResults.FramedCurves
