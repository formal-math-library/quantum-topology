/-
A level curve of the torus without discs that winds back and forth.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Frame

/-!
# A winding level curve

The curve `β'` starts as the level curve `β` of the standard frame, turns back near the upright
curve `γ 0` and goes on.  It crosses `δ` once, as `β` does, and it is a positive annulus that keeps
away from the hole chart, but it meets the core of `γ 0` in more than one point.  So these
properties of `β` do not relate it to the curves `γ j`.

## Main definitions

* `ComplementaryLemmas.TorusFrame.winding`: the curve `β'`.

## Main results

* `ComplementaryLemmas.TorusFrame.positive_winding`, `ComplementaryLemmas.TorusFrame.cross_delta_winding`,
  `ComplementaryLemmas.TorusFrame.disjoint_winding`: the properties that it shares with `β`.
* `ComplementaryLemmas.TorusFrame.not_subsingleton_gamma_winding`: it meets the core of `γ 0` in more than
  one point.
-/

open Set Topology TorusWinding unitInterval
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.TorusFrame

universe v

variable {n : ℕ} {C : Type v} (label : Fin n → C)

/-- A tent of height `3/2` over the part of the circle within `1/8` of `3/4`. -/
def tent (s : UnitAddCircle) : ℝ := 12 * max 0 (1 / 8 - ‖s - ((3 / 4 : ℝ) : UnitAddCircle)‖)

/-- A function that vanishes below `1` and falls to `-1/4`. -/
def slope (r : ℝ) : ℝ := -(min (max (r - 1) 0) 1 / 4)

/-- The tent is continuous. -/
theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

/-- The function `slope` is continuous. -/
theorem continuous_slope : Continuous slope := by
  unfold slope
  fun_prop

/-- The model annulus pushed up over a short arc of the circle, and then back along the circle where
it is high. -/
def bend : UnitAddCircle × ℝ ≃ₜ UnitAddCircle × ℝ where
  toFun q := (q.1 + (slope (q.2 + tent q.1) : ℝ), q.2 + tent q.1)
  invFun q := (q.1 - (slope q.2 : ℝ), q.2 - tent (q.1 - (slope q.2 : ℝ)))
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by
    have := continuous_tent
    have := continuous_slope
    fun_prop
  continuous_invFun := by
    have := continuous_tent
    have := continuous_slope
    fun_prop

/-- The distance on the circle between two numbers that differ by at most `1/2`. -/
theorem norm_coe_sub {a b : ℝ} (h : |a - b| ≤ 1 / 2) :
    ‖(a : UnitAddCircle) - (b : UnitAddCircle)‖ = |a - b| := by
  rw [← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using h)

/-- The tent stands over the second half of the circle. -/
theorem tent_eq_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : tent (t : UnitAddCircle) = 0 := by
  have h : 1 / 4 ≤ ‖(t : UnitAddCircle) - ((3 / 4 : ℝ) : UnitAddCircle)‖ := by
    rcases le_total (1 / 4) t with h2 | h2
    · rw [norm_coe_sub (by rw [abs_le]; constructor <;> linarith), abs_sub_comm]
      exact (by linarith : 1 / 4 ≤ 3 / 4 - t).trans (le_abs_self _)
    · have h3 : (t : UnitAddCircle) = ((t + 1 : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      rw [h3, norm_coe_sub (by rw [abs_le]; constructor <;> linarith)]
      exact (by linarith : 1 / 4 ≤ t + 1 - 3 / 4).trans (le_abs_self _)
  rw [tent, max_eq_left (by linarith), mul_zero]

/-- The function `slope` vanishes below `1`. -/
theorem slope_eq_zero {r : ℝ} (h : r ≤ 1) : slope r = 0 := by
  rw [slope, max_eq_right (by linarith)]
  norm_num

/-- The values of `slope` lie in `[-1/4, 0]`. -/
theorem slope_mem (r : ℝ) : -(1 / 4) ≤ slope r ∧ slope r ≤ 0 := by
  have h1 : min (max (r - 1) 0) 1 ≤ 1 := min_le_right _ _
  have h2 : 0 ≤ min (max (r - 1) 0) 1 := le_min (le_max_right _ _) zero_le_one
  rw [slope]
  constructor <;> linarith

/-- Over the first half of the circle, and below the height `1`, nothing is moved. -/
theorem bend_eq {t r : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (hr : r ≤ 1) :
    bend ((t : UnitAddCircle), r) = ((t : UnitAddCircle), r) := by
  show ((t : UnitAddCircle) + (slope (r + tent t) : ℝ), r + tent t) = _
  rw [tent_eq_zero h0 h1, add_zero, slope_eq_zero hr]
  simp

/-- The curve `β'`: a level annulus that winds back and forth near `γ 0`. -/
def winding (q : UnitAddCircle × ℝ) : surface label :=
  level label (squeeze (1 / 2) + 7 / 12) narrow narrow_mem (bend q)

/-- The curve `β'` is a positive annulus. -/
theorem positive_winding :
    ∃ h : IsOpenEmbedding fun z : (univ : Set (UnitAddCircle × ℝ)) => winding label z,
      ∀ φ : C(I × I, (univ : Set (UnitAddCircle × ℝ))),
        (∀ p, (φ p : UnitAddCircle × ℝ) = modelSquare p) →
          (⟨_, h.continuous⟩ : C((univ : Set (UnitAddCircle × ℝ)), surface label)).comp φ ∈
            (surface label).orientation.discs := by
  refine ⟨(isOpenEmbedding_level label narrow_mem _ isOpenEmbedding_narrow narrow_sub_lt).comp
    (bend.isOpenEmbedding.comp (Homeomorph.Set.univ _).isOpenEmbedding), fun φ hφ =>
    level_comp_mem label narrow_mem _ isOpenEmbedding_narrow strictMono_narrow narrow_sub_lt
      fun p => congrArg (level label _ narrow narrow_mem) ?_⟩
  show bend (φ p) = _
  rw [hφ]
  exact bend_eq (by linarith [p.2.2.1]) (by linarith [p.2.2.2]) p.1.2.2

/-- The curves `δ` and `β'` keep away from the hole chart. -/
theorem disjoint_winding :
    Disjoint (range (delta label) ∪ range (winding label)) (closure (range (holeChart label))) := by
  refine disjoint_left.2 ?_
  rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
  · exact notMem_closure_holeChart label (.inl rfl)
  · exact notMem_closure_holeChart label (.inr rfl)

/-- The curves `δ` and `β'` cross once. -/
theorem cross_delta_winding : ∃ φ ∈ (surface label).orientation.discs,
    (∀ p : I × I, (p.1 : ℝ) = 1 / 2 → φ p ∈ delta label '' univ ×ˢ {1 / 2}) ∧
    (∀ p : I × I, (p.2 : ℝ) = 1 / 2 → φ p ∈ winding label '' univ ×ˢ {1 / 2}) ∧
    delta label '' univ ×ˢ {1 / 2} ∩ winding label '' univ ×ˢ {1 / 2} ⊆
      φ '' {p | (p.1 : ℝ) = 1 / 2 ∧ (p.2 : ℝ) = 1 / 2} := by
  have hc0 : 1 / 2 < squeeze (1 / 2) := by
    have := strictMono_squeeze (show (0 : ℝ) < 1 / 2 by norm_num)
    rwa [squeeze_zero] at this
  have hc1 := (squeeze_mem (1 / 2)).2
  refine ⟨cross 0, cross_mem 0, fun p hp => (mem_core_delta_iff label).2 ?_, fun p hp => ?_, ?_⟩
  · show ((0 + ((p.1 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle) = 0
    rw [hp]
    norm_num
  · have h0 := p.1.2.1
    have h1 := p.1.2.2
    let t : ℝ := squeeze (1 / 2) - 5 / 12 - ((p.1 : ℝ) - 1 / 2) / 8
    refine ⟨((t : UnitAddCircle), 1 / 2), ⟨mem_univ _, rfl⟩, ?_⟩
    have h2 : winding label ((t : UnitAddCircle), 1 / 2) =
        level label (squeeze (1 / 2) + 7 / 12) narrow narrow_mem ((t : UnitAddCircle), 1 / 2) :=
      congrArg (level label _ narrow narrow_mem)
        (bend_eq (by simp only [t]; linarith) (by simp only [t]; linarith) (by norm_num))
    rw [h2]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((squeeze (1 / 2) + 7 / 12 : ℝ) : UnitAddCircle) - (t : UnitAddCircle) =
        ((0 + ((p.1 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle)
      rw [← AddCircle.coe_sub]
      have h3 : squeeze (1 / 2) + 7 / 12 - t = 0 + ((p.1 : ℝ) - 1 / 2) / 8 + 1 := by
        simp only [t]
        ring
      rw [h3, AddCircle.coe_add 1 _ 1, AddCircle.coe_period, add_zero]
    · show ((narrow (1 / 2) : ℝ) : UnitAddCircle) = ((((p.2 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle)
      rw [hp, narrow_half]
      norm_num
  · rintro q ⟨hq, ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩⟩
    have hr' : r = 1 / 2 := hr
    subst hr'
    obtain ⟨t, ht0, ht1, rfl⟩ := exists_coe_eq s
    have h1 : ((squeeze (1 / 2) + 7 / 12 : ℝ) : UnitAddCircle) -
        ((t : UnitAddCircle) + (slope (1 / 2 + tent t) : ℝ)) = 0 := (mem_core_delta_iff label).1 hq
    have htent : tent (t : UnitAddCircle) = 0 := by
      rcases le_or_gt t (1 / 2) with h | h
      · exact tent_eq_zero ht0 h
      · exfalso
        have h2 : tent (t : UnitAddCircle) = 12 * max 0 (1 / 8 - |t - 3 / 4|) := by
          rw [tent, norm_coe_sub (by rw [abs_le]; constructor <;> linarith)]
        have h3 : squeeze (1 / 2) - 5 / 12 = t + slope (1 / 2 + tent t) := by
          have h4 : ((squeeze (1 / 2) - 5 / 12 : ℝ) : UnitAddCircle) =
              ((t + slope (1 / 2 + tent t) : ℝ) : UnitAddCircle) := by
            rw [AddCircle.coe_add, ← sub_eq_zero.1 h1]
            have h5 : squeeze (1 / 2) + 7 / 12 = squeeze (1 / 2) - 5 / 12 + 1 := by ring
            rw [h5, AddCircle.coe_add 1 _ 1, AddCircle.coe_period, add_zero]
          have h6 := slope_mem (1 / 2 + tent t)
          exact eq_of_coe_eq h4 (by linarith [h6.1]) (by linarith [h6.2])
        have h7 : 2 / 3 < min (max (1 / 2 + tent t - 1) 0) 1 := by
          rw [slope] at h3
          linarith
        have h8 : 2 / 3 < max (1 / 2 + tent t - 1) 0 := (lt_min_iff.1 h7).1
        have h9 : 7 / 6 < tent t := by
          rcases lt_max_iff.1 h8 with h | h <;> linarith
        rw [h2] at h9
        have h10 : 7 / 72 < max 0 (1 / 8 - |t - 3 / 4|) := by linarith
        have h11 : |t - 3 / 4| < 1 / 36 := by
          rcases lt_max_iff.1 h10 with h | h <;> linarith
        linarith [(abs_lt.1 h11).1, (slope_mem (1 / 2 + tent t)).1]
    have hhalf : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    refine ⟨(⟨1 / 2, hhalf⟩, ⟨1 / 2, hhalf⟩), ⟨rfl, rfl⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · refine Eq.trans ?_ h1.symm
      show ((0 + ((1 / 2 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle) = 0
      norm_num
    · show ((((1 / 2 : ℝ) - 1 / 2) / 8 : ℝ) : UnitAddCircle) =
        ((narrow (1 / 2 + tent t) : ℝ) : UnitAddCircle)
      rw [htent, add_zero, narrow_half]
      norm_num

/-- The curve `β'` meets the core of `γ 0` in more than one point. -/
theorem not_subsingleton_gamma_winding (label : Fin (n + 1) → C) :
    ¬ (gamma label 0 '' univ ×ˢ {1 / 2} ∩ winding label '' univ ×ˢ {1 / 2}).Subsingleton := by
  intro h
  have key (t r : ℝ) (ht : t + slope (1 / 2 + tent t) = 7 / 12) (hr : 1 / 2 + tent t = r) :
      ∃ q ∈ gamma label 0 '' univ ×ˢ {1 / 2} ∩ winding label '' univ ×ˢ {1 / 2},
        (show Holed (n + 1) from q).1.2 = (narrow r : ℝ) := by
    refine ⟨winding label (t, 1 / 2),
      ⟨(mem_core_gamma_iff label).2 ?_, (t, 1 / 2), ⟨mem_univ _, rfl⟩, rfl⟩, ?_⟩
    · show ((squeeze (1 / 2) + 7 / 12 : ℝ) : UnitAddCircle) -
        ((t : UnitAddCircle) + (slope (1 / 2 + tent t) : ℝ)) = _
      rw [← AddCircle.coe_add, ht, ← AddCircle.coe_sub, add_sub_cancel_right]
      simp
    · rw [← hr]
      rfl
  have h1 : tent ((7 / 12 : ℝ) : UnitAddCircle) = 0 := by
    rw [tent, norm_coe_sub (by rw [abs_le]; norm_num)]
    norm_num [abs_of_neg]
  have h2 : tent ((17 / 24 : ℝ) : UnitAddCircle) = 1 := by
    rw [tent, norm_coe_sub (by rw [abs_le]; norm_num)]
    norm_num [abs_of_neg]
  obtain ⟨p, hp, hp'⟩ := key (7 / 12) (1 / 2) (by rw [h1, slope]; norm_num) (by rw [h1]; norm_num)
  obtain ⟨q, hq, hq'⟩ := key (17 / 24) (3 / 2) (by rw [h2, slope]; norm_num) (by rw [h2]; norm_num)
  rw [h hp hq, hq'] at hp'
  have h3 := strictMono_narrow.injective
    (eq_of_coe_eq hp' (narrow_sub_lt _ _) (narrow_sub_lt _ _))
  norm_num at h3

end ComplementaryLemmas.TorusFrame
