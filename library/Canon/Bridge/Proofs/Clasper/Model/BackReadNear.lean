/-
The plane of a hairpin at a leaf or disk-leaf is read near the hairpin.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackReading

/-!
# The plane of a hairpin read near the hairpin at a leaf or disk-leaf

Near a hairpin the hole of a leaf is out of the way, and the maps there and back move the points of
the plane only along the axis.

## Main results

* `Clasper.ModelBridge.eventually_isReadPlane_of_ne_node`: `Clasper.ModelBridge.IsReadPlane` holds
  near hairpins at leaves and disk-leaves.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent hairpin framingPlane hairpinProfile profile_eq_one profile_eq_of_le
  half_le_profile profile_le_one neg_three_half_le_of_mem)

/-- The hairpin stays away from the hole of a leaf. -/
theorem hole_lt_of_mem {r : V} (hr : r ∈ hairpin) :
    16 / 25 < endU (r 0) ^ 2 + squeeze (r 1) ^ 2 := by
  have h32 := neg_three_half_le_of_mem hr
  rw [squeeze_eq_self (abs_le_one_of_mem hr), hr.2.1]
  rcases le_or_gt (-1 / 2) (r 0) with h | h
  · rw [profile_eq_one h]
    nlinarith [sq_nonneg (endU (r 0))]
  rw [endU_eq_squeeze (by linarith)]
  rcases le_or_gt (-1) (r 0) with h1 | h1
  · rw [squeeze_eq_self (abs_le.2 ⟨h1, by linarith⟩)]
    nlinarith [half_le_profile h1]
  · have hp : 0 ≤ hairpinProfile (r 0) := by rw [← hr.2.1]; positivity
    have := strictMono_squeeze.monotone h1.le
    rw [squeeze_eq_self (by norm_num : |(-1 : ℝ)| ≤ 1)] at this
    nlinarith

/-- The plane near a hairpin at a leaf or disk-leaf, read along the axis. -/
theorem kindBack_endMap_planePoint {k : Constituent} (hk : k ≠ .node) {a b : ℝ} (ha : -8 / 5 ≤ a)
    (hb : |b| ≤ 8 / 5) (hd : 16 / 25 ≤ endU a ^ 2 + squeeze b ^ 2) :
    kindBack k (kindMap k (planePoint a b)) = planePoint (axisRun (endU a) (endU a)) b := by
  have hb0 : breadth ≠ 0 := by norm_num [breadth]
  have e : kindMap k (planePoint a b) = armForm k (endU a) (squeeze b) := by
    rw [← endMap_plane_armForm hk ha]
    cases k <;> first | exact absurd rfl hk | rfl
  have h0 : endBack (planeChart.symm (armForm k (endU a) (squeeze b))) =
      planePoint (axisRun (endU a) (endU a)) b := by
    have hs : settle 0 = 0 := settle_eq_self (by norm_num)
    have hrise : armRise k (endU a) (squeeze b) = armRise .diskLeaf (endU a) (squeeze b) := by
      simp [armRise, armLift, armSlope, hk]
    ext i
    fin_cases i <;> simp [endBack, endSettle, endSolve, planeChart, armForm, planePoint, hb0, hrise,
      settle_squeeze hb, hs, mul_div_cancel₀]
  rw [e]
  cases k
  · exact absurd rfl hk
  · show leafBack _ = _
    rw [leafBack, holePush_eq_self, h0]
    rwa [show holeDist (planeChart.symm (armForm .leaf (endU a) (squeeze b))) =
      endU a ^ 2 + squeeze b ^ 2 by simp [holeDist, planeChart, armForm, hb0]]
  · exact h0

/-- **Near a hairpin at a leaf or disk-leaf its plane is read in that plane.** -/
theorem eventually_isReadPlane_of_ne_node {k : Constituent} (hk : k ≠ .node) {r : V}
    (hr : r ∈ hairpin) : ∀ᶠ p in 𝓝[framingPlane] r, IsReadPlane k p := by
  set O : Set V := {p | -8 / 5 < p 0 ∧ |p 1| < 8 / 5 ∧
    16 / 25 < endU (p 0) ^ 2 + squeeze (p 1) ^ 2}
  have hO : IsOpen O := by
    have c : Continuous fun p : V => endU (p 0) ^ 2 + squeeze (p 1) ^ 2 :=
      ((contDiff_endU.continuous.comp (contDiff_coord 0).continuous).pow 2).add
        ((contDiff_squeeze.continuous.comp (contDiff_coord 1).continuous).pow 2)
    exact (isOpen_lt continuous_const (contDiff_coord 0).continuous).inter
      ((isOpen_lt (contDiff_coord 1).continuous.abs continuous_const).inter
        (isOpen_lt continuous_const c))
  have hrO : r ∈ O := ⟨by linarith [neg_three_half_le_of_mem hr],
    by linarith [abs_le_one_of_mem hr], hole_lt_of_mem hr⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hrO), self_mem_nhdsWithin]
    with p ⟨h0, h1, hd⟩ hp
  obtain ⟨a, b, rfl⟩ : ∃ a b, planePoint a b = p :=
    ⟨p 0, p 1, by ext i; fin_cases i <;> simp [planePoint, hp.2.1]⟩
  simp only [show planePoint a b 0 = a by simp [planePoint],
    show planePoint a b 1 = b by simp [planePoint]] at h0 h1 hd
  have e1 : endU 1 = 1 := by rw [endU_eq_squeeze le_rfl, squeeze_eq_self (by norm_num)]
  have hre : (kindMap k (planePoint a b)).2.re = endU a := by
    cases k <;> first | exact absurd rfl hk | simp [kindMap, endMap_plane]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show 0 ≤ planePoint a b 0
    simp only [planePoint]
    by_contra hneg
    have := strictMono_endU.monotone (show a ≤ 1 by simp at hneg; linarith)
    linarith
  rw [hre] at h
  have key : axisRun (endU a) (endU a) = a ∨ 1 < a ∧ 1 ≤ axisRun (endU a) (endU a) := by
    rcases le_or_gt a 1 with h' | h'
    · left
      rw [endU_eq_squeeze h', axisRun_bounds.1 (by linarith [(abs_lt.1 (abs_squeeze_lt a)).2]),
        settle_squeeze (abs_le.2 ⟨by linarith, by linarith⟩)]
    · right
      have := (strictMono_of_exists_hasDerivAt exists_hasDerivAt_endRun).monotone
        (e1.ge.trans (strictMono_endU.monotone h'.le))
      simp only [axisRun_bounds.1 (by norm_num : (1 : ℝ) ≤ 79 / 50),
        settle_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)] at this
      exact ⟨h', this⟩
  have hp2 := hp.2.2
  simp only [show planePoint a b 0 = a by simp [planePoint],
    show planePoint a b 1 = b by simp [planePoint]] at hp2 ⊢
  refine ⟨⟨mapsTo_kindMap k (mem_kindNhd_of_mem_framingPlane k hp), fun i hi => ?_⟩, _,
    ⟨?_, ?_⟩, kindBack_endMap_planePoint hk h0.le h1.le hd.le, ?_, ?_⟩
  · rw [hi.resolve_left hk, slotRotInv_zero', hre]
    exact h
  · linarith [(axisRun_bounds (u := endU a) (s := endU a)).2.2.1]
  · exact ((axisRun_bounds (u := endU a) (s := endU a)).2.2.2 h).le
  · rcases key with e | ⟨e, e'⟩
    · rw [e]
    · rw [profile_eq_one (by linarith), profile_eq_one (by linarith)]
  · rcases key with e | ⟨e, e'⟩
    · rwa [e]
    · nlinarith [sq_nonneg b]

end Clasper.ModelBridge
