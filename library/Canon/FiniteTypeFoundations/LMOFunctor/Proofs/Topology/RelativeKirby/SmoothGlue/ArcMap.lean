/-
The arcs of two regular presentations with one speed.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Regular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The map between the arcs of two regular presentations

Two regular presentations with one speed have the same tubes near the ends of the arcs.  So the
map that takes the thin tubes of the first to those of the second is the identity there and is
smooth near the arcs, their ends included.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.endZone`
* `FiniteTypeFoundations.RelativeKirby.IsRegularPresentation.exists_arcMap`
-/

open Set Filter Topology Metric Function
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k k' : ℕ}

/-- The points with heights below `c * r` and radii below `r` in the coordinates at the ends. -/
def endZone (g f : ℕ) (c r : ℝ) : Set Space :=
  ⋃ x : ArcIndex g f × Bool, endChart x.1 x.2 '' {p | |p.1| < c * r ∧ ‖p.2‖ < r}

theorem isOpen_endZone {c r : ℝ} : IsOpen (endZone g f c r) :=
  isOpen_iUnion fun x => (endChart x.1 x.2).isOpenMap _
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))

namespace IsRegularPresentation

variable {S : FramedTangleB (g + f) k} {S' : FramedTangleB (g + f) k'}
  {B B' : BottomTopTangle g f} {K K' : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space} {J' : Fin k' → ℝ × ℂ → Space} {c ρ ρ' r : ℝ}

/-- Near an end the tube is the coordinate chart. -/
theorem apply_endParam (h : IsRegularPresentation S B K J c ρ) (a : ArcIndex g f) (b : Bool)
    {s : ℝ} {w : ℂ} (hs : |s| < ρ) (hw : ‖w‖ < ρ) :
    K a (endParam b (s, w)) = endChart a b (c * s, w) := by
  rw [endChart_apply]
  cases b
  · exact (h.straight a w s hs hw).1
  · have e := (h.straight a w (-s) (by rwa [abs_neg]) hw).2
    rw [← sub_eq_add_neg] at e
    exact e.trans (by rw [mul_neg, neg_smul, sub_neg_eq_add])

/-- The closed end discs are in the zone of the ends. -/
theorem arc_end_mem_endZone (h : IsRegularPresentation S B K J c ρ) (hr0 : 0 < r) (hr : r ≤ ρ)
    (a : ArcIndex g f) {t : ℝ} (ht : t = 0 ∨ t = 1) {w : ℂ} (hw : ‖w‖ < r) :
    K a (t, w) ∈ endZone g f c r := by
  obtain ⟨b, hb⟩ : ∃ b, endParam b (0, w) = (t, w) := by
    rcases ht with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, by simp [endParam]⟩]
  refine mem_iUnion.2 ⟨(a, b), (0, w), ⟨by simpa using mul_pos h.speed_pos hr0, hw⟩, ?_⟩
  rw [← hb, h.apply_endParam a b (by simpa using h.radius_pos) (hw.trans_le hr), mul_zero]

/-- A point of the zone of the ends is outside the open cube or is the same point of both tubes. -/
theorem notMem_or_exists_of_mem_endZone (h : IsRegularPresentation S B K J c ρ)
    (h' : IsRegularPresentation S' B' K' J' c ρ') (hr : r ≤ ρ) (hr' : r ≤ ρ') {y : Space}
    (hy : y ∈ endZone g f c r) :
    y ∉ openCube ∨ ∃ a, ∃ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, ‖w‖ < r ∧ K a (t, w) = y ∧
      K' a (t, w) = y := by
  obtain ⟨⟨a, b⟩, ⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ := mem_iUnion.1 hy
  refine or_iff_not_imp_left.2 fun hin => ?_
  have hz0 : 0 < z := height_pos_of_mem_openCube (not_not.1 hin)
  have hzr : z / c < r := by
    rw [div_lt_iff₀ h.speed_pos, mul_comm]
    exact (le_abs_self z).trans_lt hz
  have hz1 : |z / c| < r := by rwa [abs_of_pos (div_pos hz0 h.speed_pos)]
  have hI : z / c ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hz0 h.speed_pos).le, hzr.le.trans (hr.trans (h.radius_le.trans (by norm_num)))⟩
  have e : c * (z / c) = z := mul_div_cancel₀ _ h.speed_pos.ne'
  refine ⟨a, _, endParam_mem_Icc (b := b) w hI, w, hw, ?_, ?_⟩
  · refine (h.apply_endParam a b (hz1.trans_le hr) (hw.trans_le hr)).trans ?_
    rw [e]
  · refine (h'.apply_endParam a b (hz1.trans_le hr') (hw.trans_le hr')).trans ?_
    rw [e]

/-- Near the core of an arc its tube is a smooth immersion, the ends included. -/
theorem eventually_immersed (h : IsRegularPresentation S B K J c ρ) (a : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ContDiffAt ℝ ∞ (K a) p ∧ Bijective (fderiv ℝ (K a) p) :=
  (h.soft.arc_core a t ht).1.and (eventually_bijective_fderiv (h.soft.arc_core a t ht).1
    (h.arc_immersed a t ht 0 (by simpa using h.radius_pos)).2)

/-- The tube takes the neighbourhoods of the core to those of the arc. -/
theorem map_nhds_arc (h : IsRegularPresentation S B K J c ρ) (a : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : map (K a) (𝓝 (t, 0)) = 𝓝 (K a (t, 0)) := by
  obtain ⟨hs, hb⟩ := h.arc_immersed a t ht 0 (by simpa using h.radius_pos)
  let e := (LinearEquiv.ofBijective (fderiv ℝ (K a) (t, 0)).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (K a) (e : ℝ × ℂ →L[ℝ] Space) (t, 0) :=
    hs.hasStrictFDerivAt (by simp)
  exact hd.map_nhds_eq_of_equiv

/-- Near a core the parameters are in the closed tube or both tubes give one point outside. -/
theorem eventually_tube_or_outside (h : IsRegularPresentation S B K J c ρ)
    (h' : IsRegularPresentation S' B' K' J' c ρ') (hr0 : 0 < r) (hr : r ≤ ρ) (hr' : r ≤ ρ')
    (a : ArcIndex g f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), (p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2‖ < r) ∨
      (K a p ∉ openCube ∧ K' a p = K a p) := by
  have hw : ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), ‖p.2‖ < r :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by simpa using hr0)
  by_cases hi : t ∈ Ioo (0 : ℝ) 1
  · filter_upwards [hw, (isOpen_Ioo.preimage continuous_fst).mem_nhds hi] with p hp hpI
    exact .inl ⟨Ioo_subset_Icc_self hpI, hp⟩
  · obtain ⟨b, hb⟩ : ∃ b, endParam b (0, (0 : ℂ)) = (t, 0) := by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact ⟨false, rfl⟩
      · exact ⟨true, Prod.ext (by
          simpa [endParam] using (le_antisymm ht.2 (not_lt.1 fun h1 => hi ⟨h0, h1⟩)).symm) rfl⟩
    have hnear : ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), |(endParam b p).1| < r :=
      ((contDiff_endParam b).continuous.fst.abs).continuousAt.eventually_lt continuousAt_const (by
        rw [← hb, endParam_endParam]
        simpa using hr0)
    filter_upwards [hw, hnear] with p hp hps
    obtain ⟨s, w, rfl⟩ : ∃ s w, endParam b (s, w) = p := ⟨_, _, endParam_endParam b p⟩
    rw [endParam_endParam] at hps
    have hp' : ‖w‖ < r := hp
    rw [h.apply_endParam a b (hps.trans_le hr) (hp'.trans_le hr),
      h'.apply_endParam a b (hps.trans_le hr') (hp'.trans_le hr')]
    by_cases hs : 0 ≤ s
    · exact .inl ⟨endParam_mem_Icc w ⟨hs, (le_abs_self s).trans
        (hps.le.trans (hr.trans (h.radius_le.trans (by norm_num))))⟩, hp'⟩
    · exact .inr ⟨fun hm => hs (le_of_lt (pos_of_mul_pos_right (height_pos_of_mem_openCube hm)
        h.speed_pos.le)), rfl⟩

/-- **The map between the arcs.** -/
theorem exists_arcMap (h : IsRegularPresentation S B K J c ρ)
    (h' : IsRegularPresentation S' B' K' J' c ρ') (hr0 : 0 < r) (hr : r ≤ ρ) (hr' : r ≤ ρ') :
    ∃ θ : Space → Space, (∀ x ∉ openCube, θ x = x) ∧
      (∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ < r → θ (K a (t, w)) = K' a (t, w)) ∧
      ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, (∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), θ (K a p) = K' a p) ∧
        ∀ᶠ x in 𝓝 (K a (t, 0)), ContDiffAt ℝ ∞ θ x := by
  classical
  let θ : Space → Space := fun x => if e : ∃ q : ArcIndex g f × ℝ × ℂ,
      q.2.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2.2‖ < r ∧ K q.1 q.2 = x ∧ x ∈ openCube
    then K' e.choose.1 e.choose.2 else x
  have hfix : ∀ x ∉ openCube, θ x = x := fun x hx =>
    dif_neg fun ⟨_, _, _, _, hm⟩ => hx hm
  have hr2 : r ≤ 2 := hr.trans (h.radius_le.trans (by norm_num))
  have htube : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ < r → θ (K a (t, w)) = K' a (t, w) := by
    intro a t ht w hw
    by_cases hm : K a (t, w) ∈ openCube
    · have e : ∃ q : ArcIndex g f × ℝ × ℂ, q.2.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2.2‖ < r ∧
          K q.1 q.2 = K a (t, w) ∧ K a (t, w) ∈ openCube := ⟨(a, t, w), ht, hw, rfl, hm⟩
      simp only [θ, dif_pos e]
      obtain ⟨hq1, hq2, hq3, -⟩ := e.choose_spec
      rw [h.soft.arc_injOn (x₁ := e.choose) (x₂ := (a, t, w)) ⟨hq1, hq2.le.trans hr2⟩
        ⟨ht, hw.le.trans hr2⟩ hq3]
    · rw [hfix _ hm]
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact (h.soft.arc_ends a w (hw.le.trans hr2)).1.trans
          (h'.soft.arc_ends a w (hw.le.trans hr2)).1.symm
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact (h.soft.arc_ends a w (hw.le.trans hr2)).2.trans
          (h'.soft.arc_ends a w (hw.le.trans hr2)).2.symm
      · exact absurd (h.soft.arc_interior a t ⟨h0, h1⟩ w (hw.le.trans hr2)) hm
  have hnear : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), θ (K a p) = K' a p :=
    fun a t ht => by
      filter_upwards [h.eventually_tube_or_outside h' hr0 hr hr' a ht] with p hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact htube a p.1 h1 p.2 h2
      · rw [hfix _ h1, h2]
  refine ⟨θ, hfix, htube, fun a t ht => ⟨hnear a t ht, ?_⟩⟩
  rw [← h.map_nhds_arc a ht, eventually_map]
  filter_upwards [(hnear a t ht).eventually_nhds, h.eventually_immersed a ht,
    h'.eventually_immersed a ht] with p hp hK hK'
  let e := (LinearEquiv.ofBijective (fderiv ℝ (K a) p).toLinearMap hK.2).toContinuousLinearEquiv
  have hd : HasFDerivAt (K a) (e : ℝ × ℂ →L[ℝ] Space) p :=
    (hK.1.differentiableAt (by simp)).hasFDerivAt
  have hs : HasStrictFDerivAt (K a) (e : ℝ × ℂ →L[ℝ] Space) p := hK.1.hasStrictFDerivAt (by simp)
  refine (((hs.localInverse_apply_image).symm ▸ hK'.1 : ContDiffAt ℝ ∞ (K' a)
    (hs.localInverse (K a) e p (K a p))).comp (K a p)
      (hK.1.to_localInverse hd (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [hs.localInverse_tendsto.eventually hp, hs.eventually_right_inverse] with y hy hy'
  rw [hy'] at hy
  exact hy

end IsRegularPresentation

end FiniteTypeFoundations.RelativeKirby

end
