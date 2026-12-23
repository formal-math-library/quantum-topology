/-
Normal heights of layouts.
-/
import Canon.Lemmas.Diagram.Layout.ArcUpdate
import Canon.Lemmas.Diagram.Layout.Motion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Normal heights

The height of a layout may be replaced by a normal one: one at the branches
passing over and zero at the others, zero on the forest and from shortly after the beginning of a
free arc up to half the margin, and at its end likewise, and unchanged in the middle of the arc.
The normal heights of two layouts agree near the nodes and on the forest.

## Main results

* `Diagram.IsSpatial.spatiallyJoined_of_order`: another height in the same order.
* `Diagram.Layout.exists_normalHeight`: the normal heights.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram

variable {k : ℕ}

/-- A height in the same order as that of a link lifts the projection to an isotopic link. -/
theorem IsSpatial.spatiallyJoined_of_order {p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {z z' : Fin k → ℝ → ℝ} (h : IsSpatial p z) (hs : ∀ i, ContDiff ℝ ∞ (z' i))
    (hper : ∀ i, Function.Periodic (z' i) (2 * Real.pi))
    (horder : ∀ x y : CirclePoint k, p x.1 x.2 = p y.1 y.2 → z x.1 x.2 < z y.1 y.2 →
      z' x.1 x.2 < z' y.1 y.2)
    (hstop : ∀ i t, deriv (p i) t = 0 → 0 < deriv (z i) t * deriv (z' i) t) :
    SpatiallyJoined p z p z' := by
  refine spatiallyJoined_of_heights h ⟨h.contDiff_proj, hs, h.periodic_proj, hper,
    fun i t ht h0 => ?_, fun x y hxy hz => ?_⟩ horder hstop
  · have := hstop i t ht
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  · rcases lt_trichotomy (z x.1 x.2) (z y.1 y.2) with h' | h' | h'
    · exact absurd hz (horder x y hxy h').ne
    · exact h.injective x y hxy h'
    · exact absurd hz (horder y x hxy.symm h').ne'

namespace Layout

variable {F : Frame k} {η : ℝ} {rank : F.Arc → ℕ}
  {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z w : Fin k → ℝ → ℝ}

/-- A prohibited point and another with its image form a crossing, if different. -/
theorem IsProjection.isPair {x y : CirclePoint k} (hp : IsProjection F η p)
    (hx : F.Prohibited η x) (h : p x.1 x.2 = p y.1 y.2) (hne : ¬ SamePoint x y) : F.IsPair x y :=
  (hp.unique x y hx h).resolve_left hne

/-- The points with one image inside two different free arcs are not prohibited. -/
theorem IsProjection.not_prohibited_of_inArc {g e : F.Arc} {x y : CirclePoint k}
    (hp : IsProjection F η p) (hx : F.InArc g x) (hy : F.InArc e y) (hne : g ≠ e)
    (h : p x.1 x.2 = p y.1 y.2) : ¬ F.Prohibited η x := fun hP =>
  (hp.unique x y hP h).elim (fun hs => hne ((hx.congr hs.symm).unique hy)) hx.not_isPair

/-- Nodes closer than the margin are one node. -/
theorem Frame.samePoint_start_of_near (hm : F.IsMargin η) {e e' : F.Arc} {n : ℤ}
    (hc : F.comp e = F.comp e')
    (h : |F.start e - F.start e' + n * (2 * Real.pi)| < η) :
    SamePoint (F.comp e, F.start e) (F.comp e', F.start e') := by
  set δ := F.start e - F.start e' + n * (2 * Real.pi) with hδ
  have hη := hm.1
  rw [abs_lt] at h
  rcases lt_trichotomy δ 0 with hd | hd | hd
  · refine absurd (show SamePoint (F.comp e, F.start e - δ) (F.comp e', F.start e') from
      ⟨hc, -n, by push_cast; linarith [hδ]⟩) ((Frame.inArc_of_mem (g := e) ?_).not_samePoint_start)
    exact ⟨by linarith, by linarith [hm.2 e]⟩
  · exact ⟨hc, -n, by push_cast; linarith [hδ, hd]⟩
  · refine absurd (show SamePoint (F.comp e', F.start e' + δ) (F.comp e, F.start e) from
      ⟨hc.symm, n, by linarith [hδ]⟩) ((Frame.inArc_of_mem (g := e') ?_).not_samePoint_start)
    exact ⟨by linarith, by linarith [hm.2 e']⟩

/-- A margin is less than `π`. -/
theorem Frame.IsMargin.lt_pi (hm : F.IsMargin η) (e : F.Arc) : η < Real.pi := by
  linarith [hm.2 e, F.stop_le e]

/-- A bump of radius `η / 32` about zero, one at zero. -/
def nodeBump (η t : ℝ) : ℝ :=
  Real.smoothTransition (1 - (t / (η / 32)) ^ 2)

/-- The bump vanishes at distance at least `η/32` from zero. -/
theorem nodeBump_eq_zero {η t : ℝ} (hη : 0 < η) (h : η / 32 ≤ |t|) : nodeBump η t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
  rw [div_pow, one_le_div (by positivity), ← sq_abs t]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- One at the branches passing over, zero away from them. -/
def overHeight (F : Frame k) (η : ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  ∑ c, if j = (F.over c).1 then
    repeatCircle ((F.over c).2 - Real.pi) (fun t => nodeBump η (t - (F.over c).2)) t else 0

open Classical in
/-- Equal to the height `z` in the middle of the free arcs and zero near their ends and off
them. -/
def middleHeight (F : Frame k) (η : ℝ) (z : Fin k → ℝ → ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e => e ∉ F.tree), F.updateArc e (fun _ _ => 0)
    (fun t => Real.smoothTransition ((t - (F.start e + η / 2)) / (η / 2)) *
      Real.smoothTransition ((F.stop e - η / 2 - t) / (η / 2)) * z (F.comp e) t) j t

/-- The weight of the middle of an arc vanishes outside the middle. -/
theorem middleWeight_eq_zero {L R η t : ℝ} (hη : 0 < η)
    (h : t ∉ Icc (L + η / 2) (R - η / 2)) (a : ℝ) :
    Real.smoothTransition ((t - (L + η / 2)) / (η / 2)) *
      Real.smoothTransition ((R - η / 2 - t) / (η / 2)) * a = 0 := by
  rcases not_and_or.1 h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := (t - (L + η / 2)) / (η / 2))
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) (by positivity))]
    simp
  · rw [Real.smoothTransition.zero_of_nonpos (x := (R - η / 2 - t) / (η / 2))
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) (by positivity))]
    simp

section

variable (hm : F.IsMargin η)

include hm

/-- The height of the upper branches is smooth. -/
theorem contDiff_overHeight (j : Fin k) : ContDiff ℝ ∞ (overHeight F η j) := by
  refine ContDiff.sum fun c _ => ?_
  split_ifs
  · obtain ⟨e, -⟩ := F.over_eq_start c
    have := hm.lt_pi e
    have hsupp : ∀ (_ : ℝ) t, t ∉ Icc ((F.over c).2 - η / 32) ((F.over c).2 + η / 32) →
        nodeBump η (t - (F.over c).2) = 0 := fun _ t ht => nodeBump_eq_zero hm.1 (by
      by_contra hlt
      rw [not_le, abs_lt] at hlt
      exact ht ⟨by linarith [hlt.1], by linarith [hlt.2]⟩)
    have hsm : ContDiff ℝ ∞ fun y : ℝ × ℝ => nodeBump η (y.2 - (F.over c).2) := by
      unfold nodeBump
      exact Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (((contDiff_snd.sub contDiff_const).div_const _).pow 2))
    have hrep := contDiff_repeatCircle (f := fun (_ : ℝ) (t : ℝ) => nodeBump η (t - (F.over c).2))
      hsm (a := (F.over c).2 - Real.pi) (u := (F.over c).2 - η / 32)
      (v := (F.over c).2 + η / 32) (by linarith [hm.1]) (by linarith [hm.1])
      (by linarith [hm.1, Real.pi_pos]) hsupp
    have hrep' :=
      hrep.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t))
    simp only [Function.comp_def] at hrep'
    exact hrep'
  · exact contDiff_const

/-- Away from all upper branches their height vanishes. -/
theorem overHeight_eq_zero {x : CirclePoint k}
    (h : ∀ c, x.1 = (F.over c).1 → ∀ n : ℤ,
      η / 32 ≤ |x.2 + n * (2 * Real.pi) - (F.over c).2|) : overHeight F η x.1 x.2 = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hc
  · obtain ⟨m, hmem, -⟩ :=
      existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x.2 ((F.over c).2 - Real.pi)
    rw [zsmul_eq_mul] at hmem
    rw [repeatCircle_add_int m hmem]
    exact nodeBump_eq_zero hm.1 (h c hc m)
  · rfl

omit hm in
/-- The height of the upper branches is periodic. -/
theorem periodic_overHeight (j : Fin k) : Function.Periodic (overHeight F η j) (2 * Real.pi) :=
  fun t => Finset.sum_congr rfl fun c _ => by
    rw [periodic_repeatCircle ((F.over c).2 - Real.pi) _ t]

/-- Inside an arc, away from the nodes, the bumps vanish. -/
theorem overHeight_eq_zero_of_mem {g : F.Arc} {τ : ℝ}
    (hτ : τ ∈ Icc (F.start g + η / 32) (F.stop g - η / 32)) :
    overHeight F η (F.comp g) τ = 0 := by
  refine overHeight_eq_zero hm (x := (F.comp g, τ)) fun c hc n => not_lt.1 fun hlt => ?_
  obtain ⟨e, he⟩ := F.over_eq_start c
  rw [abs_lt] at hlt
  refine (Frame.inArc_of_mem (g := g) (τ := (F.over c).2 - n * (2 * Real.pi))
    ⟨by linarith [hτ.1, hlt.2], by linarith [hτ.2, hlt.1]⟩).not_samePoint_start (e := e)
    ((show SamePoint (F.comp g, (F.over c).2 - n * (2 * Real.pi)) (F.over c) from
      ⟨hc, -n, by push_cast; ring⟩).trans he)

/-- Two branches closer than the margin are one. -/
theorem samePoint_over_of_near {x : CirclePoint k} {c : F.Crossing}
    (hx : ∃ e, SamePoint x (F.comp e, F.start e)) (hc : x.1 = (F.over c).1) {n : ℤ}
    (h : |x.2 + n * (2 * Real.pi) - (F.over c).2| < η) : SamePoint x (F.over c) := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨e', he'⟩ := F.over_eq_start c
  obtain ⟨hc1, m, hm1⟩ := he
  obtain ⟨hc2, m', hm2⟩ := he'
  refine (show SamePoint x (F.comp e, F.start e) from ⟨hc1, m, hm1⟩).trans
    ((Frame.samePoint_start_of_near hm (e := e) (e' := e') (n := m + n - m')
      (hc1.symm.trans (hc.trans hc2)) ?_).trans
      (show SamePoint (F.over c) (F.comp e', F.start e') from ⟨hc2, m', hm2⟩).symm)
  push_cast
  rwa [show F.start e - F.start e' + ((m : ℝ) + n - m') * (2 * Real.pi) =
    x.2 + n * (2 * Real.pi) - (F.over c).2 by linarith]

/-- The height of the upper branches vanishes at the lower branches. -/
theorem overHeight_under (c : F.Crossing) :
    overHeight F η (F.under c).1 (F.under c).2 = 0 := by
  refine overHeight_eq_zero hm fun c' hc' n => not_lt.1 fun hlt => ?_
  exact (F.branch_inj c' c).2.2
    (samePoint_over_of_near hm (F.under_eq_start c) hc' (by linarith [hm.1])).symm

/-- The height of the upper branches is one at each upper branch. -/
theorem overHeight_over (c : F.Crossing) : overHeight F η (F.over c).1 (F.over c).2 = 1 := by
  rw [overHeight, Finset.sum_eq_single c]
  · have := Real.pi_pos
    rw [if_pos rfl, repeatCircle_of_mem ⟨by linarith, by linarith⟩]
    simp [nodeBump, Real.smoothTransition.one]
  · intro c' _ hne
    split_ifs with hc'
    · obtain ⟨m, hmem, -⟩ :=
        existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (F.over c).2 ((F.over c').2 - Real.pi)
      rw [zsmul_eq_mul] at hmem
      rw [repeatCircle_add_int m hmem]
      refine nodeBump_eq_zero hm.1 (not_lt.1 fun hlt => hne ?_)
      exact ((F.branch_inj c c').1
        (samePoint_over_of_near hm (F.over_eq_start c) hc' (by linarith [hm.1]))).symm
    · rfl
  · simp

/-- The middle height is smooth. -/
theorem contDiff_middleHeight {z : Fin k → ℝ → ℝ} (hz : ∀ i, ContDiff ℝ ∞ (z i)) (j : Fin k) :
    ContDiff ℝ ∞ (middleHeight F η z j) := by
  refine ContDiff.sum fun e _ => ?_
  have := hm.2 e
  exact Frame.contDiff_updateArc contDiff_const
    (((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))).mul
      (hz _)) (u := F.start e + η / 2) (v := F.stop e - η / 2) (by linarith [hm.1])
    (by linarith [hm.1]) (by linarith [hm.1]) fun t ht => middleWeight_eq_zero hm.1 ht _

omit hm in
/-- The middle height is periodic. -/
theorem periodic_middleHeight (z : Fin k → ℝ → ℝ) (j : Fin k) :
    Function.Periodic (middleHeight F η z j) (2 * Real.pi) := fun _ =>
  Finset.sum_congr rfl fun e _ => Frame.periodic_updateArc e _ (fun _ _ => rfl) j _

open Classical in
/-- The middle height vanishes at the nodes and on the forest. -/
theorem middleHeight_of_core {z : Fin k → ℝ → ℝ} {x : CirclePoint k} (hx : F.Core x) :
    middleHeight F η z x.1 x.2 = 0 := by
  refine Finset.sum_eq_zero fun e he => ?_
  have := hm.2 e
  rw [Frame.updateArc_of_not_inArc (u := F.start e + η / 2) (v := F.stop e - η / 2)
    (by linarith [hm.1]) (by linarith [hm.1]) (fun t ht => middleWeight_eq_zero hm.1 ht _)
    fun h => h.not_core (Finset.mem_filter.1 he).2 hx]

open Classical in
/-- Inside a free arc the middle height is the weighted height. -/
theorem middleHeight_of_mem {z : Fin k → ℝ → ℝ} {g : F.Arc} (hg : g ∉ F.tree) {τ : ℝ}
    (hτ : τ ∈ Ioo (F.start g) (F.stop g)) :
    middleHeight F η z (F.comp g) τ =
      Real.smoothTransition ((τ - (F.start g + η / 2)) / (η / 2)) *
        Real.smoothTransition ((F.stop g - η / 2 - τ) / (η / 2)) * z (F.comp g) τ := by
  rw [middleHeight, Finset.sum_eq_single g]
  · rw [Frame.updateArc_of_mem g _ _ hτ, zero_add]
  · intro e he hne
    have := hm.2 e
    rw [Frame.updateArc_of_not_inArc (y := (F.comp g, τ)) (u := F.start e + η / 2)
      (v := F.stop e - η / 2) (by linarith [hm.1]) (by linarith [hm.1])
      (fun t ht => middleWeight_eq_zero hm.1 ht _) fun h => hne (h.unique (Frame.inArc_of_mem hτ))]
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩) h

end

/-- The normal height of a layout. -/
def normalHeight (F : Frame k) (η : ℝ) (z : Fin k → ℝ → ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  middleHeight F η z j t + overHeight F η j t

/-- The normal height is that of the layout at the parameters that are not prohibited. -/
theorem normalHeight_of_not_prohibited (hm : F.IsMargin η) {x : CirclePoint k}
    (hx : ¬ F.Prohibited η x) (hz : ∀ i, Function.Periodic (z i) (2 * Real.pi)) :
    normalHeight F η z x.1 x.2 = z x.1 x.2 := by
  obtain ⟨g, hg, hxg⟩ := (F.core_or_inArc x).resolve_left fun hc =>
    hx (Frame.prohibited_of_core hm.1.le hc)
  obtain ⟨τ, hτ, hs⟩ := hxg.exists_lift
  have hper : ∀ i, Function.Periodic (normalHeight F η z i) (2 * Real.pi) := fun i t => by
    simp only [normalHeight, periodic_middleHeight z i t, periodic_overHeight i t]
  rw [hs.apply_eq hper, hs.apply_eq hz]
  have hnp : ¬ (τ ≤ F.start g + η ∨ F.stop g - η ≤ τ) := fun h =>
    hx (((Frame.prohibited_iff_of_mem hm hg hτ).2 h).congr hs)
  obtain ⟨h1, h2⟩ := not_or.1 hnp
  have := hm.1
  rw [normalHeight, middleHeight_of_mem hm hg hτ,
    overHeight_eq_zero_of_mem hm ⟨by linarith, by linarith⟩,
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))]
  ring

/-- The normal height of a layout makes a layout with half the margin and an isotopic lift. -/
theorem IsLayout.normal (h : IsLayout F η rank p z) :
    IsLayout F (η / 2) rank p (normalHeight F η z) ∧
      SpatiallyJoined p z p (normalHeight F η z) := by
  have hm := h.margin
  have hη := hm.1
  have hs : ∀ i, ContDiff ℝ ∞ (normalHeight F η z i) := fun i =>
    (contDiff_middleHeight hm h.contDiff_height i).add (contDiff_overHeight hm i)
  have hper : ∀ i, Function.Periodic (normalHeight F η z i) (2 * Real.pi) := fun i t => by
    simp only [normalHeight, periodic_middleHeight z i t, periodic_overHeight i t]
  have hover : ∀ c, normalHeight F η z (F.over c).1 (F.over c).2 = 1 := fun c => by
    rw [normalHeight, middleHeight_of_core hm (Or.inl ((F.over_eq_start c).imp fun e he => he)),
      overHeight_over hm, zero_add]
  have hunder : ∀ c, normalHeight F η z (F.under c).1 (F.under c).2 = 0 := fun c => by
    rw [normalHeight, middleHeight_of_core hm (Or.inl ((F.under_eq_start c).imp fun e he => he)),
      overHeight_under hm, zero_add]
  have hkeep : ∀ x, ¬ F.Prohibited η x → normalHeight F η z x.1 x.2 = z x.1 x.2 := fun x hx =>
    normalHeight_of_not_prohibited hm hx h.periodic_height
  refine ⟨{ (h.toIsProjection.mono (half_pos hη) (by linarith)) with
      contDiff_height := hs
      periodic_height := hper
      over_higher := fun c => by rw [hover, hunder]; exact one_pos
      immersed_all := h.immersed_all
      embedded := h.embedded
      stacked := fun g e x y hg he hx hy hxy hne => by
        rw [hkeep x (h.toIsProjection.not_prohibited_of_inArc hx hy hne hxy),
          hkeep y (h.toIsProjection.not_prohibited_of_inArc hy hx (Ne.symm hne) hxy.symm)]
        exact h.stacked g e x y hg he hx hy hxy hne },
    h.isSpatial.spatiallyJoined_of_order hs hper (fun x y hxy hlt => ?_)
      fun i t ht => absurd ht (h.immersed_all i t)⟩
  have hns : ¬ SamePoint x y := fun e => hlt.ne (e.apply_eq h.periodic_height)
  by_cases hxy' : F.IsPair x y
  · obtain ⟨c, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := hxy'
    · rw [hx.apply_eq h.periodic_height, hy.apply_eq h.periodic_height] at hlt
      exact absurd hlt (h.over_higher c).not_gt
    · rw [hx.apply_eq hper, hy.apply_eq hper, hover, hunder]
      exact one_pos
  · rw [hkeep x fun hP => hxy' (h.toIsProjection.isPair hP hxy hns),
      hkeep y fun hP => hxy' (h.toIsProjection.isPair hP hxy.symm fun e => hns e.symm).symm]
    exact hlt

/-- **Normal heights.** -/
theorem exists_normalHeight (hp : IsLayout F η rank p z) (hq : IsLayout F η rank q w) :
    ∃ z₀ w₀, IsLayout F (η / 2) rank p z₀ ∧ IsLayout F (η / 2) rank q w₀ ∧
      SpatiallyJoined p z p z₀ ∧ SpatiallyJoined q w q w₀ ∧
      (∀ x, F.Prohibited (η / 2) x → z₀ x.1 x.2 = w₀ x.1 x.2) ∧
      ∀ g, g ∉ F.tree → ∀ τ ∈ Icc (F.start g + η / 32) (F.start g + η / 2) ∪
        Icc (F.stop g - η / 2) (F.stop g - η / 32),
          z₀ (F.comp g) τ = 0 ∧ w₀ (F.comp g) τ = 0 := by
  have hm := hp.margin
  have hη := hm.1
  have hzero : ∀ (u : Fin k → ℝ → ℝ) g, g ∉ F.tree → ∀ τ ∈ Ioo (F.start g) (F.stop g),
      τ ≤ F.start g + η / 2 ∨ F.stop g - η / 2 ≤ τ → middleHeight F η u (F.comp g) τ = 0 := by
    intro u g hg τ hτ h
    rw [middleHeight_of_mem hm hg hτ]
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (x := (τ - (F.start g + η / 2)) / (η / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
      simp
    · rw [Real.smoothTransition.zero_of_nonpos (x := (F.stop g - η / 2 - τ) / (η / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
      simp
  refine ⟨_, _, hp.normal.1, hq.normal.1, hp.normal.2, hq.normal.2, fun x hx => ?_,
    fun g hg τ hτ => ?_⟩
  · rcases F.core_or_inArc x with hc | ⟨g, hg, hxg⟩
    · simp only [normalHeight, middleHeight_of_core hm hc]
    · obtain ⟨τ, hτ, hs⟩ := hxg.exists_lift
      have hm2 : F.IsMargin (η / 2) := ⟨half_pos hη, fun e => by linarith [hm.2 e]⟩
      rw [hs.apply_eq hp.normal.1.periodic_height, hs.apply_eq hq.normal.1.periodic_height,
        normalHeight, normalHeight]
      have := (Frame.prohibited_iff_of_mem hm2 hg hτ).1 (hx.congr hs.symm)
      rw [hzero z g hg τ hτ this, hzero w g hg τ hτ this]
  · have hτ' : τ ∈ Icc (F.start g + η / 32) (F.stop g - η / 32) := by
      have := hm.2 g
      rcases hτ with h | h <;> constructor <;> linarith [h.1, h.2]
    have hτ'' : τ ∈ Ioo (F.start g) (F.stop g) := ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
    have hd := hτ.imp (fun h : τ ∈ Icc _ _ => h.2) fun h : τ ∈ Icc _ _ => h.1
    simp only [normalHeight, overHeight_eq_zero_of_mem hm hτ', hzero z g hg τ hτ'' hd,
      hzero w g hg τ hτ'' hd, add_zero, and_self]

end Layout

end Diagram
