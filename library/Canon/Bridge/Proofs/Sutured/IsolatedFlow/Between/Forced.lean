/-
The level zero between two edges and the flat zeros on it.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Descent
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Isolation
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.RegularSet

/-!
# Flat zeros between the edges

Let a function `u` with the signs of the side and of the cut on their edges increase where it
vanishes between them.  An orbit then crosses its level zero once there, so a point of that level
is on no disc of the cut and on no disc of the wrong sign.  Off a middle part the height of the
cut can be lowered along the level, down to the sutures of the side or to the middle part.  So
the sutures of the cut are flat zeros and a regular point between the edges is one, or is joined
to the cut.

## Main definitions

* `Canon.Sutured.SideFlow.IsLevelBetween`

## Main results

* `Canon.Sutured.IsEdgeFlow.level_forward`
* `Canon.Sutured.SideFlow.mem_closure_regular`
* `Canon.Sutured.SideFlow.IsLevelBetween.suture`,
  `Canon.Sutured.SideFlow.IsLevelBetween.between`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A function with positive derivative at a zero is positive just after it. -/
theorem eventually_pos_after {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a) (h0 : f a = 0)
    (hd : 0 < d) : ∀ᶠ t in 𝓝[>] a, 0 < f t := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hf).eventually_const_lt hd).filter_mono
    (nhdsWithin_mono _ fun t (ht : a < t) => ht.ne'), self_mem_nhdsWithin] with t ht (hat : a < t)
  rw [slope_def_field, h0, sub_zero] at ht
  exact (div_pos_iff_of_pos_right (sub_pos.2 hat)).1 ht

namespace IsEdgeFlow

variable {h h₀ s₀ u : N → ℝ} {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N}

/-- A function with the sign of the cut on its edge that increases where it vanishes outside the
cut stays non-negative forwards there, and so the orbit stays outside the cut. -/
theorem level_forward (hE : IsEdgeFlow h₀ s₀ X φ) (hu : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) u)
    (hu₀ : ∀ y, h₀ y = 0 → (0 < u y ↔ 0 < s₀ y) ∧ (u y = 0 ↔ s₀ y = 0))
    (hlev : ∀ y, 0 ≤ h y → h₀ y ≤ 0 → u y = 0 → 0 < rateAlong X u y) {x : N} (hx : h₀ x ≤ 0)
    (hux : 0 ≤ u x) {t : ℝ} (ht : 0 ≤ t) (hin : ∀ w ∈ Icc 0 t, 0 ≤ h (φ w x)) :
    h₀ (φ t x) ≤ 0 ∧ 0 ≤ u (φ t x) := by
  set A := {w | h₀ (φ w x) ≤ 0 ∧ 0 ≤ u (φ w x)}
  have hg : Continuous fun w => h₀ (φ w x) :=
    hE.side.contMDiff.continuous.comp (hE.continuous_orbit x)
  have hf : Continuous fun w => u (φ w x) := hu.continuous.comp (hE.continuous_orbit x)
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := A) ?_ ?_ ?_ (right_mem_Icc.2 ht)
  · exact ((isClosed_le hg continuous_const).inter (isClosed_le continuous_const hf)).inter
      isClosed_Icc
  · show h₀ (φ 0 x) ≤ 0 ∧ 0 ≤ u (φ 0 x)
    rw [hE.isFlow.map_zero]
    exact ⟨hx, hux⟩
  rintro w ⟨⟨hw0, hwu⟩, hw⟩
  have hA : ∀ᶠ v in 𝓝[>] w, 0 ≤ u (φ v x) := by
    rcases hwu.lt_or_eq with hpos | h0
    · exact (eventually_nhdsWithin_of_eventually_nhds
        (hf.continuousAt.eventually (eventually_gt_nhds hpos))).mono fun v hv => le_of_lt hv
    · exact (eventually_pos_after (hE.isFlow.hasDerivAt_comp hu x w) h0.symm
        (hlev _ (hin w (Ico_subset_Icc_self hw)) hw0 h0.symm)).mono fun v hv => le_of_lt hv
  have hB : ∀ᶠ v in 𝓝[>] w, h₀ (φ v x) < 0 := by
    rcases hw0.lt_or_eq with hneg | h0
    · exact eventually_nhdsWithin_of_eventually_nhds
        (hg.continuousAt.eventually (eventually_lt_nhds hneg))
    have hs : 0 ≤ s₀ (φ w x) := by
      rcases hwu.lt_or_eq with hpos | hz
      · exact ((hu₀ _ h0).1.1 hpos).le
      · exact ((hu₀ _ h0).2.1 hz.symm).ge
    have hev := hE.eventually_neg_after h0 hs
    have hsub : Tendsto (fun v => v - w) (𝓝[>] w) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using ((continuous_sub_right w).tendsto w).mono_left
          (nhdsWithin_le_nhds (s := Ioi w)),
        eventually_nhdsWithin_of_forall fun v hv => sub_pos.2 (mem_Ioi.1 hv)⟩
    filter_upwards [hsub.eventually hev] with v hv
    rwa [← hE.isFlow.map_add, sub_add_cancel] at hv
  filter_upwards [hA, hB] with v h1 h2
  exact ⟨h2.le, h1⟩

/-- Backwards the function stays non-positive. -/
theorem level_backward (hE : IsEdgeFlow h₀ s₀ X φ) (hu : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) u)
    (hu₀ : ∀ y, h₀ y = 0 → (0 < u y ↔ 0 < s₀ y) ∧ (u y = 0 ↔ s₀ y = 0))
    (hlev : ∀ y, 0 ≤ h y → h₀ y ≤ 0 → u y = 0 → 0 < rateAlong X u y) {x : N} (hx : h₀ x ≤ 0)
    (hux : u x ≤ 0) {t : ℝ} (ht : t ≤ 0) (hin : ∀ w ∈ Icc t 0, 0 ≤ h (φ w x)) :
    h₀ (φ t x) ≤ 0 ∧ u (φ t x) ≤ 0 := by
  have hr : ∀ y, 0 ≤ h y → h₀ y ≤ 0 → -u y = 0 →
      0 < rateAlong (fun z => -X z) (fun z => -u z) y := fun y hy hy₀ h0 => by
    have hn : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -u z) y = -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y :=
      mfderiv_neg
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y
    show 0 < (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -u z) y) (-X y)
    rw [hn]
    show 0 < (-L) (-X y)
    rw [map_neg, neg_apply, neg_neg]
    exact hlev y hy hy₀ (neg_eq_zero.1 h0)
  have := hE.reverse.level_forward (u := fun z => -u z) hu.neg
    (fun y hy => ⟨by
      rcases lt_trichotomy (u y) 0 with hn | h0 | hp
      · have hs : s₀ y < 0 := lt_of_le_of_ne
          (not_lt.1 fun hp => hn.not_gt ((hu₀ y hy).1.2 hp)) fun e => hn.ne ((hu₀ y hy).2.2 e)
        simp [hn, hs]
      · simp [h0, (hu₀ y hy).2.1 h0]
      · have hs := (hu₀ y hy).1.1 hp
        simp [hp.not_gt, hs.not_gt],
      by simpa using (hu₀ y hy).2⟩) hr hx (neg_nonneg.2 hux) (neg_nonneg.2 ht) fun w hw =>
        hin (-w) ⟨by linarith [hw.2], by linarith [hw.1]⟩
  simpa using this

end IsEdgeFlow

namespace SideFlow

variable {o : Manifold.Orientation (𝓡 3) N} {h s h₀ s₀ u : N → ℝ} {O S : Set N} {d m : ℕ}
  {F : SideFlow o h s} {lo hi : SlabIndex d m ≃ Fin F.size}

/-- A forced zero is a flat zero. -/
theorem forcedZero_subset_flatZero :
    F.forcedZero S ⊆ F.flatZero lo hi S := by
  rintro r ⟨hr, hj⟩
  have hsub : connectedComponentIn F.regular r ⊆ connectedComponentIn (F.wideRegular lo hi) r :=
    connectedComponentIn_mono r (F.regular_subset_wideRegular lo hi)
  exact ⟨F.regular_subset_wideRegular lo hi hr,
    hj.imp (fun ⟨p, hp, hpS⟩ => ⟨p, hsub hp, connectedComponentIn_subset _ _ hp, hpS⟩)
      fun ⟨q, hq, hsq, hqc⟩ => ⟨q, hq, hsq, closure_mono hsub hqc⟩⟩

/-- A point of the open side that runs into no zero of index one and comes from none of index two
is next to regular points. -/
theorem mem_closure_regular [T2Space N] [CompactSpace N] (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {ψ : ℝ → N → N} (hψ : IsFlowOf ψ F.field) {q : N}
    (hq : 0 < h q) (hsl : ∀ i, q ∉ stableIn h F.field (F.low i))
    (huh : ∀ j, q ∉ unstableIn h F.field (F.high j)) : q ∈ closure F.regular := by
  have hzero : ∀ {t : N → ℝ} {o : Manifold.Orientation (𝓡 3) N} (G : SideFlow o h t),
      G.IsDomain ∅ ∅ 0 := fun G => by
    refine ⟨fun p _ => Eventually.of_forall fun _ => rfl,
      fun p _ _ => Eventually.of_forall fun _ => rfl, fun i j p hp => ?_⟩
    obtain ⟨e, he, hpe, he0, hb, hf, hd⟩ := G.transverse i j p hp
    exact ⟨e, he, hpe, he0, hb, fun x hx => ⟨(hf x hx).2, (hd x hx).1, (hd x hx).2.1⟩,
      fun _ _ => 0, fun _ _ _ _ => rfl, by simp⟩
  by_cases hu : ∃ i, q ∈ unstableIn h F.field (F.low i)
  · obtain ⟨i, hi⟩ := hu
    exact F.mem_closure_regular_low hh hs hψ (hzero F) hi fun e =>
      hsl i (e ▸ (F.low_mem hψ i).2)
  push Not at hu
  by_cases hst : ∃ j, q ∈ stableIn h F.field (F.high j)
  · obtain ⟨j, hj⟩ := hst
    have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s := hs.mdifferentiable (by simp)
    rw [← F.regular_reverse hsd]
    exact (F.reverse hsd).mem_closure_regular_low hh hs.neg hψ.reverse (hzero _) (i := j)
      ((unstableIn_neg h F.field _).ge hj) fun (e : q = F.high j) =>
        huh j (e ▸ (F.high_mem hψ j).1)
  push Not at hst
  refine subset_closure ⟨hq, ?_⟩
  rintro (hm | hm) <;> obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
  exacts [hu k hk, hsl k hk, huh k hk, hst k hk]

/-- A wide regular point in the closure of the middle part is a flat zero when the regular points
there are forced zeros. -/
theorem mem_flatZero_of_mem_closure_middle [T2Space N] [CompactSpace N]
    (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {ψ : ℝ → N → N}
    (hψ : IsFlowOf ψ F.field) (hO : IsOpen O) (hmid : O ∩ F.regular ⊆ F.forcedZero S) {q : N}
    (hq : q ∈ F.wideRegular lo hi) (hc : q ∈ closure O) : q ∈ F.flatZero lo hi S := by
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hW := F.isOpen_wideRegular hh hs hψ lo hi
  obtain ⟨z, hzq, hzO⟩ := mem_closure_iff_nhds.1 hc _
    (hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hq))
  obtain ⟨hz0, hzl, hzh, -, -⟩ := connectedComponentIn_subset _ _ hzq
  obtain ⟨r, ⟨hrC, hrO⟩, hr⟩ := mem_closure_iff.1 (F.mem_closure_regular hh hs hψ hz0 hzl hzh) _
    (hW.connectedComponentIn.inter hO) ⟨hzq, hzO⟩
  exact F.mem_flatZero_of_joined (forcedZero_subset_flatZero (hmid ⟨hrO, hr⟩))
    (connectedComponentIn_eq hrC ▸ mem_connectedComponentIn hq)

/-- The function `u` is a level between the edge of the side and that of the cut `0 ≤ h₀`: it has
their signs there and increases where it vanishes between, and off the open middle part `O` it
and the height of the cut have independent differentials there.  The middle discs are in `O`, and
the other zeros outside the cut are off the level. -/
structure IsLevelBetween (F : SideFlow o h s) (h₀ s₀ u : N → ℝ) (O : Set N)
    (lo hi : SlabIndex d m ≃ Fin F.size) : Prop where
  side : ∀ x, 0 ≤ h₀ x → 0 < h x
  contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u
  level_edge : ∀ x, h x = 0 → (0 < u x ↔ 0 < s x) ∧ (u x = 0 ↔ s x = 0)
  level_cut : ∀ x, h₀ x = 0 → (0 < u x ↔ 0 < s₀ x) ∧ (u x = 0 ↔ s₀ x = 0)
  increases : ∀ x, 0 ≤ h x → h₀ x ≤ 0 → u x = 0 → 0 < rateAlong F.field u x
  low_child : ∀ i, 0 < h₀ (F.low (lo (.inl i)))
  high_child : ∀ j, 0 < h₀ (F.high (hi (.inl j)))
  low_slab : ∀ k, u (F.low (lo (.inr k))) < 0
  high_slab : ∀ k, 0 < u (F.high (hi (.inr k)))
  isOpen_middle : IsOpen O
  middle_outside : ∀ x ∈ closure O, 0 ≤ h x → h₀ x < 0
  low_mid : ∀ z, unstableIn h F.field (F.low (lo (mid z))) ⊆ O
  high_mid : ∀ z, stableIn h F.field (F.high (hi (mid z))) ⊆ O
  transverse : ∀ x, 0 < h x → h₀ x ≤ 0 → u x = 0 → x ∉ closure O →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (u y, h₀ y)) x)

namespace IsLevelBetween

variable [T2Space N] (hL : IsLevelBetween F h₀ s₀ u O lo hi) {φ : ℝ → N → N}
  (hE₀ : IsEdgeFlow h₀ s₀ F.field φ)
include hL hE₀

/-- A point of the level off the middle part is wide regular. -/
theorem mem_wideRegular {x : N} (hx : 0 < h x) (hx₀ : h₀ x ≤ 0) (hux : u x = 0) (hO : x ∉ O) :
    x ∈ F.wideRegular lo hi := by
  have hu := hL.contMDiff_level.mdifferentiable (by simp)
  have hst : ∀ p, x ∈ stableIn h F.field p → h₀ p ≤ 0 ∧ 0 ≤ u p := fun p hp => by
    obtain ⟨hin, hl⟩ := (mem_stableIn_iff F.contMDiff_field hE₀.isFlow).1 hp
    have hev : ∀ t ≥ (0 : ℝ), h₀ (φ t x) ≤ 0 ∧ 0 ≤ u (φ t x) := fun t ht =>
      hE₀.level_forward hu hL.level_cut hL.increases hx₀ hux.ge ht fun w hw => (hin w hw.1).le
    exact ⟨le_of_tendsto ((hE₀.side.contMDiff.continuous.tendsto p).comp hl)
        ((eventually_ge_atTop 0).mono fun t ht => (hev t ht).1),
      ge_of_tendsto ((hu.continuous.tendsto p).comp hl)
        ((eventually_ge_atTop 0).mono fun t ht => (hev t ht).2)⟩
  have hun : ∀ p, x ∈ unstableIn h F.field p → h₀ p ≤ 0 ∧ u p ≤ 0 := fun p hp => by
    obtain ⟨hin, hl⟩ := (mem_unstableIn_iff F.contMDiff_field hE₀.isFlow).1 hp
    have hev : ∀ t ≤ (0 : ℝ), h₀ (φ t x) ≤ 0 ∧ u (φ t x) ≤ 0 := fun t ht =>
      hE₀.level_backward hu hL.level_cut hL.increases hx₀ hux.le ht fun w hw => (hin w hw.2).le
    exact ⟨le_of_tendsto ((hE₀.side.contMDiff.continuous.tendsto p).comp hl)
        ((eventually_le_atBot 0).mono fun t ht => (hev t ht).1),
      le_of_tendsto ((hu.continuous.tendsto p).comp hl)
        ((eventually_le_atBot 0).mono fun t ht => (hev t ht).2)⟩
  refine ⟨hx, fun i hm => ?_, fun j hm => ?_, fun k hm => ?_, fun k hm => ?_⟩
  · obtain ⟨k | k, rfl⟩ := lo.surjective i
    · exact (hL.low_child k).not_ge (hst _ hm).1
    · exact (hL.low_slab k).not_ge (hst _ hm).2
  · obtain ⟨k | k, rfl⟩ := hi.surjective j
    · exact (hL.high_child k).not_ge (hun _ hm).1
    · exact (hL.high_slab k).not_ge (hun _ hm).2
  · rcases k with k | k | k
    · exact absurd (hun _ hm).1 (hL.low_child k).not_ge
    · exact absurd (hL.low_mid k hm) hO
    · exact ⟨k, rfl⟩
  · rcases k with k | k | k
    · exact absurd (hst _ hm).1 (hL.high_child k).not_ge
    · exact absurd (hL.high_mid k hm) hO
    · exact ⟨k, rfl⟩

variable [CompactSpace N] (hh : Chartwise.IsCompactSide h)
  (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
  (hmid : O ∩ F.regular ⊆ F.forcedZero S)
include hh hs hmid

/-- A wide regular point of the level is a flat zero. -/
theorem mem_flatZero_of_level {x : N} (hw : x ∈ F.wideRegular lo hi) (hx₀ : h₀ x ≤ 0)
    (hux : u x = 0) : x ∈ F.flatZero lo hi S := by
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hW := F.isOpen_wideRegular hh hs hE₀.isFlow lo hi
  by_cases hxO : x ∈ closure O
  · exact mem_flatZero_of_mem_closure_middle hh hs hE₀.isFlow hL.isOpen_middle hmid hw hxO
  have hhc := hh.contMDiff.continuous
  have hh₀c := hE₀.side.contMDiff.continuous
  set K := {y | 0 ≤ h y ∧ h₀ y ≤ 0 ∧ u y = 0} \ O with hK
  have hKc : IsCompact K := hh.isCompact.of_isClosed_subset
    (((isClosed_le continuous_const hhc).inter ((isClosed_le hh₀c continuous_const).inter
      (isClosed_eq hL.contMDiff_level.continuous continuous_const))).sdiff hL.isOpen_middle)
    fun y hy => hy.1.1
  have hstep : ∀ q ∈ K, q ∈ {y | h y = 0} ∪ closure O ∨ q ∈ F.wideRegular lo hi ∧
      ∃ᶠ y in 𝓝 q, y ∈ K ∧ h₀ y < h₀ q := by
    intro q hq
    rw [or_iff_not_imp_left]
    intro hqE
    obtain ⟨⟨hq0, hq₀, huq⟩, hqO⟩ := hq
    have hqp : 0 < h q := hq0.lt_of_ne' fun e => hqE (Or.inl e)
    have hqc : q ∉ closure O := fun hm => hqE (Or.inr hm)
    refine ⟨hL.mem_wideRegular hE₀ hqp hq₀ huq hqO, ((frequently_lt_on_level isOpen_univ
      (mem_univ q) hL.contMDiff_level.contMDiffOn hE₀.side.contMDiff.contMDiffOn
      (hL.transverse q hqp hq₀ huq hqc)).and_eventually
        ((hhc.continuousAt.eventually (eventually_gt_nhds hqp)).and
          (isClosed_closure.isOpen_compl.eventually_mem hqc))).mono ?_⟩
    rintro y ⟨⟨hyu, hy₀⟩, hy, hyO⟩
    exact ⟨⟨⟨le_of_lt hy, hy₀.le.trans hq₀, hyu.trans huq⟩, fun hm => hyO (subset_closure hm)⟩,
      hy₀⟩
  obtain ⟨q, hqC, hqK, hqE⟩ := exists_mem_closure_component_of_descent (E := {y | h y = 0} ∪
    closure O) hW hKc hh₀c.continuousOn hstep hw
      ⟨⟨hw.1.le, hx₀, hux⟩, fun hm => hxO (subset_closure hm)⟩
  by_cases hq0 : h q = 0
  · exact ⟨hw, Or.inr ⟨q, hq0, (hL.level_edge q hq0).2.1 hqK.1.2.2, hqC⟩⟩
  have hqp : 0 < h q := hqK.1.1.lt_of_ne' hq0
  have hqw := hL.mem_wideRegular hE₀ hqp hqK.1.2.1 hqK.1.2.2 hqK.2
  have hqf := mem_flatZero_of_mem_closure_middle hh hs hE₀.isFlow hL.isOpen_middle hmid hqw
    (hqE.resolve_left hq0)
  obtain ⟨z, hzq, hzx⟩ := mem_closure_iff_nhds.1 hqC _
    (hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hqw))
  refine F.mem_flatZero_of_joined hqf ?_
  rw [connectedComponentIn_eq hzq, ← connectedComponentIn_eq hzx]
  exact mem_connectedComponentIn hw

/-- The sutures of the cut are flat zeros. -/
theorem suture {q : N} (hq : h₀ q = 0) (hsq : s₀ q = 0) : q ∈ F.flatZero lo hi S := by
  have hu : u q = 0 := (hL.level_cut q hq).2.2 hsq
  have hp := hL.side q hq.ge
  exact hL.mem_flatZero_of_level hE₀ hh hs hmid (hL.mem_wideRegular hE₀ hp hq.le hu
    fun hm => (hL.middle_outside q (subset_closure hm) hp.le).ne hq) hq.le hu

/-- A regular point between the edges is a flat zero or is joined to the cut. -/
theorem between {r : N} (hr : r ∈ F.regular) :
    r ∈ F.flatZero lo hi S ∨
      (connectedComponentIn (F.wideRegular lo hi) r ∩ {x | 0 < h₀ x}).Nonempty := by
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨t, hseg, hut⟩ := F.exists_crossing hh hs hE₀.isFlow
    hL.contMDiff_level.continuous hL.level_edge hr
  have hp : φ t r ∈ connectedComponentIn (F.wideRegular lo hi) r :=
    connectedComponentIn_mono r (F.regular_subset_wideRegular lo hi)
      (F.flow_mem_component hh hs hE₀.isFlow hr hseg)
  rcases le_or_gt (h₀ (φ t r)) 0 with hle | hpos
  · refine Or.inl (F.mem_flatZero_of_joined (hL.mem_flatZero_of_level hE₀ hh hs hmid
      (connectedComponentIn_subset _ _ hp) hle hut) ?_)
    rw [← connectedComponentIn_eq hp]
    exact mem_connectedComponentIn (F.regular_subset_wideRegular lo hi hr)
  · exact Or.inr ⟨_, hp, hpos⟩

end IsLevelBetween

end SideFlow

end Canon.Sutured

end
