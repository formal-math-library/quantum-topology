/-
The state of an extended side flow is isolated.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.CutOrbits

/-!
# Isolation of the extended state

A state that avoids the middle fibres takes the two outer fibres over each saddle, so it extends a
state of the cut.  A non-negative domain to or from the extended state is then zero on the sheet,
so next to the long discs of the outer zeros, along which it has no corners; hence it is one
function on the regular points of the cut, a domain there, and isolation makes it zero.

## Main results

* `Canon.Sutured.SideFlow.IsSlabExtension.isState_extendedState`
* `Canon.Sutured.SideFlow.IsSlabExtension.isIsolated_extendedState`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured.SideFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N} {h s h₀ s₀ : N → ℝ}

omit [T2Space N] in
/-- A point is next to the regular points when near it they are all the points off a plane or two. -/
theorem mem_closure_regular_of_coord (F : SideFlow o h s)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} {q : N} (hq : q ∈ e.source)
    {w : EuclideanSpace ℝ (Fin 3)}
    (hev : ∀ᶠ y in 𝓝 q, (∀ l, w l ≠ 0 → e y l ≠ e q l) → y ∈ F.regular) :
    q ∈ closure F.regular := by
  rw [mem_closure_iff_nhds]
  intro V hV
  have hct : ContinuousAt (fun t : ℝ => e.symm (e q + t • w)) 0 :=
    ContinuousAt.comp (g := e.symm)
      (by simpa using e.continuousAt_symm (e.map_source hq)) (by fun_prop)
  have htg : ∀ᶠ t in 𝓝 (0 : ℝ), e q + t • w ∈ e.target :=
    (show ContinuousAt (fun t : ℝ => e q + t • w) 0 by
      fun_prop).preimage_mem_nhds (e.open_target.mem_nhds (by simpa using e.map_source hq))
  obtain ⟨t, ⟨htt, hVt, hreg⟩, ht⟩ := (((htg.and (hct.eventually
    (p := fun y => y ∈ V ∧ ((∀ l, w l ≠ 0 → e y l ≠ e q l) → y ∈ F.regular))
    (by simpa [e.left_inv hq] using And.intro hV hev))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and (self_mem_nhdsWithin (a := (0 : ℝ)))).exists
  exact ⟨_, hVt, hreg fun l hl => by simp [e.right_inv htt, ne_of_gt (show (0 : ℝ) < t from ht), hl]⟩

/-- A zero of index one lies in the sets out of it and into it. -/
theorem low_mem (F : SideFlow o h s) {φ : ℝ → N → N} (hφ : IsFlowOf φ F.field) (i : Fin F.size) :
    F.low i ∈ unstableIn h F.field (F.low i) ∧ F.low i ∈ stableIn h F.field (F.low i) := by
  simp only [mem_unstableIn_iff F.contMDiff_field hφ, mem_stableIn_iff F.contMDiff_field hφ,
    F.flow_low hφ]
  exact ⟨⟨fun _ _ => (F.low_zero i).1, tendsto_const_nhds⟩,
    fun _ _ => (F.low_zero i).1, tendsto_const_nhds⟩

/-- A zero of index two lies in the sets out of it and into it. -/
theorem high_mem (F : SideFlow o h s) {φ : ℝ → N → N} (hφ : IsFlowOf φ F.field) (j : Fin F.size) :
    F.high j ∈ unstableIn h F.field (F.high j) ∧ F.high j ∈ stableIn h F.field (F.high j) := by
  simp only [mem_unstableIn_iff F.contMDiff_field hφ, mem_stableIn_iff F.contMDiff_field hφ,
    F.flow_high hφ]
  exact ⟨⟨fun _ _ => (F.high_zero j).1, tendsto_const_nhds⟩,
    fun _ _ => (F.high_zero j).1, tendsto_const_nhds⟩

variable [CompactSpace N]

/-- Every point of the disc out of a zero of index one other than the zero is next to regular
points. -/
theorem mem_closure_regular_low (F : SideFlow o h s) (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {φ : ℝ → N → N} (hφ : IsFlowOf φ F.field) {x y : Set N}
    {D : N → ℤ} (hD : F.IsDomain x y D) {i : Fin F.size} {q : N}
    (hq : q ∈ unstableIn h F.field (F.low i)) (hne : q ≠ F.low i) : q ∈ closure F.regular := by
  by_cases hno : ∀ j, q ∉ stableIn h F.field (F.high j)
  · obtain ⟨f, hqf, hf0, hev⟩ := F.exists_disc_chart hh hs hφ hq
    refine F.mem_closure_regular_of_coord hqf (w := EuclideanSpace.single 0 1) ?_
    filter_upwards [hev, (F.eventually_notMem_stableIn_low hh hs hφ hq hne).2 hno] with z hz hzs hz0
    have h0 : f z 0 ≠ 0 := fun e => hz0 0 (by simp) (by simp [hf0, e])
    refine ⟨hz.1, ?_⟩
    rintro (hm | hm) <;> obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
    · exact h0 (hz.2.1.2 (hz.2.2 _ hk ▸ hk))
    · exact hzs _ hk
    · have := F.injective (a₁ := Sum.inr k) (a₂ := Sum.inl i) (hz.2.2 _ hk)
      simp at this
    · exact hzs _ hk
  · push Not at hno
    obtain ⟨j, hj⟩ := hno
    obtain ⟨e, v, hqe, he0, -, hev⟩ := F.exists_quadrants hh hs hφ hD
      (show q ∈ F.connection i j from ⟨hq, hj⟩)
    refine F.mem_closure_regular_of_coord hqe
      (w := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) ?_
    filter_upwards [hev] with z hz hz0
    exact hz.1.2 ⟨fun e => hz0 0 (by simp) (by simp [he0, e]),
      fun e => hz0 1 (by simp) (by simp [he0, e])⟩

namespace IsSlabExtension

variable {F : SideFlow o h s} {F₀ : SideFlow o h₀ s₀} {S : Set N} {m : ℕ}
  {lo hi : SlabIndex F₀.size m ≃ Fin F.size} (hE : IsSlabExtension F F₀ S lo hi) {φ : ℝ → N → N}
  (hh₀ : Chartwise.IsCompactSide h₀) (hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₀)
  (hφ : IsFlowOf φ F.field)

omit [CompactSpace N] in
include hφ in
/-- A point is on the disc out of one zero of index one only. -/
theorem eq_of_mem_low {q : N} {a b : SlabIndex F₀.size m}
    (ha : q ∈ unstableIn h F.field (F.low (lo a))) (hb : q ∈ unstableIn h F.field (F.low (lo b))) :
    a = b :=
  lo.injective (Sum.inl.inj (F.injective (a₁ := .inl (lo a)) (a₂ := .inl (lo b))
    (tendsto_nhds_unique ((mem_unstableIn_iff F.contMDiff_field hφ).1 ha).2
      ((mem_unstableIn_iff F.contMDiff_field hφ).1 hb).2)))

omit [CompactSpace N] in
include hφ in
/-- A point is on the disc into one zero of index two only. -/
theorem eq_of_mem_high {q : N} {a b : SlabIndex F₀.size m}
    (ha : q ∈ stableIn h F.field (F.high (hi a))) (hb : q ∈ stableIn h F.field (F.high (hi b))) :
    a = b :=
  hi.injective (Sum.inr.inj (F.injective (a₁ := .inr (hi a)) (a₂ := .inr (hi b))
    (tendsto_nhds_unique ((mem_stableIn_iff F.contMDiff_field hφ).1 ha).2
      ((mem_stableIn_iff F.contMDiff_field hφ).1 hb).2)))

include hE hh₀ hs₀ hφ

omit [CompactSpace N] in
/-- The orbits chosen by a state that takes the two outer fibres over each saddle make the
extension of those chosen in the cut. -/
theorem iUnion_eq_extendedState {σ : Fin F.size → Fin F.size} {p : Fin F.size → N}
    {τ : Fin F₀.size → Fin F₀.size} (hp : ∀ i, p i ∈ F.connection i (σ i))
    (hinl : ∀ i, σ (lo (.inl i)) = hi (.inl (τ i))) (hmid : ∀ z, σ (lo (mid z)) = hi (outer z))
    (hout : ∀ z, σ (lo (outer z)) = hi (mid z)) :
    ⋃ i, connectedComponentIn (F.connection i (σ i)) (p i) = F.extendedState F₀ lo hi
      (⋃ i, connectedComponentIn (F₀.connection i (τ i)) (p (lo (.inl i)))) := by
  rw [← lo.surjective.iUnion_comp, iUnion_sum, iUnion_sum, extendedState, iUnion_union_distrib]
  congr 1
  · exact iUnion_congr fun i => by rw [hinl, hE.connection_child hh₀ hs₀ hφ]
  congr 1
  · exact iUnion_congr fun z => by
      have := hp (lo (mid z))
      rw [hmid] at this ⊢
      exact (hE.below z).isPreconnected.connectedComponentIn this
  · exact iUnion_congr fun z => by
      have := hp (lo (outer z))
      rw [hout] at this ⊢
      exact (hE.above z).isPreconnected.connectedComponentIn this

omit [CompactSpace N] in
/-- The extension of a state of the cut is a state. -/
theorem isState_extendedState {x₀ : Set N} (hx₀ : F₀.IsState x₀) :
    F.IsState (F.extendedState F₀ lo hi x₀) := by
  obtain ⟨σ₀, p₀, hp₀, rfl⟩ := hx₀
  refine ⟨lo.symm.trans ((Equiv.sumCongr σ₀ (Equiv.sumComm _ _)).trans hi),
    fun i => Sum.elim p₀ (Sum.elim (fun z => (hE.below z).nonempty.some)
      fun z => (hE.above z).nonempty.some) (lo.symm i), fun i => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := lo.surjective i
    rcases k with k | z | z
    · simpa [hE.connection_child hh₀ hs₀ hφ] using hp₀ k
    · simpa [mid, outer] using (hE.below z).nonempty.some_mem
    · simpa [mid, outer] using (hE.above z).nonempty.some_mem
  · rw [hE.iUnion_eq_extendedState hh₀ hs₀ hφ (τ := σ₀)]
    · simp
    · intro i
      obtain ⟨k, rfl⟩ := lo.surjective i
      rcases k with k | z | z
      · simpa [hE.connection_child hh₀ hs₀ hφ] using hp₀ k
      · simpa [mid, outer] using (hE.below z).nonempty.some_mem
      · simpa [mid, outer] using (hE.above z).nonempty.some_mem
    all_goals simp [mid, outer]

omit [CompactSpace N] in
/-- A state that avoids the middle fibres extends one of the cut. -/
theorem exists_eq_extendedState {y : Set N} (hy : F.IsState y)
    (hav : ∀ z, Disjoint y (F.connection (lo (mid z)) (hi (mid z)))) :
    ∃ y₀, F₀.IsState y₀ ∧ y = F.extendedState F₀ lo hi y₀ := by
  obtain ⟨σ, p, hp, rfl⟩ := hy
  have hpy : ∀ i, p i ∈ ⋃ k, connectedComponentIn (F.connection k (σ k)) (p k) := fun i =>
    mem_iUnion.2 ⟨i, mem_connectedComponentIn (hp i)⟩
  have hmid : ∀ z, σ (lo (mid z)) = hi (outer z) := by
    intro z
    obtain ⟨j, hj⟩ := hi.surjective (σ (lo (mid z)))
    have hc : p (lo (mid z)) ∈ F.connection (lo (mid z)) (hi j) := hj ▸ hp _
    rcases hE.low_mid z j ⟨_, hc⟩ with rfl | rfl
    · exact absurd hc (disjoint_left.1 (hav z) (hpy _))
    · exact hj.symm
  have hout : ∀ z, σ (lo (outer z)) = hi (mid z) := by
    intro z
    obtain ⟨i, hi'⟩ := lo.surjective (σ.symm (hi (mid z)))
    have hσ : σ (lo i) = hi (mid z) := by rw [hi', Equiv.apply_symm_apply]
    rcases hE.high_mid z i ⟨_, hσ ▸ hp (lo i)⟩ with rfl | rfl
    · exact absurd (hσ.symm.trans (hmid z)) (by simp [mid, outer])
    · exact hσ
  have hinl : ∀ i, ∃ j, σ (lo (.inl i)) = hi (.inl j) := by
    intro i
    obtain ⟨j, hj⟩ := hi.surjective (σ (lo (.inl i)))
    rcases j with j | z | z
    · exact ⟨j, hj.symm⟩
    · exact absurd (σ.injective (hj.symm.trans (hout z).symm)) (by simp [outer])
    · exact absurd (σ.injective (hj.symm.trans (hmid z).symm)) (by simp [mid])
  choose τ hτ using hinl
  have hτi : Injective τ := fun a b e =>
    Sum.inl.inj (lo.injective (σ.injective (by rw [hτ, hτ, e])))
  refine ⟨⋃ i, connectedComponentIn (F₀.connection i (τ i)) (p (lo (.inl i))),
    ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi), fun i => p (lo (.inl i)),
      fun i => ?_, rfl⟩, hE.iUnion_eq_extendedState hh₀ hs₀ hφ hp hτ hmid hout⟩
  rw [Equiv.ofBijective_apply, ← hE.connection_child hh₀ hs₀ hφ]
  exact hτ i ▸ hp _

omit [CompactSpace N] in
/-- A state of the cut and the fibres of the outer zeros have no point in common. -/
theorem disjoint_child {x₀ : Set N} (hx₀ : F₀.IsState x₀) {q : N} (hq : q ∈ x₀) :
    (∀ z, q ∉ unstableIn h F.field (F.low (lo (mid z)))) ∧
      (∀ z, q ∉ unstableIn h F.field (F.low (lo (outer z)))) ∧
      ∀ z, q ∉ stableIn h F.field (F.high (hi (outer z))) := by
  obtain ⟨σ₀, p₀, -, rfl⟩ := hx₀
  obtain ⟨i, hi'⟩ := mem_iUnion.1 hq
  have hc := connectedComponentIn_subset _ _ hi'
  rw [← hE.connection_child hh₀ hs₀ hφ] at hc
  exact ⟨fun z hz => by simpa [mid] using eq_of_mem_low (lo := lo) hφ hc.1 hz,
    fun z hz => by simpa [outer] using eq_of_mem_low (lo := lo) hφ hc.1 hz,
    fun z hz => by simpa [outer] using eq_of_mem_high (hi := hi) hφ hc.2 hz⟩

omit [CompactSpace N] in
/-- The extended state avoids the middle fibres. -/
theorem disjoint_extendedState_middle {x₀ : Set N} (hx₀ : F₀.IsState x₀) (z : Fin m) :
    Disjoint (F.extendedState F₀ lo hi x₀) (F.connection (lo (mid z)) (hi (mid z))) := by
  rw [disjoint_left]
  rintro q (hq | hq) hc
  · exact (hE.disjoint_child hh₀ hs₀ hφ hx₀ hq).1 z hc.1
  · obtain ⟨z', hz | hz⟩ := mem_iUnion.1 hq
    · simpa [mid, outer] using eq_of_mem_high (hi := hi) hφ hz.2 hc.2
    · simpa [mid, outer] using eq_of_mem_low (lo := lo) hφ hz.1 hc.1

variable (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
include hh hs

omit [CompactSpace N] hh hs in
/-- The regular points of the extended flow are wide regular, and so are those of the cut. -/
theorem mem_wideRegular {q : N} (hq : q ∈ F.regular ∨ q ∈ F₀.regular) :
    q ∈ F.wideRegular lo hi := by
  rcases hq with hq | hq
  · exact ⟨hq.1, fun i hm => hq.2 (Or.inl (mem_iUnion.2 ⟨i, Or.inr hm⟩)),
      fun j hm => hq.2 (Or.inr (mem_iUnion.2 ⟨j, Or.inl hm⟩)),
      fun k hm => (hq.2 (Or.inl (mem_iUnion.2 ⟨lo k, Or.inl hm⟩))).elim,
      fun k hm => (hq.2 (Or.inr (mem_iUnion.2 ⟨hi k, Or.inr hm⟩))).elim⟩
  · have hq₀ : 0 < h₀ q := hq.1
    refine ⟨hE.side q hq₀.le, fun i hm => ?_, fun j hm => ?_, fun k hm => ?_, fun k hm => ?_⟩
    · obtain ⟨k, rfl⟩ := lo.surjective i
      rcases k with k | z | z
      · exact hq.2 (Or.inl (mem_iUnion.2 ⟨k, Or.inr ((hE.mem_stableIn_child hh₀ hs₀ hφ
          (F₀.low_zero k).1).2 ⟨hE.low_child k ▸ hm, hq₀⟩)⟩))
      · exact (hE.off_cut z q hq₀.le).2.2.1 hm
      · exact (hE.off_cut z q hq₀.le).2.2.2.2.1 hm
    · obtain ⟨k, rfl⟩ := hi.surjective j
      rcases k with k | z | z
      · exact hq.2 (Or.inr (mem_iUnion.2 ⟨k, Or.inl ((hE.mem_unstableIn_child hh₀ hs₀ hφ
          (F₀.high_zero k).1).2 ⟨hE.high_child k ▸ hm, hq₀⟩)⟩))
      · exact (hE.off_cut z q hq₀.le).2.2.2.1 hm
      · exact (hE.off_cut z q hq₀.le).2.2.2.2.2 hm
    · rcases k with k | z | z
      · exact absurd (Or.inl (mem_iUnion.2 ⟨k, Or.inl ((hE.mem_unstableIn_child hh₀ hs₀ hφ
          (F₀.low_zero k).1).2 ⟨hE.low_child k ▸ hm, hq₀⟩)⟩)) hq.2
      · exact absurd hm (hE.off_cut z q hq₀.le).1
      · exact ⟨z, rfl⟩
    · rcases k with k | z | z
      · exact absurd (Or.inr (mem_iUnion.2 ⟨k, Or.inr ((hE.mem_stableIn_child hh₀ hs₀ hφ
          (F₀.high_zero k).1).2 ⟨hE.high_child k ▸ hm, hq₀⟩)⟩)) hq.2
      · exact absurd hm (hE.off_cut z q hq₀.le).2.1
      · exact ⟨z, rfl⟩

/-- A domain between two extended states that is zero on the forced zeros is flat at every
wide regular point, and these are next to regular points. -/
theorem isFlatAt_of_mem_wideRegular {x₁ y₁ : Set N} (hx : F₀.IsState x₁) (hy : F₀.IsState y₁)
    {D : N → ℤ} (hD : F.IsDomain (F.extendedState F₀ lo hi x₁) (F.extendedState F₀ lo hi y₁) D)
    (hforced : ∀ r ∈ F.forcedZero S, D r = 0) {q : N} (hq : q ∈ F.wideRegular lo hi) :
    F.IsFlatAt D q ∧ q ∈ closure F.regular := by
  have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s := hs.mdifferentiable (by simp)
  have hnelow : ∀ z, q ≠ F.low (lo (outer z)) := fun z e =>
    hq.2.1 (lo (outer z)) (e.symm ▸ (F.low_mem hφ (lo (outer z))).2)
  have hnehigh : ∀ z, q ≠ F.high (hi (outer z)) := fun z e =>
    hq.2.2.1 (hi (outer z)) (e.symm ▸ (F.high_mem hφ (hi (outer z))).1)
  have hnot : ∀ {p : N} {x : Set N}, F₀.IsState x →
      ((∃ z, p ∈ unstableIn h F.field (F.low (lo (outer z)))) ∨
        ∃ z, p ∈ stableIn h F.field (F.high (hi (outer z)))) → p ∉ x := by
    rintro p x hx' (⟨z, hz⟩ | ⟨z, hz⟩) hp
    · exact (hE.disjoint_child hh₀ hs₀ hφ hx' hp).2.1 z hz
    · exact (hE.disjoint_child hh₀ hs₀ hφ hx' hp).2.2 z hz
  have hlow : ∀ z, ∀ r ∈ unstableIn h F.field (F.low (lo (outer z))), r ≠ F.low (lo (outer z)) →
      (∀ j, r ∉ stableIn h F.field (F.high j)) → F.IsFlatAt D r := by
    intro z r hr hrne hrno
    obtain ⟨q₀, hq₀, hne₀, hev⟩ := hE.outer_low z
    refine F.isFlatAt_of_isFlatAt_low hh hs hφ hD (fun j p hp => ?_) hq₀ hne₀
      ⟨0, hev.mono hforced⟩ hr hrne hrno
    simp only [extendedState, mem_union, hnot hx (.inl ⟨z, hp.1⟩), hnot hy (.inl ⟨z, hp.1⟩)]
  have hhigh : ∀ z, ∀ r ∈ stableIn h F.field (F.high (hi (outer z))), r ≠ F.high (hi (outer z)) →
      (∀ i, r ∉ unstableIn h F.field (F.low i)) → F.IsFlatAt D r := by
    intro z r hr hrne hrno
    obtain ⟨q₀, hq₀, hne₀, hev⟩ := hE.outer_high z
    refine F.isFlatAt_of_isFlatAt_high hh hs hφ hD (fun j p hp => ?_) hq₀ hne₀
      ⟨0, hev.mono hforced⟩ hr hrne hrno
    simp only [extendedState, mem_union, hnot hx (.inr ⟨z, hp.2⟩), hnot hy (.inr ⟨z, hp.2⟩)]
  have hboth : ∀ z z', q ∈ F.connection (lo (outer z)) (hi (outer z')) → F.IsFlatAt D q := by
    intro z z' hc
    obtain ⟨e, v, -, -, -, hev⟩ := F.exists_quadrants hh hs hφ hD hc
    obtain ⟨f, -, -, hf⟩ := F.exists_disc_chart hh hs hφ hc.1
    refine F.isFlatAt_connection hh hs hφ hD hc ?_ ?_
    · filter_upwards [hev, isOpen_ne.mem_nhds (hnelow z)] with r hr hrne hrU hrS
      exact hlow z r hrU hrne fun k hk => hrS (hr.2.2.2.2 k hk ▸ hk)
    · filter_upwards [hf, isOpen_ne.mem_nhds (hnehigh z')] with r hr hrne hrS hrU
      exact hhigh z' r hrS hrne fun k hk => hrU (hr.2.2 _ hk ▸ hk)
  by_cases hl : ∃ i, q ∈ unstableIn h F.field (F.low i)
  · obtain ⟨i, hqi⟩ := hl
    obtain ⟨k, rfl⟩ := lo.surjective i
    obtain ⟨z, rfl⟩ := hq.2.2.2.1 k hqi
    refine ⟨?_, F.mem_closure_regular_low hh hs hφ hD hqi (hnelow z)⟩
    by_cases hno : ∀ j, q ∉ stableIn h F.field (F.high j)
    · exact hlow z q hqi (hnelow z) hno
    · push Not at hno
      obtain ⟨j, hj⟩ := hno
      obtain ⟨k, rfl⟩ := hi.surjective j
      obtain ⟨z', rfl⟩ := hq.2.2.2.2 k hj
      exact hboth z z' ⟨hqi, hj⟩
  push Not at hl
  by_cases hu : ∃ j, q ∈ stableIn h F.field (F.high j)
  · obtain ⟨j, hqj⟩ := hu
    obtain ⟨k, rfl⟩ := hi.surjective j
    obtain ⟨z, rfl⟩ := hq.2.2.2.2 k hqj
    refine ⟨hhigh z q hqj (hnehigh z) hl, ?_⟩
    rw [← regular_reverse F hsd]
    exact (F.reverse hsd).mem_closure_regular_low hh hs.neg hφ.reverse (hD.reverse F hsd)
      (i := hi (outer z)) ((unstableIn_neg h F.field _).ge hqj) (hnehigh z)
  push Not at hu
  have hr : q ∈ F.regular := by
    refine ⟨hq.1, ?_⟩
    rintro (hm | hm) <;> obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
    exacts [hl k hk, hq.2.1 k hk, hq.2.2.1 k hk, hu k hk]
  exact ⟨⟨D q, hD.1 q hr⟩, subset_closure hr⟩

open Classical in
/-- **Isolation of a domain between extended states.**  If the only non-negative domain of the
cut between the two states is zero, a non-negative domain between their extensions that is zero on
the sheet is zero. -/
theorem eq_zero_of_isDomain {x₁ y₁ : Set N} (hx : F₀.IsState x₁) (hy : F₀.IsState y₁)
    {D : N → ℤ} (hD : F.IsDomain (F.extendedState F₀ lo hi x₁) (F.extendedState F₀ lo hi y₁) D)
    (hnn : ∀ q ∈ F.regular, 0 ≤ D q) (hsheet : ∀ q ∈ F.regular ∩ S, D q = 0)
    (hiso : ∀ E : N → ℤ, F₀.IsDomain x₁ y₁ E → (∀ q ∈ F₀.regular, 0 ≤ E q) →
      ∀ q ∈ F₀.regular, E q = 0) : ∀ q ∈ F.regular, D q = 0 := by
  have hconst : ∀ {a b : N}, a ∈ F.regular → b ∈ connectedComponentIn F.regular a → D a = D b :=
    fun ha hb => hD.eq_of_isPreconnected F isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn ha) hb
  have hforced : ∀ r ∈ F.forcedZero S, D r = 0 := by
    rintro r ⟨hr, ⟨b, hb, hbS⟩ | ⟨q, hq, hsq, hqcl⟩⟩
    · exact (hconst hr hb).trans (hsheet b ⟨connectedComponentIn_subset _ _ hb, hbS⟩)
    · obtain ⟨b, hb0, hbc⟩ := mem_closure_iff_nhds.1 hqcl _
        (eventually_nhdsWithin_iff.1 (hD.2.1 q hq hsq))
      exact (hconst hr hbc).trans (hb0 (connectedComponentIn_subset _ _ hbc))
  set W := F.wideRegular lo hi
  have hRW : F.regular ⊆ W := fun q hq => hE.mem_wideRegular hh₀ hs₀ hφ (Or.inl hq)
  have hR₀W : F₀.regular ⊆ W := fun q hq => hE.mem_wideRegular hh₀ hs₀ hφ (Or.inr hq)
  have hflat := fun q (hq : q ∈ W) =>
    hE.isFlatAt_of_mem_wideRegular hh₀ hs₀ hφ hh hs hx hy hD hforced hq
  let E : N → ℤ := fun q => if hq : F.IsFlatAt D q then hq.choose else 0
  have hEeq : ∀ {q : N} {c : ℤ}, (∀ᶠ r in 𝓝[F.regular] q, D r = c) →
      ∀ᶠ q' in 𝓝[W] q, E q' = c := by
    intro q c hc
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.2
      (eventually_nhdsWithin_iff.1 hc)), self_mem_nhdsWithin] with q' hq' hq'r
    obtain ⟨hfl, hcl⟩ := hflat q' hq'r
    obtain ⟨b, ⟨hb1, hb2⟩, hbr⟩ := mem_closure_iff_nhds.1 hcl _
      (Filter.inter_mem (hq' : _ ∈ 𝓝 q') (eventually_nhdsWithin_iff.1 hfl.choose_spec))
    simp only [E, dif_pos hfl]
    exact (hb2 hbr).symm.trans (hb1 hbr)
  have hED : ∀ q ∈ F.regular, E q = D q := fun q hq =>
    (hEeq (hD.1 q hq)).self_of_nhdsWithin (hRW hq)
  have hEloc : ∀ q ∈ W, ∀ᶠ r in 𝓝[W] q, E r = E q := fun q hq => by
    obtain ⟨⟨c, hc⟩, -⟩ := hflat q hq
    rw [(hEeq hc).self_of_nhdsWithin hq]
    exact hEeq hc
  have hWconst : ∀ {a b : N}, a ∈ W → b ∈ connectedComponentIn W a → E a = E b :=
    fun {a b} ha hb => isPreconnected_connectedComponentIn.constant
      (fun r hr => continuousWithinAt_const.congr_of_eventuallyEq
        ((hEloc r (connectedComponentIn_subset _ _ hr)).filter_mono
          (nhdsWithin_mono r (connectedComponentIn_subset _ _))) rfl)
      (mem_connectedComponentIn ha) hb
  have hflatZero : ∀ r ∈ F.flatZero lo hi S, E r = 0 := by
    rintro r ⟨hr, ⟨b, hb, hbr, hbS⟩ | ⟨q, hq, hsq, hqcl⟩⟩
    · exact (hWconst hr hb).trans ((hED b hbr).trans (hsheet b ⟨hbr, hbS⟩))
    · obtain ⟨b, hb0, hbc⟩ := mem_closure_iff_nhds.1 hqcl _
        (eventually_nhdsWithin_iff.1 (hEeq (hD.2.1 q hq hsq)))
      exact (hWconst hr hbc).trans (hb0 (connectedComponentIn_subset _ _ hbc))
  have hdom : F₀.IsDomain x₁ y₁ E := by
    refine ⟨fun q hq => (hEloc q (hR₀W hq)).filter_mono (nhdsWithin_mono q hR₀W),
      fun q hq hsq => ?_, fun i j p hp => ?_⟩
    · have hqz := hE.suture q hq hsq
      exact (((hEloc q hqz.1).filter_mono (nhdsWithin_mono q hR₀W)).mono
        fun r hr => hr.trans (hflatZero q hqz))
    · have hp' : p ∈ F.connection (lo (.inl i)) (hi (.inl j)) :=
        (hE.connection_child hh₀ hs₀ hφ i j).ge hp
      obtain ⟨e, he, hpe, he0, hb, hdisc, v, hv, hcor⟩ := hD.2.2 _ _ p hp'
      obtain ⟨e', -, hpe', -, -, -, hoth⟩ := F.transverse _ _ p hp'
      have hpp : 0 < h₀ p := by
        obtain ⟨γ, -, hpos, rfl, -⟩ := hp.1
        exact hpos 0 self_mem_Iic
      set U := {z | 0 < h₀ z} ∩ e'.source
      have hU : IsOpen U :=
        (isOpen_lt continuous_const hh₀.contMDiff.continuous).inter e'.open_source
      refine ⟨e.restr U, restr_mem_maximalAtlas _ he hU, ?_, he0, hb, fun q hq => ?_, v,
        fun q hq h1 h2 => ?_, ?_⟩
      · rw [e.restr_source' U hU]
        exact ⟨hpe, hpp, hpe'⟩
      · rw [e.restr_source' U hU] at hq
        obtain ⟨hq1, hq2 : 0 < h₀ q, -⟩ := hq
        obtain ⟨g1, g2, g3⟩ := hdisc q hq1
        rw [hE.low_child] at g2
        rw [hE.high_child] at g3
        refine ⟨?_, ?_, ?_⟩
        · rw [← hE.field_eq q hq2.le]
          exact g1
        · rw [hE.mem_unstableIn_child hh₀ hs₀ hφ (F₀.low_zero i).1, and_iff_left hq2]
          exact g2
        · rw [hE.mem_stableIn_child hh₀ hs₀ hφ (F₀.high_zero j).1, and_iff_left hq2]
          exact g3
      · rw [e.restr_source' U hU] at hq
        obtain ⟨⟨hqe, hq2, hqe'⟩, hqr⟩ := hq
        obtain ⟨-, -, hol, hoh⟩ := hoth q hqe'
        rcases hE.eq_or_mem_of_mem_regular hh₀ hs₀ hφ hqr with hr | ⟨z, hz⟩ | ⟨z, hz⟩
        · rw [hED q hr]
          exact hv q ⟨hqe, hr⟩ h1 h2
        · exact absurd hz (hol _ (by simp [outer]))
        · exact absurd hz (hoh _ (by simp [outer]))
      · have hni : ∀ {x : Set N}, p ∈ F.extendedState F₀ lo hi x → p ∈ x := by
          rintro x (hpx | hpx)
          · exact hpx
          · obtain ⟨z, hz | hz⟩ := mem_iUnion.1 hpx
            · simpa [mid] using eq_of_mem_low (lo := lo) hφ hp'.1 hz.1
            · simpa [outer] using eq_of_mem_low (lo := lo) hφ hp'.1 hz.1
        have hiff : ∀ x : Set N, p ∈ F.extendedState F₀ lo hi x ↔ p ∈ x := fun x =>
          ⟨hni, fun h => Or.inl h⟩
        simp only [hiff] at hcor
        exact hcor
  have hEnn : ∀ q ∈ F₀.regular, 0 ≤ E q := by
    intro q hq
    obtain ⟨hfl, hcl⟩ := hflat q (hR₀W hq)
    obtain ⟨b, hb, hbr⟩ := mem_closure_iff_nhds.1 hcl _
      (eventually_nhdsWithin_iff.1 hfl.choose_spec)
    simp only [E, dif_pos hfl]
    exact hb hbr ▸ hnn b hbr
  intro r hr
  rw [← hED r hr]
  rcases lt_or_ge 0 (h₀ r) with hr₀ | hr₀
  · exact hiso E hdom hEnn r (hE.mem_regular_child hh₀ hs₀ hφ hr hr₀)
  rcases hE.between r hr hr₀ with hf | ⟨b, hb, hb₀ : 0 < h₀ b⟩
  · exact hflatZero r hf
  · rw [hWconst (hRW hr) hb]
    refine hiso E hdom hEnn b ⟨hb₀, ?_⟩
    obtain ⟨-, hbs, hbu, hbl, hbh⟩ := connectedComponentIn_subset _ _ hb
    rintro (hm | hm) <;> obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
    · obtain ⟨z, hz⟩ := hbl (.inl k)
        (hE.low_child k ▸ ((hE.mem_unstableIn_child hh₀ hs₀ hφ (F₀.low_zero k).1).1 hk).1)
      simp [outer] at hz
    · exact hbs (lo (.inl k))
        (hE.low_child k ▸ ((hE.mem_stableIn_child hh₀ hs₀ hφ (F₀.low_zero k).1).1 hk).1)
    · exact hbu (hi (.inl k))
        (hE.high_child k ▸ ((hE.mem_unstableIn_child hh₀ hs₀ hφ (F₀.high_zero k).1).1 hk).1)
    · obtain ⟨z, hz⟩ := hbh (.inl k)
        (hE.high_child k ▸ ((hE.mem_stableIn_child hh₀ hs₀ hφ (F₀.high_zero k).1).1 hk).1)
      simp [outer] at hz

end IsSlabExtension

/-- **The extended state is isolated.** -/
theorem IsSlabExtension.isIsolated_extendedState {F : SideFlow o h s} {F₀ : SideFlow o h₀ s₀}
    {S : Set N} {m : ℕ} {lo hi : SlabIndex F₀.size m ≃ Fin F.size}
    (hE : IsSlabExtension F F₀ S lo hi) (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hh₀ : Chartwise.IsCompactSide h₀)
    (hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₀) {x₀ : Set N} (hx₀ : F₀.IsIsolated x₀) :
    F.IsIsolated (F.extendedState F₀ lo hi x₀) := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf F.contMDiff_field
  have hxs := hE.isState_extendedState hh₀ hs₀ hφ hx₀.1
  have hav := hE.disjoint_extendedState_middle hh₀ hs₀ hφ hx₀.1
  refine ⟨hxs, fun y D hy hD hnn => ?_⟩
  rcases hD with hD | hD
  · obtain ⟨hsheet, havoid⟩ := hE.pattern _ _ D hxs hy hD hnn (Or.inl hav)
    obtain ⟨y₀, hy₀, rfl⟩ := hE.exists_eq_extendedState hh₀ hs₀ hφ hy fun z => (havoid z).2
    exact hE.eq_zero_of_isDomain hh₀ hs₀ hφ hh hs hx₀.1 hy₀ hD hnn hsheet
      fun E hE' hE'' => hx₀.2 y₀ E hy₀ (Or.inl hE') hE''
  · obtain ⟨hsheet, havoid⟩ := hE.pattern _ _ D hy hxs hD hnn (Or.inr hav)
    obtain ⟨y₀, hy₀, rfl⟩ := hE.exists_eq_extendedState hh₀ hs₀ hφ hy fun z => (havoid z).1
    exact hE.eq_zero_of_isDomain hh₀ hs₀ hφ hh hs hy₀ hx₀.1 hD hnn hsheet
      fun E hE' hE'' => hx₀.2 y₀ E hy₀ (Or.inr hE') hE''

end Canon.Sutured.SideFlow
