/-
The regular points of a side flow and where their orbits cross the level zero.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Discs
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Exits
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Extension

/-!
# Regular points of a side flow

A point of the open side is regular exactly when its orbit leaves the side in both directions, so
the regular points form an open set.  The orbit of a regular point
crosses the level zero of every function with the sign of `s` on the edge.  Near a point of the
disc of an outer zero only that disc comes, so the wide regular points form an open set too.

## Main results

* `Canon.Sutured.SideFlow.isOpen_regular`
* `Canon.Sutured.SideFlow.exists_crossing`
* `Canon.Sutured.SideFlow.isOpen_wideRegular`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}
  {h s : N → ℝ} {φ : ℝ → N → N}

/-- A continuous function positive at zero and negative later has a first later zero. -/
theorem exists_first_zero {g : ℝ → ℝ} (hg : Continuous g) (h0 : 0 < g 0) {b : ℝ} (hb : 0 < b)
    (hgb : g b ≤ 0) : ∃ c, 0 < c ∧ c ≤ b ∧ g c = 0 ∧ ∀ u ∈ Ico (0 : ℝ) c, 0 < g u := by
  set Z := Icc (0 : ℝ) b ∩ g ⁻¹' Iic 0
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_Iic.preimage hg)
  obtain ⟨c, hc, hmin⟩ :=
    hZ.exists_isMinOn ⟨b, right_mem_Icc.2 hb.le, hgb⟩ continuous_id.continuousOn
  have hc0 : 0 < c := hc.1.1.lt_of_ne fun e => (e ▸ hc.2 : g 0 ≤ 0).not_gt h0
  have hlt : ∀ u ∈ Ico (0 : ℝ) c, 0 < g u := fun u hu => not_le.1 fun hle =>
    (hmin (a := u) ⟨⟨hu.1, hu.2.le.trans hc.1.2⟩, hle⟩).not_gt hu.2
  refine ⟨c, hc0, hc.1.2, le_antisymm hc.2 ?_, hlt⟩
  refine isClosed_Ici.mem_of_tendsto (hg.continuousWithinAt (s := Iio c) (x := c)) ?_
  filter_upwards [Ioo_mem_nhdsLT hc0] with u hu
  exact (hlt u ⟨hu.1.le, hu.2⟩).le

namespace SideFlow

variable (F : SideFlow o h s) {S : Set N}

/-- A forced zero makes every point joined to it inside the regular set one. -/
theorem mem_forcedZero_of_joined {r q : N} (hr : r ∈ F.forcedZero S)
    (hq : q ∈ connectedComponentIn F.regular r) : q ∈ F.forcedZero S :=
  ⟨connectedComponentIn_subset _ _ hq, connectedComponentIn_eq hq ▸ hr.2⟩

variable [CompactSpace N] [T2Space N] (hh : Chartwise.IsCompactSide h)
  (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hφ : IsFlowOf φ F.field)

omit [CompactSpace N] in
include hφ in
/-- A point of the open side whose orbit leaves the side in both directions is regular. -/
theorem mem_regular_of_exits {x : N} (hx : 0 < h x) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hha : h (φ a x) ≤ 0) (hhb : h (φ b x) ≤ 0) : x ∈ F.regular := by
  refine ⟨hx, fun hm => ?_⟩
  have hu : ∀ p, x ∉ unstableIn h F.field p := fun p hp =>
    (((mem_unstableIn_iff F.contMDiff_field hφ).1 hp).1 a ha).not_ge hha
  have hsp : ∀ p, x ∉ stableIn h F.field p := fun p hp =>
    (((mem_stableIn_iff F.contMDiff_field hφ).1 hp).1 b hb).not_ge hhb
  simp only [mem_union, mem_iUnion] at hm
  rcases hm with ⟨i, hi | hi⟩ | ⟨j, hj | hj⟩
  · exact hu _ hi
  · exact hsp _ hi
  · exact hu _ hj
  · exact hsp _ hj

include hh hs hφ in
/-- The orbit of a regular point leaves the side in both directions. -/
theorem exists_exits {x : N} (hx : x ∈ F.regular) :
    ∃ a b, a < 0 ∧ 0 < b ∧ h (φ a x) < 0 ∧ h (φ b x) < 0 := by
  have hn := hx.2
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
  obtain ⟨b, hb, hhb⟩ := F.exists_neg_forward hh hs hφ hx.1 (fun k => (hn.1 k).2)
    fun j => (hn.2 j).2
  obtain ⟨a, ha, hha⟩ := F.exists_neg_backward hh hs hφ hx.1 (fun k => (hn.1 k).1)
    fun j => (hn.2 j).1
  exact ⟨a, b, ha, hb, hha, hhb⟩

include hh hs hφ in
/-- The regular points form an open set. -/
theorem isOpen_regular : IsOpen F.regular := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨a, b, ha, hb, hha, hhb⟩ := F.exists_exits hh hs hφ hx
  have hc : ∀ t, Continuous fun y => h (φ t y) := fun t =>
    hh.contMDiff.continuous.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  filter_upwards [(isOpen_lt continuous_const hh.contMDiff.continuous).mem_nhds hx.1,
    (isOpen_lt (hc a) continuous_const).mem_nhds hha,
    (isOpen_lt (hc b) continuous_const).mem_nhds hhb] with y hy hya hyb
  exact F.mem_regular_of_exits hφ hy ha.le hb.le (le_of_lt hya) (le_of_lt hyb)

include hh hs hφ in
/-- An orbit segment in the open side through a regular point joins it to its end in the regular
set. -/
theorem flow_mem_component {x : N} (hx : x ∈ F.regular) {t : ℝ}
    (hseg : ∀ u ∈ uIcc 0 t, 0 < h (φ u x)) : φ t x ∈ connectedComponentIn F.regular x := by
  obtain ⟨a, b, ha, hb, hha, hhb⟩ := F.exists_exits hh hs hφ hx
  have hreg : (fun u => φ u x) '' uIcc 0 t ⊆ F.regular := by
    rintro _ ⟨u, hu, rfl⟩
    have hau : a ≤ u := by
      by_contra! hlt
      refine (hseg a ?_).not_gt hha
      exact uIcc_subset_uIcc left_mem_uIcc hu (mem_uIcc.2 (Or.inr ⟨hlt.le, ha.le⟩))
    have hub : u ≤ b := by
      by_contra! hlt
      refine (hseg b ?_).not_gt hhb
      exact uIcc_subset_uIcc left_mem_uIcc hu (mem_uIcc.2 (Or.inl ⟨hb.le, hlt.le⟩))
    refine F.mem_regular_of_exits hφ (hseg u hu) (a := a - u) (b := b - u) (by linarith)
      (by linarith) ?_ ?_ <;> rw [← hφ.map_add, sub_add_cancel]
    exacts [hha.le, hhb.le]
  refine (isPreconnected_uIcc.image _
    (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
      |>.subset_connectedComponentIn ⟨0, left_mem_uIcc, hφ.map_zero x⟩ hreg
    (mem_image_of_mem _ right_mem_uIcc)

include hh hs hφ in
/-- The orbit of a regular point crosses inside the open side the level zero of a function with
the sign of `s` on the edge. -/
theorem exists_crossing {u : N → ℝ} (hu : Continuous u)
    (hue : ∀ y, h y = 0 → (0 < u y ↔ 0 < s y) ∧ (u y = 0 ↔ s y = 0)) {x : N} (hx : x ∈ F.regular) :
    ∃ t, (∀ w ∈ uIcc 0 t, 0 < h (φ w x)) ∧ u (φ t x) = 0 := by
  obtain ⟨a, b, ha, hb, hha, hhb⟩ := F.exists_exits hh hs hφ hx
  have hE := F.isEdgeFlow hh hs hφ
  have hc : Continuous fun w => h (φ w x) :=
    hh.contMDiff.continuous.comp (hE.continuous_orbit x)
  have h0 : 0 < h (φ 0 x) := by rw [hφ.map_zero]; exact hx.1
  obtain ⟨β, hβ, -, hβ0, hβp⟩ := exists_first_zero hc h0 hb hhb.le
  obtain ⟨α, hα, -, hα0, hαp⟩ := exists_first_zero (g := fun w => h (φ (-w) x))
    (hc.comp continuous_neg) (by simpa using h0) (neg_pos.2 ha) (by simpa using hha.le)
  have hpos : ∀ w ∈ Ioo (-α) β, 0 < h (φ w x) := fun w hw => by
    rcases le_total 0 w with hw0 | hw0
    · exact hβp w ⟨hw0, hw.2⟩
    · simpa using hαp (-w) ⟨by linarith, by linarith [hw.1]⟩
  have hsβ : 0 < s (φ β x) := not_le.1 fun hle => by
    obtain ⟨w, hw, hwm⟩ := ((hE.eventually_neg_before hβ0 hle).and
      (Ioo_mem_nhdsLT (neg_lt_zero.2 hβ))).exists
    rw [← hφ.map_add] at hw
    exact hw.not_gt (hpos _ ⟨by linarith [hwm.1], by linarith [hwm.2]⟩)
  have hsα : s (φ (-α) x) < 0 := not_le.1 fun hle => by
    obtain ⟨w, hw, hwm⟩ := ((hE.eventually_neg_after hα0 hle).and (Ioo_mem_nhdsGT hα)).exists
    rw [← hφ.map_add] at hw
    exact hw.not_gt (hpos _ ⟨by linarith [hwm.1], by linarith [hwm.2]⟩)
  have hfβ : 0 < u (φ β x) := (hue _ hβ0).1.2 hsβ
  have hfα : u (φ (-α) x) < 0 := lt_of_le_of_ne
    (not_lt.1 fun hp => hsα.not_gt ((hue _ hα0).1.1 hp))
    fun e => hsα.ne ((hue _ hα0).2.1 e)
  obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo (by linarith)
    (hu.comp (hE.continuous_orbit x)).continuousOn ⟨hfα, hfβ⟩
  refine ⟨t, fun w hw => hpos w ?_, hft⟩
  rcases mem_uIcc.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith [ht.2]⟩
  · exact ⟨by linarith [ht.1], by linarith⟩

omit [CompactSpace N] [T2Space N] in
/-- The regular points are wide regular. -/
theorem regular_subset_wideRegular {d m : ℕ} (lo hi : SlabIndex d m ≃ Fin F.size) :
    F.regular ⊆ F.wideRegular lo hi := fun _ hx =>
  ⟨hx.1, fun i hm => hx.2 (Or.inl (mem_iUnion.2 ⟨i, Or.inr hm⟩)),
    fun j hm => hx.2 (Or.inr (mem_iUnion.2 ⟨j, Or.inl hm⟩)),
    fun k hm => (hx.2 (Or.inl (mem_iUnion.2 ⟨lo k, Or.inl hm⟩))).elim,
    fun k hm => (hx.2 (Or.inr (mem_iUnion.2 ⟨hi k, Or.inr hm⟩))).elim⟩

omit [CompactSpace N] [T2Space N] in
/-- A point joined to a flat zero inside the wide regular set is one. -/
theorem mem_flatZero_of_joined {d m : ℕ} {lo hi : SlabIndex d m ≃ Fin F.size} {r q : N}
    (hr : r ∈ F.flatZero lo hi S) (hq : q ∈ connectedComponentIn (F.wideRegular lo hi) r) :
    q ∈ F.flatZero lo hi S :=
  ⟨connectedComponentIn_subset _ _ hq, connectedComponentIn_eq hq ▸ hr.2⟩

include hh hs hφ in
/-- Near a point on no disc out of a zero, or only on discs out of given zeros of index one, the
discs out of zeros are those of given zeros of index one. -/
theorem eventually_unstableIn_only {x : N} (hx : 0 < h x) {P : Fin F.size → Prop}
    (hhigh : ∀ j, x ∉ unstableIn h F.field (F.high j))
    (hlow : ∀ i, x ∈ unstableIn h F.field (F.low i) → P i) :
    ∀ᶠ y in 𝓝 x, (∀ j, y ∉ unstableIn h F.field (F.high j)) ∧
      ∀ i, y ∈ unstableIn h F.field (F.low i) → P i := by
  by_cases hu : ∃ i, x ∈ unstableIn h F.field (F.low i)
  · obtain ⟨i, hi⟩ := hu
    obtain ⟨f, -, -, hev⟩ := F.exists_disc_chart hh hs hφ hi
    filter_upwards [hev] with y hy
    refine ⟨fun j hj => ?_, fun k hk => ?_⟩
    · simpa using F.injective (a₁ := Sum.inr j) (a₂ := Sum.inl i) (hy.2.2 _ hj)
    · rw [show k = i by simpa using F.injective (a₁ := Sum.inl k) (a₂ := Sum.inl i) (hy.2.2 _ hk)]
      exact hlow i hi
  · push Not at hu
    obtain ⟨a, ha, hha⟩ := F.exists_neg_backward hh hs hφ hx hu hhigh
    have hc : Continuous fun y => h (φ a y) :=
      hh.contMDiff.continuous.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds hha)] with y hy
    have hno : ∀ p, y ∉ unstableIn h F.field p := fun p hp =>
      (hy.trans (((mem_unstableIn_iff F.contMDiff_field hφ).1 hp).1 a ha.le)).false
    exact ⟨fun j => hno _, fun i hi => absurd hi (hno _)⟩

include hh hs hφ in
/-- The wide regular points form an open set. -/
theorem isOpen_wideRegular {d m : ℕ} (lo hi : SlabIndex d m ≃ Fin F.size) :
    IsOpen (F.wideRegular lo hi) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hsl, huh, hul, hsh⟩
  have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s := hs.mdifferentiable (by simp)
  filter_upwards [(isOpen_lt continuous_const hh.contMDiff.continuous).mem_nhds hx,
    F.eventually_unstableIn_only hh hs hφ hx (P := fun i => ∃ z, lo.symm i = outer z) huh
      (fun i hi' => by
        obtain ⟨k, rfl⟩ := lo.surjective i
        simpa using hul k hi'),
    (F.reverse hsd).eventually_unstableIn_only hh hs.neg hφ.reverse hx
      (P := fun j => ∃ z, hi.symm j = outer z)
      (fun i hm => hsl i ((unstableIn_neg h F.field _).le hm))
      (fun j hm => by
        obtain ⟨k, rfl⟩ := hi.surjective j
        simpa using hsh k ((unstableIn_neg h F.field _).le hm))] with y hy h1 h2
  refine ⟨hy, fun i hm => h2.1 i ((unstableIn_neg h F.field _).ge hm), h1.1,
    fun k hm => ?_, fun k hm => ?_⟩
  · simpa using h1.2 _ hm
  · simpa using h2.2 _ ((unstableIn_neg h F.field _).ge hm)

end SideFlow

end Canon.Sutured
