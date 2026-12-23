/-
A finger chart for two meridian classes.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Drag
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.EndChart

/-!
# A chart of the finger model for two meridian classes

For two meridian classes of plumbed discs there is a chart, missing a given finite set, in which
the discs are the two planes of the finger model and along one whisker to the corner the classes
are powers of the meridians of the two planes: a small chart at a point of the first disc is
dragged along the path between the two whiskers to a point of the second and straightened there.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_fingerChart`.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff
open SimplyConnectedFour.Finger (plane pt fstSide sndSide fstLoop sndLoop corner_mem_sides
  offPlanes offBox corner_mem meridianFst meridianSnd mem_zpowers_fstLoop mem_zpowers_sndLoop)
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath circleClass)

noncomputable section

namespace DiscEmbedding

/-- The segment between two real numbers stays in an interval containing them. -/
theorem segment_mem_Icc {u v lo hi : ℝ} (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (s : unitInterval) : Path.segment u v s ∈ Icc lo hi :=
  (convex_Icc lo hi).segment_subset hu hv (Path.range_segment u v ▸ mem_range_self s)

/-- The segment between two points of a convex set stays in it. -/
theorem segment_mem {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {C : Set V} (hC : Convex ℝ C) {u v : V} (hu : u ∈ C)
    (hv : v ∈ C) (s : unitInterval) : Path.segment u v s ∈ C :=
  hC.segment_subset hu hv (Path.range_segment u v ▸ mem_range_self s)

/-- Between the planes lies beside both. -/
theorem modelSlab_subset : modelSlab ⊆ fstSide ∩ sndSide :=
  SimplyConnectedFour.Finger.convex_slab.2

/-- The path through a map along the segment between two points of a convex set. -/
def mapPath {M : Type*} [TopologicalSpace M] {S : Set M} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {C : Set V}
    (hC : Convex ℝ C) (f : V → M) (hf : ContinuousOn f C) (hS : MapsTo f C S) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) {A A' : S} (hA : (A : M) = f u) (hA' : (A' : M) = f v) :
    Path A A' where
  toFun s := ⟨f (Path.segment u v s), hS (segment_mem hC hu hv s)⟩
  continuous_toFun := (hf.comp_continuous (Path.segment u v).continuous
    (segment_mem hC hu hv)).subtype_mk _
  source' := Subtype.ext (by simp [hA])
  target' := Subtype.ext (by simp [hA'])

namespace PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D : PlumbedDiscs J M ι} {W T : Set M} {i j : ι} {x₁ x₂ : ℂ}

/-- Near a simple point there are simple points off a finite set. -/
theorem IsSimple.exists_notMem {x : ℂ} (hx : D.IsSimple i x) {δ : ℝ} (hδ : 0 < δ)
    (hT : T.Finite) : ∃ p ∈ ball x δ, D.IsSimple i p ∧ D.toFun i (p, 0) ∉ T := by
  have hU : {p | p ∈ ball x δ ∧ D.IsSimple i p} ∈ 𝓝 x :=
    inter_mem (ball_mem_nhds x hδ) hx.eventually
  have hfin : ({p | p ∈ ball x δ ∧ D.IsSimple i p} ∩
      (fun p => D.toFun i (p, 0)) ⁻¹' T).Finite := by
    refine Finite.of_finite_image (f := fun p => D.toFun i (p, 0))
      (hT.subset (image_subset_iff.2 inter_subset_right)) fun p hp q hq h => ?_
    exact ((hp.1.2.eq_of_toFun_eq (mem_closedBall_zero_iff.2 hq.1.2.1.le) h.symm).2).symm
  obtain ⟨p, hp, hpT⟩ := ((infinite_of_mem_nhds x hU).sdiff hfin).nonempty
  exact ⟨p, hp.1, hp.2, fun h => hpT ⟨hp, h⟩⟩

/-- The image of the complement of the planes in a chart of the model avoids the discs. -/
theorem IsChartMissing.mapsTo_offPlanes {e : ℂ × ℂ → M} (he : D.IsChartMissing W T e)
    (hs : ∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane) {A : Set (ℂ × ℂ)}
    (hA : A ⊆ offPlanes fun _ _ => 1) : MapsTo e A (W \ D.support) := fun z hz =>
  ⟨(he.range_subset (mem_range_self z)).1, fun h => ((hs z).1 h).elim (hA hz).1 fun h' =>
    (hA hz).2 h'.1 h'.2⟩

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [Finite ι]

set_option maxHeartbeats 800000 in
/-- **The finger chart of two meridian classes.** -/
theorem exists_fingerChart (hdim : Module.finrank ℝ EM = 4) (hW : IsOpen W)
    (hint : W ⊆ J.interior M) (hS : IsPathConnected (W \ D.support)) (hT : T.Finite)
    {y₀ : ↥(W \ D.support)} {a b : FundamentalGroup ↥(W \ D.support) y₀}
    (ha : D.IsMeridianClass W i x₁ a) (hxa : D.IsSimple i x₁)
    (hb : D.IsMeridianClass W j x₂ b) (hxb : D.IsSimple j x₂) :
    ∃ e : ℂ × ℂ → M, D.IsChartMissing W T e ∧
      (∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane) ∧
      ∃ f : C(offBox, ↥(W \ D.support)), (∀ z, (f z : M) = e z) ∧
        ∃ κ : Path y₀ (f ⟨_, corner_mem⟩),
          fundamentalGroupMulEquivOfPath κ a ∈ Subgroup.zpowers (FundamentalGroup.map f _
            (fromPath (Path.Homotopic.Quotient.mk meridianFst))) ∧
          fundamentalGroupMulEquivOfPath κ b ∈ Subgroup.zpowers (FundamentalGroup.map f _
            (fromPath (Path.Homotopic.Quotient.mk meridianSnd))) := by
  -- the two small charts
  obtain ⟨δ₁, hδ₁, hsheet₁⟩ := exists_sheetChart ha hxa hW hT.isClosed
  obtain ⟨δ₂, hδ₂, hsheet₂⟩ := exists_sheetChart hb hxb hW hT.isClosed
  obtain ⟨p, hp, -, hpT⟩ := hxa.exists_notMem hδ₁ hT
  obtain ⟨q, hq, -, hqT⟩ := hxb.exists_notMem hδ₂ (hT.insert (D.toFun i (p, 0)))
  obtain ⟨hqp, hqT⟩ : D.toFun j (q, 0) ≠ D.toFun i (p, 0) ∧ D.toFun j (q, 0) ∉ T := by
    simpa using hqT
  obtain ⟨N₁, N₂, hN₁, hN₂, hpN, hqN, hN⟩ := t2_separation hqp.symm
  obtain ⟨g₀, h₀, hr₀, -, hg₀, γA, hγA, hA⟩ := hsheet₁ p hp hpT N₁ (hN₁.mem_nhds hpN)
  obtain ⟨g₂, h₂, hr₂, -, hg₂, γB, hγB, hB⟩ := hsheet₂ q hq hqT N₂ (hN₂.mem_nhds hqN)
  let sw : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  set e₁ : ℂ × ℂ → M := g₂ ∘ sw
  have hr₁ : range e₁ = range g₂ := sw.surjective.range_comp g₂
  have h₁ : D.IsChartMissing W T e₁ :=
    ⟨fun z => IsLocalDiffeomorphAt.comp J M (sw.toDiffeomorph.isLocalDiffeomorph z)
      (h₂.isLocalDiffeomorph _), h₂.injective.comp sw.injective, hr₁ ▸ h₂.range_subset,
      hr₁ ▸ h₂.isSimple⟩
  have he₁ : ∀ z, e₁ z ∈ D.support ↔ z.2 = 0 := fun z => hg₂ _
  have hd : Disjoint (range g₀) (range e₁) := hr₁.symm ▸ hN.mono hr₀ hr₂
  obtain ⟨κa, hκa⟩ := hA
  obtain ⟨κb, hκb⟩ := hB
  have hγA1 : (γA 1 : M) = g₀ (1, 0) := by simp [hγA]
  have hγB1 : (γB 1 : M) = e₁ (0, 1) := by simp [hγB, e₁, sw]
  -- drag and straighten
  set c : Path (γA 1) (γB 1) := κa.symm.trans κb
  obtain ⟨g, hg, hgs, hgfix, htip, hdrag⟩ :=
    exists_draggedChart hdim hW hint hS hT h₀ hg₀ h₁ he₁ hd hγA1 hγB1 c
  have hfar : ∀ z, z ∈ closedBall (0 : ℂ × ℂ) (1 / 2) ∨ z.1 = 0 → g z ∉ range e₁ := fun z hz h =>
    disjoint_left.1 hd (mem_range_self z) (hgfix z hz ▸ h)
  obtain ⟨u₀, e, ax, he, hes, he0, he10, haxc, hax, haxg, hjoin⟩ :=
    exists_endChart hg hgs h₁ he₁ htip hfar
  have heo := he.isOpenEmbedding
  -- radii
  have hVA : g₀ ⁻¹' (e '' {z : ℂ × ℂ | z.1.re < 1}) ∈ 𝓝 (0 : ℂ × ℂ) :=
    ((heo.isOpenMap _ (isOpen_lt (Complex.continuous_re.comp continuous_fst)
      continuous_const)).preimage h₀.isOpenEmbedding.continuous).mem_nhds
      ⟨0, by simp, by rw [he0, hgfix 0 (Or.inr rfl)]⟩
  have hVB : (fun z => e₁ (tilt u₀ z)) ⁻¹' (e '' {z : ℂ × ℂ | 0 < z.1.re}) ∈ 𝓝 (0 : ℂ × ℂ) :=
    ((heo.isOpenMap _ (isOpen_lt continuous_const
      (Complex.continuous_re.comp continuous_fst))).preimage
        (h₁.isOpenEmbedding.continuous.comp (contDiff_tilt u₀).continuous)).mem_nhds
      ⟨(1, 0), by simp, he10⟩
  obtain ⟨ρA, hρA, hballA⟩ := Metric.mem_nhds_iff.1 hVA
  obtain ⟨ρB, hρB, hballB⟩ := Metric.mem_nhds_iff.1 hVB
  obtain ⟨t₁, q₁, ht₁, ht₁', hq₁, hq₁re, hq₁ax, hjoin⟩ := hjoin ρB hρB
  set r : ℝ := min ρA (1 / 4) / 2
  set r' : ℝ := min ρB 1 / 2
  have hr : 0 < r := half_pos (lt_min hρA (by norm_num))
  have hrA : r < ρA := lt_of_lt_of_le (half_lt_self (lt_min hρA (by norm_num))) (min_le_left _ _)
  have hr4 : r ≤ 1 / 4 := (half_le_self (le_min hρA.le (by norm_num))).trans (min_le_right _ _)
  have hr' : 0 < r' := half_pos (lt_min hρB one_pos)
  have hrB : r' < ρB := lt_of_lt_of_le (half_lt_self (lt_min hρB one_pos)) (min_le_left _ _)
  have hr'1 : r' ≤ 1 := (half_le_self (le_min hρB.le one_pos.le)).trans (min_le_right _ _)
  -- the loop of the first class shrunk
  have hk : ∀ (k : ℝ) (s : unitInterval), 0 < k →
      0 < 1 - (s : ℝ) + s * k := fun k s hk0 => by
    rcases eq_or_lt_of_le s.2.1 with h | h
    · simp [← h]
    · linarith [mul_pos h hk0, s.2.2]
  set LA : unitInterval × Circle → ℂ × ℂ := fun sz =>
    (((1 - (sz.1 : ℝ) + sz.1 * r : ℝ) : ℂ) * sz.2, 0) with hLAdef
  have hLA : ∀ sz, g₀ (LA sz) ∈ W \ D.support := fun sz =>
    ⟨(h₀.range_subset (mem_range_self _)).1, fun h => mul_ne_zero
      (by exact_mod_cast (hk r sz.1 hr).ne') (Circle.coe_ne_zero _) ((hg₀ _).1 h)⟩
  have hLAc : Continuous LA :=
    ((Complex.continuous_ofReal.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).mul
          (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const
  let γA' : C(Circle, ↥(W \ D.support)) :=
    ⟨fun z => ⟨g₀ (LA (1, z)), hLA _⟩, (h₀.isOpenEmbedding.continuous.comp
      (hLAc.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let FA : γA.Homotopy γA' :=
    { toFun := fun sz => ⟨g₀ (LA sz), hLA sz⟩
      continuous_toFun := (h₀.isOpenEmbedding.continuous.comp hLAc).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [hγA, LA])
      map_one_left := fun z => rfl }
  have hA0 : IsCarried (e '' fstSide) (κa.trans (FA.evalAt 1)) a := by
    refine isCarried_of_homotopy hκa FA fun z => ?_
    have hn : ‖LA (1, z)‖ < ρA := by
      simp [LA, Prod.norm_def, abs_of_pos hr, hρA, hrA, Circle.norm_coe]
    obtain ⟨w, hw, hwe⟩ := hballA (mem_ball_zero_iff.2 hn)
    refine ⟨w, ⟨fun h0 => (hLA (1, z)).2 ?_, hw⟩, hwe⟩
    rw [← hwe]
    exact (hes w).2 (Or.inl h0)
  -- the loop of the second class shrunk, towards the tilted centre
  set LB : unitInterval × Circle → ℂ × ℂ := fun sz =>
    (((sz.1 : ℝ) * (1 - r' * (sz.2 : ℂ).re)) • u₀,
      ((1 - (sz.1 : ℝ) + sz.1 * r' : ℝ) : ℂ) * sz.2) with hLBdef
  have hLB : ∀ sz, e₁ (LB sz) ∈ W \ D.support := fun sz =>
    ⟨(h₁.range_subset (mem_range_self _)).1, fun h => mul_ne_zero
      (by exact_mod_cast (hk r' sz.1 hr').ne') (Circle.coe_ne_zero _) ((he₁ _).1 h)⟩
  have hLBc : Continuous LB :=
    (((continuous_subtype_val.comp continuous_fst).mul (continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))))).smul
        continuous_const).prodMk ((Complex.continuous_ofReal.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).mul
          (continuous_subtype_val.comp continuous_snd))
  let γB' : C(Circle, ↥(W \ D.support)) :=
    ⟨fun z => ⟨e₁ (LB (1, z)), hLB _⟩, (h₁.isOpenEmbedding.continuous.comp
      (hLBc.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let FB : γB.Homotopy γB' :=
    { toFun := fun sz => ⟨e₁ (LB sz), hLB sz⟩
      continuous_toFun := (h₁.isOpenEmbedding.continuous.comp hLBc).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [hγB, LB, e₁, sw])
      map_one_left := fun z => rfl }
  have hLB1 : ∀ z : Circle, LB (1, z) = tilt u₀ (0, (r' : ℂ) * z) := fun z => by
    simp [LB, tilt]
  have hsideB : ∀ z : ℂ × ℂ, ‖z‖ < ρB → z.2 ≠ 0 → e₁ (tilt u₀ z) ∈ e '' sndSide := fun z hz h2 => by
    obtain ⟨w, hw, hwe⟩ := hballB (mem_ball_zero_iff.2 hz)
    refine ⟨w, ⟨hw, fun hp => h2 ((he₁ (tilt u₀ z)).1 ?_)⟩, hwe⟩
    rw [show e₁ (tilt u₀ z) = e w from hwe.symm]
    exact (hes w).2 (Or.inr hp)
  have hB0 : IsCarried (e '' sndSide) (κb.trans (FB.evalAt 1)) b := by
    refine isCarried_of_homotopy hκb FB fun z => ?_
    show e₁ (LB (1, z)) ∈ e '' sndSide
    rw [hLB1]
    exact hsideB _ (by simp [Prod.norm_def, abs_of_pos hr', hρB, hrB, Circle.norm_coe])
      (mul_ne_zero (by exact_mod_cast hr'.ne') (Circle.coe_ne_zero _))
  -- the paths to the common point
  have hsl : MapsTo e modelSlab (W \ D.support) := he.mapsTo_offPlanes hes fun z hz =>
    ⟨(modelSlab_subset hz).1.1, fun _ => hz.2.ne⟩
  have haxS : MapsTo ax (Ioo 0 1) (W \ D.support) := fun t ht => by
    obtain ⟨z, hz, hze⟩ := hax ht
    exact hze ▸ hsl hz
  let Q : ↥(W \ D.support) := ⟨ax t₁, haxS ⟨by linarith, ht₁'⟩⟩
  have hP : (γA' 1 : M) = g (axisPoint r) := by
    rw [hgfix (axisPoint r) (Or.inl (by
      rw [mem_closedBall_zero_iff, axisPoint, Prod.norm_def, Complex.norm_real, norm_zero,
        Real.norm_eq_abs, abs_of_pos hr, max_eq_left hr.le]
      linarith))]
    simp [γA', LA, axisPoint]
  have hIsub : Icc r t₁ ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo hr ht₁'
  let α : Path (γA' 1) Q := mapPath (convex_Icc r t₁) ax (haxc.mono hIsub) (haxS.mono_left hIsub)
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    (hP.trans (haxg r ⟨hr, hr4⟩).symm) rfl
  have hgseg : MapsTo (fun t => g (axisPoint t)) (Icc r 1) (W \ D.support) := fun t ht =>
    ⟨(hg.range_subset (mem_range_self _)).1,
      fun h => (hr.trans_le ht.1).ne' (by simpa [axisPoint] using (hgs _).1 h)⟩
  let σ : Path (γA' 1) (γB 1) := mapPath (convex_Icc r 1) (fun t => g (axisPoint t))
    (hg.isOpenEmbedding.continuous.comp continuous_axisPoint).continuousOn
    hgseg
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) hP
    (by rw [hγB1, ← htip]; simp [axisPoint])
  set H : Set (ℂ × ℂ) := {z | 0 < z.2.re}
  have hHc : Convex ℝ H := (convex_halfSpace_re_gt 0).linear_preimage (LinearMap.snd ℝ ℂ ℂ)
  have hH0 : ∀ z ∈ H, z.2 ≠ 0 := fun z (hz : 0 < z.2.re) h => by simp [h] at hz
  have hHS : MapsTo (fun z => e₁ (tilt u₀ z)) H (W \ D.support) := fun z hz =>
    ⟨(h₁.range_subset (mem_range_self _)).1, fun h => hH0 z hz ((he₁ (tilt u₀ z)).1 h)⟩
  have htc : Continuous fun z => e₁ (tilt u₀ z) :=
    h₁.isOpenEmbedding.continuous.comp (contDiff_tilt u₀).continuous
  let k : Path Q (γB 1) := mapPath hHc _ htc.continuousOn hHS (u := q₁) (v := ((0 : ℂ), (1 : ℂ)))
    hq₁re (by simp [H]) hq₁ax.symm (by simp [hγB1, tilt])
  have hjoined : σ.Homotopic (α.trans k) :=
    hjoin r hr hr4 (γA' 1) Q (γB 1) σ α k (Path.segment r 1) (Path.segment r t₁)
      (Path.segment q₁ ((0 : ℂ), (1 : ℂ)))
      (segment_mem_Icc (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)))
      (segment_mem_Icc (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)))
      (segment_mem hHc hq₁re (by simp [H])) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hdragged : ((FA.evalAt 1).trans σ).Homotopic c :=
    hdrag r hr (by linarith) (γA' 1) (FA.evalAt 1) σ (Path.segment 1 r) (Path.segment r 1)
      (segment_mem_Icc (right_mem_Icc.2 (by linarith)) (left_mem_Icc.2 (by linarith)))
      (segment_mem_Icc (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)))
      (fun s => show g₀ (LA (s, 1)) = _ by
        simp [LA, AffineMap.lineMap_apply_ring]) (fun _ => rfl)
  set κ₁ : Path y₀ Q := (κa.trans (FA.evalAt 1)).trans α
  have hslab : ∀ t ∈ Ioo (0 : ℝ) 1, ax t ∈ e '' fstSide ∧ ax t ∈ e '' sndSide := fun t ht => by
    obtain ⟨z, hz, hze⟩ := hax ht
    exact ⟨⟨z, (modelSlab_subset hz).1, hze⟩, ⟨z, (modelSlab_subset hz).2, hze⟩⟩
  have hA1 : IsCarried (e '' fstSide) κ₁ a :=
    hA0.trans α fun s => (hslab _ (hIsub (segment_mem_Icc (left_mem_Icc.2 (by linarith))
      (right_mem_Icc.2 (by linarith)) s))).1
  set L₀ : ℂ × ℂ := ((0 : ℂ), (r' : ℂ))
  set HB : Set (ℂ × ℂ) := H ∩ ball 0 ρB
  have hHB : Convex ℝ HB := hHc.inter (convex_ball _ _)
  have hL₀ : L₀ ∈ HB := ⟨by simpa [H, L₀] using hr', by
    simp [L₀, Prod.norm_def, abs_of_pos hr', hρB, hrB]⟩
  let h : Path (γB' 1) Q := mapPath hHB _ htc.continuousOn (hHS.mono_left inter_subset_left)
    hL₀ ⟨hq₁re, mem_ball_zero_iff.2 hq₁⟩ (show e₁ (LB (1, 1)) = _ by simp [hLB1, L₀])
    hq₁ax.symm
  have hB1 : IsCarried (e '' sndSide) ((κb.trans (FB.evalAt 1)).trans h) b :=
    hB0.trans h fun s =>
      have hm := segment_mem hHB hL₀ ⟨hq₁re, mem_ball_zero_iff.2 hq₁⟩ s
      hsideB _ (mem_ball_zero_iff.1 hm.2) (hH0 _ hm.1)
  have hback : ((FB.evalAt 1).trans h).Homotopic k.symm := by
    let trB : Path ((0 : ℂ), (1 : ℂ)) L₀ :=
      { toFun := fun s => tilt (-u₀) (LB (s, 1))
        continuous_toFun := (contDiff_tilt (-u₀)).continuous.comp
          (hLBc.comp (continuous_id.prodMk continuous_const))
        source' := by simp [LB, tilt]
        target' := by
          rw [hLB1, tilt_neg]
          simp [L₀] }
    have htrB : ∀ u, 0 < (trB u).2.re := fun u => by
      show 0 < ((((1 - (u : ℝ) + u * r' : ℝ)) : ℂ) * ((1 : Circle) : ℂ)).re
      simpa using hk r' u hr'
    refine homotopic_of_lift hHc _ htc.continuousOn hHS
      (trB.trans (Path.segment L₀ q₁)) (Path.segment q₁ ((0 : ℂ), (1 : ℂ))).symm (fun s => ?_)
      (fun s => segment_mem hHc hq₁re (by simp [H]) _) _ _
      (fun s => lift_trans (f := fun z => e₁ (tilt u₀ z)) (fun s => ?_) (fun _ => rfl) s)
      (fun s => rfl)
    · simp only [Path.trans_apply]
      split_ifs
      · exact htrB _
      · exact segment_mem hHc hL₀.1 hq₁re _
    · show e₁ (LB (s, 1)) = e₁ (tilt u₀ (tilt (-u₀) (LB (s, 1))))
      congr 1
      simpa using (tilt_neg (-u₀) (LB (s, 1))).symm
  have hκ : κ₁.Homotopic ((κb.trans (FB.evalAt 1)).trans h) := by
    have e1 := Path.Homotopic.Quotient.eq.2 hdragged
    have e2 := Path.Homotopic.Quotient.eq.2 hjoined
    have e3 := Path.Homotopic.Quotient.eq.2 hback
    refine Path.Homotopic.Quotient.eq.1 ?_
    simp only [κ₁, c, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc] at e1 e2 e3 ⊢
    rw [e2] at e1
    have e4 : Path.Homotopic.Quotient.mk κb = (Path.Homotopic.Quotient.mk κa).trans
        ((Path.Homotopic.Quotient.mk (FA.evalAt 1)).trans
          ((Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk k))) := by
      rw [e1, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    rw [e3, e4]
    simp [Path.Homotopic.Quotient.trans_assoc]
  have hB2 : IsCarried (e '' sndSide) κ₁ b :=
    hB1.congr (by rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hκ])
  -- to the corner
  let f : C(offBox, ↥(W \ D.support)) :=
    ⟨fun z => ⟨e z, he.mapsTo_offPlanes hes (fun _ h => h.1) z.2⟩,
      (heo.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨z₁, hz₁, hz₁e⟩ := hax (show t₁ ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, ht₁'⟩)
  have hcorner : pt (1 / 2) 0 1 5 ∈ modelSlab := by norm_num [modelSlab, pt]
  let toCorner : Path Q (f ⟨_, corner_mem⟩) :=
    mapPath SimplyConnectedFour.Finger.convex_slab.1 e heo.continuous.continuousOn hsl hz₁ hcorner
      hz₁e.symm rfl
  have htoCorner : ∀ s, (toCorner s : M) ∈ e '' fstSide ∧ (toCorner s : M) ∈ e '' sndSide :=
    fun s => by
      have hm := modelSlab_subset
        (segment_mem SimplyConnectedFour.Finger.convex_slab.1 hz₁ hcorner s)
      exact ⟨⟨_, hm.1, rfl⟩, ⟨_, hm.2, rfl⟩⟩
  have hfst : fstSide ⊆ offPlanes fun _ _ => 1 := fun z hz => ⟨hz.1, fun _ => hz.2.ne⟩
  have hsnd : sndSide ⊆ offPlanes fun _ _ => 1 := fun z hz =>
    ⟨fun h0 => hz.1.ne' (by simp [h0]), fun h1 h2 => hz.2 ⟨h1, h2⟩⟩
  let fA : C(fstSide, ↥(W \ D.support)) :=
    ⟨fun z => ⟨e z, he.mapsTo_offPlanes hes hfst z.2⟩,
      (heo.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let fB : C(sndSide, ↥(W \ D.support)) :=
    ⟨fun z => ⟨e z, he.mapsTo_offPlanes hes hsnd z.2⟩,
      (heo.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨e, he, hes, f, fun z => rfl, κ₁.trans toCorner, ?_, ?_⟩
  · have key := IsCarried.mem_zpowers mem_zpowers_fstLoop heo.isEmbedding fA (fun z => rfl)
      (hA1.trans toCorner fun s => (htoCorner s).1)
    exact key
  · have key := IsCarried.mem_zpowers mem_zpowers_sndLoop heo.isEmbedding fB (fun z => rfl)
      (hB2.trans toCorner fun s => (htoCorner s).2)
    exact key

end PlumbedDiscs

end DiscEmbedding
