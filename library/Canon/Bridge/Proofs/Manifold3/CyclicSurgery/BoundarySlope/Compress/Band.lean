/-
The band and the caps of a compression, with their radial paths.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressWeight
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product

/-!
# The band and the caps of a compression

A compression replaces the band round the rim by two caps.  A point of the band off the rim is
joined to the centre of the cap on its side by the image of a radial path, continuously in the
point, and to its image by a path in the chart.

## Main definitions

* `CyclicSurgery.Compress.chartPath`: the class of the paths in the chart between two points.
* `CyclicSurgery.Compress.sideSet`: the two halves of the band.
* `CyclicSurgery.Compress.radial`: the radial paths in the caps.
* `CyclicSurgery.Compress.slide`: the path from a point to its image.

## Main results

* `CyclicSurgery.Compress.map_radialPath`, `CyclicSurgery.Compress.map_trans_slidePath`
-/

open Set Metric Topology Function Canon
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk mk_trans mk_map)

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The two ways round a square agree. -/
theorem square {X : Type*} [TopologicalSpace X] (K : C(X × I, M)) {a b : X} (γ : Path a b)
    {p p' q q' : M} (g₀ : Path p p') (hg₀ : ∀ t, g₀ t = K (γ t, 0))
    (g₁ : Path q q') (hg₁ : ∀ t, g₁ t = K (γ t, 1))
    (ca : Path p q) (hca : ∀ s, ca s = K (a, s)) (cb : Path p' q') (hcb : ∀ s, cb s = K (b, s)) :
    (mk g₀).trans (mk cb) = (mk ca).trans (mk g₁) := by
  obtain rfl : p = K (a, 0) := by rw [← ca.source, hca]
  obtain rfl : q = K (a, 1) := by rw [← ca.target, hca]
  obtain rfl : p' = K (b, 0) := by rw [← cb.source, hcb]
  obtain rfl : q' = K (b, 1) := by rw [← cb.target, hcb]
  let seg : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have key : mk ((γ.prod (Path.refl (0 : I))).trans ((Path.refl b).prod seg)) =
      mk (((Path.refl a).prod seg).trans (γ.prod (Path.refl (1 : I)))) := by
    rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
    exact Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopic.prodHomotopy
      ((Path.Homotopy.transRefl γ).trans (Path.Homotopy.reflTrans γ).symm)
      (SimplyConnectedSpace.paths_homotopic _ _).some⟩
  have h := congrArg (fun q => Path.Homotopic.Quotient.map q K) key
  rw [← mk_map, ← mk_map, Path.map_trans, Path.map_trans, mk_trans, mk_trans] at h
  rw [show g₀ = (γ.prod (Path.refl (0 : I))).map K.continuous from Path.ext (funext hg₀),
    show g₁ = (γ.prod (Path.refl (1 : I))).map K.continuous from Path.ext (funext hg₁),
    show ca = ((Path.refl a).prod seg).map K.continuous from Path.ext (funext hca),
    show cb = ((Path.refl b).prod seg).map K.continuous from Path.ext (funext hcb)]
  exact h

variable (he : IsCompressionChart S e)
include he

/-- The chart is simply connected. -/
theorem simplyConnected_target : SimplyConnectedSpace e.target := by
  have hc : ContractibleSpace e.source := by
    rw [he.source_eq]
    exact ((convex_ball _ _).prod (convex_Ioo _ _)).contractibleSpace
      ⟨(0, 0), mem_ball_self two_pos, by norm_num⟩
  have : ContractibleSpace e.target :=
    e.toHomeomorphSourceTarget.contractibleSpace_iff.1 hc
  infer_instance

/-- The class of the paths in the chart between two of its points. -/
def chartPath {a b : M} (ha : a ∈ e.target) (hb : b ∈ e.target) : Quotient a b :=
  haveI := simplyConnected_target he
  mk ((PathConnectedSpace.somePath (⟨a, ha⟩ : e.target) ⟨b, hb⟩).map continuous_subtype_val)

/-- Every path in the chart is of that class. -/
theorem mk_eq_chartPath {a b : M} (γ : Path a b) (hγ : ∀ t, γ t ∈ e.target) :
    mk γ = chartPath he (γ.source ▸ hγ 0) (γ.target ▸ hγ 1) := by
  have := simplyConnected_target he
  let γ' : Path (⟨a, γ.source ▸ hγ 0⟩ : e.target) ⟨b, γ.target ▸ hγ 1⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have e1 : γ = γ'.map continuous_subtype_val := Path.ext rfl
  conv_lhs => rw [e1]
  exact Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic γ' _).map ⟨_, continuous_subtype_val⟩)

/-- The classes in the chart compose. -/
theorem chartPath_trans {a b c : M} (ha : a ∈ e.target) (hb : b ∈ e.target) (hc : c ∈ e.target) :
    (chartPath he ha hb).trans (chartPath he hb hc) = chartPath he ha hc := by
  have := simplyConnected_target he
  rw [chartPath, chartPath, chartPath, ← mk_trans, ← Path.map_trans]
  exact Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, continuous_subtype_val⟩)

omit he

variable (S e) in
/-- The surface off the rim. -/
abbrev restSet : Set S := {x | (x : M) ∉ compressionRim e}

variable (e) in
/-- The height in the chart. -/
def height (x : M) : ℝ := (e.symm x).2

variable (S e) in
/-- One half of the band: the points of the chart above or below the rim. -/
abbrev sideSet (b : Bool) : Set S :=
  {x | (x : M) ∈ e.target ∧ if b then 0 < height e x else height e x < 0}

/-- The height of a centre. -/
def sideHeight (b : Bool) : ℝ := if b then centreHeight else -centreHeight

theorem abs_sideHeight (b : Bool) : |sideHeight b| = centreHeight := by
  cases b <;> simp [sideHeight, abs_of_pos centreHeight.pos]

include he

/-- The rim is where the band has height zero. -/
theorem height_eq_zero_iff {x : S} (hx : (x : M) ∈ e.target) :
    height e x = 0 ↔ (x : M) ∈ compressionRim e := by
  refine ⟨fun h => by_contra fun hr => (he.band_coordinates x.2 hx).2.2 hr h, ?_⟩
  rintro ⟨p, ⟨hp1, hp2⟩, hp⟩
  have hs : p ∈ e.source := he.mem_source (by rw [mem_sphere_zero_iff_norm.1 hp1]; norm_num)
    (by simp [mem_singleton_iff.1 hp2])
  rw [height, ← hp, e.left_inv hs]
  exact hp2

/-- A point of a half is off the rim. -/
theorem sideSet_subset_restSet (b : Bool) {x : S} (hmem : x ∈ sideSet S e b) :
    x ∈ restSet S e := fun hr => by
  obtain ⟨hx, h⟩ := hmem
  rw [← height_eq_zero_iff he hx] at hr
  cases b <;> simp [hr] at h

/-- A point of the band off the rim is in one half. -/
theorem exists_mem_sideSet {x : S} (hx : (x : M) ∈ e.target) (hr : x ∈ restSet S e) :
    ∃ b, x ∈ sideSet S e b := by
  have hne : height e x ≠ 0 := fun h0 => hr ((height_eq_zero_iff he hx).1 h0)
  rcases hne.lt_or_gt with h | h
  · exact ⟨false, hx, by simpa using h⟩
  · exact ⟨true, hx, by simpa using h⟩

/-- A path in the band off the rim stays in one half. -/
theorem exists_forall_mem_sideSet {x y : S} (γ : Path x y) (hγ : ∀ t, (γ t : M) ∈ e.target)
    (hr : ∀ t, γ t ∈ restSet S e) : ∃ b, ∀ t, γ t ∈ sideSet S e b := by
  obtain ⟨b, hb⟩ := exists_mem_sideSet he (hγ 0) (hr 0)
  refine ⟨b, fun t => ?_⟩
  obtain ⟨c, hc⟩ := exists_mem_sideSet he (hγ t) (hr t)
  by_contra hcon
  have hcont : Continuous fun s => height e (γ s : M) :=
    continuous_snd.comp (e.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp γ.continuous) hγ)
  obtain ⟨s, hs⟩ : ∃ s, height e (γ s : M) = 0 := by
    cases b <;> cases c
    · exact absurd hc hcon
    · have h0 : height e (γ 0 : M) < 0 := by simpa using hb.2
      have h1 : 0 < height e (γ t : M) := by simpa using hc.2
      exact intermediate_value_univ 0 t hcont ⟨h0.le, h1.le⟩
    · have h0 : 0 < height e (γ 0 : M) := by simpa using hb.2
      have h1 : height e (γ t : M) < 0 := by simpa using hc.2
      exact intermediate_value_univ t 0 hcont ⟨h1.le, h0.le⟩
    · exact absurd hc hcon
  exact hr s ((height_eq_zero_iff he (hγ s)).1 hs)

omit [ChartedSpace (EuclideanHalfSpace 3) M] he in
/-- The point on a radial path in the model. -/
def radialModel (b : Bool) (p : EuclideanSpace ℝ (Fin 2) × ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  let T := (1 - s) * sideHeight b + s * compressionShift centreHeight p.2
  (√(compressionProfile T) • p.1, T)

/-- The radial path stays on the cap. -/
theorem radialModel_mem {b : Bool} {x : S} (hx : x ∈ sideSet S e b) (s : I) :
    radialModel b (e.symm x) s ∈ e.source ∧
      ‖(radialModel b (e.symm x) s).1‖ ^ 2 =
        compressionProfile (radialModel b (e.symm x) s).2 := by
  obtain ⟨h1, ht1, -⟩ := he.band_coordinates x.2 hx.1
  set t := (e.symm (x : M)).2
  set T := (1 - (s : ℝ)) * sideHeight b + s * compressionShift centreHeight t with hT
  have := centreHeight.pos
  have := centreHeight.lt
  have hs0 := s.2.1
  have hs1 := s.2.2
  have hT' : centreHeight ≤ |T| ∧ |T| < 1 := by
    cases b
    · have ht : t < 0 := by simpa [height] using hx.2
      have hm := compressionShift_mem (neg_pos.2 ht) (by linarith [abs_of_neg ht])
      rw [compressionShift.apply_neg] at hm
      simp only [sideHeight, Bool.false_eq_true, if_false] at hT
      have h2 : T ≤ -centreHeight ∧ -1 < T := by
        rw [hT]
        constructor <;> nlinarith [hm.1, hm.2]
      rw [abs_of_neg (by linarith [h2.1])]
      constructor <;> linarith [h2.1, h2.2]
    · have ht : 0 < t := by simpa [height] using hx.2
      have hm := compressionShift_mem ht (by linarith [abs_of_pos ht])
      simp only [sideHeight, if_true] at hT
      have h2 : centreHeight ≤ T ∧ T < 1 := by
        rw [hT]
        constructor <;> nlinarith [hm.1, hm.2]
      rw [abs_of_pos (by linarith [h2.1])]
      exact h2
  have hnn : 0 ≤ compressionProfile T := by
    rcases hT'.1.eq_or_lt with h | h
    · rw [← compressionProfile.apply_abs, ← h, centreHeight.compressionProfile_eq]
    · exact (centreHeight.compressionProfile_pos_iff.2 h).le
  have hn : ‖(√(compressionProfile T) • (e.symm (x : M)).1)‖ = √(compressionProfile T) := by
    rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨he.mem_source ?_ hT'.2, ?_⟩
  · show ‖(√(compressionProfile T) • (e.symm (x : M)).1)‖ < 2
    rw [hn]
    exact (Real.sqrt_le_one.2 (compressionProfile.le_one _)).trans_lt one_lt_two
  · show ‖(√(compressionProfile T) • (e.symm (x : M)).1)‖ ^ 2 = compressionProfile T
    rw [hn, Real.sq_sqrt hnn]

/-- The centre on a side, on the compressed surface. -/
def centre (b : Bool) : compressed S e :=
  ⟨e (0, sideHeight b), (IsCompressionChart.mem_compressed_iff
    (he.centre_mem_source (abs_sideHeight b))).2 (by
      rw [← compressionProfile.apply_abs, abs_sideHeight, centreHeight.compressionProfile_eq]
      simp)⟩

theorem centre_mem_target (b : Bool) : (centre he b : M) ∈ e.target :=
  e.map_source (he.centre_mem_source (abs_sideHeight b))

theorem centre_mem_centres (b : Bool) : (centre he b : M) ∈ compressionCentres e := by
  cases b <;> simp [centre, sideHeight, compressionCentres]

/-- The centres are the only points of the compressed surface that are not reached. -/
theorem mem_centres_iff (y : compressed S e) :
    (y : M) ∈ compressionCentres e ↔ ∃ b, y = centre he b := by
  refine ⟨fun h => ?_, fun ⟨b, hb⟩ => hb ▸ centre_mem_centres he b⟩
  rcases h with h | h
  · exact ⟨true, Subtype.ext h⟩
  · exact ⟨false, Subtype.ext (mem_singleton_iff.1 h)⟩

variable [T2Space M]

/-- The map of the surface off the rim to the compressed surface. -/
def toComp : C(restSet S e, compressed S e) :=
  ⟨fun x => ⟨toCompressed e x, (he.mapsTo_toCompressed ⟨x.1.2, x.2⟩).1⟩,
    (he.continuousOn_toCompressed.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val)
      fun x => ⟨x.1.2, x.2⟩).subtype_mk _⟩

omit [T2Space M] in
/-- The radial model is continuous on a half. -/
theorem continuous_radialModel (b : Bool) :
    Continuous fun q : sideSet S e b × I => radialModel b (e.symm (q.1 : M)) q.2 := by
  have hp : Continuous fun q : sideSet S e b × I => e.symm (q.1 : M) :=
    e.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst)
      fun q => q.1.2.1
  have hs : Continuous fun q : sideSet S e b × I =>
      compressionShift centreHeight (e.symm (q.1 : M)).2 := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have hne : (e.symm (q.1 : M)).2 ≠ 0 := fun h0 =>
      sideSet_subset_restSet he b q.1.2 ((height_eq_zero_iff he q.1.2.1).1 h0)
    exact ContinuousAt.comp (g := compressionShift centreHeight)
      (f := fun q : sideSet S e b × I => (e.symm (q.1 : M)).2)
      (compressionShift.continuousAt _ hne) (continuous_snd.comp hp).continuousAt
  have hT : Continuous fun q : sideSet S e b × I => (1 - (q.2 : ℝ)) * sideHeight b +
      q.2 * compressionShift centreHeight (e.symm (q.1 : M)).2 :=
    .add (by fun_prop) (.mul (by fun_prop) hs)
  exact ((Real.continuous_sqrt.comp (compressionProfile.contDiff.continuous.comp hT)).smul
    (continuous_fst.comp hp)).prodMk hT

/-- The radial paths of a half, continuous in the point. -/
def radial (b : Bool) : C(sideSet S e b × I, compressed S e) :=
  ⟨fun q => ⟨e (radialModel b (e.symm (q.1 : M)) q.2),
      (IsCompressionChart.mem_compressed_iff (radialModel_mem he q.1.2 q.2).1).2
        (radialModel_mem he q.1.2 q.2).2⟩,
    (e.continuousOn.comp_continuous (continuous_radialModel he b)
      fun q => (radialModel_mem he q.1.2 q.2).1).subtype_mk _⟩

omit [T2Space M] in
/-- The radial path starts at the centre. -/
theorem radial_zero (b : Bool) (x : sideSet S e b) : radial he b (x, 0) = centre he b := by
  refine Subtype.ext (congrArg e ?_)
  simp [radialModel, ← compressionProfile.apply_abs (sideHeight b), abs_sideHeight,
    centreHeight.compressionProfile_eq]

/-- The radial path ends at the image. -/
theorem radial_one (b : Bool) (x : sideSet S e b) :
    radial he b (x, 1) = toComp he ⟨x, sideSet_subset_restSet he b x.2⟩ := by
  refine Subtype.ext ?_
  show e (radialModel b (e.symm (x : M)) ((1 : I) : ℝ)) = toCompressed e (x : M)
  rw [toCompressed, if_pos x.2.1]
  simp [radialModel, bandToDisc]

/-- The class of the radial path. -/
def radialPath (b : Bool) (x : sideSet S e b) :
    Quotient (centre he b) (toComp he ⟨x, sideSet_subset_restSet he b x.2⟩) :=
  mk
    { toFun := fun s => radial he b (x, s)
      source' := radial_zero he b x
      target' := radial_one he b x }

/-- Moving along a half and along the radial paths. -/
theorem radialPath_trans_map {b : Bool} {x y : sideSet S e b} (γ : Path x y) :
    (radialPath he b x).trans
        ((mk (γ.map (continuous_inclusion fun _ => sideSet_subset_restSet he b))).map (toComp he)) =
      radialPath he b y := by
  let c : ∀ z : sideSet S e b,
      Path (centre he b) (toComp he ⟨z, sideSet_subset_restSet he b z.2⟩) := fun z =>
    { toFun := fun s => radial he b (z, s)
      source' := radial_zero he b z
      target' := radial_one he b z }
  rw [← mk_map]
  refine (square (radial he b) γ (Path.refl (centre he b)) (fun t => (radial_zero he b _).symm)
    ((γ.map (continuous_inclusion fun _ => sideSet_subset_restSet he b)).map (toComp he).continuous)
    (fun t => (radial_one he b _).symm) (c x) (fun _ => rfl) (c y) (fun _ => rfl)).symm.trans ?_
  rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  rfl

open Classical in
/-- The point on the way of a point to its image. -/
def slidePoint (q : restSet S e × I) : M :=
  if (q.1 : M) ∈ e.target then
    e ((1 - (q.2 : ℝ)) • e.symm (q.1 : M) + (q.2 : ℝ) • bandToDisc (e.symm (q.1 : M)))
  else q.1

omit [T2Space M] in
/-- The points between a point of the band and its image are in the chart. -/
theorem slideModel_mem {x : restSet S e} (hx : (x : M) ∈ e.target) (s : I) :
    (1 - (s : ℝ)) • e.symm (x : M) + (s : ℝ) • bandToDisc (e.symm (x : M)) ∈ e.source := by
  obtain ⟨h1, ht1, h0⟩ := he.band_coordinates x.1.2 hx
  obtain ⟨-, -, hle, hlt⟩ := bandToDisc_mem h1 (h0 x.2) ht1
  have hc : Convex ℝ e.source := by
    rw [he.source_eq]
    exact (convex_ball _ _).prod (convex_Ioo _ _)
  exact hc (e.map_target hx) (he.mem_source (hle.trans_lt one_lt_two) hlt)
    (by linarith [s.2.2]) s.2.1 (by ring)

/-- The way to the image is continuous. -/
theorem continuous_slidePoint : Continuous (slidePoint (S := S) (e := e)) := by
  have hval : Continuous fun q : restSet S e × I => ((q.1 : S) : M) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : (q.1 : M) ∈ e.target
  · have h0 := (he.band_coordinates q.1.1.2 hq).2.2 q.1.2
    have hp : ContinuousAt (fun q : restSet S e × I => e.symm (q.1 : M)) q :=
      ContinuousAt.comp (g := e.symm) (f := fun q : restSet S e × I => ((q.1 : S) : M))
        (e.continuousAt_symm hq) hval.continuousAt
    have hb : ContinuousAt (fun q : restSet S e × I => bandToDisc (e.symm (q.1 : M))) q :=
      ContinuousAt.comp (g := bandToDisc (E := EuclideanSpace ℝ (Fin 2)))
        (f := fun q : restSet S e × I => e.symm (q.1 : M)) (continuousAt_bandToDisc h0) hp
    have hs1 : Continuous fun q : restSet S e × I => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hs0 : Continuous fun q : restSet S e × I => 1 - (q.2 : ℝ) := continuous_const.sub hs1
    have hin : ContinuousAt (fun q : restSet S e × I => (1 - (q.2 : ℝ)) • e.symm (q.1 : M) +
        (q.2 : ℝ) • bandToDisc (e.symm (q.1 : M))) q :=
      ((hs0.continuousAt).smul hp).add ((hs1.continuousAt).smul hb)
    refine (ContinuousAt.comp (g := e)
      (f := fun q : restSet S e × I => (1 - (q.2 : ℝ)) • e.symm (q.1 : M) +
        (q.2 : ℝ) • bandToDisc (e.symm (q.1 : M)))
      (e.continuousAt (slideModel_mem he hq q.2)) hin).congr ?_
    filter_upwards [hval.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hq)] with r hr
    exact (if_pos hr).symm
  · obtain ⟨K, hK, hKt, hhigh, -⟩ := he.exists_isClosed_high
    refine hval.continuousAt.congr ?_
    filter_upwards [hval.continuousAt.preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds fun h => hq (hKt h))] with r hrK
    rw [slidePoint]
    by_cases hr : (r.1 : M) ∈ e.target
    · rw [if_pos hr, bandToDisc_of_le (hhigh _ ⟨r.1.1.2, hr⟩ hrK), ← add_smul,
        sub_add_cancel, one_smul, e.right_inv hr]
    · rw [if_neg hr]

/-- The paths from the points to their images, continuous in the point. -/
def slide : C(restSet S e × I, M) := ⟨slidePoint, continuous_slidePoint he⟩

theorem slide_zero (x : restSet S e) : slide he (x, 0) = (x : M) := by
  show slidePoint _ = _
  rw [slidePoint]
  split_ifs with hx
  · simp [e.right_inv hx]
  · rfl

theorem slide_one (x : restSet S e) : slide he (x, 1) = (toComp he x : M) := by
  show slidePoint _ = toCompressed e (x : M)
  rw [toCompressed, slidePoint]
  split_ifs with hx
  · simp
  · rfl

theorem slide_mem_target {x : restSet S e} (hx : (x : M) ∈ e.target) (s : I) :
    slide he (x, s) ∈ e.target := by
  show slidePoint _ ∈ _
  rw [slidePoint, if_pos hx]
  exact e.map_source (slideModel_mem he hx s)

/-- The class of the path from a point to its image. -/
def slidePath (x : restSet S e) : Quotient (x : M) (toComp he x : M) :=
  mk
    { toFun := fun s => slide he (x, s)
      source' := slide_zero he x
      target' := slide_one he x }

/-- Moving along the surface off the rim commutes with the paths to the images. -/
theorem map_trans_slidePath {x y : restSet S e} (γ : Path x y) :
    (mk (γ.map (f := fun z : restSet S e => ((z : S) : M))
        (continuous_subtype_val.comp continuous_subtype_val))).trans (slidePath he y) =
      (slidePath he x).trans
        (mk ((γ.map (toComp he).continuous).map continuous_subtype_val)) :=
  square (slide he) γ _ (fun _ => (slide_zero he _).symm) _ (fun _ => (slide_one he _).symm)
    _ (fun _ => rfl) _ (fun _ => rfl)

/-- In the chart the path to the image is a path in the chart. -/
theorem slidePath_eq_chartPath {x : restSet S e} (hx : (x : M) ∈ e.target)
    (hfx : (toComp he x : M) ∈ e.target) : slidePath he x = chartPath he hx hfx :=
  mk_eq_chartPath he _ fun s => slide_mem_target he hx s

/-- The radial paths lie in the chart. -/
theorem map_radialPath {b : Bool} (x : sideSet S e b)
    (hfx : (toComp he ⟨x, sideSet_subset_restSet he b x.2⟩ : M) ∈ e.target) :
    (radialPath he b x).map ⟨Subtype.val, continuous_subtype_val⟩ =
      chartPath he (centre_mem_target he b) hfx := by
  rw [radialPath, ← mk_map]
  exact mk_eq_chartPath he _ fun s => e.map_source (radialModel_mem he x.2 s).1

/-- The image of a point of the band is in the chart. -/
theorem toComp_mem_target {x : restSet S e} (hx : (x : M) ∈ e.target) :
    (toComp he x : M) ∈ e.target :=
  slide_one he x ▸ slide_mem_target he hx 1

end CyclicSurgery.Compress

end
