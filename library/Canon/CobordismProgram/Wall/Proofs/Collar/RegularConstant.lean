import Canon.CobordismGeneral.Values.Proofs.Classes.RegularBoxes
import Canon.CobordismProgram.Host.Proofs.Classes.RegularConstant
import Canon.CobordismProgram.Wall.Proofs.Base.Products
import Canon.CobordismProgram.Wall.Proofs.Collar.Arctan.Host
import Canon.CobordismProgram.Wall.Proofs.Slices.Constant
import Canon.CobordismProgram.Wall.Proofs.Folded.Equivalence

/-!
# Collared bordisms without critical points are constant in the last direction

A wall whose last time is regular on it and on the bordism is regular, near the wall, on the level
sets of the first position too.  So straightening by a rise made only there creates no critical
point of the last time, and a standard collar costs nothing among these bordisms.  Forgetting the
labels leaves the regular walls without critical points, which are products of sliced walls with
the interval, so the collared bordisms without critical points are constant in the last direction.

## Main definitions

* `CobordismProgram.Collar.regularLabelPlace`: the condition on places and values.

## Main results

* `CobordismProgram.Collar.exists_regular_straightening`: small rises keep regularity.
* `CobordismProgram.Collar.isConstantLast_collarRegular`.
* `CobordismProgram.Collar.isConstantHost_collarHost`: the collared host is constant.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open CobordismLow (Local.Sub Local.Index Opens.fieldBord Opens.value)
open CobordismGeneral (labelType)
open CobordismGeneral.Slices (lastTimes)
open CobordismGeneral.Values (IsConstantLast)
open CobordismLow.DimensionOne (pullField pullFamily pullPoint)
open CobordismLow.Generic (atParam)
open CobordismProgram.Excision (IsAdmissible sideSub)
open CobordismProgram.Walls (basePlace regularPlace placeSide placeSub placeMap
  crossesWall_basePlace isShapeProperty_isTransverse)
open CobordismProgram.Folded (halved source lower IsStraightenable straighten sheared)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Collar

variable {n : ℕ} {L : Type} [TopologicalSpace L]

/-- The condition at the wall with nonzero last times everywhere, on labelled frames. -/
def regularLabelPlace (z : Ambient (n + 1) × (labelType (n + 1) L).Value) : Prop :=
  regularPlace (fun _ _ ↦ True) (z.1, z.2.1)

/-- The condition is open. -/
theorem isOpen_regularLabelPlace :
    IsOpen (Set.ofPred (regularLabelPlace (n := n) (L := L))) :=
  (Walls.isOpen_regularPlace (fun _ _ ↦ True) isOpen_univ).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- The condition makes the last vector leave the wall. -/
theorem crossesWall_regularLabelPlace :
    Walls.CrossesWall (regularLabelPlace (n := n) (L := L)) :=
  fun _ z hW hz h0 ↦ ⟨z.2.1 (Fin.last n), hW.2 _, (hz.1 h0).1.ne'⟩

variable {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}

/-- The last times of the frame do not all vanish exactly when some tangent vector moves the last
time. -/
theorem lastTimes_ne_zero_iff (p : x.family.total) :
    lastTimes (Opens.value x p).1 ≠ 0 ↔
      ∃ e ∈ verticalTangent x.family.total p.1, e.2 (Fin.last n) ≠ 0 := by
  rw [← CobordismGeneral.span_frame_eq x p]
  refine ⟨fun h ↦ ?_, fun ⟨e, he, he'⟩ h ↦ he' ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨_, Submodule.subset_span (mem_range_self i), hi⟩
  · rw [Submodule.mem_span_range_iff_exists_fun] at he
    obtain ⟨w, rfl⟩ := he
    simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [show ((Opens.value x p).1 i).2 (Fin.last n) = 0 from congrFun h i, mul_zero]

/-- Near the wall, at the times which a rise by at most `4δ²` brings to the halved box, some
tangent vector along the level of the first position moves the last time. -/
def HasRegularLevels (δ : ℝ) (G : IntervalGrid k a.len) (M : Set (Point (n + 1) a.len)) : Prop :=
  ∀ q ∈ M, |q.1.1 0| ≤ 2 * δ → ∀ τ ∈ Icc (0 : ℝ) (4 * δ ^ 2),
    ((q.1.2 + Pi.single (Fin.last n) τ, q.2) : _ × TopologicalSimplex a.len) ∈ (halved G).box →
      ∃ e ∈ verticalTangent M q, e.1 0 = 0 ∧ e.2 (Fin.last n) ≠ 0

/-- At a point of the wall of a family with the condition some tangent vector along the wall moves
the last time. -/
theorem exists_tangent_of_eq_zero (hx : ∀ p, regularLabelPlace (Walls.atPlace x p))
    (p : x.family.total) (h0 : p.1.1.1 0 = 0) :
    ∃ e ∈ verticalTangent x.family.total p.1, e.1 0 = 0 ∧ e.2 (Fin.last n) ≠ 0 := by
  obtain ⟨f, hf, hf'⟩ := (lastTimes_ne_zero_iff p).1 (hx p).2.1
  obtain ⟨e, he, he', he0⟩ := ((hx p).1 h0).exists_level
  replace he : e ∈ Submodule.span ℝ (range (Opens.value x p).1) := he
  rw [CobordismGeneral.span_frame_eq x p] at he
  refine ⟨f - (f.1 0 / e.1 0) • e, sub_mem hf (Submodule.smul_mem _ _ he), ?_, by simpa [he']⟩
  have : e.1 0 ≠ 0 := he0.ne'
  simp [div_mul_cancel₀ _ this]

/-- Smaller rises can be made where larger ones can. -/
theorem mono_isStraightenable {δ δ' : ℝ} (h : IsStraightenable x δ) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsStraightenable x δ' where
  pos := h0
  le_one := hle.trans h.le_one
  transverse := h.transverse
  inward := h.inward
  margins i j s := by
    obtain ⟨h₁, h₂⟩ := h.margins i j s
    have : 4 * δ' ^ 2 ≤ 4 * δ ^ 2 := by gcongr
    constructor <;> linarith
  leaves q hq hq0 τ hτ hbox := h.leaves q hq (hq0.trans (by linarith)) τ
    ⟨hτ.1, hτ.2.trans (by gcongr)⟩ hbox

/-- **Some rise is small enough for the regular levels.** -/
theorem exists_hasRegularLevels {δ : ℝ} (h : IsStraightenable x δ)
    (hx : ∀ p, regularLabelPlace (Walls.atPlace x p)) :
    ∃ δ', IsStraightenable x δ' ∧
      HasRegularLevels δ' x.family.intervals x.family.total := by
  obtain ⟨μ, hμ, hgap⟩ := Folded.exists_halved_margin x.family.intervals
  let B : Set ((Fin (n + 1) → ℝ) × TopologicalSimplex a.len) :=
    Folded.lowerBand (μ / 2) x.family.intervals
  obtain ⟨hband, hbox⟩ := Folded.isCompact_lowerBand hμ hgap
  let T : Set x.family.total := Set.ofPred fun p ↦ ∀ (c : ℝ) (w : Fin (n + 1) → ℝ),
    ∃ v ∈ verticalTangent x.family.total p.1, v.1 0 = c ∧ ∀ i', Fin.last n ≤ i' → v.2 i' = w i'
  let S : Set x.family.total :=
    ((Subtype.val : x.family.total → Point (n + 1) a.len) ⁻¹' (timeParam ⁻¹' B)) ∩ Tᶜ
  have hS : IsCompact ((fun p : x.family.total ↦ |p.1.1.1 0|) '' S) := by
    refine (IsCompact.inter_right ?_
      (Wall.isOpen_setOf_surjective_wallCoordinate x.family (Fin.last n)).isClosed_compl).image
        (by fun_prop)
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
    exact x.family.isBordismFamily_total.proper _ hband hbox
  have h0 : (0 : ℝ) ∉ (fun p : x.family.total ↦ |p.1.1.1 0|) '' S := by
    rintro ⟨p, ⟨-, hpT⟩, hp0⟩
    refine hpT fun c w ↦ ?_
    obtain ⟨f, hf, hf0, hf'⟩ := exists_tangent_of_eq_zero hx p (abs_eq_zero.1 hp0)
    obtain ⟨e, he, he', he0⟩ := ((hx p).1 (abs_eq_zero.1 hp0)).exists_level
    replace he : e ∈ Submodule.span ℝ (range (Opens.value x p).1) := he
    rw [CobordismGeneral.span_frame_eq x p] at he
    refine ⟨(c / e.1 0) • e + (w (Fin.last n) / f.2 (Fin.last n)) • f,
      add_mem (Submodule.smul_mem _ _ he) (Submodule.smul_mem _ _ hf), ?_, fun i hi ↦ ?_⟩
    · have : e.1 0 ≠ 0 := he0.ne'
      simp [hf0, div_mul_cancel₀ _ this]
    · obtain rfl : i = Fin.last n := le_antisymm (Fin.le_last i) hi
      simp [he', div_mul_cancel₀ _ hf']
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl 0 h0
  have hδ := h.pos
  obtain ⟨δ', hδ', hle, hε', hsq⟩ : ∃ δ' > 0, δ' ≤ δ ∧ 2 * δ' < ε ∧ 4 * δ' ^ 2 ≤ μ / 2 := by
    refine ⟨min δ (min (μ / 8) (ε / 3)), lt_min hδ (lt_min (by linarith) (by linarith)),
      min_le_left _ _, ?_, ?_⟩
    · linarith [(min_le_right δ (min (μ / 8) (ε / 3))).trans (min_le_right _ _)]
    · have h₁ : min δ (min (μ / 8) (ε / 3)) ≤ μ / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have h₂ : min δ (min (μ / 8) (ε / 3)) ≤ 1 := (min_le_left _ _).trans h.le_one
      nlinarith [lt_min hδ (lt_min (show 0 < μ / 8 by linarith) (show 0 < ε / 3 by linarith))]
  refine ⟨δ', mono_isStraightenable h hδ' hle, fun q hq hq0 τ hτ hb ↦ ?_⟩
  have hqT : (⟨q, hq⟩ : x.family.total) ∈ T := by
    by_contra hne
    refine hball (show |q.1.1 0| ∈ Metric.ball (0 : ℝ) ε by
      simpa using hq0.trans_lt hε') ⟨⟨q, hq⟩, ⟨?_, hne⟩, rfl⟩
    exact ⟨((q.1.2 + Pi.single (Fin.last n) τ, q.2), τ),
      ⟨fun i ↦ Ioo_subset_Icc_self (hb i), hτ.1, hτ.2.trans hsq⟩,
      Prod.ext (add_sub_cancel_right _ _) rfl⟩
  obtain ⟨e, he, he0, he'⟩ := hqT 0 1
  exact ⟨e, he, he0, by simp [he' _ le_rfl]⟩

/-- **Straightening by a small rise keeps regularity.** -/
theorem regularLabelPlace_straighten {δ : ℝ} (h : IsStraightenable x δ)
    (hlev : HasRegularLevels δ x.family.intervals x.family.total)
    (hx : ∀ p, regularLabelPlace (Walls.atPlace x p)) (r : C(TopologicalSimplex a.len, I))
    (p : (straighten h r).family.total) :
    regularLabelPlace (Walls.atPlace (straighten h r) p) := by
  refine ⟨fun h0 ↦ ?_, (lastTimes_ne_zero_iff p).2 ?_, trivial⟩
  · obtain ⟨hp, hv⟩ := Folded.value_straighten_of_eq_zero h r p h0
    show Walls.IsRegularPair (lastTimes (Opens.value _ p).1) (Walls.wallDiff (Opens.value _ p).1)
    rw [hv]
    exact ((hx ⟨p.1, hp⟩).1 h0).foldFrame _
  have hp := (Folded.total_straightFamily h r).subset p.2
  obtain ⟨_, _, _, htan⟩ := Folded.exists_chart_straightSet x.family.isBordismFamily_total h.pos
    (Folded.isPositionChange_flatten x.family h.transverse r) (G := x.family.intervals)
  rw [show verticalTangent (straighten h r).family.total p.1 = _ from
    (congrArg (fun M ↦ verticalTangent M p.1) (Folded.total_straightFamily h r)).trans
      (htan p.1 hp)]
  set q := source δ r p.1 with hqdef
  set c := Fold.positionRate (Folded.flatChange r) (lower δ r p.1)
  have hq0 : q.1.1 0 = Folded.flatten (r p.1.2) (p.1.1.1 0) := by
    simp [hqdef, source, Fold.positionPoint, Folded.flatChange, lower]
  have hnear : |q.1.1 0| ≤ 2 * δ →
      ∃ v ∈ (Fold.positionTangent (Folded.flatChange r) x.family.total (lower δ r p.1)).map
        (Folded.raiseTangent h.pos r (lower δ r p.1)).toLinearMap, v.2 (Fin.last n) ≠ 0 :=
    fun hn ↦ by
    obtain ⟨e, he, he0, he'⟩ := hlev q hp.2 hn _ (Folded.rise_mem h.pos (r p.1.2) (p.1.1.1 0))
      (by simpa [hqdef, source, Fold.positionPoint, lower, timeParam] using hp.1)
    refine ⟨_, ⟨e, ?_, rfl⟩, ?_⟩
    · show Fold.positionLinear (n + 1) _ e ∈ verticalTangent x.family.total _
      rw [show Fold.positionLinear (n + 1) c e = e from Prod.ext (funext fun j ↦ by
        rcases eq_or_ne j 0 with rfl | hj <;> simp [Fold.positionLinear_apply, *]) rfl]
      exact he
    · show ((Folded.raiseMove n 0 δ r h.pos).tangentMap (lower δ r p.1) e).2 (Fin.last n) ≠ 0
      simpa [Folded.tangentMap_raiseMove, he0] using he'
  rcases le_total (2 * δ) |p.1.1.1 0| with hfar | hclose
  · rcases eq_or_ne c 0 with hc | hc
    · refine hnear ?_
      rw [hq0, Folded.flatten_eq_zero_of_deriv_eq_zero (r p.1.2) (by
        simpa [c, Fold.positionRate, fibreDeriv, Folded.flatChange, lower] using hc), abs_zero]
      linarith [h.pos]
    · obtain ⟨e, he, he'⟩ := (lastTimes_ne_zero_iff ⟨q, hp.2⟩).1 (hx _).2.1
      refine ⟨_, ⟨(Function.update e.1 0 (e.1 0 / c), e.2), ?_, rfl⟩, ?_⟩
      · show Fold.positionLinear (n + 1) c _ ∈ verticalTangent x.family.total _
        rw [show Fold.positionLinear (n + 1) c (Function.update e.1 0 (e.1 0 / c), e.2) = e from
          Prod.ext (funext fun j ↦ by
            rcases eq_or_ne j 0 with rfl | hj <;>
              simp [Fold.positionLinear_apply, mul_div_cancel₀, *]) rfl]
        exact he
      · have h0 : deriv (Folded.raiseProfile δ) ((lower δ r p.1).1.1 0) = 0 :=
          Folded.deriv_raiseProfile_of_le_abs h.pos hfar
        show ((Folded.raiseMove n 0 δ r h.pos).tangentMap (lower δ r p.1) _).2 (Fin.last n) ≠ 0
        simpa [Folded.tangentMap_raiseMove, h0] using he'
  · exact hnear (hq0 ▸ (Folded.abs_flatten_le _ _).trans hclose)

variable (n) in
/-- **The rises for the side condition.** -/
theorem exists_regular_straightening {l : ℕ}
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋l⦌)
    (hx : IsAdmissible (placeSide (isOpen_regularLabelPlace (n := n) (L := L))) x) :
    ∃ (δ : ℝ) (_ : IsStraightenable x δ), ∀ s (h' : IsStraightenable (atParam x s) δ) r,
      IsAdmissible (placeSide (isOpen_regularLabelPlace (n := n) (L := L))) (straighten h' r) := by
  have hwall : IsAdmissible (Folded.labelledWallSide n L) x :=
    ⟨fun p h0 ↦ ((hx.1 p).1 h0).1, hx.2⟩
  obtain ⟨δ₀, h₀⟩ := Folded.exists_isStraightenable x hwall
  obtain ⟨δ, h, hlev⟩ := exists_hasRegularLevels h₀ hx.1
  refine ⟨δ, h, fun s h' r ↦ ?_⟩
  have hxs := hx.piece_top
    (CobordismLow.Stage.isPiece_pullField (b := ⦋0⦌) (n + 1) x (ContinuousMap.const _ s))
  have hw : IsAdmissible (Folded.labelledWallSide n L) (atParam x s) :=
    ⟨fun p h0 ↦ ((hxs.1 p).1 h0).1, hxs.2⟩
  refine ⟨fun p ↦ regularLabelPlace_straighten h' (fun q hq hq0 τ hτ hb ↦ ?_) hxs.1 r p,
    (Folded.isAdmissible_straighten h' r hw).2⟩
  rw [show (atParam x s).family = pullFamily (ContinuousMap.const _ s) x.family from rfl,
    Strata.verticalTangent_total_pullFamily]
  exact hlev (q.1, s) (pullPoint _ x.family ⟨q, hq⟩).2 hq0 τ hτ hb

/-- Shearing keeps the side condition. -/
theorem isAdmissible_sheared_regular
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
    (r : C(TopologicalSimplex a.len, I))
    (hx : IsAdmissible (placeSide (isOpen_regularLabelPlace (n := n) (L := L))) x) :
    IsAdmissible (placeSide (isOpen_regularLabelPlace (n := n) (L := L))) (sheared x r) :=
  ⟨fun p ↦ ⟨fun h0 ↦ ((hx.1 p).1 h0).shearFrame (r p.1.2).2, (lastTimes_ne_zero_iff p).2
    ((lastTimes_ne_zero_iff (x := x) p).1 (hx.1 p).2.1), trivial⟩, hx.2⟩

variable (n)

/-- **The collared bordisms without critical points** are those with the side condition and a
collar. -/
theorem inter_filtration_zero_eq :
    Local.Sub.inter (collarFiltration n 0) (CobordismGeneral.Generation.filtration n 0) =
      Local.Sub.inter (sideSub (placeSide (isOpen_regularLabelPlace (n := n)
        (L := Fin (n + 1) → Fin (n + 1) → ℝ)))) (collarSub n) := by
  rw [Walls.collarFiltration_zero_eq]
  refine Local.Sub.ext fun {d l} z ↦ ?_
  let τ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ := z
  have hreg : (CobordismGeneral.Generation.filtration n 0).Mem z ↔
      ∀ p : τ.family.total, lastTimes (Opens.value τ p).1 ≠ 0 := by
    refine ⟨fun h p hp ↦ ?_, fun h p c hc hcrit ↦ ?_⟩
    · obtain ⟨c, hc⟩ := CobordismGeneral.exists_isFrameChart τ p
      exact CobordismGeneral.CriticalData.not_isInFiltration_zero _
        (h p c hc ((CobordismGeneral.fderiv_time_eq_zero_iff hc _).2 fun i ↦ congrFun hp i))
    · exact absurd (funext ((CobordismGeneral.fderiv_time_eq_zero_iff hc _).1 hcrit)) (h p)
  exact ⟨fun h ↦ ⟨⟨fun p ↦ ⟨h.1.1.1 p, hreg.1 h.2 p, trivial⟩, h.1.1.2⟩, h.1.2⟩,
    fun h ↦ ⟨⟨⟨fun p ↦ (h.1.1 p).1, h.1.2⟩, h.2⟩, hreg.2 fun p ↦ (h.1.1 p).2.1⟩⟩

/-- A diagram which maps by a levelwise equivalence to one constant in the last direction is
constant in the last direction. -/
theorem isConstantLast_of_levelwise_source {R R' : CobordismLow.Local.Diagram (n + 1)}
    (hR : IsConstantLast R') (φ : R ⟶ R') (hφ : ∀ d, Canon.IsWeakEquivalence (φ.app d)) :
    IsConstantLast R := fun d d' f hf c ↦ by
  obtain ⟨y, rfl⟩ := c.mk_surjective
  obtain ⟨b, hb⟩ := hR f hf (SSet.π₀.mk ((φ.app d').app (op ⦋0⦌) y))
  obtain ⟨a, rfl⟩ := (hφ d).bijective_mapπ₀.2 b
  refine ⟨a, (hφ d').bijective_mapπ₀.1 ?_⟩
  obtain ⟨x, rfl⟩ := a.mk_surjective
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hb
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hb, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply, φ.naturality f]

/-- **The collared bordisms without critical points are constant in the last direction.** -/
theorem isConstantLast_collarRegular :
    IsConstantLast (Local.Sub.inter (collarFiltration n 0)
      (CobordismGeneral.Generation.filtration n 0)).toDiagram := by
  rw [inter_filtration_zero_eq]
  refine isConstantLast_of_levelwise_source n ?_ (Local.Sub.homOfLE fun _ _ _ h ↦ h.1)
    fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (Folded.isWeakEquivalence_inter_collarSub _ (fun x r h ↦ isAdmissible_sheared_regular x r h)
        (fun x hx ↦ exists_regular_straightening n x hx) d)
  rw [Walls.sideSub_placeSide _ crossesWall_regularLabelPlace]
  refine isConstantLast_of_levelwise_source n ?_
    (placeMap isShapeProperty_isTransverse (Walls.forgetPlace (regularPlace fun _ _ ↦ True))
      Walls.isPlaceMap_forgetPlace fun z ↦ z.2)
    fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (Walls.isWeakEquivalence_forgetLabels_app _ d)
  refine (CobordismProgram.Walls.isConstantLast_regularWallSub n).of_levelwise
    (Walls.toRegularClass _) fun d ↦ ?_
  have := Walls.isIso_toRegularClass (n := n) fun _ _ ↦ True
  exact Canon.IsWeakEquivalence.of_isIso _

/-- **The collared host is constant in the last direction.** -/
theorem isConstantHost_collarHost : @Host.IsConstantHost collarHost :=
  @Host.IsConstantHost.mk collarHost fun n ↦
    let e := @asIso _ _ _ _ _ (isIso_hostRegular n)
    (isConstantLast_collarRegular n).of_levelwise e.inv fun x ↦
      @Canon.IsWeakEquivalence.of_isIso _ _ _ (e.app x).symm.isIso_hom

end CobordismProgram.Collar
