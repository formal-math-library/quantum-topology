import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismProgram.Wall.Proofs.Base.RegularPairs
import Canon.CobordismProgram.Wall.Proofs.Folded.CollarData
import Canon.CobordismProgram.Wall.Proofs.Halves.PlaceExcision

/-!
# The bordisms with regular walls and anything off them

The first class of the bordisms with walls asks nothing off the wall and at the wall the condition
on last times and first coordinates of the frames, so there the last time of the wall is regular.
With labels, its bordisms with a standard collar are the collared bordisms whose first class this
is, and they include locally, as shears and straightenings keep the condition.  Forgetting the
labels is a weak equivalence at every index.  So theories of the collared bordisms without critical
points on the wall are theories of this class of framed bordisms.

## Main definitions

* `CobordismProgram.Walls.basePlace`, `baseSub n`: the class.
* `CobordismProgram.Walls.collarToBase n`: the collared bordisms of the first class in it.

## Main results

* `CobordismProgram.Walls.collarFiltration_zero_eq`: the collared bordisms of the first class.
* `CobordismProgram.Walls.isLocal_collarToBase`: the comparison is local.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon Canon.Bordism Matrix
open CobordismLow (Local.Sub Local.IsLocal Local.Sub.inter Local.Sub.homOfLE Opens.fieldBord
  Opens.value)
open CobordismGeneral (labelType)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (IsAdmissible sideSub)
open CobordismProgram.Collar (HasCollar collarSub collarFiltration)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ} {L : Type} [TopologicalSpace L]

/-- Frames with the condition at the wall. -/
def basePlace (z : Ambient (n + 1) × (frameType (n + 1) (n + 1)).Value) : Prop :=
  wallCoord z.1 = 0 → IsRegularPair (lastTimes z.2) (wallDiff z.2)

variable (n) in
/-- **The framed bordisms with regular walls**, with any last time off them. -/
abbrev baseSub : Local.Sub (Opens.fieldBord (frameType (n + 1) (n + 1))) :=
  placeSub (frameType (n + 1) (n + 1)) isShapeProperty_isTransverse basePlace

/-- Labelled frames with the condition at the wall. -/
def baseLabelPlace (z : Ambient (n + 1) × (labelType (n + 1) L).Value) : Prop :=
  basePlace (z.1, z.2.1)

/-- The condition at the wall is open. -/
theorem isOpen_basePlace : IsOpen (Set.ofPred (basePlace (n := n))) := by
  have hv : ∀ i : Fin (n + 1), Continuous fun z : Ambient (n + 1) ×
      (frameType (n + 1) (n + 1)).Value ↦ z.2 i :=
    fun i ↦ (continuous_apply i).comp continuous_snd
  have hb : ∀ i : Fin (n + 1), Continuous fun z : Ambient (n + 1) ×
      (frameType (n + 1) (n + 1)).Value ↦ lastTimes z.2 i :=
    fun i ↦ ((continuous_apply (Fin.last n)).comp continuous_snd).comp (hv i)
  have hd : ∀ i : Fin (n + 1), Continuous fun z : Ambient (n + 1) ×
      (frameType (n + 1) (n + 1)).Value ↦ wallDiff z.2 i :=
    fun i ↦ ((continuous_apply 0).comp continuous_fst).comp (hv i)
  have e : Set.ofPred (basePlace (n := n)) =
      Set.ofPred (fun z : Ambient (n + 1) × (frameType (n + 1) (n + 1)).Value ↦
          wallCoord z.1 ≠ 0) ∪
        (Set.ofPred (fun z ↦ 0 < wallDiff z.2 (Fin.last n)) ∩
          Set.ofPred fun z ↦ 0 < ∑ i : Fin n, lastTimes z.2 i.castSucc *
            (wallDiff z.2 (Fin.last n) * lastTimes z.2 i.castSucc -
              wallDiff z.2 i.castSucc * lastTimes z.2 (Fin.last n))) :=
    Set.ext fun z ↦ imp_iff_not_or.trans (or_congr Iff.rfl isRegularPair_iff)
  rw [e]
  refine (isOpen_ne_fun ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))
    continuous_const).union ((isOpen_lt continuous_const (hd _)).inter
      (isOpen_lt continuous_const (continuous_finsetSum _ fun i _ ↦ ?_)))
  exact (hb _).mul (((hd _).mul (hb _)).sub ((hd _).mul (hb _)))

/-- So is it with labels. -/
theorem isOpen_baseLabelPlace : IsOpen (Set.ofPred (baseLabelPlace (n := n) (L := L))) :=
  isOpen_basePlace.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- The condition makes the last vector leave the wall. -/
theorem crossesWall_basePlace : CrossesWall (basePlace (n := n)) :=
  fun _ z hW hz h0 ↦ ⟨z.2 (Fin.last n), hW.2 _, (hz h0).1.ne'⟩

/-- So does it with labels. -/
theorem crossesWall_baseLabelPlace : CrossesWall (baseLabelPlace (n := n) (L := L)) :=
  fun _ z hW hz h0 ↦ ⟨z.2.1 (Fin.last n), hW.2 _, (hz h0).1.ne'⟩

/-- The labelled bordisms with regular walls include those with a collar by weak equivalences at
every index. -/
theorem isWeakEquivalence_collar_baseLabel (d : CobordismLow.Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE
      (show Local.Sub.inter (sideSub (placeSide (isOpen_baseLabelPlace (n := n) (L := L))))
          (collarSub n L) ≤ sideSub (placeSide (isOpen_baseLabelPlace (n := n) (L := L))) from
        fun _ _ _ h ↦ h.1)).app d) := by
  have hwall : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a),
        IsAdmissible (placeSide isOpen_baseLabelPlace) x →
          IsAdmissible (Folded.labelledWallSide n L) x :=
    fun x h ↦ ⟨fun p h0 ↦ (h.1 p h0).1, h.2⟩
  refine Folded.isWeakEquivalence_inter_collarSub (placeSide isOpen_baseLabelPlace)
    (fun x r h ↦ ⟨fun p h0 ↦ (h.1 p h0).shearFrame (r p.1.2).2, h.2⟩) (fun x hxS ↦ ?_) d
  obtain ⟨δ, hδ⟩ := Folded.exists_isStraightenable x (hwall x hxS)
  refine ⟨δ, hδ, fun s hx r ↦ ?_⟩
  have h := hxS.piece_top
    (CobordismLow.Stage.isPiece_pullField (b := ⦋0⦌) (n + 1) x (ContinuousMap.const _ s))
  refine ⟨fun p h0 ↦ ?_, (Folded.isAdmissible_straighten hx r (hwall _ h)).2⟩
  obtain ⟨hp, hv⟩ := Folded.value_straighten_of_eq_zero hx r p h0
  show IsRegularPair (lastTimes (Opens.value _ p).1) (wallDiff (Opens.value _ p).1)
  rw [hv]
  exact (h.1 ⟨p.1, hp⟩ h0).foldFrame _

/-- At a point of the wall of a collared bordism the condition is that the last time is not
critical. -/
theorem isRegularPair_iff_of_hasCollar {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a} (hx : HasCollar x)
    (p : x.family.total) (h0 : p.1.1.1 0 = 0) :
    IsRegularPair (lastTimes (Opens.value x p).1) (wallDiff (Opens.value x p).1) ↔
      ∃ i, ((Opens.value x p).1 i).2 (Fin.last n) ≠ 0 := by
  obtain ⟨c, hc, hv⟩ := hx.frame_normal p h0
  rw [isRegularPair_iff_of_eq_zero (by simp [wallDiff, wallCoord, hv, hc])
    fun i ↦ hx.frame_tangent p h0 i]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩, ?_⟩
  rintro ⟨i, hi⟩
  induction i using Fin.lastCases with
  | last => simp [hv] at hi
  | cast i => exact ⟨i, hi⟩

/-- **The first class of the collared bordisms** is that of the regular walls with a collar. -/
theorem collarFiltration_zero_eq (n : ℕ) :
    collarFiltration n 0 =
      Local.Sub.inter (sideSub (placeSide (isOpen_baseLabelPlace (n := n)
        (L := Fin (n + 1) → Fin (n + 1) → ℝ)))) (collarSub n) := by
  refine Local.Sub.ext fun {d l} z ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, h₂⟩⟩
  · have hw := Folded.isAdmissible_labelledWallSide_of_hasCollar h₂
    refine ⟨fun p h0 ↦ (isRegularPair_iff_of_hasCollar h₂ p h0).2 ?_, hw.2⟩
    obtain ⟨c, hc⟩ := CobordismGeneral.exists_isFrameChart _ p
    by_contra! hz
    exact CobordismGeneral.CriticalData.not_isInFiltration_zero _
      (h₁ p h0 c hc ((CobordismGeneral.fderiv_time_eq_zero_iff hc _).2 hz))
  · intro p h0 c hc hcrit
    obtain ⟨i, hi⟩ := (isRegularPair_iff_of_hasCollar h₂ p h0).1 (h₁.1 p h0)
    exact (hi ((CobordismGeneral.fderiv_time_eq_zero_iff hc _).1 hcrit i)).elim

section Forget

variable (P : Ambient (n + 1) × (frameType (n + 1) (n + 1)).Value → Prop)

/-- Frames as values of frames with labels, where a condition on the frames holds. -/
def forgetPlace : C({z : Ambient (n + 1) × (labelType (n + 1)).Value // P (z.1, z.2.1)},
    (frameType (n + 1) (n + 1)).Value) :=
  ⟨fun z ↦ z.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- The frames are admissible. -/
theorem isPlaceMap_forgetPlace {P : Ambient (n + 1) × (frameType (n + 1) (n + 1)).Value → Prop} :
    IsPlaceMap (forgetPlace P) :=
  fun _ _ _ _ h ↦ h

variable (n) in
/-- Forgetting the labels of regular walls. -/
def forgetBase :
    (placeSub (labelType (n + 1)) isShapeProperty_isTransverse baseLabelPlace).toDiagram ⟶
      (baseSub n).toDiagram :=
  placeMap isShapeProperty_isTransverse (forgetPlace basePlace) isPlaceMap_forgetPlace fun z ↦ z.2

/-- **Forgetting the labels is a weak equivalence at every index**, whatever the condition on
the frames. -/
theorem isWeakEquivalence_forgetLabels_app (d : CobordismLow.Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((placeMap (Q := P) isShapeProperty_isTransverse (forgetPlace P)
      isPlaceMap_forgetPlace fun z ↦ z.2).app d) := by
  refine isWeakEquivalence_placeMap_app _ (forgetPlace P) isPlaceMap_forgetPlace (fun z ↦ z.2)
    ⟨fun z ↦ (z.1.2, 0), (continuous_snd.comp continuous_subtype_val).prodMk continuous_const⟩
    (fun _ _ _ _ h ↦ h) (fun z ↦ z.2)
    ⟨fun w ↦ (w.2.1.2.1, (1 - (w.1 : ℝ)) • w.2.1.2.2), ?_⟩ (fun _ _ _ _ _ h ↦ h) (fun _ z ↦ z.2)
    (fun _ z _ ↦ ?_) (fun _ z _ ↦ ?_)
    ⟨fun w ↦ w.2.1.2, continuous_snd.comp (continuous_subtype_val.comp continuous_snd)⟩
    (fun _ _ _ _ _ h ↦ h) (fun _ z ↦ z.2) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) d
  · have hz : Continuous fun w : I ×
        {z : Ambient (n + 1) × (labelType (n + 1)).Value // P (z.1, z.2.1)} ↦ w.2.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact hz.fst.prodMk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hz.snd)
  · refine Prod.ext rfl ?_
    change (1 - ((0 : I) : ℝ)) • z.1.2.2 = _
    rw [Icc.coe_zero, sub_zero, one_smul]
  · refine Prod.ext rfl ?_
    change (1 - ((1 : I) : ℝ)) • z.1.2.2 = 0
    rw [Icc.coe_one, sub_self, zero_smul]

/-- Forgetting the labels of regular walls is a weak equivalence at every index. -/
theorem isWeakEquivalence_forgetBase_app (d : CobordismLow.Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((forgetBase n).app d) :=
  isWeakEquivalence_forgetLabels_app basePlace d

end Forget

variable (n) in
/-- The collared bordisms of the first class among the regular walls. -/
def collarToBase : (collarFiltration n 0).toDiagram ⟶ (baseSub n).toDiagram :=
  Local.Sub.homOfLE (show collarFiltration n 0 ≤
      placeSub (labelType (n + 1)) isShapeProperty_isTransverse baseLabelPlace from
    fun _ _ _ hz ↦ (sideSub_placeSide _ crossesWall_baseLabelPlace).le _
      ((collarFiltration_zero_eq n).le _ hz).1) ≫ forgetBase n

/-- **The comparison is a weak equivalence at every index.** -/
theorem isWeakEquivalence_collarToBase_app (n : ℕ) (d : CobordismLow.Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((collarToBase n).app d) := by
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_forgetBase_app d)
  have key : ∀ {F : CobordismLow.Local.Diagram (n + 1)} {a b s t : Local.Sub F} (hab : a ≤ b)
      (hst : s ≤ t), a = s → b = t → HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hst).app d) →
        HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hab).app d) := by
    rintro F a b s t hab hst rfl rfl hl
    exact hl
  exact key _ _ (collarFiltration_zero_eq n) (sideSub_placeSide _ crossesWall_baseLabelPlace).symm
    (isWeakEquivalence_collar_baseLabel d)

/-- **The comparison is local.** -/
theorem isLocal_collarToBase (n : ℕ) : Local.IsLocal (collarToBase n) :=
  CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_collarToBase_app n)

end CobordismProgram.Walls
