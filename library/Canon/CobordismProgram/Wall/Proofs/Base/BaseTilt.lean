import Canon.CobordismGeneral.Values.Proofs.Overlap.Glue
import Canon.CobordismProgram.Wall.Proofs.Base.Cover
import Canon.CobordismProgram.Wall.Proofs.Base.SideTilts

/-!
# The tilt of the regular walls into the overlap

The tilt at the height before the last carries the framed bordisms with regular walls to sliced
walls in the upper half which on the wall are in the lower one as well.  On the regular ones it is
the tilt of regular walls into both halves; off the wall, on each side, it is the tilt on that
side.  So targets with duals see it as an equivalence.

## Main definitions

* `CobordismProgram.Walls.heightMap k h`: the tilt among all bordisms with fields.
* `CobordismProgram.Walls.baseTilt k`: the tilt of the regular walls into the overlap.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_precomp_baseTilt`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.Sub Local.Index Local.IsLocal Local.model
  Local.isTarget_of_isSymmetricMonoidalComplete Local.isInjectivelyFibrant_model
  Opens.fieldBord Opens.value Opens.valueSub)
open CobordismGeneral.Slices (slicedType lastTimes)
open CobordismGeneral.Values (emptyDiagram isEmpty_emptyDiagram regularFrames)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ} {ε : ℝ} (h : ε ≠ 0)

variable (k) in
/-- **The tilt at the height**, among all bordisms with fields. -/
def heightMap : Opens.fieldBord (frameType (k + 1) (k + 1)) ⟶
    Opens.fieldBord (slicedType (k + 1)) :=
  heightHalfTilt k h ≫ (heightHalf k ε).ι

/-- Where it sends frames of walls with a condition on the first coordinate and the tilted last
times. -/
theorem mapsInto_heightMap
    {P : Ambient (k + 1) × (frameType (k + 1) (k + 1)).Value → Prop}
    {K : ℝ → (Fin (k + 1 + 1) → ℝ) → Prop} (hP : ∀ z, P z → framePlace z)
    (hK : ∀ z, P z → K (wallCoord z.1) (tiltedTimes ε z.2)) :
    Local.Sub.MapsInto (heightMap k h) (placeSub _ isShapeProperty_isTransverse P)
      (slicedWallSubOn K) := fun {d L} σ hσ ↦ by
  let σ' : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _
    (fun i ↦ (d.2.unop i).len) L.unop := σ
  refine ⟨hσ.1, fun q hq ↦ ?_, fun q ↦ ?_⟩
  · refine (hP _ (hσ.2 ⟨q.1, q.2⟩) hq).trans_eq ?_
    refine Eq.trans ?_ (congrArg (fun v : (slicedType (k + 1)).Value ↦
      wallDiff v.1 (Fin.last (k + 1))) (value_heightHalfTilt h σ' ⟨q.1, q.2⟩).symm)
    exact congrArg wallCoord (graphVector_heightIndex_last (tiltedTimes ε (Opens.value σ'
      ⟨q.1, q.2⟩)) (Opens.value σ' ⟨q.1, q.2⟩)).symm
  · have e := congrArg (fun v : (slicedType (k + 1)).Value ↦ v.2.1)
      (value_heightHalfTilt h σ' ⟨q.1, q.2⟩)
    exact e ▸ hK _ (hσ.2 ⟨q.1, q.2⟩)

/-- Bordisms none of whose places are allowed receive a local map from the diagram without
simplices. -/
theorem exists_isLocal_placeSub_false {N : ℕ} (D : FieldType (N + 1))
    {P : Ambient (N + 1) × D.Value → Prop} (hP : ∀ z, ¬ P z) :
    ∃ α : emptyDiagram (Opens.fieldBord D) ⟶
      (placeSub D isShapeProperty_isTransverse P).toDiagram, Local.IsLocal α := by
  have e : Opens.valueSub D (fun _ ↦ False) = placeSub D isShapeProperty_isTransverse P :=
    Local.Sub.ext fun _ ↦ ⟨fun h ↦ ⟨fun p hp ↦ (h ⟨p, hp⟩).elim, fun q ↦ (h q).elim⟩,
      fun h q ↦ hP _ (h.2 q)⟩
  rw [← e]
  exact CobordismGeneral.Values.exists_isLocal_emptyDiagram D fun _ h ↦ h

/-- **Every target sees a map between bordisms without points as an equivalence.** -/
theorem isWeakEquivalence_precomp_restrictMap_of_forall_not {N : ℕ} {D E : FieldType (N + 1)}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)} (hC : IsSymmetricMonoidalComplete C)
    (φ : Opens.fieldBord D ⟶ Opens.fieldBord E) {P : Ambient (N + 1) × D.Value → Prop}
    {Q : Ambient (N + 1) × E.Value → Prop} (hP : ∀ z, ¬ P z) (hQ : ∀ z, ¬ Q z)
    {a : Local.Sub (Opens.fieldBord D)} {b : Local.Sub (Opens.fieldBord E)}
    (ha : a = placeSub D isShapeProperty_isTransverse P)
    (hb : b = placeSub E isShapeProperty_isTransverse Q) (hab : Local.Sub.MapsInto φ a b) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.restrictMap φ a b hab) (Local.model C)) := by
  subst ha hb
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  obtain ⟨α, hα⟩ := exists_isLocal_placeSub_false D hP
  obtain ⟨β, hβ⟩ := exists_isLocal_placeSub_false E hQ
  let ι : emptyDiagram (Opens.fieldBord D) ⟶ emptyDiagram (Opens.fieldBord E) :=
    { app := fun d ↦
        { app := fun L ↦ ↾fun z ↦ ((isEmpty_emptyDiagram _ _ L).false z).elim
          naturality := fun L _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
            ((isEmpty_emptyDiagram _ _ L).false z).elim }
      naturality := fun d _ _ ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        ((isEmpty_emptyDiagram _ _ L).false z).elim }
  have : IsIso ι := CobordismLow.Local.Sub.isIso_of_isEmpty ι
    (fun _ _ ↦ isEmpty_emptyDiagram _ _ _) (isEmpty_emptyDiagram _)
  refine (Canon.IsWeakEquivalence.comp_iff_left (hα.isWeakEquivalence hT)).1 ?_
  rw [← Canon.mapSpace.precomp_comp, show α ≫ Local.Sub.restrictMap φ _ _ hab = ι ≫ β by
    ext d L z
    exact ((isEmpty_emptyDiagram _ _ L).false z).elim]
  exact ((CobordismLow.Local.isLocal_of_isIso ι).comp hβ).isWeakEquivalence hT

section TwoSides

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)}

/-- The condition of one side on places. -/
def onSide {N : ℕ} {V : Type} (r : ℝ) (P : Ambient N × V → Prop) (z : Ambient N × V) : Prop :=
  P z ∧ 0 < r * wallCoord z.1

/-- Off the wall a place is on one of the sides. -/
theorem pos_or_pos {x : ℝ} (hx : x ≠ 0) : 0 < 1 * x ∨ 0 < (-1) * x :=
  (lt_or_gt_of_ne hx).symm.imp (by simp) (by simp)

/-- **Off the wall the tilt is seen as an equivalence when it is on each side.** -/
theorem isWeakEquivalence_precomp_heightMap_offWall (hC : IsSymmetricMonoidalComplete C)
    {P : Ambient (k + 1) × (frameType (k + 1) (k + 1)).Value → Prop}
    {K : ℝ → (Fin (k + 1 + 1) → ℝ) → Prop} (hP : IsOpen (Set.ofPred P))
    (hx : ∀ z, P z → wallCoord z.1 ≠ 0) (hK : IsOpen (Set.ofPred fun z : ℝ × _ ↦ K z.1 z.2))
    (hKx : ∀ x b, K x b → x ≠ 0) (hPK : ∀ z, P z → K (wallCoord z.1) (tiltedTimes ε z.2))
    (hside : ∀ r : ℝ, r ≠ 0 → ∀ hm, Canon.IsWeakEquivalence (mapSpace.precomp
      (Local.Sub.restrictMap (heightMap k h)
        (placeSub _ isShapeProperty_isTransverse (onSide r P))
        (slicedWallSubOn fun x b ↦ K x b ∧ 0 < r * x) hm) (Local.model C)))
    (hm : Local.Sub.MapsInto (heightMap k h) (placeSub _ isShapeProperty_isTransverse P)
      (slicedWallSubOn K)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.restrictMap (heightMap k h) _ _ hm)
      (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hr : ∀ r : ℝ, IsOpen (Set.ofPred (onSide r P)) := fun r ↦
    hP.inter (isOpen_lt continuous_const (continuous_const.mul
      ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))))
  have hr' : ∀ r : ℝ, IsOpen (Set.ofPred fun z : ℝ × (Fin (k + 1 + 1) → ℝ) ↦
      K z.1 z.2 ∧ 0 < r * z.1) := fun r ↦
    hK.inter (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hle : Local.Sub.union (placeSub _ isShapeProperty_isTransverse (onSide 1 P))
      (placeSub _ isShapeProperty_isTransverse (onSide (-1) P)) ≤
        placeSub _ isShapeProperty_isTransverse P :=
    fun _ _ _ hz ↦ hz.elim (fun h ↦ ⟨h.1, fun q ↦ (h.2 q).1⟩) fun h ↦ ⟨h.1, fun q ↦ (h.2 q).1⟩
  have hle' : Local.Sub.union (slicedWallSubOn fun x b ↦ K x b ∧ 0 < 1 * x)
      (slicedWallSubOn fun x b ↦ K x b ∧ 0 < (-1) * x) ≤ slicedWallSubOn K :=
    fun _ _ _ hz ↦ hz.elim (fun h ↦ ⟨h.1, h.2.1, fun q ↦ (h.2.2 q).1⟩)
      fun h ↦ ⟨h.1, h.2.1, fun q ↦ (h.2.2 q).1⟩
  have hnot : ∀ x : ℝ, 0 < 1 * x → 0 < (-1) * x → False := fun x a b ↦ by linarith
  have hmi : ∀ r : ℝ, Local.Sub.MapsInto (heightMap k h)
      (placeSub _ isShapeProperty_isTransverse (onSide r P))
      (slicedWallSubOn fun x b ↦ K x b ∧ 0 < r * x) := fun r ↦
    mapsInto_heightMap h (fun z hz h0 ↦ absurd h0 (hx z hz.1)) fun z hz ↦ ⟨hPK z hz.1, hz.2⟩
  refine CobordismGeneral.Values.isWeakEquivalence_precomp_restrictMap_union
    (Local.isInjectivelyFibrant_model hT) (heightMap k h)
    (s₁₂ := placeSub _ isShapeProperty_isTransverse fun z ↦ onSide 1 P z ∧ onSide (-1) P z)
    (t₁₂ := Local.Sub.inter (slicedWallSubOn fun x b ↦ K x b ∧ 0 < 1 * x)
      (slicedWallSubOn fun x b ↦ K x b ∧ 0 < (-1) * x))
    (inter_placeSub _ _).symm rfl hle hle'
    ((isLocal_union_placeSub (hr 1) (hr (-1)) hP (fun _ z _ hz h0 ↦ absurd h0 (hx z hz)) hle
      fun σ p hp ↦ (pos_or_pos (hx _ hp)).imp (fun h ↦ ⟨hp, h⟩) fun h ↦ ⟨hp, h⟩).isWeakEquivalence
        hT)
    ((isLocal_union_slicedWallSubOn (hr' 1) (hr' (-1)) hK hle' fun σ p hp ↦
      (pos_or_pos (hKx _ _ hp.2)).imp (fun h ↦ ⟨hp.2, h⟩) fun h ↦ ⟨hp.2, h⟩).isWeakEquivalence hT)
    (hmi 1) (hmi (-1)) ?_ hm (hside 1 one_ne_zero (hmi 1))
    (hside (-1) (neg_ne_zero.2 one_ne_zero) (hmi (-1))) ?_
  · intro d L z hz
    exact ⟨hmi 1 z ⟨hz.1, fun q ↦ (hz.2 q).1⟩, hmi (-1) z ⟨hz.1, fun q ↦ (hz.2 q).2⟩⟩
  · refine isWeakEquivalence_precomp_restrictMap_of_forall_not hC _
      (Q := fun z ↦ slicePlace (fun x b ↦ K x b ∧ 0 < 1 * x) z ∧
        slicePlace (fun x b ↦ K x b ∧ 0 < (-1) * x) z)
      (fun z hz ↦ hnot _ hz.1.2 hz.2.2) (fun z hz ↦ hnot _ hz.1.2.2 hz.2.2.2) rfl ?_ _
    rw [← inter_placeSub, slicePlaceSub_eq, slicePlaceSub_eq]

end TwoSides

/-- Off the wall a height of the sign of one gives the upper half, and that is all of it. -/
theorem inWallHalf_iff_of_ne_zero {x : ℝ} (hx : x ≠ 0) (δ : ℝ) (b : Fin (k + 1 + 1) → ℝ) :
    InWallHalf δ x b ↔
      0 < δ * b (heightIndex k) ∨ ∃ i, b ((heightIndex k).succAbove i) ≠ 0 := by
  rw [inWallHalf_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (⟨a, ha⟩ | ⟨-, hl⟩)
    · exact ⟨a.castSucc, by rwa [heightIndex_succAbove_castSucc]⟩
    · exact ⟨Fin.last k, by rwa [heightIndex_succAbove_last]⟩
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr ⟨hx, by rwa [heightIndex_succAbove_last] at hi⟩
    | cast a => exact Or.inl ⟨a, by rwa [heightIndex_succAbove_castSucc] at hi⟩

/-- Off the wall both halves are the last times off the axis of the height. -/
theorem inWallHalf_and_iff_of_ne_zero {x : ℝ} (hx : x ≠ 0) (b : Fin (k + 1 + 1) → ℝ) :
    InWallHalf (-1) x b ∧ InWallHalf 1 x b ↔ ∃ i, b ((heightIndex k).succAbove i) ≠ 0 := by
  rw [inWallHalf_iff_of_ne_zero hx, inWallHalf_iff_of_ne_zero hx]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim (fun a ↦ h₂.elim (fun a' ↦ absurd a' (by linarith)) id) id,
    fun h ↦ ⟨Or.inr h, Or.inr h⟩⟩

/-- Tilted last times have a height of the sign of one. -/
theorem inWallHalf_tiltedTimes (x : ℝ) (v : Fin (k + 1) → Ambient (k + 1)) :
    InWallHalf 1 x (tiltedTimes 1 v) :=
  (inWallHalf_iff 1 _ _).2 (Or.inl (by rw [tiltedTimes_height]; norm_num))

variable (k) in
/-- **The tilt of the regular walls into the overlap.** -/
def baseTilt : (baseSub k).toDiagram ⟶ (slicedWallSubOn (InBothHalves (k := k))).toDiagram :=
  Local.Sub.restrictMap (heightMap k one_ne_zero) (baseSub k) (slicedWallSubOn InBothHalves)
    (mapsInto_heightMap one_ne_zero (fun _ hz h0 ↦ (hz h0).1) fun z hz ↦ by
      refine ⟨inWallHalf_tiltedTimes _ _, or_iff_not_imp_left.2 fun h0 ↦ ?_⟩
      obtain ⟨-, hs⟩ := isRegularPair_iff.1 (hz (not_not.1 h0))
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs.ne'
      refine (inWallHalf_iff (-1) _ _).2 (Or.inr (Or.inl ⟨a, ?_⟩))
      rw [← heightIndex_succAbove_castSucc]
      simp only [tiltedTimes, Fin.insertNth_apply_succAbove]
      exact fun e ↦ ha (by simp [lastTimes, e]))

/-- The two side conditions of bordisms off the wall give those on that side. -/
theorem placeSub_onSide_eq {r : ℝ} :
    placeSub (frameType (k + 1) (k + 1)) isShapeProperty_isTransverse
        (onSide r fun z ↦ wallCoord z.1 ≠ 0) = sideOf (frameType (k + 1) (k + 1)) r :=
  Local.Sub.ext fun _ ↦ ⟨fun h q ↦ (h.2 q).2, fun h ↦
    ⟨fun p hp h0 ↦ absurd (h ⟨p, hp⟩) (by simp [wallCoord] at h0; simp [onSideOf, h0]),
      fun q ↦ ⟨right_ne_zero_of_mul (h q).ne', h q⟩⟩⟩

/-- Those without critical points too. -/
theorem placeSub_onSide_regular_eq {r : ℝ} :
    placeSub (frameType (k + 1) (k + 1)) isShapeProperty_isTransverse
        (onSide r fun z ↦ wallCoord z.1 ≠ 0 ∧ lastTimes z.2 ≠ 0) = sideRegular k r := by
  refine Local.Sub.ext fun {d L} z ↦ ?_
  let σ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _
    (fun i ↦ (d.2.unop i).len) L.unop := z
  refine ⟨fun h ↦ ⟨fun q ↦ (h.2 q).2,
      (isRegular_iff_lastTimes_ne_zero σ).2 fun q ↦ (h.2 q).1.2⟩,
    fun h ↦ ⟨(placeSub_onSide_eq.ge _ h.1).1, fun q ↦ ⟨⟨right_ne_zero_of_mul (h.1 q).ne',
      (isRegular_iff_lastTimes_ne_zero σ).1 h.2 q⟩, h.1 q⟩⟩⟩

/-- Sliced walls of one side in the upper half are that half of the side. -/
theorem slicedWallSubOn_side_eq {r : ℝ} :
    slicedWallSubOn (fun x b ↦ (x ≠ 0 ∧ InWallHalf (k := k) 1 x b) ∧ 0 < r * x) =
      sideHalf k r 1 := by
  refine Local.Sub.ext fun _ ↦ ⟨fun h ↦ ⟨fun q ↦ (h.2.2 q).2, fun q ↦
      (inWallHalf_iff_of_ne_zero (h.2.2 q).1.1 1 _).1 (h.2.2 q).1.2⟩, fun h ↦ ?_⟩
  have hx := fun q ↦ right_ne_zero_of_mul (h.1 q).ne'
  exact ⟨fun p hp h0 ↦ absurd h0 (hx ⟨p, hp⟩), fun q h0 ↦ absurd h0 (hx q), fun q ↦
    ⟨⟨hx q, (inWallHalf_iff_of_ne_zero (hx q) 1 _).2 (h.2 q)⟩, h.1 q⟩⟩

/-- Sliced walls of one side in both halves are the overlap of the side. -/
theorem slicedWallSubOn_side_overlap_eq {r : ℝ} :
    slicedWallSubOn (fun x b ↦ (x ≠ 0 ∧ InWallHalf (k := k) (-1) x b ∧ InWallHalf 1 x b) ∧
      0 < r * x) = sideHeightOverlap k r := by
  refine Local.Sub.ext fun _ ↦ ⟨fun h ↦ ⟨fun q ↦ (h.2.2 q).2, fun q ↦
      (inWallHalf_and_iff_of_ne_zero (h.2.2 q).1.1 _).1 (h.2.2 q).1.2⟩, fun h ↦ ?_⟩
  have hx := fun q ↦ right_ne_zero_of_mul (h.1 q).ne'
  exact ⟨fun p hp h0 ↦ absurd h0 (hx ⟨p, hp⟩), fun q h0 ↦ absurd h0 (hx q), fun q ↦
    ⟨⟨hx q, (inWallHalf_and_iff_of_ne_zero (hx q) _).2 (h.2 q)⟩, h.1 q⟩⟩

section Overlap

variable {j : ℕ}

/-- On the regular walls the tilt is the tilt of regular walls. -/
theorem toRegularClass_restrictMap
    (hm : Local.Sub.MapsInto (heightMap k one_ne_zero) (regularClass fun _ _ ↦ True)
      (halvesOverlap k)) :
    toRegularClass (fun _ _ ↦ True) ≫ Local.Sub.restrictMap (heightMap k one_ne_zero) _ _ hm =
      regularWallTilt k one_ne_zero := by
  refine (cancel_mono (halvesOverlap k).ι).1 (NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ ?_))
  let σ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _
    (fun i ↦ (d.2.unop i).len) L.unop :=
    (((toRegularClass fun _ _ ↦ True).app d).app L z).1
  exact StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦
    value_heightHalfTilt one_ne_zero σ ⟨p, hp⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 1)}
  (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (hwlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1), IsSymmetricMonoidalComplete D →
    HasDuals D → HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing j D))
  (hwtop : HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 1) C))
  (hflow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1), IsSymmetricMonoidalComplete D →
    HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (j + 1) D))
  (hftop : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (j + 1 + 1) C))

include hC in
/-- On each side the tilt into the upper half is a weak equivalence at every index. -/
theorem isWeakEquivalence_precomp_baseTilt_side {r : ℝ} (hr : r ≠ 0)
    (hm : Local.Sub.MapsInto (heightMap (j + 1) one_ne_zero)
      (placeSub _ isShapeProperty_isTransverse (onSide r fun z ↦ wallCoord z.1 ≠ 0))
      (slicedWallSubOn fun x b ↦ (x ≠ 0 ∧ InWallHalf 1 x b) ∧ 0 < r * x)) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.restrictMap _ _ _ hm) (Local.model C)) := by
  have hW := (CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_sideTilt_app (k := j + 1)
    (one_ne_zero (α := ℝ)) hr)).isWeakEquivalence (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have key : ∀ (a : Local.Sub (Opens.fieldBord (frameType (j + 1 + 1) (j + 1 + 1))))
      (b : Local.Sub (Opens.fieldBord (slicedType (j + 1 + 1))))
      (_ : a = sideOf _ r) (_ : b = sideHalf (j + 1) r 1) (hab : Local.Sub.MapsInto _ a b),
      Canon.IsWeakEquivalence (mapSpace.precomp
        (Local.Sub.restrictMap (heightMap (j + 1) one_ne_zero) a b hab) (Local.model C)) := by
    rintro a b rfl rfl hab
    exact hW
  exact key _ _ placeSub_onSide_eq slicedWallSubOn_side_eq hm

include hC hd hflow hftop in
/-- On each side the tilt of the regular ones into both halves is seen as an equivalence. -/
theorem isWeakEquivalence_precomp_baseTilt_sideRegular {r : ℝ} (hr : r ≠ 0)
    (hm : Local.Sub.MapsInto (heightMap (j + 1) one_ne_zero)
      (placeSub _ isShapeProperty_isTransverse
        (onSide r fun z ↦ wallCoord z.1 ≠ 0 ∧ lastTimes z.2 ≠ 0))
      (slicedWallSubOn fun x b ↦
        (x ≠ 0 ∧ InWallHalf (-1) x b ∧ InWallHalf 1 x b) ∧ 0 < r * x)) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.restrictMap _ _ _ hm) (Local.model C)) := by
  have hW := isWeakEquivalence_precomp_sideOverlapTilt (k := j + 1) (one_ne_zero (α := ℝ)) hr
    j.succ_pos hflow hC hd hftop
  have key : ∀ (a : Local.Sub (Opens.fieldBord (frameType (j + 1 + 1) (j + 1 + 1))))
      (b : Local.Sub (Opens.fieldBord (slicedType (j + 1 + 1))))
      (_ : a = sideRegular (j + 1) r) (_ : b = sideHeightOverlap (j + 1) r)
      (hab : Local.Sub.MapsInto _ a b),
      Canon.IsWeakEquivalence (mapSpace.precomp
        (Local.Sub.restrictMap (heightMap (j + 1) one_ne_zero) a b hab) (Local.model C)) := by
    rintro a b rfl rfl hab
    exact hW
  exact key _ _ placeSub_onSide_regular_eq slicedWallSubOn_side_overlap_eq hm

include hC hd hwlow hwtop hflow hftop in
/-- **Targets with duals see the tilt of the regular walls into the overlap as an equivalence.** -/
theorem isWeakEquivalence_precomp_baseTilt :
    Canon.IsWeakEquivalence (mapSpace.precomp (baseTilt (j + 1)) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hx : Continuous fun z : Ambient (j + 1 + 1) ×
      (frameType (j + 1 + 1) (j + 1 + 1)).Value ↦ wallCoord z.1 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_fst)
  have hb : Continuous fun z : Ambient (j + 1 + 1) ×
      (frameType (j + 1 + 1) (j + 1 + 1)).Value ↦ lastTimes z.2 :=
    continuous_pi fun i ↦ (continuous_apply (Fin.last (j + 1))).comp
      (continuous_snd.comp ((continuous_apply i).comp continuous_snd))
  have hne : IsOpen (Set.ofPred fun z : ℝ × (Fin (j + 1 + 1 + 1) → ℝ) ↦ z.1 ≠ 0) :=
    isOpen_ne_fun continuous_fst continuous_const
  have hPo : IsOpen (Set.ofPred fun z : Ambient (j + 1 + 1) ×
      (frameType (j + 1 + 1) (j + 1 + 1)).Value ↦ wallCoord z.1 ≠ 0 ∧ lastTimes z.2 ≠ 0) :=
    (isOpen_ne_fun hx continuous_const).inter (isOpen_ne_fun hb continuous_const)
  let A := regularClass (n := j + 1) fun _ _ ↦ True
  let U := placeSub (frameType (j + 1 + 1) (j + 1 + 1)) isShapeProperty_isTransverse
    fun z ↦ wallCoord z.1 ≠ 0
  let B := halvesOverlap (j + 1)
  let V := slicedWallSubOn fun x b ↦ x ≠ 0 ∧ InWallHalf (k := j + 1) 1 x b
  have hA : Local.Sub.MapsInto (heightMap (j + 1) one_ne_zero) A B :=
    mapsInto_heightMap one_ne_zero (fun _ hz h0 ↦ (hz.1 h0).1) fun z hz ↦ by
      refine (bandColour_ne_zero_iff 1 _ _).1 ?_
      change wallColour _ (tiltedTimes 1 z.2 ∘ (heightIndex (j + 1)).succAbove) ≠ 0
      rw [show tiltedTimes 1 z.2 ∘ (heightIndex (j + 1)).succAbove = lastTimes z.2 from
        funext fun i ↦ by simp [tiltedTimes, lastTimes]]
      by_cases h0 : wallCoord z.1 = 0
      · rw [h0]
        exact (hz.1 h0).wallColour_ne_zero
      · exact wallColour_ne_zero h0 hz.2.1
  have hhalf : ∀ z : Ambient (j + 1 + 1) × (frameType (j + 1 + 1) (j + 1 + 1)).Value,
      InWallHalf 1 (wallCoord z.1) (tiltedTimes 1 z.2) := fun z ↦ inWallHalf_tiltedTimes _ _
  have hU : Local.Sub.MapsInto (heightMap (j + 1) one_ne_zero) U V :=
    mapsInto_heightMap one_ne_zero (fun _ hz h0 ↦ absurd h0 hz) fun z hz ↦ ⟨hz, hhalf z⟩
  have hboth : ∀ z : Ambient (j + 1 + 1) × (frameType (j + 1 + 1) (j + 1 + 1)).Value,
      wallCoord z.1 ≠ 0 ∧ lastTimes z.2 ≠ 0 →
        wallCoord z.1 ≠ 0 ∧ InWallHalf (-1) (wallCoord z.1) (tiltedTimes 1 z.2) ∧
          InWallHalf 1 (wallCoord z.1) (tiltedTimes 1 z.2) := fun z hz ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz.2
    exact ⟨hz.1, (inWallHalf_and_iff_of_ne_zero hz.1 _).2
      ⟨i, by simp only [tiltedTimes, Fin.insertNth_apply_succAbove]; exact hi⟩⟩
  have hUR := isWeakEquivalence_precomp_heightMap_offWall (k := j + 1) one_ne_zero hC hPo
    (fun _ h ↦ h.1) (K := fun x b ↦ x ≠ 0 ∧ InWallHalf (-1) x b ∧ InWallHalf 1 x b)
    (hne.inter ((isOpen_inWallHalf (-1)).inter (isOpen_inWallHalf 1)))
    (fun _ _ h ↦ h.1) hboth
    (fun r hr hm ↦ isWeakEquivalence_precomp_baseTilt_sideRegular hC hd hflow hftop hr hm)
    (mapsInto_heightMap one_ne_zero (fun _ hz h0 ↦ absurd h0 hz.1) hboth)
  have hUW := isWeakEquivalence_precomp_heightMap_offWall (k := j + 1) one_ne_zero hC
    (isOpen_ne_fun hx continuous_const) (fun _ h ↦ h)
    (K := fun x b ↦ x ≠ 0 ∧ InWallHalf 1 x b) (hne.inter (isOpen_inWallHalf 1))
    (fun _ _ h ↦ h.1) (fun z hz ↦ ⟨hz, hhalf z⟩)
    (fun r hr hm ↦ isWeakEquivalence_precomp_baseTilt_side hC hr hm) hU
  have := isIso_toRegularClass (n := j + 1) fun _ _ ↦ True
  have hAW : Canon.IsWeakEquivalence (mapSpace.precomp
      (Local.Sub.restrictMap (heightMap (j + 1) one_ne_zero) A B hA) (Local.model C)) := by
    refine (Canon.IsWeakEquivalence.comp_iff_left ((CobordismLow.Local.isLocal_of_isIso
      (toRegularClass (n := j + 1) fun _ _ ↦ True)).isWeakEquivalence hT)).1 ?_
    rw [← Canon.mapSpace.precomp_comp, toRegularClass_restrictMap hA]
    exact isWeakEquivalence_precomp_regularWallTilt one_ne_zero hC hd hwlow hwtop hflow hftop
  have hle : Local.Sub.union A U ≤ baseSub (j + 1) := fun _ _ _ hz ↦ hz.elim
    (fun h ↦ regularClass_le_baseSub _ _ h) fun h ↦ ⟨h.1, fun q h0 ↦ absurd h0 (h.2 q)⟩
  have hle' : Local.Sub.union B V ≤ slicedWallSubOn InBothHalves := fun _ _ _ hz ↦ hz.elim
    (fun h ↦ ⟨h.1, h.2.1, fun q ↦ ⟨(h.2.2 q).2, Or.inr (h.2.2 q).1⟩⟩)
    fun h ↦ ⟨h.1, h.2.1, fun q ↦ ⟨(h.2.2 q).2, Or.inl (h.2.2 q).1⟩⟩
  refine CobordismGeneral.Values.isWeakEquivalence_precomp_restrictMap_union
    (Local.isInjectivelyFibrant_model hT) (heightMap (j + 1) one_ne_zero) (s₁ := A) (s₂ := U)
    (s₁₂ := placeSub _ isShapeProperty_isTransverse fun z ↦
      wallCoord z.1 ≠ 0 ∧ lastTimes z.2 ≠ 0)
    (t₁ := B) (t₂ := V)
    (t₁₂ := slicedWallSubOn fun x b ↦ x ≠ 0 ∧ InWallHalf (-1) x b ∧ InWallHalf 1 x b)
    ?_ ?_ hle hle' ?_ ?_ hA hU
    (mapsInto_heightMap one_ne_zero (fun _ hz h0 ↦ absurd h0 hz.1) hboth)
    (fun {d L} z hz ↦ (((baseTilt (j + 1)).app d).app L ⟨z, hz⟩).2) hAW hUW hUR
  · refine Eq.trans ?_ (inter_placeSub _ _).symm
    exact Local.Sub.ext fun _ ↦
      ⟨fun h ↦ ⟨h.1, fun p ↦ ⟨⟨fun h0 ↦ absurd h0 (h.2 p).1, (h.2 p).2, trivial⟩, (h.2 p).1⟩⟩,
        fun h ↦ ⟨h.1, fun p ↦ ⟨(h.2 p).2, (h.2 p).1.2.1⟩⟩⟩
  · exact Local.Sub.ext fun _ ↦
      ⟨fun h ↦ ⟨⟨h.1, h.2.1, fun q ↦ (h.2.2 q).2⟩, h.1, h.2.1,
          fun q ↦ ⟨(h.2.2 q).1, (h.2.2 q).2.2⟩⟩,
        fun h ↦ ⟨h.1.1, h.1.2.1, fun q ↦ ⟨(h.2.2.2 q).1, h.1.2.2 q⟩⟩⟩
  · exact (isLocal_union_placeSub
      (isOpen_regularPlace (fun _ _ ↦ True) isOpen_univ) (isOpen_ne_fun hx continuous_const)
      isOpen_basePlace
      crossesWall_basePlace hle fun σ p hp ↦
        (eq_or_ne (wallCoord p.1.1) 0).imp (fun h0 ↦ ⟨hp, (hp h0).ne_zero, trivial⟩) id
      ).isWeakEquivalence hT
  · exact (isLocal_union_slicedWallSubOn
      (K := fun x b ↦ InWallHalf (k := j + 1) (-1) x b ∧ InWallHalf 1 x b)
      (L := fun x b ↦ x ≠ 0 ∧ InWallHalf (k := j + 1) 1 x b)
      (M := InBothHalves (k := j + 1))
      ((isOpen_inWallHalf (-1)).inter (isOpen_inWallHalf 1))
      (hne.inter (isOpen_inWallHalf 1))
      ((isOpen_inWallHalf 1).inter (hne.union (isOpen_inWallHalf (-1)))) hle' fun σ p hp ↦
        (eq_or_ne (wallCoord p.1.1) 0).imp
          (fun h0 ↦ ⟨hp.2.2.resolve_left fun h ↦ h h0, hp.2.1⟩) fun h0 ↦ ⟨h0, hp.2.1⟩
      ).isWeakEquivalence hT

end Overlap

end CobordismProgram.Walls
