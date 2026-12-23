import Canon.CobordismProgram.Wall.Proofs.Base.Halves
import Canon.CobordismProgram.Wall.Proofs.Base.PairTurn
import Canon.CobordismProgram.Wall.Proofs.OffWall.Halves
import Canon.CobordismProgram.Wall.Proofs.Sides.Evaluation

/-!
# The lower part as framed bordisms with walls

The lower part allows critical points off the wall.  On one side of the wall the products of the
tilts carry the translated point to the translated point with two vectors of its frame turned,
so when framed field theories in both dimensions are objects, targets with duals do not see these
critical points.  Hence they see the lower part as the framed bordisms with walls.

## Main definitions

* `CobordismProgram.Walls.InSideHalf r`: a half on one side.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_precomp_sideClass`: on one side.
* `CobordismProgram.Walls.isWeakEquivalence_precomp_lowerWallMap`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.Sub Local.Sub.homOfLE Local.IsLocal Local.model
  Local.isTarget_of_isSymmetricMonoidalComplete Opens.value objectIndex)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Slices (forgetLast lastTimes suspFrame suspBase suspension slicedType)
open CobordismGeneral.Values (graphVector)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ} {r : ℝ}

/-- The lower half on one side. -/
def InSideHalf (r x : ℝ) (b : Fin (k + 1 + 1) → ℝ) : Prop :=
  InWallHalf (-1) x b ∧ 0 < r * x

/-- Sliced walls of the lower half on one side are that half of the side. -/
theorem slicedWallSubOn_inSideHalf_eq :
    slicedWallSubOn (InSideHalf (k := k) r) = sideHalf k r (-1) := by
  refine Local.Sub.ext fun _ ↦ ⟨fun h ↦ ⟨fun q ↦ (h.2.2 q).2, fun q ↦
      (inWallHalf_iff_of_ne_zero (right_ne_zero_of_mul (h.2.2 q).2.ne') (-1) _).1 (h.2.2 q).1⟩,
    fun h ↦ ?_⟩
  have hx := fun q ↦ right_ne_zero_of_mul (h.1 q).ne'
  exact ⟨fun p hp h0 ↦ absurd h0 (hx ⟨p, hp⟩), fun q h0 ↦ absurd h0 (hx q), fun q ↦
    ⟨(inWallHalf_iff_of_ne_zero (hx q) (-1) _).2 (h.2 q), h.1 q⟩⟩

/-- Their products are on the side. -/
theorem regularClass_inSideHalf_le :
    regularClass (InSideHalf (k := k) r) ≤ sideOf (frameType (k + 1 + 1) (k + 1 + 1)) r :=
  fun _ _ _ h q ↦ (h.2 q).2.2.2

variable (k r) in
/-- The framed bordisms of one side into the products of the lower half on that side. -/
def sideClassMap : forgetLast (k + 1) ⋙ (sideOf (frameType (k + 1) (k + 1)) r).toDiagram ⟶
    (regularClass (InSideHalf (k := k) r)).toDiagram :=
  Functor.whiskerLeft (forgetLast (k + 1))
      (sideTilt k r (neg_ne_zero.2 one_ne_zero) ≫
        Local.Sub.homOfLE slicedWallSubOn_inSideHalf_eq.ge) ≫
    wallProduct (InSideHalf r)

/-- The frames of products with the interval. -/
theorem value_suspension {n m : ℕ} {d : Fin (n + 1) → SimplexCategory} {L : SimplexCategoryᵒᵖ}
    (z : ((forgetLast n ⋙ CobordismLow.Opens.fieldBord (slicedType n)).obj
      (CobordismLow.Local.Index.mk m d)).obj L) {p : Point (n + 1) L.unop.len}
    (hp : p ∈ ((((suspension ≫ (CobordismGeneral.Assembly.framesIso (n + 1)).hom).app
      (CobordismLow.Local.Index.mk m d)).app L z :
        StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m
          (fun i ↦ (d i).len) L.unop)).family.total) :
    Opens.value (((suspension ≫ (CobordismGeneral.Assembly.framesIso (n + 1)).hom).app
      (CobordismLow.Local.Index.mk m d)).app L z :
        StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m
          (fun i ↦ (d i).len) L.unop) ⟨p, hp⟩ =
      suspFrame (Opens.value (z : StructuredFamily (fieldStructure (slicedType n)) m
          (fun i ↦ (d i.castSucc).len) L.unop)
        (suspBase (k := fun i ↦ (d i).len)
          (z : StructuredFamily (fieldStructure (slicedType n)) m
            (fun i ↦ (d i.castSucc).len) L.unop).family ⟨p, hp⟩)) :=
  rfl

/-- The coefficients of the turn of the last two vectors. -/
abbrev lowerTurn : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]

/-- They are independent. -/
theorem det_lowerTurn : lowerTurn.det ≠ 0 := by norm_num [Matrix.det_fin_two]

/-- The height is not the last index. -/
theorem heightIndex_ne_last : heightIndex k ≠ Fin.last (k + 1) :=
  Fin.castSucc_ne_last _

/-- The product of the tilt of the standard frame has its last two vectors turned. -/
theorem suspFrame_heightTilt_standard :
    suspFrame (heightTilt (-1) (neg_ne_zero.2 one_ne_zero)
        (fun i : Fin (k + 1) ↦ ((0, Pi.single i 1) : Canon.Bordism.Ambient (k + 1)))) =
      pairTurned (heightIndex k) (Fin.last (k + 1)) lowerTurn
        fun i ↦ ((0, Pi.single i 1) : Canon.Bordism.Ambient (k + 1 + 1)) := by
  let v : Fin (k + 1) → Canon.Bordism.Ambient (k + 1) := fun i ↦ (0, Pi.single i 1)
  have hb : ∀ i, tiltedTimes (-1) v ((heightIndex k).succAbove i) =
      (Pi.single i 1 : Fin (k + 1) → ℝ) (Fin.last k) := fun i ↦ by
    simp [tiltedTimes, v]
  have hg : graphVector (heightIndex k) (tiltedTimes (-1) v) v (heightIndex k) =
      v (Fin.last k) := by
    rw [CobordismGeneral.Values.graphVector_self, tiltedTimes_height]
    simp [hb, Pi.single_apply, ite_smul]
  funext j
  change CobordismGeneral.Slices.upVec (graphVector (heightIndex k) (tiltedTimes (-1) v) v j)
    (tiltedTimes (-1) v j) = _
  rcases eq_or_ne j (Fin.last (k + 1)) with rfl | hl
  · rw [pairTurned_right, ← heightIndex_succAbove_last,
      CobordismGeneral.Values.graphVector_succAbove, hb, heightIndex_succAbove_last]
    ext i
    · simp [v, CobordismGeneral.Slices.upVec]
    · induction i using Fin.lastCases with
      | last => simp [v, CobordismGeneral.Slices.upVec, lowerTurn]
      | cast i =>
        simp [v, CobordismGeneral.Slices.upVec, lowerTurn, Pi.single_apply, Fin.castSucc_ne_last,
          Fin.castSucc_inj]
  rcases eq_or_ne j (heightIndex k) with rfl | hh
  · rw [pairTurned_left _ heightIndex_ne_last, hg, tiltedTimes_height]
    ext i
    · simp [v, CobordismGeneral.Slices.upVec]
    · induction i using Fin.lastCases with
      | last =>
        simp [v, CobordismGeneral.Slices.upVec, lowerTurn, (heightIndex_ne_last (k := k)).symm]
      | cast i =>
        simp [v, CobordismGeneral.Slices.upVec, lowerTurn, Pi.single_apply, Fin.castSucc_ne_last,
          Fin.castSucc_inj]
  · rw [pairTurned_of_ne _ _ _ hh hl]
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hh
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (show a ≠ Fin.last k from fun e ↦
      hl (e ▸ heightIndex_succAbove_last))
    rw [CobordismGeneral.Values.graphVector_succAbove, hb]
    ext i
    · simp [v, CobordismGeneral.Slices.upVec]
    · rw [heightIndex_succAbove_castSucc]
      induction i using Fin.lastCases with
      | last =>
        simp [v, CobordismGeneral.Slices.upVec, (Fin.castSucc_ne_last _).symm]
      | cast i =>
        simp [v, CobordismGeneral.Slices.upVec, Pi.single_apply, Fin.castSucc_inj]

variable (hr : r ≠ 0)

/-- **The translated point goes to the translated point with turned frame.** -/
theorem sideClassMap_sidePoint :
    ((regularClass (InSideHalf (k := k) r)).ι.app (objectIndex (k + 1 + 1))).app (op ⦋0⦌)
        (((sideClassMap k r).app (objectIndex (k + 1 + 1))).app (op ⦋0⦌) (sidePoint (k + 1) hr)) =
      ((pairTurn (heightIndex_ne_last (k := k)) det_lowerTurn).app
          (objectIndex (k + 1 + 1))).app (op ⦋0⦌)
        (((sideOf (frameType (k + 1 + 1) (k + 1 + 1)) r).ι.app (objectIndex (k + 1 + 1))).app
          (op ⦋0⦌) (sidePoint (k + 1 + 1) hr)) := by
  let σ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) 1
    (fun _ : Fin (k + 1) ↦ 0) ⦋0⦌ := (sidePoint (k + 1) hr).1
  let w : ((forgetLast (k + 1) ⋙ CobordismLow.Opens.fieldBord (slicedType (k + 1))).obj
      (objectIndex (k + 1 + 1))) _⦋0⦌ :=
    (((heightHalfTilt k (ε := -1) (neg_ne_zero.2 one_ne_zero)).app (objectIndex (k + 1))).app
      (op ⦋0⦌) σ).1
  have hw : ((regularClass (InSideHalf (k := k) r)).ι.app (objectIndex (k + 1 + 1))).app (op ⦋0⦌)
      (((sideClassMap k r).app (objectIndex (k + 1 + 1))).app (op ⦋0⦌) (sidePoint (k + 1) hr)) =
      ((suspension ≫ (CobordismGeneral.Assembly.framesIso (k + 1 + 1)).hom).app
        (objectIndex (k + 1 + 1))).app (op ⦋0⦌) w := rfl
  rw [hw]
  refine StructuredFamily.eq_of_value_eq (suspBordism_sidePoint (k + 1) hr) fun p hp hp' ↦ ?_
  let q : σ.family.total :=
    suspBase (k := fun _ : Fin (k + 1 + 1) ↦ 0) σ.family ⟨p, hp⟩
  refine (value_suspension (d := fun _ ↦ ⦋0⦌) w hp).trans ?_
  refine (congrArg suspFrame (value_heightHalfTilt (d := objectIndex (k + 1)) (L := op ⦋0⦌)
    _ σ q)).trans ?_
  refine Eq.trans ?_ (congrArg (pairTurned (heightIndex k) (Fin.last (k + 1)) lowerTurn)
    (value_sidePoint (k + 1 + 1) hr ⟨p, hp'⟩).symm)
  have hv : (Opens.value σ q : Fin (k + 1) → Canon.Bordism.Ambient (k + 1)) =
      fun i ↦ ((0, Pi.single i 1) : Canon.Bordism.Ambient (k + 1)) :=
    value_sidePoint (k + 1) hr q
  exact (congrArg (fun v ↦ suspFrame (heightTilt (-1) (neg_ne_zero.2 one_ne_zero) v)) hv).trans
    suspFrame_heightTilt_standard

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1 + 1)}
  (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1), IsSymmetricMonoidalComplete D →
    HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (k + 1) D))
  (htop : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (k + 1 + 1) C))

include hr hC hd hlow htop in
/-- **On one side targets with duals do not see critical points of the last time.** -/
theorem isWeakEquivalence_precomp_sideClass :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Local.Sub.homOfLE (regularClass_inSideHalf_le (k := k) (r := r))) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hG : Canon.IsWeakEquivalence (mapSpace.precomp (sideClassMap k r) (Local.model C)) := by
    rw [sideClassMap, Canon.mapSpace.precomp_comp]
    exact ((isLocal_wallProduct _).isWeakEquivalence hT).comp
      (CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast
        ((CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_sideTilt_app
          (k := k) (neg_ne_zero.2 (one_ne_zero (α := ℝ))) hr)).comp
            (isLocal_homOfLE_of_eq _ slicedWallSubOn_inSideHalf_eq.symm)) hC)
  have hι : Canon.IsWeakEquivalence (mapSpace.precomp
      (sideOf (frameType (k + 1 + 1) (k + 1 + 1)) r).ι (Local.model C)) :=
    (isLocal_sideOf_ι hr).isWeakEquivalence hT
  have e : sideClassMap k r ≫ Local.Sub.homOfLE regularClass_inSideHalf_le ≫
      (sideOf (frameType (k + 1 + 1) (k + 1 + 1)) r).ι =
      sideClassMap k r ≫ (regularClass (InSideHalf (k := k) r)).ι := rfl
  have hF : Canon.IsWeakEquivalence (mapSpace.precomp
      (sideClassMap k r ≫ (regularClass (InSideHalf (k := k) r)).ι) (Local.model C)) := by
    refine CobordismGeneral.Values.isWeakEquivalence_precomp_of_vertex _
      (d := objectIndex (k + 1 + 1)) (sidePoint (k + 1) hr)
      (isWeakEquivalence_precomp_sidePoint_read (k + 1) hr k.succ_pos hC hd hlow) ?_
    have hy : ((sideClassMap k r ≫ (regularClass (InSideHalf (k := k) r)).ι).app
        (objectIndex (k + 1 + 1))).app (op ⦋0⦌) (sidePoint (k + 1) hr) = _ :=
      sideClassMap_sidePoint hr
    rw [hy, ← CobordismGeneral.Slices.elementMap_comp,
      Canon.mapSpace.precomp_comp, ← CobordismGeneral.Slices.elementMap_comp,
      Canon.mapSpace.precomp_comp]
    have := isIso_pairTurn (heightIndex_ne_last (k := k)) det_lowerTurn
    exact ((CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence hT).comp
      (hι.comp (isWeakEquivalence_precomp_sidePoint (k + 1 + 1) hr C hC htop))
  rw [← e, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp] at hF
  exact (Canon.IsWeakEquivalence.comp_iff_right hι).1
    ((Canon.IsWeakEquivalence.comp_iff_left hG).1 hF)

omit hr

variable (r) in
/-- The lower half or a side. -/
def halfOrSide (z : Canon.Bordism.Ambient (k + 1 + 1) ×
    (frameType (k + 1 + 1) (k + 1 + 1)).Value) : Prop :=
  regularPlace (InWallHalf (-1)) z ∨ onSidePlace r z

/-- On one side they make the half of that side. -/
theorem inter_onSidePlace_regularPlace :
    regularClass (InSideHalf (k := k) r) =
      Local.Sub.inter (placeSub (frameType (k + 1 + 1) (k + 1 + 1)) isShapeProperty_isTransverse
        (onSidePlace r)) (regularClass (InWallHalf (-1))) := by
  refine Eq.trans ?_ (inter_placeSub _ _).symm
  exact Local.Sub.ext fun _ ↦
    ⟨fun h ↦ ⟨h.1, fun q ↦ ⟨(h.2 q).2.2.2, (h.2 q).1, (h.2 q).2.1, (h.2 q).2.2.1⟩⟩,
      fun h ↦ ⟨h.1, fun q ↦ ⟨(h.2 q).2.1, (h.2 q).2.2.1, (h.2 q).2.2.2, (h.2 q).1⟩⟩⟩

/-- The condition of the lower half or a side is open. -/
theorem isOpen_halfOrSide : IsOpen (Set.ofPred (halfOrSide (k := k) r)) :=
  (isOpen_regularPlace _ (isOpen_inWallHalf (-1))).union
    (isOpen_lt continuous_const (continuous_const.mul
      ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))))

/-- It lets the last vector leave the wall. -/
theorem crossesWall_halfOrSide : CrossesWall (halfOrSide (k := k) r) :=
  crossesWall_basePlace.mono fun z h ↦ h.elim (fun h ↦ h.1) fun h h0 ↦
    absurd h0 (right_ne_zero_of_mul (show 0 < r * wallCoord z.1 from h).ne')

include hC hd hlow htop in
/-- **Targets with duals see the lower part as the regular walls in the lower half.** -/
theorem isWeakEquivalence_precomp_regularClass_le_lowerBase :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Local.Sub.homOfLE (regularClass_le_lowerBase (k := k))) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let D := frameType (k + 1 + 1) (k + 1 + 1)
  let R := regularClass (InWallHalf (k := k) (-1))
  let S := fun r ↦ placeSub D isShapeProperty_isTransverse (onSidePlace r)
  let A := placeSub D isShapeProperty_isTransverse (halfOrSide (k := k) 1)
  have hS : ∀ r : ℝ, IsOpen (Set.ofPred (onSidePlace (n := k + 1 + 1) r)) := fun r ↦
    isOpen_lt continuous_const (continuous_const.mul
      ((continuous_apply 0).comp (continuous_fst.comp continuous_fst)))
  have key : ∀ {s t u : Local.Sub (CobordismLow.Opens.fieldBord D)} (hst : s ≤ t) (hsu : s ≤ u),
      t = u → Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hst) (Local.model C)) →
        Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hsu) (Local.model C)) := by
    rintro s t u hst hsu rfl h
    exact h
  have hside : ∀ r : ℝ, r ≠ 0 → ∀ hle : regularClass (InSideHalf (k := k) r) ≤ S r,
      Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hle) (Local.model C)) :=
    fun r hr hle ↦ key regularClass_inSideHalf_le hle (placeSub_onSidePlace r _).symm
      (isWeakEquivalence_precomp_sideClass hr hC hd hlow htop)
  have hleS : ∀ r, regularClass (InSideHalf (k := k) r) ≤ S r := fun r _ _ _ h ↦
    ⟨h.1, fun q ↦ (h.2 q).2.2.2⟩
  have h₁ := CobordismProgram.OffWall.isWeakEquivalence_precomp_union hT (hleS 1)
    (Local.Sub.le_union_right (S 1) R) inter_onSidePlace_regularPlace rfl
    (hside 1 one_ne_zero (hleS 1))
  have hu₁ : Local.Sub.union (S 1) R ≤ A := fun _ _ _ hz ↦ hz.elim
    (fun h ↦ ⟨h.1, fun q ↦ Or.inr (h.2 q)⟩) fun h ↦ ⟨h.1, fun q ↦ Or.inl (h.2 q)⟩
  have l₁ := (isLocal_union_placeSub (hS 1) (isOpen_regularPlace _ (isOpen_inWallHalf (-1)))
    isOpen_halfOrSide crossesWall_halfOrSide hu₁ fun σ p hp ↦ hp.symm).isWeakEquivalence hT
  have hi : regularClass (InSideHalf (k := k) (-1)) = Local.Sub.inter (S (-1)) A := by
    refine inter_onSidePlace_regularPlace.trans ?_
    refine Local.Sub.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.1, fun q ↦ Or.inl (h.2.2 q)⟩, fun h ↦
      ⟨h.1, h.2.1, fun q ↦ (h.2.2 q).resolve_right fun e ↦ ?_⟩⟩
    have e₁ : 0 < (-1 : ℝ) * _ := h.1.2 q
    have e₂ : 0 < (1 : ℝ) * _ := e
    linarith
  have h₂ := CobordismProgram.OffWall.isWeakEquivalence_precomp_union hT (hleS (-1))
    (Local.Sub.le_union_right (S (-1)) A) hi rfl
    (hside (-1) (neg_ne_zero.2 one_ne_zero) (hleS (-1)))
  have hu₂ : Local.Sub.union (S (-1)) A ≤ lowerBase k := fun _ _ _ hz ↦ hz.elim
    (fun h ↦ ⟨h.1, fun q ↦
      have hx := right_ne_zero_of_mul (show 0 < (-1 : ℝ) * _ from h.2 q).ne'
      ⟨fun h0 ↦ absurd h0 hx, Or.inl hx⟩⟩)
    fun h ↦ ⟨h.1, fun q ↦ (h.2 q).elim (fun e ↦ ⟨e.1, Or.inr e.2.2⟩) fun e ↦
      have hx := right_ne_zero_of_mul (show 0 < (1 : ℝ) * _ from e).ne'
      ⟨fun h0 ↦ absurd h0 hx, Or.inl hx⟩⟩
  have hM : CrossesWall (lowerPlace (k := k)) := crossesWall_basePlace.mono fun _ h ↦ h.1
  have l₂ := (isLocal_union_placeSub (hS (-1)) isOpen_halfOrSide isOpen_lowerPlace hM hu₂
    fun σ p hp ↦ (eq_or_ne (wallCoord (atPlace σ p).1) 0).elim
      (fun h0 ↦ Or.inr (Or.inl ⟨hp.1, (hp.1 h0).ne_zero, hp.2.resolve_left fun h ↦ h h0⟩))
      fun h0 ↦ (pos_or_pos h0).symm.imp id Or.inr).isWeakEquivalence hT
  have h := l₂.comp (h₂.comp (l₁.comp h₁))
  rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
    ← Canon.mapSpace.precomp_comp, Local.Sub.homOfLE_comp, Local.Sub.homOfLE_comp,
    Local.Sub.homOfLE_comp] at h
  exact h

include hC hd hlow htop in
/-- **Targets with duals see the lower part as the framed bordisms with walls.** -/
theorem isWeakEquivalence_precomp_lowerWallMap :
    Canon.IsWeakEquivalence (mapSpace.precomp (lowerWallMap k) (Local.model C)) := by
  rw [lowerWallMap, lowerProduct, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
  exact ((isWeakEquivalence_precomp_regularClass_le_lowerBase hC hd hlow htop).comp
      ((isLocal_wallProduct _).isWeakEquivalence
        (Local.isTarget_of_isSymmetricMonoidalComplete hC))).comp
    (CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast (isLocal_halfWallTilt k _) hC)

end CobordismProgram.Walls
