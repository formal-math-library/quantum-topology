import Canon.CobordismLow.DimensionOne.Proofs.Cells.DiscreteCell
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowPairing
import Canon.CobordismProgram.Wall.Proofs.Base.SideTilts
import Canon.CobordismProgram.Wall.Proofs.Base.Two.ElbowUniversal

/-!
# Pairings off the wall

On one side of the wall and where the height of the last times is positive the sliced walls read
as framed bordisms, by their tangential vector off the height, and theories see them so.  So a
pairing there goes to universal pairings when the lists of its framed curves are those of the
pairing of two points with the points exchanged.

## Main definitions

* `CobordismProgram.Walls.risingHalf r`: the sliced values on a side with positive height.
* `CobordismProgram.Walls.sideFrame r`: their framed bordisms.

## Main results

* `CobordismProgram.Walls.isUniversalPairing_of_lists`
* `CobordismProgram.Walls.exists_π₀_mk_precomp_sideFrame`
* `CobordismProgram.Walls.isUniversalPairing_offWall`
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.Index Local.model IsDualizable
  Local.isTarget_of_isSymmetricMonoidalComplete)
open CobordismLow.Opens (fieldBord valueSub value valueSub_mono)
open CobordismLow.DimensionOne.Lists (listsDiagram)
open CobordismLow.DimensionOne (dualBase baseToList toListBord openBord openBordι
  framesFieldIso IsUniversalArrow levelsOf pairingHom pairingPoints IsGoodPairing
  isSymmetricMonoidal_model)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Values (Height partType ofPart isIso_ofPart height_map initFrame tiltHeight
  halfSub)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- A value at the diagram of a pairing with universal arrow and dualizable first point. -/
abbrev IsUniversalPairing (hC : IsSymmetricMonoidalComplete C)
    (Z : (mapSpace dualBase (Local.model C)) _⦋0⦌) : Prop :=
  IsUniversalArrow (levelsOf (Local.model C)) (pairingHom Z) ∧
    IsDualizable (isSymmetricMonoidal_model hC)
      (NUpleSimplicialSpace.objMap
        ((levelsOf (Local.model C)).map CobordismLow.DimensionOne.Labels.pr₀) (pairingPoints Z))

/-- Exchanging the points twice changes nothing. -/
theorem swapBase_swapBase : swapBase ≫ swapBase = 𝟙 dualBase := by
  have e : swapIndex ≫ swapIndex = 𝟙 _ :=
    Prod.ext (SegalGamma.hom_ext (by decide)) (Category.id_comp _)
  have e' : CobordismLow.Local.corepMap (𝟙 (CobordismLow.DimensionOne.Index.mk 2 0)) = 𝟙 _ :=
    NatTrans.ext (funext fun d ↦ by ext l f; exact Category.id_comp f)
  have hp : dualBase.points ≫ swapBase ≫ swapBase = dualBase.points := by
    rw [← Category.assoc, points_swapBase, Category.assoc, points_swapBase, ← Category.assoc,
      CobordismLow.Local.corepMap_comp, e, e', Category.id_comp]
  have hu : dualBase.unit ≫ swapBase ≫ swapBase = dualBase.unit := by
    rw [← Category.assoc, unit_swapBase, unit_swapBase]
  have ha : dualBase.arrow ≫ swapBase ≫ swapBase = dualBase.arrow := by
    rw [← Category.assoc, arrow_swapBase, arrow_swapBase]
  refine Limits.pushout.hom_ext (ha.trans (Category.comp_id _).symm) (Limits.coprod.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).symm.trans
      ((hp.trans (Category.comp_id _).symm).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans
      ((hu.trans (Category.comp_id _).symm).trans (Category.assoc _ _ _))

/-- **Theories with the lists of the pairing of two points, exchanged, are universal pairings.** -/
theorem isUniversalPairing_of_π₀_eq (hC : IsSymmetricMonoidalComplete C)
    (y : (mapSpace dualBase (Local.model C)) _⦋0⦌)
    (φ : (mapSpace listsDiagram (Local.model C)) _⦋0⦌)
    (h : SSet.π₀.mk ((mapSpace.precomp swapBase (Local.model C)).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((mapSpace.precomp baseToList (Local.model C)).app (op ⦋0⦌) φ)) :
    IsUniversalPairing hC y := by
  let θ := fun F : CobordismLow.DimensionOne.Diagram ↦
    HigherCat.Bridge.coherentNatIso F (Functor.uncurry.obj C)
  let W := (θ listsDiagram).inv.app (op ⦋0⦌) φ
  let z := (mapSpace.precomp swapBase (Local.model C)).app (op ⦋0⦌) y
  let g := (θ dualBase).inv.app (op ⦋0⦌) z
  have hg : (θ dualBase).hom.app (op ⦋0⦌) g = z := Iso.inv_hom_id_app_apply _ _ _
  have hW : (θ dualBase).hom.app (op ⦋0⦌)
      ((coherentNat.precomp baseToList _).app (op ⦋0⦌) W) =
      (mapSpace.precomp baseToList (Local.model C)).app (op ⦋0⦌) φ :=
    (CobordismLow.DimensionOne.coherentNatIso_precomp_apply baseToList W).trans
      (congrArg ((mapSpace.precomp baseToList (Local.model C)).app (op ⦋0⦌))
        (Iso.inv_hom_id_app_apply _ _ _))
  have hgood : IsGoodPairing hC g := by
    refine (CobordismLow.DimensionOne.isGoodPairing_iff_of_π₀_eq hC ?_).2
      (CobordismLow.DimensionOne.isGoodPairing_precomp_baseToList hC W)
    have h' := congrArg (SSet.mapπ₀ (θ dualBase).inv) (h.trans (congrArg SSet.π₀.mk hW.symm))
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    exact h'.trans (congrArg SSet.π₀.mk (Iso.hom_inv_id_app_apply _ _ _))
  have hd := CobordismLow.DimensionOne.isDualizable_pairingPoints hC g hgood
  have hu := hgood.2
  rw [hg] at hd
  rw [show (HigherCat.Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).hom.app
    (op ⦋0⦌) g = z from hg] at hu
  have hs := isUniversalArrow_swapBase z (isSymmetricMonoidal_model hC) hu hd
  have e : (mapSpace.precomp swapBase (Local.model C)).app (op ⦋0⦌) z = y := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Canon.mapSpace.precomp_comp swapBase swapBase (Local.model C)).symm (op ⦋0⦌)) y).trans ?_
    rw [swapBase_swapBase, Canon.mapSpace.precomp_id]
    rfl
  rwa [e] at hs

/-- **A diagram whose theories see it as the open curves** sends a pairing with the lists of the
exchanged pairing of two points to universal pairings. -/
theorem isUniversalPairing_of_lists (hC : IsSymmetricMonoidalComplete C) {q : dualBase ⟶ openBord}
    {e : CobordismLow.DimensionOne.Lists.Name ≃ CobordismLow.DimensionOne.Lists.Name}
    (hq : swapBase ≫ q ≫ toListBord =
      baseToList ≫ CobordismLow.DimensionOne.Lists.renameLists e)
    {y : (mapSpace dualBase (Local.model C)) _⦋0⦌}
    (Z : (mapSpace openBord (Local.model C)) _⦋0⦌)
    (h : SSet.π₀.mk y =
      SSet.π₀.mk ((mapSpace.precomp q (Local.model C)).app (op ⦋0⦌) Z)) :
    IsUniversalPairing hC y := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  obtain ⟨c, hc⟩ := ((CobordismLow.Local.isLocal_of_levelwise
      CobordismLow.DimensionOne.isWeakEquivalence_toListBord_app).isWeakEquivalence
        hT).bijective_mapπ₀.2 (SSet.π₀.mk Z)
  obtain ⟨φ, rfl⟩ := SSet.π₀.mk_surjective c
  refine isUniversalPairing_of_π₀_eq hC y ((mapSpace.precomp
    (CobordismLow.DimensionOne.Lists.renameLists e) (Local.model C)).app (op ⦋0⦌) φ) ?_
  rw [← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk]
  have h' := congrArg (SSet.mapπ₀ (mapSpace.precomp (swapBase ≫ q) (Local.model C))) hc.symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  refine Eq.trans ?_ (h'.trans (congrArg SSet.π₀.mk ?_))
  · rw [Canon.mapSpace.precomp_comp]
    rfl
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Canon.mapSpace.precomp_comp (swapBase ≫ q) toListBord (Local.model C)).symm (op ⦋0⦌))
        φ).trans ?_
    rw [Category.assoc, hq, Canon.mapSpace.precomp_comp]
    rfl

section Frames

variable (k : ℕ) (r : ℝ)

/-- **The sliced values on a side with positive height.** -/
def risingHalf : Local.Sub (fieldBord (slicedType (k + 1))) :=
  Local.Sub.inter (sideOf (slicedType (k + 1)) r)
    (valueSub (slicedType (k + 1)) fun v ↦ 0 < v.2.1 (heightIndex k))

/-- They are among the half of the side. -/
theorem risingHalf_le_sideHalf : risingHalf k r ≤ sideHalf k r 1 :=
  fun _ _ _ h ↦ ⟨h.1, fun q ↦ Or.inl (lt_of_lt_of_eq (h.2 q) (one_mul _).symm)⟩

/-- The height carried to the last index. -/
def risingSwap : (risingHalf k r).toDiagram ⟶
    (valueSub (slicedType (k + 1)) (Height 1)).toDiagram :=
  Local.Sub.restrictMap (permuteIndices (heightSwap k)) _ _ fun {d L} ρ hρ p ↦ by
    let y : (slicedType (k + 1)).Value :=
      value (ρ : StructuredFamily (fieldStructure (slicedType (k + 1))) _ _ L.unop) ⟨p.1, p.2⟩
    show 0 < 1 * y.2.1 (heightSwap k (Fin.last (k + 1)))
    rw [show heightSwap k (Fin.last (k + 1)) = heightIndex k from Equiv.swap_apply_right _ _,
      one_mul]
    exact hρ.2 ⟨p.1, p.2⟩

/-- The same, as fields valued in the height. -/
def risingPart : (risingHalf k r).toDiagram ⟶
    fieldBord (partType (slicedType (k + 1)) (Height 1) (height_map 1)) :=
  have := isIso_ofPart (slicedType (k + 1)) (Height 1) (height_map 1) (Height 1) fun _ h ↦ h
  risingSwap k r ≫ inv (ofPart (slicedType (k + 1)) (Height 1) (height_map 1) (Height 1)) ≫
    (valueSub (partType (slicedType (k + 1)) (Height 1) (height_map 1)) fun x ↦ Height 1 x.1).ι

/-- **The framed bordisms of the sliced values with positive height.** -/
def sideFrame : (risingHalf k r).toDiagram ⟶ fieldBord (frameType (k + 1) (k + 1)) :=
  risingPart k r ≫ initFrame k 1

/-- Bordisms valued in the height, in the half at the height. -/
def partHalf : fieldBord (partType (slicedType (k + 1)) (Height 1) (height_map 1)) ⟶
    (heightHalf k 1).toDiagram :=
  Local.Sub.lift (𝟙 _) (valueSub (partType (slicedType (k + 1)) (Height 1) (height_map 1))
      fun x ↦ Height 1 x.1) (fun {_ _} z p ↦ (value (D := partType (slicedType (k + 1))
        (Height 1) (height_map 1)) z p).2) ≫
    ofPart (slicedType (k + 1)) (Height 1) (height_map 1) (Height 1) ≫
      Local.Sub.homOfLE (valueSub_mono (D := slicedType (k + 1)) fun _ hx ↦ Or.inl hx) ≫
        swapHalf k 1

/-- In the half they are the sliced values they come from. -/
theorem risingPart_partHalf : risingPart k r ≫ partHalf k =
    Local.Sub.homOfLE (risingHalf_le_sideHalf k r) ≫
      Local.Sub.homOfLE (show sideHalf k r 1 ≤ heightHalf k 1 from
        Local.Sub.inter_le_right _ _) := by
  have := isIso_ofPart (slicedType (k + 1)) (Height 1) (height_map 1) (Height 1) fun _ h ↦ h
  let P := valueSub (partType (slicedType (k + 1)) (Height 1) (height_map 1))
    fun x ↦ Height 1 x.1
  have e : P.ι ≫ Local.Sub.lift (𝟙 _) P (fun {_ _} z p ↦
      (value (D := partType (slicedType (k + 1)) (Height 1) (height_map 1)) z p).2) = 𝟙 _ :=
    (cancel_mono P.ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (P.ι ≫ ·) (Local.Sub.lift_ι _ P _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
  rw [risingPart, partHalf]
  simp only [Category.assoc]
  rw [reassoc_of% e, IsIso.inv_hom_id_assoc, ← cancel_mono (heightHalf k 1).ι]
  have h2 : permuteIndices (heightSwap k) ≫ permuteIndices (heightSwap k) = 𝟙 _ :=
    (congrArg (permuteIndices (heightSwap k) ≫ permuteIndices ·)
      (show heightSwap k = (heightSwap k).symm from (Equiv.symm_swap _ _).symm)).trans
        (permuteIndices_comp_symm (heightSwap k))
  exact congrArg ((risingHalf k r).ι ≫ ·) h2 |>.trans (Category.comp_id _)

variable {k r}

/-- The initial frame of the tilt is the frame. -/
theorem tiltHeight_initFrame :
    tiltHeight k 1 one_ne_zero ≫ initFrame k 1 = 𝟙 (fieldBord (frameType (k + 1) (k + 1))) := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_)
  refine StructuredFamily.eq_of_value_eq ?_ fun p hp _ ↦ funext fun a ↦ ?_
  · rfl
  · exact Fin.snoc_castSucc (α := fun _ ↦ Ambient (k + 1)) _ _ a

/-- **Theories on a side are theories of the frames of the values with positive height.** -/
theorem exists_π₀_mk_precomp_sideFrame {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)}
    (hC : IsSymmetricMonoidalComplete C) (hr : r ≠ 0)
    (Z : (mapSpace (sideHalf k r 1).toDiagram (Local.model C)) _⦋0⦌) :
    ∃ Z' : (mapSpace (fieldBord (frameType (k + 1) (k + 1))) (Local.model C)) _⦋0⦌,
      SSet.π₀.mk ((mapSpace.precomp (Local.Sub.homOfLE (risingHalf_le_sideHalf k r))
          (Local.model C)).app (op ⦋0⦌) Z) =
        SSet.π₀.mk ((mapSpace.precomp (sideFrame k r) (Local.model C)).app (op ⦋0⦌) Z') := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hle : sideHalf k r 1 ≤ heightHalf k 1 := Local.Sub.inter_le_right _ _
  have hι : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hle) (Local.model C)) :=
    (CobordismLow.Local.isLocal_of_levelwise (fun d ↦
      OffWall.isWeakEquivalence_homOfLE_half hr (heightHalf k 1) (fun _ _ hz p ↦ by
        obtain ⟨q, hq⟩ := exists_snd_value_shiftFamily p
        rw [hq]
        exact hz q) d)).isWeakEquivalence hT
  obtain ⟨c, hc⟩ := hι.bijective_mapπ₀.2 (SSet.π₀.mk Z)
  obtain ⟨Z₁, rfl⟩ := SSet.π₀.mk_surjective c
  let Y := (mapSpace.precomp (partHalf k) (Local.model C)).app (op ⦋0⦌) Z₁
  have ht : Canon.IsWeakEquivalence
      (mapSpace.precomp (tiltHeight k 1 one_ne_zero) (Local.model C)) :=
    (CobordismLow.Local.isLocal_of_levelwise fun d ↦
      CobordismGeneral.Values.isWeakEquivalence_tiltHeight_app 1 one_ne_zero d).isWeakEquivalence hT
  let Z' := (mapSpace.precomp (tiltHeight k 1 one_ne_zero) (Local.model C)).app (op ⦋0⦌) Y
  refine ⟨Z', ?_⟩
  have hY : SSet.π₀.mk ((mapSpace.precomp (initFrame k 1) (Local.model C)).app (op ⦋0⦌) Z') =
      SSet.π₀.mk Y := by
    refine ht.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (Canon.mapSpace.precomp_comp (tiltHeight k 1 one_ne_zero) (initFrame k 1)
        (Local.model C)).symm (op ⦋0⦌)) Z').trans ?_)
    rw [tiltHeight_initFrame, Canon.mapSpace.precomp_id]
    rfl
  have h₁ := congrArg (SSet.mapπ₀ (mapSpace.precomp (risingPart k r) (Local.model C))) hY
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁
  rw [sideFrame, Canon.mapSpace.precomp_comp]
  refine Eq.trans ?_ h₁.symm
  have h₂ := congrArg (SSet.mapπ₀ (mapSpace.precomp
    (Local.Sub.homOfLE (risingHalf_le_sideHalf k r)) (Local.model C))) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    ← Canon.mapSpace.precomp_comp] at h₂
  refine h₂.symm.trans ?_
  exact congrArg SSet.π₀.mk ((ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg (fun f ↦ mapSpace.precomp f (Local.model C)) (risingPart_partHalf k r).symm).trans
      (Canon.mapSpace.precomp_comp (risingPart k r) (partHalf k) (Local.model C))) (op ⦋0⦌)) Z₁))

/-- **A pairing of rising curves on a side with the lists of the exchanged pairing of two points
goes to universal pairings.** -/
theorem isUniversalPairing_offWall (hC : IsSymmetricMonoidalComplete C) {r : ℝ} (hr : r ≠ 0)
    {p : dualBase ⟶ (risingHalf 0 r).toDiagram} {q : dualBase ⟶ openBord}
    (hpq : p ≫ sideFrame 0 r = q ≫ openBordι ≫ framesFieldIso.hom)
    {e : CobordismLow.DimensionOne.Lists.Name ≃ CobordismLow.DimensionOne.Lists.Name}
    (hq : swapBase ≫ q ≫ toListBord =
      baseToList ≫ CobordismLow.DimensionOne.Lists.renameLists e)
    (Z : (mapSpace (sideHalf 0 r 1).toDiagram (Local.model C)) _⦋0⦌) :
    IsUniversalPairing hC ((mapSpace.precomp (p ≫ Local.Sub.homOfLE (risingHalf_le_sideHalf 0 r))
      (Local.model C)).app (op ⦋0⦌) Z) := by
  obtain ⟨Z', hZ⟩ := exists_π₀_mk_precomp_sideFrame hC hr Z
  refine isUniversalPairing_of_lists hC hq
    ((mapSpace.precomp (openBordι ≫ framesFieldIso.hom) (Local.model C)).app (op ⦋0⦌) Z') ?_
  have h := congrArg (SSet.mapπ₀ (mapSpace.precomp p (Local.model C))) hZ
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, hpq,
    Canon.mapSpace.precomp_comp q] at h
  exact h

end Frames

end CobordismProgram.Walls
