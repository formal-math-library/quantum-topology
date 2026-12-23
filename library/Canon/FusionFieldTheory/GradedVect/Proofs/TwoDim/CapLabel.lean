/-
The component of the cap of a theory of lists at an object of a tensor category.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerComplete
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.GoodBend
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Generators
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SeparableTarget
import Canon.FusionFieldTheory.Proofs.Boundary.ListCircle
import Canon.Lemmas.FusionFieldTheory.Dualizable.StandardPairing

/-!
# The cap at an object of a tensor category

Read in the model of the truncation to one direction, the value of the cap of a theory of lists is
the evaluation of an exact pairing at its value at the positive point, up to isomorphisms. When
this value is the object of a tensor category `C` of a presentation, the evaluation of `C` gives
such a pairing, and composing with isomorphisms does not move the component of a morphism among
the edges. So the value of the cap is in the component of the edge of the evaluation of `C`.

## Main results

* `FusionFieldTheory.levelReading_toModelCells`: cells of the target read in the levels.
* `FusionFieldTheory.π₀_mk_familyValue_capFamily`: **the component of the cap**.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart (familyValue cellPlace)
open CobordismLow.DimensionOne (levelsOf modelUnit)
open CobordismLow.DimensionOne.Lists
open CobordismLow.Slices (forgetLast appendLast appendLastAdjunction levelReading readAt
  columnArrow)
open CobordismLow.Local (model)
open CobordismLow.DualLink (hoArrow_homMk)
open FusionFieldTheory.Dualizable (truncOne truncLevel oneArr)

noncomputable section

namespace FusionFieldTheory

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- An index of the levels of the truncation as an index of the cells of degree one. -/
abbrev levelCellIndex (a : SimplexCategory) :
    truncLevel ((consFunctor 0).obj (a, zeroIndex 0)) ⟶ (cellIndexFunctor 1 3).obj (a, ⦋0⦌) :=
  fun j ↦ match j with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
    | ⟨2, _⟩ => 𝟙 _

/-- Cells of the target, read through the model in the levels of the truncation to one direction,
are their images in the model of that truncation. -/
theorem levelReading_toModelCells (a : ℕ) (x : levelPoint ((A.obj (1 : ℕ)).cells 1) a) :
    ((levelReading (A ⋙ truncation 2 1) (1 : ℕ)).app (op ⦋a⦌)).app (op ⦋0⦌)
        (mapPoint (SeparablePart.toModelCells A) x) =
      (((modelUnit (truncOne A)).app (1 : ℕ)).app
          (op ((consFunctor 0).obj (⦋a⦌, zeroIndex 0)))).app (op ⦋0⦌)
        (((A.obj (1 : ℕ)).map (levelCellIndex ⦋a⦌).op).app (op ⦋0⦌) x) := by
  let C₂ := A ⋙ truncation 2 1
  let Y := Functor.uncurry.obj C₂
  let k : CobordismLow.Local.Index 1 := ((1 : ℕ), op ((consFunctor 0).obj (⦋a⦌, zeroIndex 0)))
  let m : (Y.obj (CobordismLow.Local.Index.mk 1 ((cellIndexFunctor 1 2).obj (⦋a⦌, ⦋0⦌)))) _⦋0⦌ :=
    mapPoint (Dualizable.truncationCells (A.obj (1 : ℕ))).hom x
  show (readAt C₂ k).app (op ⦋0⦌) (((model C₂).map
    (columnArrow ((1 : ℕ) : SegalGamma) ⦋a⦌)).app (op ⦋0⦌)
      (((Canon.InjectiveReplacement.unit Y).app _).app (op ⦋0⦌) m)) = _
  rw [← NatTrans.comp_app_apply ((Canon.InjectiveReplacement.unit Y).app _),
    ← (Canon.InjectiveReplacement.unit Y).naturality, NatTrans.comp_app_apply]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (Canon.InjectiveReplacement.whiskerLeft_unit_reindex appendLast Y) k) (op ⦋0⦌)) _).trans ?_
  refine congrArg (((Canon.InjectiveReplacement.unit (appendLast ⋙ Y)).app k).app (op ⦋0⦌)) ?_
  show ((Y.map (columnArrow ((1 : ℕ) : SegalGamma) ⦋a⦌)).app (op ⦋0⦌)) m = _
  dsimp only [m, Y, C₂, columnArrow, Dualizable.truncationCells]
  simp only [Functor.uncurry_obj_map]
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  refine (Dualizable.map_map_point (A.obj (1 : ℕ))
    ((appendZeroFunctor 2 1).map (CobordismLow.Slices.columnIndex ⦋a⦌))
    (Dualizable.truncationIndex.hom.app (⦋a⦌, ⦋0⦌)) x).trans ?_
  exact congrArg (fun φ ↦ ((A.obj (1 : ℕ)).map (Quiver.Hom.op φ)).app (op ⦋0⦌) x)
    (Dualizable.hom_three_ext (Category.comp_id (𝟙 ⦋a⦌))
      (Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _)
      (Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _))

/-- Reading in the levels of the truncation is a levelwise weak equivalence. -/
theorem isWeakEquivalence_levelReading (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (m : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    Canon.IsWeakEquivalence ((levelReading C m).app a) := by
  have : IsIso (columnArrow m a.unop) := by
    have : ∀ i, IsIso (CobordismLow.Slices.columnIndex a.unop i) := fun i ↦
      match i with
      | ⟨0, _⟩ => inferInstanceAs (IsIso (𝟙 a.unop))
      | ⟨1, _⟩ => inferInstanceAs (IsIso (𝟙 (⦋0⦌ : SimplexCategory)))
    have : IsIso (CobordismLow.Slices.columnIndex a.unop) :=
      ⟨fun i ↦ inv (CobordismLow.Slices.columnIndex a.unop i),
        funext fun i ↦ IsIso.hom_inv_id (CobordismLow.Slices.columnIndex a.unop i),
        funext fun i ↦ IsIso.inv_hom_id (CobordismLow.Slices.columnIndex a.unop i)⟩
    exact (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 m)),
      isIso_op (CobordismLow.Slices.columnIndex a.unop)⟩
  have : IsIso ((model C).map (columnArrow m a.unop)) :=
    Functor.map_isIso _ _
  exact (Canon.IsWeakEquivalence.of_isIso ((model C).map
    (columnArrow m a.unop))).comp
    (Bridge.isLevelwiseWeakEquivalence_reindex appendLast _ _)

/-- A morphism in the middle of a composite. -/
private theorem comp_middle {W : Type*} [Category W] {a b c d e f g h : W} (θ : a ⟶ b)
    (β : b ⟶ c) (m : c ⟶ d) (s : d ⟶ e) (F : e ⟶ f) (t : f ⟶ g) (υ : g ⟶ h) :
    θ ≫ β ≫ (m ≫ s ≫ F ≫ t) ≫ υ = (θ ≫ β ≫ m ≫ s) ≫ F ≫ (t ≫ υ) := by
  simp

variable {k : Type} [Field k] [PerfectField k] (P : TCPresentation k A)

/-- **The component of the cap.** When a theory of lists in the model of the truncation to two
directions has at the positive point the object of a tensor category `C`, its cap is in the
component of the edge of the evaluation of `C`. -/
theorem π₀_mk_familyValue_capFamily (hA : IsSymmetricMonoidalComplete A)
    {C E : FinTensorCat.{0, 0, 1} k} [IsSemisimple C.carrier] [IsSemisimple C.mop.carrier]
    (T : FinTensorCat.Product C C.mop E)
    (z : forgetLast ⋙ listsDiagram ⟶ model (A ⋙ truncation 2 1))
    {a b : Name} (hab : a ≠ b)
    (hz : SSet.π₀.mk (familyValue z (singlePoint true a)) =
      SSet.π₀.mk (mapPoint (SeparablePart.toModelCells A)
        (Dualizable.objMark (A.obj (1 : ℕ)) (P.obj C)))) :
    SSet.π₀.mk (familyValue z (capFamily hab)) =
      SSet.π₀.mk (mapPoint (SeparablePart.toModelCells A)
        (mapPoint (pinnedι ((A.obj (1 : ℕ)).cells 1)) (oneArr P T.evaluation).edge)) := by
  let C₂ := A ⋙ truncation 2 1
  have hT := Dualizable.isSymmetricMonoidalComplete_truncOne hA
  have hG := CobordismLow.DimensionOne.isSymmetricMonoidalComplete_model hT
  let _ := (hoSymmMonoidal hT.1).1
  let _ := (hoSymmMonoidal hT.1).2
  let _ := (hoSymmMonoidal hG.1).1
  let _ := (hoSymmMonoidal hG.1).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hG.1
  -- the theory of lists in the levels
  let f : listsDiagram ⟶ model (truncOne A) :=
    (appendLastAdjunction.whiskerLeft SSet.{0}).homEquiv _ _ z ≫
      Canon.InjectiveReplacement.reindex appendLast (Functor.uncurry.obj C₂)
  let z' : listsGamma ⟶ levelsOf (model (truncOne A)) := Functor.curry.map f
  have hcell : ∀ {j : ℕ} (F : Family 1 j), familyCell z' F =
      ((levelReading C₂ (1 : ℕ)).app (op ⦋j⦌)).app (op ⦋0⦌) (familyValue z F) := by
    intro j F
    let d : CobordismLow.Local.Index 1 :=
      ((1 : ℕ), op ((consFunctor 0).obj (⦋j⦌, zeroIndex 0)))
    let u := appendLastAdjunction.unit.app d
    let v : forgetLast.obj (cellPlace 1 j) ⟶ forgetLast.obj (appendLast.obj d) :=
      forgetLast.map (columnArrow ((1 : ℕ) : SegalGamma) ⦋j⦌)
    show (readAt C₂ d).app (op ⦋0⦌) ((z.app (appendLast.obj d)).app (op ⦋0⦌)
      ((listsDiagram.map u).app (op ⦋0⦌) (ComposableArrows.mk₀ F))) = _
    refine congrArg ((readAt C₂ d).app (op ⦋0⦌)) ?_
    refine Eq.trans (congrArg ((z.app (appendLast.obj d)).app (op ⦋0⦌)) ?_)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (z.naturality (columnArrow ((1 : ℕ) : SegalGamma) ⦋j⦌)) (op ⦋0⦌)) (ComposableArrows.mk₀ F))
    refine ComposableArrows.ext₀
      (F := (listsDiagram.map u).app (op ⦋0⦌) (ComposableArrows.mk₀ F))
      (G := (listsDiagram.map v).app (op ⦋0⦌) (ComposableArrows.mk₀ F)) ?_
    show F.pull (labelMap u.1) (u.2.unop 0).toOrderHom =
      F.pull (labelMap v.1) (v.2.unop 0).toOrderHom
    refine congrArg (fun θ : ⦋j⦌ ⟶ ⦋j⦌ ↦ F.pull (labelMap (𝟙 _)) θ.toOrderHom) ?_
    show ((CobordismLow.Slices.initAppendAdjunction 1).counit.app (unop d.2)) 0 =
      (𝟙 ⦋j⦌ : ⦋j⦌ ⟶ ⦋j⦌)
    rw [CobordismLow.Slices.initAppendAdjunction, eqToHom_app, Functor.eqToHom_proj]
    exact eqToHom_refl _ rfl
  -- the monoidal reading and its image in the levels
  obtain ⟨R, hpt, hone⟩ :=
    Dualizable.exists_monoidalReading P hA (hoSymmMonoidal_nonempty_comparisons hT.1)
  obtain ⟨E', ⟨T'⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.mop C
  obtain ⟨n, hn₁, hn₂⟩ := Dualizable.exists_evaluation_transitive T
  obtain ⟨m, hm₁, hm₂⟩ := Dualizable.exists_coevaluation_transitive T'
  obtain ⟨e, σ, -, hev⟩ := R.exists_exactPairing (X := C.mop) (Y := C) T T' T.evaluation
    T'.coevaluation n hn₁ hn₂ m hm₁ hm₂
  let Φ := hoCat.map ((modelUnit (truncOne A)).app (1 : ℕ))
  obtain ⟨br⟩ := InducedComparisons.nonempty_braided_map
    (hoSymmMonoidal_nonempty_comparisons hT.1) hT.1 ⟨h⟩ (modelUnit (truncOne A))
  let _ : Φ.Braided := br
  let _ : ExactPairing (R.pt C.mop) (R.pt C) := e
  let _ : ExactPairing (R.pt C) (R.pt C.mop) := BraidedCategory.exactPairing_swap _ _
  let p : ExactPairing (Φ.obj (R.pt C)) (Φ.obj (R.pt C.mop)) :=
    Functor.Monoidal.mapExactPairing Φ _ _
  -- the positive point
  have hpoint : SSet.π₀.mk (familyObj z' (singlePoint true a)) =
      SSet.π₀.mk (Φ.obj (R.pt C)).as := by
    let X := A.obj (1 : ℕ)
    let L := (levelsOf (model (truncOne A))).obj (1 : ℕ)
    have hread : ∀ y : L.Obj, CobordismLow.Slices.readObj (L.objZero y) = y := fun y ↦
      HigherBord.objZero_injective L (CobordismLow.Slices.objZero_readObj _)
    rw [← hread (familyObj z' _), ← hread (Φ.obj (R.pt C)).as]
    refine π₀_mk_app_eq (L.map CobordismLow.Slices.fromZero.op) ?_
    rw [objZero_familyObj, hcell]
    refine (π₀_mk_app_eq ((levelReading C₂ (1 : ℕ)).app (op ⦋0⦌)) hz).trans ?_
    let ψ : truncLevel ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ⟶ zeroIndex 3 :=
      levelCellIndex ⦋0⦌ ≫ toZero _
    refine Eq.trans ?_ (congrArg SSet.π₀.mk
      (CobordismLow.DualLink.zeroSliceFunctor_map_objZero _ (R.pt C).as))
    refine (congrArg SSet.π₀.mk ((levelReading_toModelCells 0 _).trans (congrArg
      ((((modelUnit (truncOne A)).app (1 : ℕ)).app _).app (op ⦋0⦌))
        (Dualizable.map_map_point X (levelCellIndex ⦋0⦌) (toZero _) _)))).trans ?_
    refine π₀_mk_app_eq (((modelUnit (truncOne A)).app (1 : ℕ)).app
      (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))) ?_
    refine (π₀_mk_app_eq (X.map ψ.op) (hpt C).symm).trans (congrArg SSet.π₀.mk ?_)
    refine (Dualizable.map_map_point X ψ Dualizable.truncVertex (R.pt C).as).trans ?_
    exact congrArg (fun φ ↦ (X.map (Quiver.Hom.op φ)).app (op ⦋0⦌) (R.pt C).as)
      (Dualizable.hom_three_ext (Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _)
        (Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _)
        (Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _))
  obtain ⟨i⟩ := CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq hpoint
  obtain ⟨θ, -, hcap⟩ := Boundary.exists_middle_iso z' h hab
    (w := (capFamily hab).pull some (faceLevels 0 1)) 
    ((CobordismLow.Slices.cupFamily_face_zero hab).trans capFamily_face_one.symm) rfl p i
    (Boundary.emptyClassIso z' h)
  have key : Dualizable.arrowClass (hG.2 (1 : ℕ))
      (arrowClass z' (capFamily hab) rfl capFamily_face_zero) =
        SSet.π₀.mk (familyCell z' (capFamily hab)) := by
    refine (Dualizable.arrowClass_homMk _ _).trans ((SSet.mapπ₀_mk _ _).symm.trans ?_)
    exact (congrArg HoArrow.edgeClass (HoArrow.mk_point_eq_ofEdge (familyCell z' (capFamily hab))
      (edgeSource_familyCell z' rfl) (edgeTarget_familyCell z' capFamily_face_zero))).trans
      (HoArrow.edgeClass_ofEdge _)
  have hiso : Dualizable.arrowClass (hG.2 (1 : ℕ))
      (arrowClass z' (capFamily hab) rfl capFamily_face_zero) =
        Dualizable.arrowClass (hG.2 (1 : ℕ)) (Φ.map (R.one T.evaluation)) := by
    have hconj : ∀ {x y x' y' : ((levelsOf (model (truncOne A))).obj (1 : ℕ)).Obj}
        (i : hoCat.mk x ⟶ hoCat.mk x') [IsIso i]
        (f : hoCat.mk x' ⟶ hoCat.mk y') (j : hoCat.mk y' ⟶ hoCat.mk y) [IsIso j],
        Dualizable.arrowClass (hG.2 (1 : ℕ)) (i ≫ f ≫ j) =
          Dualizable.arrowClass (hG.2 (1 : ℕ)) f := fun i _ f j _ ↦ by
      rw [Dualizable.arrowClass_comp_left, Dualizable.arrowClass_comp_right]
    have hev' : p.evaluation' = (Functor.Monoidal.μIso Φ (R.pt C.mop) (R.pt C)).hom ≫
        (Φ.mapIso (β_ (R.pt C.mop) (R.pt C) ≪≫ σ)).hom ≫ Φ.map (R.one T.evaluation) ≫
          (Φ.mapIso R.unit.symm ≪≫ (Functor.Monoidal.εIso Φ).symm).hom := by
      change Functor.LaxMonoidal.μ Φ _ _ ≫
        Φ.map ((β_ (R.pt C.mop) (R.pt C)).hom ≫ e.evaluation') ≫ Functor.OplaxMonoidal.η Φ = _
      simp [hev]
    rw [hcap, hev']
    refine (congrArg (Dualizable.arrowClass _) (comp_middle _ _ _ _ _ _ _)).trans ?_
    exact @hconj _ _ _ _ _
      (IsIso.comp_isIso' (Iso.isIso_hom θ) (IsIso.comp_isIso' (Iso.isIso_hom _)
        (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom _)))) _ _
      (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom _))
  have hR : Dualizable.arrowClass (hT.2 (1 : ℕ)) (R.one T.evaluation) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map (levelCellIndex ⦋1⦌).op).app (op ⦋0⦌)
        (mapPoint (pinnedι ((A.obj (1 : ℕ)).cells 1)) (oneArr P T.evaluation).edge)) := by
    obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq
      (CobordismLow.DualLink.isSegalSpace_zeroSlice hT.1 (1 : ℕ))
      (x := (R.pt E).as) (y := (R.pt (FinTensorCat.vect k)).as) (R.one T.evaluation)
    have hlabel := hone T.evaluation
    rw [← hc, ← Dualizable.π₀_pinnedι_oneArr] at hlabel
    have hlabel := (congrArg (fun u : HoArrow ((truncOne A).obj (1 : ℕ)).zeroSlice ↦ SSet.mapπ₀
      ((A.obj (1 : ℕ)).map Dualizable.truncEdge.op) u.edgeClass)
      (hoArrow_homMk (CobordismLow.DualLink.isSegalSpace_zeroSlice hT.1 (1 : ℕ)) c)).symm.trans
        hlabel
    refine (congrArg (Dualizable.arrowClass (hT.2 (1 : ℕ))) hc.symm).trans
      ((Dualizable.arrowClass_homMk (hT.2 (1 : ℕ)) c).trans ?_)
    refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_mk_app_eq
      ((A.obj (1 : ℕ)).map (levelCellIndex ⦋1⦌).op)
      (((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _)).symm.trans hlabel))
    refine Eq.trans ?_ (Dualizable.map_map_point (A.obj (1 : ℕ)) (levelCellIndex ⦋1⦌)
      Dualizable.truncEdge _).symm
    rw [show levelCellIndex ⦋1⦌ ≫ Dualizable.truncEdge = 𝟙 _ from Dualizable.hom_three_ext
      (Category.comp_id (𝟙 (⦋1⦌ : SimplexCategory)))
      (Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _)
      (Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _), op_id,
      (A.obj (1 : ℕ)).map_id]
    rfl
  refine (isWeakEquivalence_levelReading C₂ (1 : ℕ) (op ⦋1⦌)).bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine (congrArg SSet.π₀.mk (hcell _).symm).trans (key.symm.trans (hiso.trans ?_))
  refine (Dualizable.arrowClass_map (hT.2 (1 : ℕ)) (hG.2 (1 : ℕ)) _ _).trans ?_
  rw [hR]
  refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
  exact (levelReading_toModelCells 1 _).symm

end FusionFieldTheory
