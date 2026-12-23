/-
A theory with structures on products of coloured curves, as a family on coloured curves.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.StructuredSuspension
import Canon.CobordismLow.Structured.Proofs.Mapping.FieldModel
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StartValues
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.NonEmpty
import Canon.FusionFieldTheory.Proofs.Powers.RestrictedFamily
import Canon.Lemmas.Bordism.Higher.FrameRestriction

/-!
# A theory on products of coloured curves

A theory of surfaces with structures has values on fields of classes.  For a map of colours to
frames it so gives a natural map on coloured curves, by products with the interval.  On curves
with parameters this is the family of its framed theories along the frames.

## Main definitions

* `FusionFieldTheory.CircleValue.theoryHom T`: a theory as a natural map on structured bordisms.
* `FusionFieldTheory.CircleValue.theoryValue T d x`: its value at a tuple.
* `FusionFieldTheory.CircleValue.theoryRowValue T d x`: that at a tuple over a row.
* `FusionFieldTheory.CircleValue.framePairs k₀`: frames over parameters on bordisms with a frame.

## Main results

* `FusionFieldTheory.CircleValue.exists_structuredFields`: **a theory on fields of classes.**
* `FusionFieldTheory.CircleValue.π₀_mk_ofHom_structuredSuspension`: **its family on curves.**
* `FusionFieldTheory.CircleValue.π₀_mk_theoryHom_app`: its values.
* `FusionFieldTheory.CircleValue.π₀_mk_modelRows_app`: **the reading of a value.**
* `FusionFieldTheory.CircleValue.π₀_mk_modelRows_structuredSuspension`: **the value at a coloured
  curve.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism CobordismLow Bundle
open CobordismLow.Local (Index model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast colouredFrameType Directions toFields structuredSuspension)
open CobordismGeneral.Assembly (framesIso)
open FusionFieldTheory.TwoDim (fromFieldModel toFrames)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- A theory, as a natural map on the structured bordisms. -/
def theoryHom (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) C).Obj) :
    Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) ⟶ model C :=
  symmMonoidalFun.pointCell _ ≫ strictHom T

/-- The value of a theory at a tuple of structured bordisms. -/
def theoryValue (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) C).Obj)
    (d : Index 2)
    (x : ((Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2)).obj d) _⦋0⦌) :
    ((Functor.uncurry.obj C).obj d) _⦋0⦌ :=
  (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ)
    (F := Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2))
    (G := Functor.uncurry.obj C) d x).app (op ⦋0⦌) T

/-- The value of a theory at a tuple over a row, as a cell of the first row. -/
def theoryRowValue (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) C).Obj)
    (d : Index 1)
    (x : ((Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2)).obj
      (rowLevel.obj d)) _⦋0⦌) :
    ((Functor.uncurry.obj (Codiagonal.rowCells C)).obj d) _⦋0⦌ :=
  theoryValue T (rowLevel.obj d) x

/-- For complete targets the change of model has an inverse up to homotopy. -/
theorem exists_fieldModelInverse (hC : IsSymmetricMonoidalComplete C) :
    ∃ g : (symmMonoidalFun (PBordFrGamma 2 2) C).core ⟶
        coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C),
      HomotopyClass.mk (fromFieldModel C ≫ g) = HomotopyClass.mk (𝟙 _) ∧
        HomotopyClass.mk (g ≫ fromFieldModel C) = HomotopyClass.mk (𝟙 _) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK
  have : SSet.KanComplex (symmMonoidalFun (PBordFrGamma 2 2) C).core :=
    Bridge.kanComplex_coherentNat _ hK
  exact (TwoDim.isWeakEquivalence_fromFieldModel C hC).exists_homotopyInverse

/-- **A theory on fields of classes.** For complete targets a theory is, up to a path, a natural
map on bordisms with fields of classes. -/
theorem exists_structuredFields (hC : IsSymmetricMonoidalComplete C)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) C).Obj) :
    ∃ t : fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) ⟶ model C,
      SSet.π₀.mk (Canon.mapSpace.ofHom (strToFieldBord E ≫ t)) =
        SSet.π₀.mk (Canon.mapSpace.ofHom (theoryHom T)) := by
  have h := Local.isLocal_of_levelwise (α := strToFieldBord (n := 2) E)
    isWeakEquivalence_strToFieldBord C (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  obtain ⟨x, hx⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk
    ((coherentNat.precomp (symmMonoidalFun.pointCell _) (Functor.uncurry.obj C)).app (op ⦋0⦌) T))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  rw [SSet.mapπ₀_mk] at hx
  refine ⟨strictHom x, ?_⟩
  have e := congrArg (SSet.mapπ₀ (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom) hx
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← ofHom_strictHom, ← ofHom_strictHom, strictHom_precomp] at e
  exact e.trans (congrArg (fun z ↦ SSet.π₀.mk (Canon.mapSpace.ofHom z))
    (strictHom_precomp (symmMonoidalFun.pointCell _) T))

/-- Bordisms with a frame and frames over parameters, as fields of classes. -/
def framePairs (k₀ : C(Y, OrthonormalFrameB 2 E)) :
    fieldBord (frameType 2 2) ⋙ tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop Y) ⟶
      fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) where
  app d := ((framesIso 2).inv.app d ⊗ₘ extSing.map k₀) ≫ pointPairing _ d
  naturality d d' f := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pointPairing _ d') ?_)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointPairing_natural _ d d' f)).trans
        (Category.assoc _ _ _).symm))
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, u⟩ ↦ Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((framesIso 2).inv.naturality f) L) x

/-- Frames over parameters give framed bordisms the structures of the frames. -/
theorem toFrames_framePairs (k₀ : C(Y, OrthonormalFrameB 2 E)) (d : Index 2)
    (L : SimplexCategoryᵒᵖ) (x : ((Functor.uncurry.obj (PBordFrGamma 2 2)).obj d).obj L)
    (u : (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj L) :
    ((framePairs k₀).app d).app L (((toFrames 2).app d).app L x, u) =
      ((strToFieldBord E).app d).app L
        (((PBordFrGamma.frame E d.1 d.2).app L) (x, (extSing.map k₀).app L u)) :=
  (congrArg (fun z ↦ (pointPairing _ d).app L (z, (extSing.map k₀).app L u))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Iso.hom_inv_id_app (framesIso 2) d) L)
      (((toContinuousBord 2).app d).app L x))).trans
    (strToFields_frame (a := L.unop) ((extSing.map k₀).app L u) x).symm

/-- **The family of a theory on products of curves.** A theory on fields of classes is, on the
products of curves with parameters along a map of colours to frames, the family of its framed
theories along the frames, read back through an inverse of the change of model. -/
theorem π₀_mk_ofHom_structuredSuspension (hC : IsSymmetricMonoidalComplete C)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) C).Obj)
    {t : fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) ⟶ model C}
    (ht : SSet.π₀.mk (Canon.mapSpace.ofHom (strToFieldBord E ≫ t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (theoryHom T)))
    {g : (symmMonoidalFun (PBordFrGamma 2 2) C).core ⟶
      coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)}
    (hg : HomotopyClass.mk (g ≫ fromFieldModel C) = HomotopyClass.mk (𝟙 _))
    (k₀ : C(Y, OrthonormalFrameB 2 E)) (b : Directions) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (toFields Y ≫ structuredSuspension k₀ b ≫ t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (colouredFamily
        ((extSing.map k₀ ≫ PBordStrGamma.restrictFrames T) ≫ g ≫ curveRestriction C b))) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  let S := ContinuousMap.yonedaPresheaf extSimplexTop Y
  let R : Local.Diagram 2 := CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ ⋙
    (NUpleSimplicialSpace.cell.{0} 2).obj (zeroIndex 2)
  let α : Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ R ⟶ fieldBord (frameType 2 2) :=
    fst _ _ ≫ toFrames 2
  let φ := (extSing.map k₀ ≫ PBordStrGamma.restrictFrames T) ≫ g
  let θ := strictHom (familyTheory φ)
  have hα : ∀ d, HigherCat.IsWeakEquivalence (α.app d) := fun d ↦ by
    have : IsIso ((lift (𝟙 (Functor.uncurry.obj (PBordFrGamma 2 2)))
        (symmMonoidalFun.toZeroCell (Functor.uncurry.obj (PBordFrGamma 2 2)))).app d) :=
      CobordismLow.isIso_pointCell_app 2 (PBordFrGamma 2 2) d
    have : IsIso ((fst (Functor.uncurry.obj (PBordFrGamma 2 2)) R).app d) :=
      IsIso.of_isIso_fac_left (congrArg (fun t : Functor.uncurry.obj (PBordFrGamma 2 2) ⟶
        Functor.uncurry.obj (PBordFrGamma 2 2) ↦ t.app d) (lift_fst (𝟙 _)
          (symmMonoidalFun.toZeroCell _)))
    exact (isWeakEquivalence_of_isIso _).comp
      ((isWeakEquivalence_toContinuousBord_app 2 d).comp (isWeakEquivalence_of_isIso _))
  have hθ : SSet.π₀.mk (Canon.mapSpace.ofHom θ) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (framePairs k₀ ≫ t)) := by
    refine π₀_mk_ofHom_eq_of_comp (Functor.whiskerRight α (tensorRight S))
      (fun d ↦ Canon.IsWeakEquivalence.whiskerRight ((Bridge.isWeakEquivalence_iff _).2 (hα d)) S)
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)) ?_
    let Q : (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ R) ⋙ tensorRight S ⟶
        Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) :=
      { app := fun d ↦ lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ extSing.map k₀) ≫
          PBordFrGamma.frame E d.1 d.2
        naturality := fun d d' f ↦ by
          ext L ⟨⟨x, r⟩, u⟩
          exact (congrArg (fun w ↦ w.app L ((((PBordFrGamma 2 2).map f.1).app d.2).app L x,
            (extSing.map k₀).app L u)) (PBordFrGamma.frame_map d'.1 f.2)).trans
              (congrArg ((((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2).obj d'.1).map f.2).app L)
                (congrArg (fun w ↦ w.app L (x, (extSing.map k₀).app L u))
                  (PBordFrGamma.frame_app f.1 d.2) :)) }
    have eQ : Functor.whiskerRight α (tensorRight S) ≫ framePairs k₀ = Q ≫ strToFieldBord E := by
      ext d L ⟨⟨x, r⟩, u⟩
      exact toFrames_framePairs k₀ d L x u
    let ρT : S ⟶ coherentNat (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗ R)
        (Functor.uncurry.obj C) := extSing.map k₀ ≫ PBordStrGamma.restrictFrames T
    have eT : strictHom (familyTheory ρT) = Q ≫ theoryHom T := by
      refine (strictHom_familyTheory_comp (extSing.map k₀) _).trans ?_
      refine (congrArg (_ ≫ ·) (strictHom_familyTheory_restrict _ _ T)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ strictHom T) ?_).trans
        (Category.assoc _ _ _))
      refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _
        fun ⟨⟨x, r⟩, u⟩ ↦ Prod.ext rfl ?_)
      obtain ⟨r⟩ := r
      obtain ⟨r, rfl⟩ := Quot.exists_rep r
      exact congrArg (fun z ↦ ULift.up (Quot.mk _ z)) (hom_zeroIndex_ext _ _)
    have hρ := HomotopyClass.mk_comp_congr_right
      (extSing.map k₀ ≫ PBordStrGamma.restrictFrames T) hg
    rw [← Category.assoc, Category.comp_id] at hρ
    have e₁ := π₀_mk_ofHom_familyTheory_congr hK
      (K := S) (φ := φ ≫ fromFieldModel C) (ψ := ρT) hρ
    rw [fromFieldModel, strictHom_familyTheory_precomp] at e₁
    refine e₁.trans ?_
    rw [eT, ← Category.assoc, eQ, Category.assoc]
    exact (Canon.mapSpace.π₀_mk_ofHom_comp_left Q ht).symm
  have eσ : colouredFamily (φ ≫ curveRestriction C b) =
      Functor.whiskerLeft forgetLast (smoothPairs S) ≫ Functor.whiskerRight
        (constantDirection b ≫ RotationSphere.fieldProduct) (tensorRight S) ≫ θ := by
    rw [curveRestriction, RotationSphere.restrictFields, ← coherentNat.precomp_comp,
      colouredFamily, strictHom_familyTheory_precomp]
    rfl
  rw [Category.assoc] at eσ
  refine Eq.trans ?_ ((congrArg (fun z ↦ SSet.π₀.mk (Canon.mapSpace.ofHom z)) eσ).trans
    (Canon.mapSpace.π₀_mk_ofHom_comp_left _ (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hθ))).symm
  refine congrArg (fun z ↦ SSet.π₀.mk (Canon.mapSpace.ofHom z)) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) ?_).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  ext d L ⟨x, u⟩
  refine Eq.trans ?_ (congrArg (fun z ↦ (pointPairing _ d).app L (z, (extSing.map k₀).app L u))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Iso.hom_inv_id_app (framesIso 2) d) L)
      (((forgetLast.whiskerLeft (smoothPairs S) ≫
        Functor.whiskerRight (constantDirection b ≫ Slices.suspension) (tensorRight S)).app d).app L
          (x, u)).1)).symm
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  exact congrArg (fun v : (colouredFrameType Y).Value ↦ Quotient.mk (structureClassSetoid _)
      ((k₀ v.2, Slices.suspFrame (v.1, b)) : OrthonormalFrameB 2 E × _))
    (Slices.value_colouredPairing Y (forgetLast.obj d) L x u _)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The natural map of a theory has at a tuple the value of the theory there, up to a path. -/
theorem π₀_mk_theoryHom_app
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) C).Obj) (d : Index 2)
    (x : ((Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2)).obj d) _⦋0⦌) :
    SSet.π₀.mk (((theoryHom T).app d).app (op ⦋0⦌) x) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app d).app (op ⦋0⦌)
        (theoryValue T d x)) := by
  refine ((Bridge.isWeakEquivalence_iff _).1
    (DimensionOne.isWeakEquivalence_counit (Functor.uncurry.obj C) d)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk ?_
  refine (TwoDim.counit_app_coherentNatIso (ofHom_strictHom T).symm d _).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Canon.InjectiveReplacement.unit_counit (Functor.uncurry.obj C) d) (op ⦋0⦌)) _).symm

/-- A map followed by a change of indices and a reading has at a point the reading of a cell
where it has the value of that cell, up to a path. -/
theorem π₀_mk_comp_reindex_app {I J : Type} [SmallCategory I] [SmallCategory J] (Ψ : I ⥤ J)
    {V : J ⥤ SSet.{0}} {W A F : I ⥤ SSet.{0}} {p : A ⟶ Ψ ⋙ V} {z : A ⟶ W}
    {R : Canon.InjectiveReplacement.obj (Ψ ⋙ V) ⟶ Canon.InjectiveReplacement.obj W}
    (hR : p ≫ Canon.InjectiveReplacement.unit _ ≫ R = z ≫ Canon.InjectiveReplacement.unit _)
    (s : F ⟶ Ψ ⋙ Canon.InjectiveReplacement.obj V) (d : I) (c : (F.obj d) _⦋0⦌)
    (y : (A.obj d) _⦋0⦌)
    (h : SSet.π₀.mk ((s.app d).app (op ⦋0⦌) c) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit V).app (Ψ.obj d)).app (op ⦋0⦌)
        ((p.app d).app (op ⦋0⦌) y))) :
    SSet.π₀.mk (((s ≫ Canon.InjectiveReplacement.reindex Ψ V ≫ R).app d).app (op ⦋0⦌) c) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit W).app d).app (op ⦋0⦌)
        ((z.app d).app (op ⦋0⦌) y)) := by
  refine ((SSet.mapπ₀_mk ((Canon.InjectiveReplacement.reindex Ψ V ≫ R).app d) _).symm.trans
    ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ _))).trans ?_
  refine congrArg SSet.π₀.mk ?_
  exact (congrArg ((R.app d).app (op ⦋0⦌)) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (Canon.InjectiveReplacement.whiskerLeft_unit_reindex Ψ V) d) (op ⦋0⦌))
      ((p.app d).app (op ⦋0⦌) y))).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hR d) (op ⦋0⦌)) y)

/-- **The reading of a value.** Let `R` read the cells `p` of a first row as `z`.  Where a natural
map read in two directions has the value of such a cell, its rows read by `R` have that of `z`,
up to a path. -/
theorem π₀_mk_modelRows_app {U : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} {A F : Local.Diagram 1}
    {p : A ⟶ Functor.uncurry.obj (Codiagonal.rowCells C)} {z : A ⟶ Functor.uncurry.obj U}
    {R : Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.rowCells C)) ⟶
      Canon.InjectiveReplacement.obj (Functor.uncurry.obj U)}
    (hR : p ≫ Canon.InjectiveReplacement.unit _ ≫ R = z ≫ Canon.InjectiveReplacement.unit _)
    (t : forgetLast ⋙ F ⟶ model C) (d : Index 1) (c : (F.obj d) _⦋0⦌) (y : (A.obj d) _⦋0⦌)
    (h : SSet.π₀.mk ((t.app (rowLevel.obj d)).app (op ⦋0⦌)
        ((F.map (rowUnit.app d)).app (op ⦋0⦌) c)) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit _).app (rowLevel.obj d)).app (op ⦋0⦌)
        ((p.app d).app (op ⦋0⦌) y))) :
    SSet.π₀.mk (((modelRows t ≫ R).app d).app (op ⦋0⦌) c) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit _).app d).app (op ⦋0⦌)
        ((z.app d).app (op ⦋0⦌) y)) :=
  π₀_mk_comp_reindex_app rowLevel (V := Functor.uncurry.obj C) (p := p) (z := z) (R := R) hR
    ((Functor.leftUnitor F).inv ≫ Functor.whiskerRight rowUnit F ≫
      Functor.whiskerLeft rowLevel t) d c y h

/-- **The value at a coloured curve.** Where a theory has at the product of a coloured curve with
the interval the value of a cell `p` of the first row, the rows of its natural map on coloured
curves read by `R` have the reading of that cell, up to a path. -/
theorem π₀_mk_modelRows_structuredSuspension (hC : IsSymmetricMonoidalComplete C)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) C).Obj)
    {t : fieldBord (structureClassType 2 (OrthonormalFrameB 2 E)) ⟶ model C}
    (ht : SSet.π₀.mk (Canon.mapSpace.ofHom (strToFieldBord E ≫ t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (theoryHom T)))
    (k₀ : C(Y, OrthonormalFrameB 2 E)) (b : Directions)
    {U : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} {A : Local.Diagram 1}
    {p : A ⟶ Functor.uncurry.obj (Codiagonal.rowCells C)} {z : A ⟶ Functor.uncurry.obj U}
    {R : Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.rowCells C)) ⟶
      Canon.InjectiveReplacement.obj (Functor.uncurry.obj U)}
    (hR : p ≫ Canon.InjectiveReplacement.unit _ ≫ R = z ≫ Canon.InjectiveReplacement.unit _)
    (d : Index 1) (c : ((fieldBord (colouredFrameType Y)).obj d) _⦋0⦌)
    (x : ((Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2)).obj
      (rowLevel.obj d)) _⦋0⦌) (y : (A.obj d) _⦋0⦌)
    (hx : SSet.π₀.mk (((strToFieldBord E).app (rowLevel.obj d)).app (op ⦋0⦌) x) =
      SSet.π₀.mk (((structuredSuspension k₀ b).app (rowLevel.obj d)).app (op ⦋0⦌)
        (((fieldBord (colouredFrameType Y)).map (rowUnit.app d)).app (op ⦋0⦌) c)))
    (hy : SSet.π₀.mk (theoryRowValue T d x) =
      SSet.π₀.mk ((p.app d).app (op ⦋0⦌) y)) :
    SSet.π₀.mk (((modelRows (structuredSuspension k₀ b ≫ t) ≫ R).app d).app (op ⦋0⦌) c) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit _).app d).app (op ⦋0⦌)
        ((z.app d).app (op ⦋0⦌) y)) := by
  refine π₀_mk_modelRows_app hR (structuredSuspension k₀ b ≫ t) d c y ?_
  refine ((SSet.mapπ₀_mk (t.app (rowLevel.obj d)) _).symm.trans
    ((congrArg (SSet.mapπ₀ _) hx.symm).trans (SSet.mapπ₀_mk _ _))).trans ?_
  refine (CosliceTwo.π₀_mk_app_eq_of_sameClass (Local.isInjectivelyFibrant_model
    (Local.isTarget_of_isSymmetricMonoidalComplete hC)) ht x).trans
      ((π₀_mk_theoryHom_app T _ x).trans ?_)
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hy).trans (SSet.mapπ₀_mk _ _))

end FusionFieldTheory.CircleValue
