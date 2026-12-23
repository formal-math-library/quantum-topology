/-
Theories of framed families of the plane read as framed theories in the truncated target.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.BoundaryFixedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.FramingSquare
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ClassesTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.DualPart
import Canon.Lemmas.FusionFieldTheory.Stabilisation.StrStabilisation
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# The plane under a theory of space

Theories of the framed families of the plane read in space, with values in a target in three
directions, are framed theories of the plane with values in the truncation of the target.  Along
this reading the restriction of a theory of space to the plane is its restriction along the
stabilisation, and the boundary of an oriented theory is its positive half.

## Main definitions

* `FusionFieldTheory.Stabilise.planeReading C`: the reading.

## Main results

* `FusionFieldTheory.Stabilise.fromFieldModel_truncationPrecomp`: **restriction to the plane is
  restriction along the stabilisation.**
* `FusionFieldTheory.Stabilise.orientedBoundary_planeReading`: **the boundary of an oriented
  theory reads as its positive half.**
* `FusionFieldTheory.Stabilise.isModHom_planeReading`: the reading is equivariant.
* `FusionFieldTheory.Stabilise.truncationPrecomp_postcompTheories`: restriction along the
  stabilisation is natural in the target.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (Opens.fieldBord toContinuousBord continuousBord)
open CobordismGeneral.Slices (forgetLast appendLast appendLastAdjunction)
open FusionFieldTheory.Extension (flatSource flatInclusion planeRestriction orientedBoundary
  raiseTheories frameAt pairingAt Signs signMap)
open FusionFieldTheory.TwoDim (fromFieldModel postcompTheories)

noncomputable section

namespace FusionFieldTheory.Stabilise

/-- Restrictions along equal functors of shapes agree up to the identification of the diagrams. -/
theorem reindex_congr {D D' : Type} [SmallCategory D] [SmallCategory D'] {Φ Ψ : D' ⥤ D}
    (h : Φ = Ψ) (F G : D ⥤ SSet.{0}) :
    coherentNat.reindex Φ F G ≫
        coherentNat.precomp (Functor.whiskerRight (eqToHom h.symm) F) _ ≫
          coherentNat.postcomp _ (Functor.whiskerRight (eqToHom h) G) =
      coherentNat.reindex Ψ F G := by
  subst h
  simp [coherentNat.precomp_id, coherentNat.postcomp_id]

/-- Two precompositions around a restriction along `Φ` agree when the composed maps of sources
do. -/
theorem precomp_reindex_precomp_congr {D D' : Type} [SmallCategory D] [SmallCategory D']
    (Φ : D' ⥤ D) {F F₁ F₂ G : D ⥤ SSet.{0}} {X : D' ⥤ SSet.{0}} (α₁ : F₁ ⟶ F) (α₂ : F₂ ⟶ F)
    (a₁ : X ⟶ Φ ⋙ F₁) (a₂ : X ⟶ Φ ⋙ F₂)
    (h : ∀ d, a₁.app d ≫ α₁.app (Φ.obj d) = a₂.app d ≫ α₂.app (Φ.obj d)) :
    coherentNat.precomp α₁ G ≫ coherentNat.reindex Φ F₁ G ≫ coherentNat.precomp a₁ _ =
      coherentNat.precomp α₂ G ≫ coherentNat.reindex Φ F₂ G ≫ coherentNat.precomp a₂ _ := by
  have h' : a₁ ≫ Functor.whiskerLeft Φ α₁ = a₂ ≫ Functor.whiskerLeft Φ α₂ :=
    NatTrans.ext (funext h)
  rw [← Category.assoc, coherentNat.precomp_reindex, Category.assoc, ← coherentNat.precomp_comp,
    h', coherentNat.precomp_comp, ← Category.assoc, ← coherentNat.precomp_reindex, Category.assoc]

/-- An index with a zero appended and forgotten is the index. -/
theorem appendLast_comp_forgetLast (n : ℕ) :
    appendLast n ⋙ forgetLast n = 𝟭 (CobordismLow.Local.Index n) := by
  change (𝟭 SegalGamma).prod (appendZeroFunctor n 1 ⋙ initFunctor n).op = _
  rw [appendZeroFunctor_comp_initFunctor]
  rfl

/-- The unit of appending and forgetting is this identification. -/
theorem appendLastAdjunction_unit (n : ℕ) :
    (appendLastAdjunction n).unit = eqToHom (appendLast_comp_forgetLast n).symm := by
  have key : ∀ {x y : CobordismLow.Local.Index n} (h : x = y),
      (eqToHom h).1 = eqToHom (congrArg Prod.fst h) ∧
        (eqToHom h).2 = eqToHom (congrArg Prod.snd h) := by
    rintro x _ rfl
    exact ⟨rfl, rfl⟩
  ext d : 2
  rw [eqToHom_app]
  refine Prod.ext ?_ ?_
  · rw [(key _).1]
    rfl
  · rw [(key _).2]
    simp [appendLastAdjunction, CobordismLow.Slices.initAppendAdjunction, eqToHom_op, eqToHom_app]

/-- The counit at an appended index is this identification. -/
theorem whiskerLeft_appendLastAdjunction_counit (n : ℕ)
    (G : CobordismLow.Local.Index (n + 1) ⥤ SSet.{0}) :
    Functor.whiskerLeft (appendLast n) (Functor.whiskerRight (appendLastAdjunction n).counit G) =
      Functor.whiskerRight (eqToHom (appendLast_comp_forgetLast n)) (appendLast n ⋙ G) := by
  ext d : 2
  change G.map _ = G.map ((appendLast n).map _)
  refine congrArg G.map ?_
  have h := (appendLastAdjunction n).left_triangle_components d
  rw [appendLastAdjunction_unit, eqToHom_app, eqToHom_map, eqToHom_comp_iff] at h
  rw [eqToHom_app, eqToHom_map, h, Category.comp_id]

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The map of diagrams along which the framed bordisms of the plane are read at appended
indices. -/
def planeSource :
    Functor.uncurry.obj (PBordFrGamma 2 2) ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{0} 2).obj (zeroIndex 2)) ⟶
      appendLast 2 ⋙ flatSource :=
  fst _ _ ≫ toContinuousBord 2 ≫
    Functor.whiskerRight (appendLastAdjunction 2).unit (Functor.uncurry.obj (continuousBord 2))

/-- **Theories of the plane in space, read as framed theories in the truncated target.** -/
def planeReading :
    coherentNat flatSource (Functor.uncurry.obj C) ⟶
      (symmMonoidalFun (PBordFrGamma 2 2) (C ⋙ NUpleSimplicialSpace.truncation 2 1)).core :=
  coherentNat.reindex (appendLast 2) _ _ ≫ coherentNat.precomp planeSource _

/-- The stabilisations of the smooth and of the continuous framed bordisms agree. -/
theorem stabilise_toContinuousBord (d : CobordismLow.Local.Index 3) (L : SimplexCategoryᵒᵖ)
    (p : ((Functor.uncurry.obj (PBordFrGamma 2 2)).obj ((forgetLast 2).obj d)).obj L) :
    ((toContinuousBord 3).app d).app L
        ((((stabilise 2 2 (appendSpeed 2) (isStabilisingIso_appendSpeed 2)).app d.1).app d.2).app L
          p) =
      ((CobordismGeneral.Slices.suspension.app d).app L)
        (((Rotation.standardSliced 2).app ((forgetLast 2).obj d)).app L
          (((toContinuousBord 2).app ((forgetLast 2).obj d)).app L p)) :=
  toOfDim_prodInterval (k := fun i => (d.2.unop i).len) p

/-- The unit at an index, on framed bordisms, is the unit of the truncation. -/
theorem map_appendLastAdjunction_unit (d : CobordismLow.Local.Index 2) :
    (Functor.uncurry.obj (PBordFrGamma 2 2)).map ((appendLastAdjunction 2).unit.app d) =
      ((truncationUnit 2).app ((PBordFrGamma 2 2).obj d.1)).app d.2 := by
  change ((PBordFrGamma 2 2).map (𝟙 d.1)).app _ ≫ ((PBordFrGamma 2 2).obj d.1).map
      ((CobordismLow.Slices.initAppendAdjunction 2).op.unit.app d.2) =
    ((PBordFrGamma 2 2).obj d.1).map _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  refine congrArg ((PBordFrGamma 2 2).obj d.1).map ?_
  simp [CobordismLow.Slices.initAppendAdjunction, eqToHom_op, eqToHom_app]

/-- A map of diagrams of simplicial sets commutes with the maps of the diagrams, on simplices. -/
theorem map_app_apply {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}} (τ : F ⟶ G) {i j : J}
    (u : i ⟶ j) (L : SimplexCategoryᵒᵖ) (x : (F.obj i).obj L) :
    (G.map u).app L ((τ.app i).app L x) = (τ.app j).app L ((F.map u).app L x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (τ.naturality u) L) x).symm

/-- The product with the interval of a framed family at an appended index, restricted to
topological simplices, is the product of its restriction framed by the last direction. -/
theorem planeSource_comp_slicedProduct (d : CobordismLow.Local.Index 2) :
    (Functor.uncurry.map (stabiliseTruncated 2 2 (appendSpeed 2)
        (isStabilisingIso_appendSpeed 2)) ⊗ₘ cellAppendZero 2).app d ≫
        (fst (Functor.uncurry.obj (PBordFrGamma 3 3))
          (CategoryTheory.Prod.snd SegalGamma (Fin 3 → SimplexCategory)ᵒᵖ ⋙
            (NUpleSimplicialSpace.cell.{0} 3).obj (zeroIndex 3)) ≫ TwoDim.toFrames 3).app
              ((appendLast 2).obj d) =
      planeSource.app d ≫ (flatInclusion ≫ Extension.sliceInclusion).app ((appendLast 2).obj d) := by
  ext L x
  change ((CobordismGeneral.Assembly.framesIso 3).hom.app ((appendLast 2).obj d)).app L
      (((toContinuousBord 3).app ((appendLast 2).obj d)).app L
        ((((stabilise 2 2 (appendSpeed 2) (isStabilisingIso_appendSpeed 2)).app d.1).app
          ((appendLast 2).obj d).2).app L
          ((((truncationUnit 2).app ((PBordFrGamma 2 2).obj d.1)).app d.2).app L x.1))) = _
  refine (congrArg (((CobordismGeneral.Assembly.framesIso 3).hom.app ((appendLast 2).obj d)).app L)
    (stabilise_toContinuousBord ((appendLast 2).obj d) L _)).trans ?_
  change _ = ((CobordismGeneral.Assembly.framesIso 3).hom.app ((appendLast 2).obj d)).app L
    ((CobordismGeneral.Slices.suspension.app ((appendLast 2).obj d)).app L
      (((Rotation.standardSliced 2).app ((forgetLast 2).obj ((appendLast 2).obj d))).app L
        (((Functor.uncurry.obj (continuousBord 2)).map
          ((appendLastAdjunction 2).unit.app d)).app L
            (((toContinuousBord 2).app d).app L x.1))))
  have hn : ((Functor.uncurry.obj (continuousBord 2)).map
        ((appendLastAdjunction 2).unit.app d)).app L (((toContinuousBord 2).app d).app L x.1) =
      ((toContinuousBord 2).app ((forgetLast 2).obj ((appendLast 2).obj d))).app L
        (((Functor.uncurry.obj (PBordFrGamma 2 2)).map
          ((appendLastAdjunction 2).unit.app d)).app L x.1) := by
    exact map_app_apply (toContinuousBord 2) ((appendLastAdjunction 2).unit.app d) L x.1
  rw [map_appendLastAdjunction_unit] at hn
  exact congrArg (fun σ => ((CobordismGeneral.Assembly.framesIso 3).hom.app
      ((appendLast 2).obj d)).app L
    ((CobordismGeneral.Slices.suspension.app ((appendLast 2).obj d)).app L
      (((Rotation.standardSliced 2).app ((forgetLast 2).obj ((appendLast 2).obj d))).app L σ)))
    hn.symm

/-- **Restriction to the plane is restriction along the stabilisation.** -/
theorem fromFieldModel_truncationPrecomp :
    fromFieldModel C ≫
        truncationPrecomp (stabiliseTruncated 2 2 (appendSpeed 2)
          (isStabilisingIso_appendSpeed 2)) C =
      planeRestriction C ≫ planeReading C := by
  refine (precomp_reindex_precomp_congr (appendLast 2) (F := Opens.fieldBord (frameType 3 3)) _
    (flatInclusion ≫ Extension.sliceInclusion) _ planeSource
    planeSource_comp_slicedProduct).trans ?_
  rw [coherentNat.precomp_comp]
  rfl

/-- Theories read in space and back on the plane are unchanged. -/
theorem raiseTheories_planeReading :
    raiseTheories C (Functor.uncurry.obj (continuousBord 2)) ≫ planeReading C =
      coherentNat.precomp (fst _ _ ≫ toContinuousBord 2) _ := by
  let X := Functor.uncurry.obj (continuousBord 2)
  let G := appendLast 2 ⋙ Functor.uncurry.obj C
  have h₁ : raiseTheories C X ≫ coherentNat.reindex (appendLast 2) flatSource _ =
      coherentNat.reindex (appendLast 2 ⋙ forgetLast 2) X G ≫ coherentNat.postcomp _
        (Functor.whiskerRight (eqToHom (appendLast_comp_forgetLast 2)) G) := by
    rw [← whiskerLeft_appendLastAdjunction_counit]
    rfl
  have h₂ : coherentNat.reindex (appendLast 2 ⋙ forgetLast 2) X G ≫
      coherentNat.precomp (Functor.whiskerRight (appendLastAdjunction 2).unit X) _ ≫
        coherentNat.postcomp _
          (Functor.whiskerRight (eqToHom (appendLast_comp_forgetLast 2)) G) = 𝟙 _ := by
    rw [appendLastAdjunction_unit]
    exact (reindex_congr (appendLast_comp_forgetLast 2) X G).trans rfl
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ coherentNat.precomp (fst _ _ ≫ toContinuousBord 2) _)
    h₂).trans (Category.id_comp _))
  rfl

/-- **The boundary of an oriented theory reads as its positive half.** -/
theorem orientedBoundary_planeReading :
    orientedBoundary C ≫ coherentNat.precomp flatInclusion _ ≫ planeReading C =
      coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _ ≫
        fromFieldModel (C ⋙ NUpleSimplicialSpace.truncation 2 1) := by
  have e : Rotation.standardSliced 2 ≫ signMap 1 =
      pairingAt (QuotientGroup.mk 1 : Signs 2) := by
    ext d L σ
    refine StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ ?_
    refine (congrArg (CobordismLow.mapPoint Extension.frameSign Extension.frameSign_smul)
      (CobordismGeneral.Slices.classOf_classToSliced (Quotient.mk _ (default, _)))).trans ?_
    exact congrArg (fun s ↦ Quotient.mk _ (s, _)) Extension.frameSign_default
  let W := coherentNat.precomp (Rotation.standardSliced 2 ≫ signMap 1)
    (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 2 1))
  have h₁ : orientedBoundary C ≫ coherentNat.precomp flatInclusion _ =
      W ≫ raiseTheories C (Functor.uncurry.obj (continuousBord 2)) := by
    rw [Extension.precomp_raiseTheories, orientedBoundary, Category.assoc,
      ← coherentNat.precomp_comp]
    rfl
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ planeReading C) h₁)).trans
    ((Category.assoc _ _ _).trans ((congrArg (W ≫ ·) (raiseTheories_planeReading C)).trans ?_))
  refine (coherentNat.precomp_comp _ _ _).symm.trans ?_
  refine Eq.trans ?_ (coherentNat.precomp_comp _ _ _)
  refine congrArg (fun t => coherentNat.precomp t _) ?_
  rw [e, TwoDim.toFrames, frameAt]
  simp

/-- **Restriction along the stabilisation is natural in the target.** -/
theorem truncationPrecomp_postcompTheories {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (ι : D ⟶ A) :
    truncationPrecomp (stabiliseTruncated 2 2 (appendSpeed 2) (isStabilisingIso_appendSpeed 2)) D ≫
        postcompTheories 2 (Functor.whiskerRight ι (NUpleSimplicialSpace.truncation 2 1)) =
      postcompTheories 3 ι ≫ truncationPrecomp
        (stabiliseTruncated 2 2 (appendSpeed 2) (isStabilisingIso_appendSpeed 2)) A := by
  ext c φ
  exact Subtype.ext (funext fun m => funext fun σ => Category.assoc _ _ _)

attribute [local instance] Rotation.continuousModObj CobordismLow.framedBordModObj
  CobordismLow.framedBordIsModHom Extension.flatModObj Extension.flatIsModHom
  Extension.flatTheoryModObj

/-- **The reading is equivariant** for the rotations of the plane. -/
theorem isModHom_planeReading :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (C ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
      (planeReading C) := by
  let G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ)
  let R : CobordismLow.Local.Diagram 2 :=
    CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} 2).obj (zeroIndex 2)
  let F := Functor.uncurry.obj (PBordFrGamma 2 2)
  let _ : ∀ d, ModObj G ((F ⊗ R).obj d) := fun d ↦ tensorLeftModObj G (F.obj d) (R.obj d)
  have _ : ∀ (d d' : CobordismLow.Local.Index 2) (f : d ⟶ d'), IsModHom G ((F ⊗ R).map f) :=
    fun _ _ f ↦ isModHom_tensorHom G _ (F.map f) (R.map f)
  let _ : ∀ d, ModObj G ((appendLast 2 ⋙ flatSource).obj d) := fun d ↦
    Extension.flatModObj ((appendLast 2).obj d)
  have _ : ∀ (d d' : CobordismLow.Local.Index 2) (f : d ⟶ d'),
      IsModHom G ((appendLast 2 ⋙ flatSource).map f) :=
    fun _ _ f ↦ Extension.flatIsModHom _ _ ((appendLast 2).map f)
  have : ∀ d, IsModHom G (planeSource.app d) := fun d ↦ by
    refine (isModHom_iff_smulApp G _ _ _).2 fun L g z ↦ ?_
    exact (congrArg (((Functor.uncurry.obj (continuousBord 2)).map
        ((appendLastAdjunction 2).unit.app d)).app L)
      ((isModHom_iff_smulApp G _ _ _).1 (Rotation.isModHom_toContinuousBord_app d) L g z.1)).trans
      ((isModHom_iff_smulApp G _ _ _).1 (Rotation.isModHom_continuousBord_map _ _
        ((appendLastAdjunction 2).unit.app d)) L g _)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (C ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
  let _ := coherentNat.modObj G (appendLast 2 ⋙ flatSource)
    (appendLast 2 ⋙ Functor.uncurry.obj C)
  let _ := coherentNat.modObj G (F ⊗ R) (appendLast 2 ⋙ Functor.uncurry.obj C)
  have h := CobordismLow.PairOrbit.isModHom_precomp (G := G) planeSource
    (appendLast 2 ⋙ Functor.uncurry.obj C)
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g x ↦ ?_
  exact (isModHom_iff_smulApp G _ _ _).1 h L
    ((extSing.map (Matrix.rotationGroup.inclusion 2 :
      C(Matrix.rotationGroup 2, Matrix.orthogonalGroup (Fin 2) ℝ))).app L g)
    ((coherentNat.reindex (appendLast 2) flatSource (Functor.uncurry.obj C)).app L x)

end FusionFieldTheory.Stabilise
