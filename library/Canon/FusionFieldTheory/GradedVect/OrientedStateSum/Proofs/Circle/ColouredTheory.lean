/-
The theory with colours on coloured curves, read in the undercategory of the first two directions.
-/
import Canon.Bridge.Proofs.HigherCat.Tower.Interleaved
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CoverPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredCurves
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FrameAction
import Canon.FusionFieldTheory.Proofs.Powers.FamilyTheory
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The theory with colours on coloured curves

Framed theories of the plane over the simplices of a space of colours restrict, in one direction,
to theories of curves over them.  Let a natural map on coloured curves be these on curves with
parameters.  Its rows read in the undercategory of the first two directions form a natural map on
coloured curves.  Over parameters
where the framed theories come from planar theories whose curves are a family read through the
first row, this natural map is that family.

## Main results

* `FusionFieldTheory.CircleValue.homotopyClass_mk_curveRestriction`: **the theories of curves of
  framed theories.**
* `FusionFieldTheory.CircleValue.π₀_mk_ofHom_whiskerLeft_comp`: **a family on coloured curves.**
* `FusionFieldTheory.CircleValue.π₀_mk_ofHom_colouredReading`: **the coloured curves in the
  undercategory.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Opens (fieldBord fieldBordMap)
open CobordismLow.DimensionOne (framesFieldIso toContBord)
open CobordismLow.Slices (forgetLast colouredFrameType colouredPairing colouredFields Directions
  curveTensor toFields)
open FusionFieldTheory.Codiagonal (rowCells decalage)
open FusionFieldTheory.RotationSphere (restrictFields forgetColourTheory forgetColour)
open FusionFieldTheory.TwoDim (fromFieldModel)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- Homotopic families give theories in one component. -/
theorem π₀_mk_ofHom_familyTheory_congr {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}}
    (hG : ∀ j, SSet.KanComplex (G.obj j)) {K : SSet.{0}} {φ ψ : K ⟶ coherentNat F G}
    (h : HomotopyClass.mk φ = HomotopyClass.mk ψ) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (strictHom (familyTheory φ))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (strictHom (familyTheory ψ))) := by
  refine congrArg (Quot.lift (fun φ ↦ SSet.π₀.mk (Canon.mapSpace.ofHom
    (strictHom (familyTheory φ)))) fun φ ψ ⟨H⟩ ↦ ?_) h
  rw [strictHom_familyTheory, strictHom_familyTheory]
  refine (Canon.mapSpace.isHomotopic_iff_π₀_eq
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG) _ _).1
    (.of_homotopy (H.h ≫ (Bridge.coherentNatIso F G).hom) ?_ ?_) <;> simp

/-- A transformation of functors of simplicial sets, beside all parameters of a simplicial set. -/
def pairsHom {J : Type} [Category J] {F G : J ⥤ SSet.{0}} (φ : F ⟶ G) (K : SSet.{0}) :
    F ⊗ (Functor.const J).obj K ⟶ G ⋙ tensorRight K where
  app j := φ.app j ▷ K
  naturality _ _ u := by
    ext n ⟨x, y⟩
    exact Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality u) n) x :) rfl

/-- Curves of one colour, with all parameters of a simplicial set. -/
def smoothPairs (K : SSet.{0}) :
    Functor.uncurry.obj (PBordFrGamma 1 1) ⊗ (Functor.const _).obj K ⟶ curves ⋙ tensorRight K :=
  pairsHom (toContBord ≫ framesFieldIso.hom) K

/-- Curves with a constant direction. -/
def constantDirection (b : Directions) :
    forgetLast ⋙ curves ⟶ colouredFields Directions :=
  Functor.whiskerLeft forgetLast (fieldBordMap ⟨fun v ↦ (v, b), by fun_prop⟩ fun _ _ h ↦
    ⟨h, trivial⟩)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Theories of the plane restricted to curves of one colour, in the direction `b`. -/
def curveRestriction (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (b : Directions) :
    coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C) ⟶
      coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C) :=
  restrictFields C ≫ coherentNat.precomp (constantDirection b) _

/-- **The theories of curves of framed theories.** Read back through an inverse of the change of
model, a family of framed theories of the plane has as theories of curves those of the curves of
planar theories over every parameter where it is the family of these theories. -/
theorem homotopyClass_mk_curveRestriction (hC : IsSymmetricMonoidalComplete C) {L : SSet.{0}}
    (ρ₀ : L ⟶ (symmMonoidalFun (PBordFrGamma 2 2) C).core) (b : Directions)
    {g : (symmMonoidalFun (PBordFrGamma 2 2) C).core ⟶
      coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)}
    (hg : HomotopyClass.mk (fromFieldModel C ≫ g) = HomotopyClass.mk (𝟙 _)) {K : SSet.{0}}
    (k : K ⟶ L) (v : K ⟶ hoPullback (restrictFields C) (forgetColourTheory C))
    (h : HomotopyClass.mk (k ≫ ρ₀) =
      HomotopyClass.mk (v ≫ hoPullback.fst _ _ ≫ fromFieldModel C)) :
    HomotopyClass.mk (k ≫ ρ₀ ≫ g ≫ curveRestriction C b) =
      HomotopyClass.mk (v ≫ hoPullback.snd _ _) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK
  have : SSet.KanComplex (symmMonoidalFun (PBordFrGamma 2 2) C).core :=
    Bridge.kanComplex_coherentNat _ hK
  have hb : forgetColourTheory C ≫ coherentNat.precomp (constantDirection b) _ = 𝟙 _ := by
    rw [forgetColourTheory, ← coherentNat.precomp_comp,
      show constantDirection b ≫ forgetColour = 𝟙 _ by
        ext d L z
        exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl]
    exact coherentNat.precomp_id _ _
  let E := coherentNat.precomp (constantDirection b) (Functor.uncurry.obj C)
  have e₁ : HomotopyClass.mk (k ≫ ρ₀ ≫ g) = HomotopyClass.mk (v ≫ hoPullback.fst _ _) := by
    have h₁ := HomotopyClass.mk_comp_congr_left h g
    have h₂ := HomotopyClass.mk_comp_congr_right (v ≫ hoPullback.fst _ _) hg
    simp only [Category.assoc, Category.comp_id] at h₁ h₂
    exact h₁.trans h₂
  have e₂ := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right
    (v ≫ hoPullback.path (restrictFields C) (forgetColourTheory C)) (Bridge.mk_pathSpace_ev _)) E
  simp only [Category.assoc] at e₂
  rw [← hoPullback.condition₀_assoc, ← hoPullback.condition₁_assoc, hb, Category.comp_id] at e₂
  refine Eq.trans ?_ e₂
  simpa only [curveRestriction, Category.assoc] using
    HomotopyClass.mk_comp_congr_left e₁ (restrictFields C ≫ E)

variable {Y : Type} [TopologicalSpace Y]

/-- The natural map of a family of theories of curves over the simplices of the colours, on
coloured curves with parameters. -/
def colouredFamily (ρ : ContinuousMap.yonedaPresheaf extSimplexTop Y ⟶
      coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) :
    curveTensor.obj (ContinuousMap.yonedaPresheaf extSimplexTop Y) ⟶ model C :=
  Functor.whiskerLeft forgetLast (smoothPairs _) ≫
    strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight _) (familyTheory ρ)

/-- **A family on coloured curves.** A natural map on coloured curves which is a family of
theories of curves on curves with parameters is that family over every parameter. -/
theorem π₀_mk_ofHom_whiskerLeft_comp (hC : IsSymmetricMonoidalComplete C)
    {t : forgetLast ⋙ fieldBord (colouredFrameType Y) ⟶ model C}
    {ρ : ContinuousMap.yonedaPresheaf extSimplexTop Y ⟶
      coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)}
    (ht : SSet.π₀.mk (Canon.mapSpace.ofHom (toFields Y ≫ t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (colouredFamily ρ)))
    {K : SSet.{0}} (k : K ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y)
    (i : curves ⋙ tensorRight K ⟶ fieldBord (colouredFrameType Y))
    (hi : smoothPairs K ≫ i = (_ ◁ (Functor.const _).map k) ≫ colouredPairing Y) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (Functor.whiskerLeft forgetLast i ≫ t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
        (familyTheory (k ≫ ρ)))) := by
  have hF := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  refine π₀_mk_ofHom_eq_of_comp
    (Functor.whiskerLeft forgetLast (smoothPairs K))
    (fun d ↦ Canon.IsWeakEquivalence.whiskerRight ((Bridge.isWeakEquivalence_iff _).2
      ((DimensionOne.isWeakEquivalence_toContBord_app _).comp
        (isWeakEquivalence_of_isIso (framesFieldIso.hom.app _)))) K) hF ?_
  have e : Functor.whiskerLeft forgetLast (smoothPairs K) ≫ Functor.whiskerLeft forgetLast i =
      curveTensor.map k ≫ toFields Y :=
    (Functor.whiskerLeft_comp _ _ _).symm.trans ((congrArg _ hi).trans
      (Functor.whiskerLeft_comp _ _ _))
  refine (congrArg (fun z ↦ SSet.π₀.mk (Canon.mapSpace.ofHom z)) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ t) e).trans (Category.assoc _ _ _)))).trans
      ((Canon.mapSpace.π₀_mk_ofHom_comp_left _ ht).trans ?_)
  rw [strictHom_familyTheory_comp]
  refine congrArg (fun z ↦ SSet.π₀.mk (Canon.mapSpace.ofHom z)) ?_
  ext d L ⟨x, y⟩
  rfl

variable {Z : Canon.GammaSpace.{0} 3}

/-- **The coloured curves in the undercategory.** Let a natural map on coloured curves be on
curves with parameters that of framed theories of the plane over the simplices of the colours.
Its rows are a family of theories of the undercategory over every parameter where these framed
theories come from planar theories whose curves are that family read through the first row. -/
theorem π₀_mk_ofHom_colouredReading (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    {R : Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (rowCells (CosliceTwo.familyObj (CosliceTwo.levels Z)))) ⟶
        underDiagram (CosliceTwo.firstTwo.obj Z)}
    (hR : Functor.uncurry.map (CosliceTwo.firstRow Z) ≫ Canon.InjectiveReplacement.unit _ ≫ R =
      Canon.InjectiveReplacement.unit _)
    {ρ₀ : ContinuousMap.yonedaPresheaf extSimplexTop Y ⟶
      (symmMonoidalFun (PBordFrGamma 2 2) (CosliceTwo.familyObj (CosliceTwo.levels Z))).core}
    {g : (symmMonoidalFun (PBordFrGamma 2 2) (CosliceTwo.familyObj (CosliceTwo.levels Z))).core ⟶
      coherentNat (fieldBord (frameType 2 2))
        (Functor.uncurry.obj (CosliceTwo.familyObj (CosliceTwo.levels Z)))}
    (hg : HomotopyClass.mk (fromFieldModel _ ≫ g) = HomotopyClass.mk (𝟙 _)) (b : Directions)
    {t : forgetLast ⋙ fieldBord (colouredFrameType Y) ⟶
      model (CosliceTwo.familyObj (CosliceTwo.levels Z))}
    (ht : SSet.π₀.mk (Canon.mapSpace.ofHom (toFields Y ≫ t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (colouredFamily (ρ₀ ≫ g ≫ curveRestriction _ b))))
    {K : SSet.{0}} (k : K ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y)
    (i : curves ⋙ tensorRight K ⟶ fieldBord (colouredFrameType Y))
    (v : K ⟶ hoPullback (restrictFields (CosliceTwo.familyObj (CosliceTwo.levels Z)))
      (forgetColourTheory _))
    (l : K ⟶ coherentNat curves
      (Functor.uncurry.obj (Codiagonal.obj (decalage (CosliceTwo.firstTwo.obj Z)))))
    (hi : smoothPairs K ≫ i = (_ ◁ (Functor.const _).map k) ≫ colouredPairing Y)
    (hk : HomotopyClass.mk (k ≫ ρ₀) =
      HomotopyClass.mk (v ≫ hoPullback.fst _ _ ≫ fromFieldModel _))
    (hv : v ≫ hoPullback.snd _ _ = l ≫ Colour.rowTheories (CosliceTwo.firstRow Z)) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (i ≫ modelRows t ≫ R)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (strictHom (familyTheory l))) := by
  have hT := CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ'
  have e := π₀_mk_ofHom_familyTheory_congr (F := forgetLast ⋙ curves)
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hT).kan
    ((homotopyClass_mk_curveRestriction hT ρ₀ b hg k v hk).trans (congrArg HomotopyClass.mk hv))
  exact π₀_mk_ofHom_colouredCurves hZ hZ' hR t i l
    ((π₀_mk_ofHom_whiskerLeft_comp hT ht k i hi).trans e)

end FusionFieldTheory.CircleValue
