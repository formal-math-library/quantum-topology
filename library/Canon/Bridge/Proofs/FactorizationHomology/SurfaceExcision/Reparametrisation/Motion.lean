/-
The category of families of intervals with short intervals of times of a linear motion.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Reparametrisation.Families
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Reparametrisation.ShortIntervals
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalData

/-!
# Families of intervals moving along a linear motion

For an increasing continuous map `g` of the line the families with an interval of times on which
they are steady form a category over the families of intervals with weakly contractible final
fibres, and the common parts of the images at these times form a functor to the families.

## Main definitions

* `FactorizationHomology.Bridge.Motion`
* `FactorizationHomology.Bridge.Motion.cores`
* `FactorizationHomology.Bridge.Motion.atTime`

## Main results

* `FactorizationHomology.Bridge.Motion.isVerticalData`
-/

open CategoryTheory Limits Opposite Set Filter Topology
open FactorizationHomology.IntervalOp (IsSteady motionCore linearPath)

namespace FactorizationHomology.Bridge

/-- A family is steady during an interval of times if each member is. -/
def IsSteadyFamily (g : ℝ → ℝ) (X : LineFamily) (J : ParamInterval) : Prop :=
  ∀ i, IsSteady g J.lo J.hi (X.2 i).1

/-- The families with an interval of times during which they are steady. -/
def motionProperty (g : ℝ → ℝ) : ObjectProperty (LineFamily × ParamInterval) :=
  fun x => IsSteadyFamily g x.1 x.2

/-- The category of families with intervals of times during which they are steady. -/
abbrev Motion (g : ℝ → ℝ) : Type :=
  (motionProperty g).FullSubcategory

namespace Motion

variable {g : ℝ → ℝ}

/-- Forgetting the times. -/
abbrev toFamily (g : ℝ → ℝ) : Motion g ⥤ LineFamily :=
  (motionProperty g).ι ⋙ CategoryTheory.Prod.fst LineFamily ParamInterval

variable (hg : Continuous g) (hm : StrictMono g)

/-- The common parts of the images during the intervals of times. -/
def cores : Motion g ⥤ LineFamily where
  obj x := ⟨x.obj.1.1, fun i => ⟨motionCore g x.obj.2.lo x.obj.2.hi (x.obj.1.2 i).1,
    IntervalOp.isDiscLike_motionCore hg hm x.obj.2.nonneg x.obj.2.le_one x.obj.2.le
      (x.obj.1.2 i).2 (x.property i)⟩⟩
  map {x _} f := ⟨f.hom.1.1,
    fun i i' j hi hi' hne => ((disjoint_image_iff (IntervalOp.strictMono_linearPath hm
      ⟨x.obj.2.nonneg, x.obj.2.le.trans x.obj.2.le_one⟩).injective).2
        (f.hom.1.2.1 i i' j hi hi' hne)).mono
      (fun _ h => h x.obj.2.lo ⟨le_rfl, x.obj.2.le⟩) fun _ h => h x.obj.2.lo ⟨le_rfl, x.obj.2.le⟩,
    fun i j hi => IntervalOp.motionCore_mono (leOfHom f.hom.2).1 (leOfHom f.hom.2).2
      (f.hom.1.2.2 i j hi)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The families at one time. -/
def atTime (g : ℝ → ℝ) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : LineFamily ⥤ Motion g where
  obj X := ⟨(X, ParamInterval.point t h₀ h₁), fun i => IntervalOp.isSteady_self g t (X.2 i).1⟩
  map f := ObjectProperty.homMk (f, homOfLE le_rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The whole interval of times. -/
def whole : ParamInterval :=
  ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩

theorem whole_le (J : ParamInterval) : whole ≤ J :=
  ⟨J.nonneg, J.le_one⟩

include hg hm in
/-- The short intervals of times during which a family is steady form a weakly contractible
category. -/
theorem isWeakEquivalence_steady (b : LineFamily) (K : ParamInterval) :
    Canon.IsWeakEquivalence
      (terminal.from (nerve (ParamInterval.Sub (IsSteadyFamily g b) K))) := by
  refine ParamInterval.isWeakEquivalence_terminalFrom_nerve
    (fun J J' h hJ i => (hJ i).mono h.1 h.2) fun s h₀ h₁ => ?_
  choose ε hε hs using fun i => IntervalOp.exists_isSteady hg hm (b.2 i).2
    (show s ∈ Icc (0 : ℝ) 1 from ⟨K.nonneg.trans h₀, h₁.trans K.le_one⟩)
  obtain ⟨e, he₀, he⟩ := ((eventually_all.2 fun i => Iio_mem_nhds (hε i)).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨e, he, fun J hlo hhi i => hs i _ _ ?_ ?_⟩
  · linarith [show e < ε i from he₀ i]
  · linarith [show e < ε i from he₀ i]

/-- The intervals of times during which `b` is steady as objects over `b`. -/
def fibreFunctor (g : ℝ → ℝ) (b : LineFamily) :
    ParamInterval.Sub (IsSteadyFamily g b) whole ⥤
      (Canon.fibreArrows (toFamily g) b).FullSubcategory where
  obj J := ⟨CostructuredArrow.mk (Y := (⟨(b, J.1), J.2.2⟩ : Motion g)) (𝟙 b), rfl, rfl⟩
  map {J J'} j := ObjectProperty.homMk
    (CostructuredArrow.homMk (ObjectProperty.homMk (𝟙 b, homOfLE (leOfHom j)))
      (Category.id_comp _))

instance isEquivalence_fibreFunctor (g : ℝ → ℝ) (b : LineFamily) :
    (fibreFunctor g b).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {J J'} f => by
    refine ⟨homOfLE (leOfHom f.hom.left.hom.2), ?_⟩
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ (Prod.ext ?_ (Subsingleton.elim _ _))))
    exact ((Category.comp_id _).symm.trans (CostructuredArrow.w f.hom)).symm⟩
  essSurj := ⟨fun x => by
    obtain ⟨⟨⟨⟨b', J⟩, hs⟩, ⟨⟨⟩⟩, α⟩, h, e⟩ := x
    obtain rfl : b' = b := h
    obtain rfl : α = 𝟙 b' := e
    exact ⟨⟨J, whole_le J, hs⟩, ⟨Iso.refl _⟩⟩⟩

/-- The intervals of times inside that of an object as objects of the fibre under it. -/
def underFunctor (g : ℝ → ℝ) {b : LineFamily} (x : CostructuredArrow (toFamily g) b) :
    ParamInterval.Sub (IsSteadyFamily g b) x.left.obj.2 ⥤
      StructuredArrow x (Canon.fibreArrows (toFamily g) b).ι where
  obj J := StructuredArrow.mk (Y := (fibreFunctor g b).obj ⟨J.1, whole_le J.1, J.2.2⟩)
    (CostructuredArrow.homMk (ObjectProperty.homMk (x.hom, homOfLE J.2.1)) (Category.comp_id _))
  map {J J'} j := StructuredArrow.homMk
    ((fibreFunctor g b).map (homOfLE (leOfHom j : J.1 ≤ J'.1)))
    (CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ (Prod.ext (Category.comp_id _) (Subsingleton.elim _ _))))

instance isEquivalence_underFunctor (g : ℝ → ℝ) {b : LineFamily}
    (x : CostructuredArrow (toFamily g) b) : (underFunctor g x).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {J J'} f => by
    refine ⟨homOfLE (leOfHom f.right.hom.left.hom.2), StructuredArrow.ext _ _ ?_⟩
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ (Prod.ext ?_ (Subsingleton.elim _ _))))
    exact ((Category.comp_id _).symm.trans (CostructuredArrow.w f.right.hom)).symm⟩
  essSurj := ⟨fun y => by
    obtain ⟨⟨⟨⟩⟩, ⟨⟨⟨⟨b', J⟩, hs⟩, ⟨⟨⟩⟩, α⟩, h, e⟩, φ⟩ := y
    obtain rfl : b' = b := h
    obtain rfl : α = 𝟙 b' := e
    refine ⟨⟨J, leOfHom φ.left.hom.2, hs⟩, ⟨StructuredArrow.isoMk (Iso.refl _) ?_⟩⟩
    refine CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ (Prod.ext ?_ (Subsingleton.elim _ _)))
    exact (Category.comp_id _).trans
      ((Category.comp_id _).symm.trans (CostructuredArrow.w φ)).symm⟩

/-- The arrows over identities. -/
def isVertical (g : ℝ → ℝ) : MorphismProperty (Motion g) :=
  fun x y f => ∃ h : (toFamily g).obj x = (toFamily g).obj y, (toFamily g).map f = eqToHom h

include hg hm in
/-- The vertical arrows of the collage of forgetting the times are vertical data. -/
theorem isVerticalData :
    Canon.NerveSection.IsVerticalData (Canon.FunctorCollage.inclLeft (toFamily g))
      (Canon.FunctorCollage.vertical (toFamily g) (isVertical g)) := by
  refine Canon.NerveSection.isVerticalData_collage (fun _ _ f h e => ⟨h, e⟩) (fun b => ?_)
    fun b x => ?_
  · exact Canon.isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (fibreFunctor g b).inv
      (isWeakEquivalence_steady hg hm b whole)
  · exact Canon.isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (underFunctor g x).inv
      (isWeakEquivalence_steady hg hm b x.left.obj.2)

end Motion

end FactorizationHomology.Bridge
