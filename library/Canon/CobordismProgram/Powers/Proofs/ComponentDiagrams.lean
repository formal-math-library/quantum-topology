import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices

/-!
# Diagrams of components

Components chosen at every index and closed under restriction form a diagram, injectively fibrant
with the ambient one.  So a map whose values lie, up to components, in the image of a map which is
at every index a weak equivalence onto the components it meets is homotopic to one through it.

## Main definitions and results

* `CobordismProgram.Powers.imageDiagram`
* `CobordismProgram.Powers.exists_π₀_eq_postcomp`
-/

open CategoryTheory Simplicial Opposite

namespace CobordismProgram.Powers

open Canon

universe u

variable {J : Type} [SmallCategory J] {M₀ M X : J ⥤ SSet.{u}} (d : M₀ ⟶ M)

/-- The components met by a map of diagrams at an index. -/
abbrev imageComponents (p : J) : Set (SSet.π₀ (M.obj p)) :=
  Set.range (SSet.mapπ₀ (d.app p))

/-- Restriction preserves the components met by a map of diagrams. -/
theorem mapπ₀_mem_imageComponents {p q : J} (g : p ⟶ q) {c : SSet.π₀ (M.obj p)}
    (hc : c ∈ imageComponents d p) : SSet.mapπ₀ (M.map g) c ∈ imageComponents d q := by
  obtain ⟨b, rfl⟩ := hc
  refine ⟨SSet.mapπ₀ (M₀.map g) b, ?_⟩
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, d.naturality]

/-- The points of an image lie in the components it meets. -/
theorem π₀_mk_mem_imageComponents (p : J) (x : (M₀.obj p) _⦋0⦌) :
    SSet.π₀.mk ((d.app p).app _ x) ∈ imageComponents d p :=
  ⟨SSet.π₀.mk x, SSet.mapπ₀_mk _ x⟩

/-- Restriction of the components met by a map of diagrams. -/
def imageRestrict {p q : J} (g : p ⟶ q) :
    (componentsSubcomplex (M.obj p) (imageComponents d p) : SSet) ⟶
      (componentsSubcomplex (M.obj q) (imageComponents d q) : SSet) :=
  componentsLift _ ((componentsSubcomplex _ (imageComponents d p)).ι ≫ M.map g) fun x => by
    have := mapπ₀_mem_imageComponents d g
      (π₀_mk_mem_of_componentsSubcomplex (imageComponents d p) x)
    rwa [SSet.mapπ₀_mk] at this

/-- Restriction of the components met lies over restriction. -/
@[reassoc]
theorem imageRestrict_ι {p q : J} (g : p ⟶ q) :
    imageRestrict d g ≫ (componentsSubcomplex (M.obj q) (imageComponents d q)).ι =
      (componentsSubcomplex (M.obj p) (imageComponents d p)).ι ≫ M.map g :=
  componentsLift_ι _ _ _

/-- The components met by a map of diagrams, as a diagram. -/
def imageDiagram : J ⥤ SSet.{u} where
  obj p := (componentsSubcomplex (M.obj p) (imageComponents d p) : SSet)
  map g := imageRestrict d g
  map_id p := by
    refine (cancel_mono (componentsSubcomplex (M.obj p) (imageComponents d p)).ι).1 ?_
    rw [imageRestrict_ι, M.map_id, Category.comp_id, Category.id_comp]
  map_comp {p q r} f g := by
    refine (cancel_mono (componentsSubcomplex (M.obj r) (imageComponents d r)).ι).1 ?_
    rw [imageRestrict_ι, Category.assoc, imageRestrict_ι, imageRestrict_ι_assoc, Functor.map_comp]

/-- The inclusion of the components met by a map of diagrams. -/
def imageDiagramι : imageDiagram d ⟶ M where
  app p := (componentsSubcomplex (M.obj p) (imageComponents d p)).ι
  naturality _ _ g := imageRestrict_ι d g

instance instMonoImageDiagramιApp (p : J) : Mono ((imageDiagramι d).app p) :=
  show Mono (componentsSubcomplex (M.obj p) (imageComponents d p)).ι from inferInstance

instance instMonoImageDiagramι : Mono (imageDiagramι d) :=
  NatTrans.mono_of_mono_app _

/-- A map with values in the components met factors through them. -/
theorem exists_comp_imageDiagramι {B : J ⥤ SSet.{u}} (v : B ⟶ M)
    (h : ∀ p x, SSet.π₀.mk ((v.app p).app (op ⦋0⦌) x) ∈ imageComponents d p) :
    ∃ w : B ⟶ imageDiagram d, w ≫ imageDiagramι d = v := by
  refine ⟨{ app := fun p => componentsLift _ (v.app p) (h p)
            naturality := fun p q g => ?_ },
    NatTrans.ext (funext fun p => componentsLift_ι _ (v.app p) (h p))⟩
  refine (cancel_mono (componentsSubcomplex (M.obj q) (imageComponents d q)).ι).1 ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    ((congrArg (componentsLift _ (v.app p) (h p) ≫ ·) (imageRestrict_ι d g)).trans
      (componentsLift_ι_assoc _ (v.app p) (h p) _))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (B.map g ≫ ·) (componentsLift_ι _ _ _)).trans ?_)
  exact v.naturality g

/-- The components met form an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_imageDiagram (hM : IsInjectivelyFibrant M) :
    IsInjectivelyFibrant (imageDiagram d) := by
  intro A B c hc hw u
  obtain ⟨v, hv⟩ := hM c hc hw (u ≫ imageDiagramι d)
  obtain ⟨w, hw'⟩ := exists_comp_imageDiagramι d v fun p x => by
    obtain ⟨b, hb⟩ := (hw p).bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨y, rfl⟩ := b.mk_surjective
    have := congrArg (SSet.mapπ₀ (v.app p)) hb
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app, hv] at this
    rw [← this]
    exact π₀_mk_mem_of_componentsSubcomplex (imageComponents d p) ((u.app p).app _ y)
  exact ⟨w, (cancel_mono (imageDiagramι d)).1 (by rw [Category.assoc, hw', hv])⟩

/-- A map with values in the components met by a map which is at every index a weak equivalence
onto them is homotopic to one through it. -/
theorem exists_π₀_eq_postcomp (h₀ : IsInjectivelyFibrant M₀) (h : IsInjectivelyFibrant M)
    (hd : ∀ p, IsWeakEquivalence (componentsLift (imageComponents d p) (d.app p)
      (π₀_mk_mem_imageComponents d p)))
    (u : X ⟶ M) (hu : ∀ p x, SSet.π₀.mk ((u.app p).app (op ⦋0⦌) x) ∈ imageComponents d p) :
    ∃ c, SSet.mapπ₀ (mapSpace.postcomp X d) c = SSet.π₀.mk (mapSpace.ofHom u) := by
  obtain ⟨d', hd'⟩ := exists_comp_imageDiagramι d d (π₀_mk_mem_imageComponents d)
  obtain ⟨u', hu'⟩ := exists_comp_imageDiagramι d u hu
  have hl : IsLevelwiseWeakEquivalence d' := fun p => by
    rw [show d'.app p = componentsLift (imageComponents d p) (d.app p)
      (π₀_mk_mem_imageComponents d p) from (cancel_mono ((imageDiagramι d).app p)).1
        ((NatTrans.congr_app hd' p).trans (componentsLift_ι (imageComponents d p) (d.app p)
          (π₀_mk_mem_imageComponents d p)).symm)]
    exact hd p
  obtain ⟨c, hc⟩ := (mapSpace.isWeakEquivalence_postcomp_of_levelwise hl h₀
    (isInjectivelyFibrant_imageDiagram d h) X).bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom u'))
  refine ⟨c, ?_⟩
  rw [← hd', mapSpace.postcomp_comp, SSet.mapπ₀_comp_apply, hc, SSet.mapπ₀_mk,
    mapSpace.postcomp_ofHom, hu']

end CobordismProgram.Powers
