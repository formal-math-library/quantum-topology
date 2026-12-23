/-
Colimit cocones of sections on the boxes over a family of opens, on disjoint boxes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Active
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Transformation
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Colimit
import Canon.Bridge.Proofs.InfinityCat.Rectification.SliceValues
import Canon.FactorizationHomology.OpenFamilies

/-!
# Colimit cocones on disjoint boxes

Let `L` be a set of boxes. The cocone of a section at a family of opens of `ℝⁿ` on the families of
boxes of `L` over it is a colimit exactly when its restriction to the disjoint boxes inside the
members is. At one open this restriction is a cylinder on the disjoint boxes inside it, given by the
prism of their inclusions. A diagram of a section on single opens evaluates to the values of the
map.

## Main definitions

* `FactorizationHomology.openFamIndex`, `FactorizationHomology.IsBoxVertex`
* `FactorizationHomology.activeCylinder`, `FactorizationHomology.boxesInCocone`

## Main results

* `FactorizationHomology.isColimitCylinder_sliceCocone_iff_active`
* `FactorizationHomology.hasSectionColimit_single_iff`
* `FactorizationHomology.sectionDiagram_single_evalFibre`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} (L : Set (RnBox n))

/-- The index functor of families of opens, into Segal's category. -/
abbrev openFamIndex (X : Type u) [TopologicalSpace X] : OpenFam X ⥤ SegalGamma :=
  OpenFam.index X ⋙ FinPtd.toSegal

/-- The vertices of families of opens of `ℝⁿ` that are families of boxes of `L`. -/
def IsBoxVertex (v : (nerve (OpenFam (ULift.{u} (Fin n → ℝ))) : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ s : (BoxTuple.allIn L).FullSubcategory,
    v = ComposableArrows.mk₀ ((BoxTuple.toOpens.{u} L).obj s)

variable {L}

/-- A family of boxes of `L` is a vertex of boxes. -/
theorem isBoxVertex_toOpens (s : (BoxTuple.allIn L).FullSubcategory) :
    IsBoxVertex L (ComposableArrows.mk₀ ((BoxTuple.toOpens.{u} L).obj s)) :=
  ⟨s, rfl⟩

/-- The same for a family whose boxes belong to `L`. -/
theorem isBoxVertex_toOpenFam {s : BoxTuple n} (hs : BoxTuple.allIn L s) :
    IsBoxVertex L (ComposableArrows.mk₀ ((BoxTuple.toOpenFam.{u} n).obj s)) :=
  ⟨⟨s, hs⟩, rfl⟩

variable (L) (x : OpenFam (ULift.{u} (Fin n → ℝ)))

/-- The prism of the inclusions of disjoint boxes inside the members of a family of opens. -/
def activeCylinder : Fin 2 × ActiveBoxes L x ⥤ OpenFam (ULift.{u} (Fin n → ℝ)) :=
  (𝟭 (Fin 2)).prod (ActiveBoxes.toComma L x) ⋙ commaCylinder (BoxTuple.toOpens.{u} L) x

/-- The arrows of that prism to an object under the index of the family. -/
def activeLeg {c : SegalGamma} (h : (openFamIndex _).obj x ⟶ c) :
    activeCylinder L x ⋙ openFamIndex _ ⟶ (Functor.const _).obj c :=
  Functor.whiskerLeft ((𝟭 (Fin 2)).prod (ActiveBoxes.toComma L x))
    (commaLeg (openFamIndex _) (BoxTuple.toOpens.{u} L) x h)

variable {L x} {F : SegalGamma ⥤ SSet.{u}}

/-- The cocone of a section at a family of opens on the boxes over it is a colimit exactly when it
is one on the disjoint boxes inside its members. -/
theorem isColimitCylinder_sliceCocone_iff_active
    (Φ : PartialSection (nerveProj (openFamIndex (ULift.{u} (Fin n → ℝ)))) F fun {_} _ ↦ True)
    {c : SegalGamma} [SSet.Quasicategory (F.obj c)] (h : (openFamIndex _).obj x ⟶ c) :
    SSet.IsColimitCylinder
        (sliceCocone (nerveProj (openFamIndex _)) (P := IsBoxVertex L) Φ (ComposableArrows.mk₀ x) h)
        (vertexValue (nerveProj (openFamIndex _)) Φ (ComposableArrows.mk₀ x) h) ↔
      SSet.IsColimitCylinder
        (Canon.nerveCylinder.{u} _ ≫
          sectionDiagram (openFamIndex _) Φ (activeCylinder L x) (activeLeg L x h))
        (vertexValue (nerveProj (openFamIndex _)) Φ (ComposableArrows.mk₀ x) h) := by
  exact isColimitCylinder_sliceCocone_iff_of_final (openFamIndex _) (BoxTuple.toOpens.{u} L)
    isBoxVertex_toOpens BoxTuple.injective_toOpens_obj (fun _ hv ↦ hv)
    (ActiveBoxes.toComma L x) (fun l ↦ ActiveBoxes.isWeakEquivalence_structuredArrow_toComma l) Φ h

variable (L)

/-- Disjoint boxes inside one open as choices for the family with that one member. -/
def boxesInToActive (W : Opens (ULift.{u} (Fin n → ℝ))) :
    BoxesIn (boxesInside L (boundSet W)) ⥤ ActiveBoxes L (OpenFam.single.obj W) :=
  Monotone.functor (f := fun s _ ↦ s) fun _ _ h ↦ ActiveBoxes.le_def.2 fun _ ↦ h

/-- Choices for a family with one member as disjoint boxes inside it. -/
def activeToBoxesIn (W : Opens (ULift.{u} (Fin n → ℝ))) :
    ActiveBoxes L (OpenFam.single.obj W) ⥤ BoxesIn (boxesInside L (boundSet W)) :=
  Monotone.functor (f := fun s ↦ s (0 : Fin 1)) fun _ _ h ↦ ActiveBoxes.le_def.1 h (0 : Fin 1)

instance (W : Opens (ULift.{u} (Fin n → ℝ))) : IsIso (nerveMap (boxesInToActive L W)) := by
  refine ⟨nerveMap (activeToBoxesIn L W), ?_, ?_⟩
  · exact congrArg nerveMap (CategoryTheory.Functor.ext
      (F := boxesInToActive L W ⋙ activeToBoxesIn L W)
      (G := 𝟭 _) (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)
  · exact congrArg nerveMap (CategoryTheory.Functor.ext
      (F := activeToBoxesIn L W ⋙ boxesInToActive L W)
      (G := 𝟭 _) (fun s ↦ funext fun (b : Fin 1) ↦ by
        obtain rfl : (0 : Fin 1) = b := Subsingleton.elim _ _
        rfl)
      fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The prism of the inclusions of disjoint boxes inside one open. -/
def boxesInCylinder (W : Opens (ULift.{u} (Fin n → ℝ))) :
    Fin 2 × BoxesIn (boxesInside L (boundSet W)) ⥤ OpenFam (ULift.{u} (Fin n → ℝ)) :=
  (𝟭 (Fin 2)).prod (boxesInToActive L W) ⋙ activeCylinder L (OpenFam.single.obj W)

/-- The arrows of that prism to the index of one member. -/
def boxesInLeg (W : Opens (ULift.{u} (Fin n → ℝ))) :
    boxesInCylinder L W ⋙ openFamIndex _ ⟶
      (Functor.const _).obj ((openFamIndex _).obj (OpenFam.single.obj W)) :=
  Functor.whiskerLeft ((𝟭 (Fin 2)).prod (boxesInToActive L W))
    (activeLeg L (OpenFam.single.obj W) (𝟙 _))

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  (b : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ elements q)
  (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = OpenFam.proj _)

/-- The section of a map out of families of opens. -/
abbrev openSection :
    PartialSection (nerveProj (openFamIndex (ULift.{u} (Fin n → ℝ))))
      (FinPtd.ofSegal.{u} ⋙ straighten q) fun {_} _ ↦ True :=
  sectionOfMap _ hb

/-- The cylinder of a map on the disjoint boxes inside one open, ending at its value there. -/
def boxesInCocone (W : Opens (ULift.{u} (Fin n → ℝ))) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (BoxesIn (boxesInside L (boundSet W)))) ⊗ Δ[1] ⟶
      (FinPtd.ofSegal.{u} ⋙ straighten q).obj ((openFamIndex _).obj (OpenFam.single.obj W)) :=
  Canon.nerveCylinder.{u} _ ≫
    sectionDiagram (openFamIndex _) (openSection b hb) (boxesInCylinder L W) (boxesInLeg L W)

/-- The value of a map at one open, in the straightened value. -/
abbrev openValue (W : Opens (ULift.{u} (Fin n → ℝ))) :
    ((FinPtd.ofSegal.{u} ⋙ straighten q).obj
      ((openFamIndex _).obj (OpenFam.single.obj W))) _⦋0⦌ :=
  vertexValue (nerveProj (openFamIndex _)) (openSection b hb)
    (ComposableArrows.mk₀ (OpenFam.single.obj W)) (𝟙 _)

/-- A map has a colimit cocone at one open on the boxes over it exactly when its cylinder on the
disjoint boxes inside the open is a colimit. -/
theorem hasSectionColimit_single_iff (hq : IsSymmetricMonoidal q)
    (W : Opens (ULift.{u} (Fin n → ℝ))) :
    HasSectionColimit (IsBoxVertex L) b hb (ComposableArrows.mk₀ (OpenFam.single.obj W)) ↔
      SSet.IsColimitCylinder (boxesInCocone L b hb W) (openValue b hb W) := by
  have : ∀ c, SSet.Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj c) := fun _ ↦
    quasicategory_straightenObj hq.isCoCartesianFibration _
  refine (isColimitCylinder_sliceCocone_iff_active (openSection b hb) (𝟙 _)).trans ?_
  refine (isColimitCylinder_precomp_isIso_iff
    (SSet.uliftFunctor.{u, 0}.map (nerveMap (boxesInToActive L W)))).symm.trans
    (Iff.of_eq (congrArg (fun k ↦ SSet.IsColimitCylinder k _)
      (whiskerRight_nerveCylinder_sectionDiagram (openSection b hb) (boxesInToActive L W) _ _)))

/-- A diagram of a section on single opens evaluates to the values of the map. -/
theorem sectionDiagram_single_evalFibre {J : Type} [SmallCategory J]
    (G : J ⥤ Opens (ULift.{u} (Fin n → ℝ)))
    (β : (G ⋙ OpenFam.single) ⋙ openFamIndex _ ⟶
      (Functor.const J).obj (SegalGamma.mk 1))
    (hβ : ∀ j, β.app j = 𝟙 (SegalGamma.mk 1))
    {m : SimplexCategoryᵒᵖ} (y : (SSet.uliftFunctor.{u, 0}.obj (nerve J)).obj m) :
    (evalId q (FinPtd.ofSegal.{u}.obj (SegalGamma.mk 1))).app m
        ((sectionDiagram (openFamIndex _) (openSection b hb) (G ⋙ OpenFam.single) β).app m y) =
      (b ≫ elementsToTotal q).app m (y.down ⋙ G ⋙ OpenFam.single) := by
  refine (sectionOfMap_evalId b hb _ ?_ ⟨rfl, ?_⟩).trans rfl
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (lastHom_mk _ _).trans (hβ _)

end FactorizationHomology

end
