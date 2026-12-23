/-
The restriction of a spatial refinement to a convex family of subsets.
-/
import Canon.Lemmas.Burnside.RefinementOfBoxes
import Canon.Lemmas.Burnside.Restrict

/-!
# Restriction of a spatial refinement

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category, `P` a
convex family of subsets `P c ⊆ F c`, and `R` a spatial refinement of `F`. The little boxes of
`R` with labels in the correspondences of the restriction of `F` to `P` form a spatial
refinement of the restriction, of the same dimension: its boxes are boxes of `R`.

## Main definitions

* `Burnside.restrictConfig P Q e`: the boxes of a collection `e`, labelled by a correspondence,
  whose labels have source in `P` and target in `Q`.
* `Burnside.SpatialRefinement.restrict R hP`: the restriction of the spatial refinement `R` to
  the convex family `P`.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace Burnside

section Config

variable {k : ℕ} {X Y Z : FiniteSet.{u}}

/-- The collection of the little boxes of a collection `e`, labelled by a correspondence `A`
from `X` to `Y`, whose labels have source in `P ⊆ X` and target in `Q ⊆ Y`: a collection of
little boxes labelled by the restriction of `A`. -/
def restrictConfig (P : Set X.carrier) (Q : Set Y.carrier) {A : X ⟶ Y}
    (e : Config k A.source) : Config k (A.restrict P Q).source :=
  e.reindex (Subtype.val : (A.restrict P Q).carrier → A.carrier) Subtype.val_injective
    (A.restrict P Q).source fun _ _ h => congrArg Subtype.val h

/-- The lower corners of the boxes of the restricted collection. -/
@[simp]
theorem restrictConfig_lower (P : Set X.carrier) (Q : Set Y.carrier) {A : X ⟶ Y}
    (e : Config k A.source) (a : (A.restrict P Q).carrier) :
    (restrictConfig P Q e).lower a = e.lower a.1 :=
  rfl

/-- The upper corners of the boxes of the restricted collection. -/
@[simp]
theorem restrictConfig_upper (P : Set X.carrier) (Q : Set Y.carrier) {A : X ⟶ Y}
    (e : Config k A.source) (a : (A.restrict P Q).carrier) :
    (restrictConfig P Q e).upper a = e.upper a.1 :=
  rfl

/-- The restricted collection depends continuously on the collection of little boxes. -/
theorem continuous_restrictConfig (P : Set X.carrier) (Q : Set Y.carrier) {A : X ⟶ Y} :
    Continuous (restrictConfig (k := k) P Q (A := A)) :=
  Config.continuous_reindex (Subtype.val : (A.restrict P Q).carrier → A.carrier)
    Subtype.val_injective (A.restrict P Q).source fun _ _ h => congrArg Subtype.val h

/-- Restricting a relabelled collection of little boxes: if a 2-morphism between the
restrictions of two correspondences acts as a 2-morphism `η` on the underlying elements, the
restriction of the collection relabelled along `η` is the restricted collection relabelled
along it. -/
theorem restrictConfig_relabel (P : Set X.carrier) (Q : Set Y.carrier) {A B : X ⟶ Y}
    (η : A ⟶ B) (η' : (A.restrict P Q : X.sub P ⟶ Y.sub Q) ⟶ B.restrict P Q)
    (h : ∀ a, (η'.toEquiv a).1 = η.toEquiv a.1) (e : Config k A.source) :
    restrictConfig P Q (relabel η e) = relabel η' (restrictConfig P Q e) := by
  refine config_ext_of_hom η' (fun a => ?_) (fun a => ?_)
  · rw [relabel_lower, restrictConfig_lower, restrictConfig_lower, h a, relabel_lower]
  · rw [relabel_upper, restrictConfig_upper, restrictConfig_upper, h a, relabel_upper]

/-- Restricting a relabelled composite of two collections of little boxes: if a 2-morphism
from the composite of the restrictions of two correspondences acts as a 2-morphism `η` on the
underlying pairs of elements, the restriction of the composite relabelled along `η` is the
composite of the restricted collections relabelled along it. -/
theorem restrictConfig_relabel_boxComp (P : Set X.carrier) (Q : Set Y.carrier)
    (S : Set Z.carrier) {A : X ⟶ Y} {B : Y ⟶ Z} {AB : X ⟶ Z} (η : A ≫ B ⟶ AB)
    (η' : (A.restrict P Q : X.sub P ⟶ Y.sub Q) ≫ (B.restrict Q S : Y.sub Q ⟶ Z.sub S) ⟶
      AB.restrict P S)
    (h : ∀ p, (η'.toEquiv p).1 = η.toEquiv ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩)
    (e₂ : Config k B.source) (e₁ : Config k A.source) :
    restrictConfig P S (relabel η (boxComp e₂ e₁)) =
      relabel η' (boxComp (restrictConfig Q S e₂) (restrictConfig P Q e₁)) := by
  refine config_ext_of_hom η' (fun p => ?_) (fun p => ?_)
  · exact ((congrArg (relabel η (boxComp e₂ e₁)).lower (h p)).trans
      (relabel_lower η (boxComp e₂ e₁) _)).trans
      (relabel_lower η' (boxComp (restrictConfig Q S e₂) (restrictConfig P Q e₁)) p).symm
  · exact ((congrArg (relabel η (boxComp e₂ e₁)).upper (h p)).trans
      (relabel_upper η (boxComp e₂ e₁) _)).trans
      (relabel_upper η' (boxComp (restrictConfig Q S e₂) (restrictConfig P Q e₁)) p).symm

end Config

namespace SpatialRefinement

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
  {P : ∀ c : C, Set (F.obj ⟨c⟩).carrier} (R : SpatialRefinement F k)
  (hP : IsConvexFamily F P)

/-- The collections of little boxes of the restriction of a spatial refinement to a convex
family: the boxes of the refinement whose labels lie in the correspondences of the restricted
diagram. -/
def restrictBoxes : LittleBoxes (Burnside.restrict F P hP) k := fun x y p =>
  ⟨fun t => restrictConfig (P x) (P y) (R.boxes p t),
    (continuous_restrictConfig (P x) (P y)).comp (R.boxes p).continuous⟩

/-- **The restriction of a spatial refinement to a convex family of subsets**: the spatial
refinement of the restricted diagram, of the same dimension, whose boxes are the boxes of `R`
with labels in the correspondences of the restricted diagram. -/
noncomputable def restrict : SpatialRefinement (Burnside.restrict F P hP) k :=
  ofBoxes (R.restrictBoxes hP)
    (fun x t => by
      change restrictConfig (P x) (P x) (R.boxes Quiver.Path.nil t) = _
      rw [R.boxes_nil]
      exact Config.ext' rfl rfl)
    (fun p f g q t ht => by
      change restrictConfig _ _ (R.boxes _ fun j => t j) = _
      rw [R.boxes_zero p f g q t ht]
      exact restrictConfig_relabel_boxComp _ _ _ _ _ (restrict_compHom_val hP _ _ _ _) _ _)
    (fun p f g q t ht => by
      change restrictConfig _ _ (R.boxes _ fun j => t j) = _
      rw [R.boxes_one p f g q t ht]
      exact restrictConfig_relabel _ _ _ _ (restrict_castHom_val hP _) _)
    (fun q t => by
      change restrictConfig _ _ (R.boxes _ fun j => t j) = _
      rw [R.boxes_id_first q t]
      exact restrictConfig_relabel _ _ _ _ (restrict_castHom_val hP _) _)
    (fun p q t hp hq => by
      change restrictConfig _ _ (R.boxes _ fun j => t j) = _
      rw [R.boxes_id_middle p q t hp hq]
      exact restrictConfig_relabel _ _ _ _ (restrict_castHom_val hP _) _)
    (fun p t => by
      change restrictConfig _ _ (R.boxes _ fun j => t j) = _
      rw [R.boxes_id_last p t]
      exact restrictConfig_relabel _ _ _ _ (restrict_castHom_val hP _) _)

end SpatialRefinement

end Burnside
