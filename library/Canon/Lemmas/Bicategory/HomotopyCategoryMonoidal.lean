/-
The homotopy category of a symmetric monoidal bicategory is a symmetric monoidal category.
-/
import Canon.CategoryTheory.Bicategory.Quotient
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The homotopy category of a symmetric monoidal bicategory

The tensor homomorphism of a monoidal bicategory sends isomorphic 1-cells to isomorphic 1-cells,
so it descends to the homotopy category `Ho`, whose morphisms are the isomorphism classes of
1-cells.  The pentagonator, the middle 2-unitor, the hexagonators and the syllepsis become the
equations of a symmetric monoidal category, and the two cusp isomorphisms of a dual pair those
of an exact pairing.

## Main definitions

* `Bicategory.Ho.monoidalCategory M`: the monoidal structure of `Ho B`.
* `Bicategory.Ho.symmetricCategory C`: the symmetric structure of `Ho C`.
* `Bicategory.Ho.exactPairing P`: the exact pairing given by a dual pair.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.Ho

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two 1-cells joined by an invertible 2-cell have the same class. -/
theorem homMk_congr {a b : B} {f g : a ⟶ b} (i : f ≅ g) : homMk f = homMk g :=
  _root_.Quotient.sound ⟨i⟩

/-- Every morphism of the homotopy category is the class of a 1-cell. -/
theorem exists_homMk_eq {X Y : Ho B} (f : X ⟶ Y) : ∃ f₀ : X.as ⟶ Y.as, homMk f₀ = f :=
  _root_.Quotient.exists_rep f

/-- Two 1-cells with the same class are joined by an invertible 2-cell. -/
theorem nonempty_iso_of_homMk_eq {a b : B} {f g : a ⟶ b} (h : homMk f = homMk g) :
    Nonempty (f ≅ g) :=
  _root_.Quotient.exact h

/-- Two inverse-up-to-isomorphism 1-cells give an isomorphism of the homotopy category. -/
@[simps]
def isoMk {a b : B} (f : a ⟶ b) (g : b ⟶ a) (i : f ≫ g ≅ 𝟙 a) (j : g ≫ f ≅ 𝟙 b) :
    (⟨a⟩ : Ho B) ≅ ⟨b⟩ where
  hom := homMk f
  inv := homMk g
  hom_inv_id := homMk_congr i
  inv_hom_id := homMk_congr j

variable (M : MonoidalBicategory B)

/-- The tensor of two morphisms of the homotopy category. -/
def tensorMap {X₁ Y₁ X₂ Y₂ : Ho B} :
    (X₁ ⟶ Y₁) → (X₂ ⟶ Y₂) →
      ((⟨M.tensorObj X₁.as X₂.as⟩ : Ho B) ⟶ ⟨M.tensorObj Y₁.as Y₂.as⟩) :=
  _root_.Quotient.map₂ (fun f g => M.tensorHom f g) fun _ _ ⟨i⟩ _ _ ⟨j⟩ => ⟨M.tensorHomIso i j⟩

/-- The monoidal structure of the homotopy category of a monoidal bicategory. -/
@[reducible]
def monoidalCategory : MonoidalCategory (Ho B) :=
  letI : MonoidalCategoryStruct (Ho B) :=
    { tensorObj := fun X Y => ⟨M.tensorObj X.as Y.as⟩
      tensorHom := fun f g => tensorMap M f g
      whiskerLeft := fun X _ _ f => tensorMap M (𝟙 X) f
      whiskerRight := fun f Y => tensorMap M f (𝟙 Y)
      tensorUnit := ⟨M.tensorUnit.unit⟩
      associator := fun X Y Z => isoMk (M.assocApp X.as Y.as Z.as) (M.assocInvApp X.as Y.as Z.as)
        (M.assocUnitIso X.as Y.as Z.as).symm (M.assocCounitIso X.as Y.as Z.as)
      leftUnitor := fun X => isoMk (M.tensorUnit.lApp X.as) (M.tensorUnit.leftUnitor.inv.app X.as)
        (M.unitorCells X.as X.as (𝟙 _)).1.symm (M.unitorCells X.as X.as (𝟙 _)).2.1
      rightUnitor := fun X =>
        isoMk (M.tensorUnit.rApp X.as) (M.tensorUnit.rInvApp X.as)
          (M.unitorCells X.as X.as (𝟙 _)).2.2.1.symm (M.unitorCells X.as X.as (𝟙 _)).2.2.2.1 }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => homMk_congr (M.tensorIdIso X.as Y.as))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      obtain ⟨f₁, rfl⟩ := exists_homMk_eq f₁
      obtain ⟨f₂, rfl⟩ := exists_homMk_eq f₂
      obtain ⟨g₁, rfl⟩ := exists_homMk_eq g₁
      obtain ⟨g₂, rfl⟩ := exists_homMk_eq g₂
      exact homMk_congr (tensorator M.tensor f₁ g₁ f₂ g₂))
    (associator_naturality := fun f₁ f₂ f₃ => by
      obtain ⟨f₁, rfl⟩ := exists_homMk_eq f₁
      obtain ⟨f₂, rfl⟩ := exists_homMk_eq f₂
      obtain ⟨f₃, rfl⟩ := exists_homMk_eq f₃
      exact homMk_congr (M.assocNat f₁ f₂ f₃))
    (leftUnitor_naturality := fun f => by
      obtain ⟨f, rfl⟩ := exists_homMk_eq f
      exact homMk_congr (M.tensorUnit.lNat f))
    (rightUnitor_naturality := fun f => by
      obtain ⟨f, rfl⟩ := exists_homMk_eq f
      exact homMk_congr (M.tensorUnit.rNat f))
    (pentagon := fun W X Y Z => homMk_congr (M.pentagonator.app W.as X.as Y.as Z.as))
    (triangle := fun X Y => homMk_congr (M.twoUnitors.middleApp X.as Y.as))

/-- The braided structure of the homotopy category of a symmetric monoidal bicategory. -/
@[reducible]
def braidedCategory (C : SymMonBicat.{w, v, u}) :
    @BraidedCategory (Ho C.carrier) _ (monoidalCategory C.monoidal) :=
  letI := monoidalCategory C.monoidal
  { braiding := fun X Y => isoMk (C.symmetric.braiding.bApp X.as Y.as)
      (C.symmetric.braiding.bApp Y.as X.as) (C.symmetric.syllepsis.fullTwistIso X.as Y.as)
      (C.symmetric.syllepsis.fullTwistIso Y.as X.as)
    braiding_naturality_right := fun X _ _ f => by
      obtain ⟨f, rfl⟩ := exists_homMk_eq f
      exact homMk_congr (C.symmetric.braiding.bNat (𝟙 X.as) f)
    braiding_naturality_left := fun f Z => by
      obtain ⟨f, rfl⟩ := exists_homMk_eq f
      exact homMk_congr (C.symmetric.braiding.bNat f (𝟙 Z.as))
    hexagon_forward := fun X Y Z =>
      homMk_congr (C.symmetric.hexagonators.hexR X.as Y.as Z.as)
    hexagon_reverse := fun X Y Z =>
      homMk_congr (C.symmetric.hexagonators.hexS X.as Y.as Z.as) }

/-- The symmetric structure of the homotopy category of a symmetric monoidal bicategory. -/
@[reducible]
def symmetricCategory (C : SymMonBicat.{w, v, u}) :
    @SymmetricCategory (Ho C.carrier) _ (monoidalCategory C.monoidal) :=
  letI := monoidalCategory C.monoidal
  letI := braidedCategory C
  { symmetry := fun X Y => homMk_congr (C.symmetric.syllepsis.fullTwistIso X.as Y.as) }

/-- A dual pair `(L, R)` gives an exact pairing of the class of `R` with that of `L`. -/
@[reducible]
def exactPairing {M : MonoidalBicategory B} (P : M.DualPair) :
    @ExactPairing (Ho B) _ (monoidalCategory M) ⟨P.right⟩ ⟨P.left⟩ :=
  letI := monoidalCategory M
  { coevaluation' := homMk P.coev
    evaluation' := homMk P.ev
    coevaluation_evaluation' := by
      have h := homMk_congr P.cuspLeft
      rw [← cancel_epi (MonoidalCategoryStruct.rightUnitor (⟨P.left⟩ : Ho B)).inv,
        ← cancel_mono (MonoidalCategoryStruct.leftUnitor (⟨P.left⟩ : Ho B)).hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
      exact h
    evaluation_coevaluation' := by
      have h := homMk_congr P.cuspRight
      rw [← cancel_epi (MonoidalCategoryStruct.leftUnitor (⟨P.right⟩ : Ho B)).inv,
        ← cancel_mono (MonoidalCategoryStruct.rightUnitor (⟨P.right⟩ : Ho B)).hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
      exact h }

end CategoryTheory.Bicategory.Ho
