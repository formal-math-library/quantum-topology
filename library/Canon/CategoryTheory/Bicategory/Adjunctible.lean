/-
The adjunctible part of a bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The adjunctible part of a bicategory

A 1-cell of a bicategory can have a left adjoint and a right adjoint; these can have adjoints of
their own, and so on.  The 1-cells for which this never stops *have all adjoints*.  Together with
all objects and all 2-cells between them they form a subbicategory `B^adj`, the adjunctible part
of the bicategory: the largest subbicategory in which every 1-cell has a left adjoint and a right
adjoint.

## Main definitions

* `CategoryTheory.Bicategory.HasAllAdjoints f`: the 1-cell `f` lies in a class of 1-cells each of
  which has a left adjoint and a right adjoint in the class.
* `CategoryTheory.Bicategory.AdjunctiblePart B`: the objects of `B`, with the bicategory `B^adj`
  (`CategoryTheory.Bicategory.AdjunctiblePart.bicategory`); an object `a` of `B` is the object
  `AdjunctiblePart.of a` of `B^adj`.

## Main statements

* `CategoryTheory.Bicategory.HasAllAdjoints.id`, `CategoryTheory.Bicategory.HasAllAdjoints.comp`:
  identities have all adjoints, and so do composites of 1-cells with all adjoints.
-/

universe w v u

namespace CategoryTheory.Bicategory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The 1-cell `f` of a bicategory *has all adjoints*: there is a class `P` of 1-cells which
contains `f` and in which every 1-cell has a left adjoint in `P` and a right adjoint in `P`.
The 1-cells with all adjoints form the largest class of 1-cells with this property. -/
def HasAllAdjoints {a b : B} (f : a ⟶ b) : Prop :=
  ∃ P : ∀ ⦃x y : B⦄, (x ⟶ y) → Prop,
    (∀ ⦃x y : B⦄ (g : x ⟶ y), P g →
      (∃ l : y ⟶ x, P l ∧ Nonempty (l ⊣ g)) ∧ ∃ r : y ⟶ x, P r ∧ Nonempty (g ⊣ r)) ∧
    P f

/-- Identity 1-cells have all adjoints: an identity is left and right adjoint to itself. -/
theorem HasAllAdjoints.id (a : B) : HasAllAdjoints (𝟙 a) := by
  refine ⟨fun x y g => ∃ h : x = y, g = h ▸ 𝟙 x, ?_, rfl, rfl⟩
  rintro x _ g ⟨rfl, rfl⟩
  exact ⟨⟨𝟙 x, ⟨rfl, rfl⟩, ⟨Adjunction.id x⟩⟩, ⟨𝟙 x, ⟨rfl, rfl⟩, ⟨Adjunction.id x⟩⟩⟩

/-- A composite of 1-cells with all adjoints has all adjoints: the composites of the adjoints,
in the opposite order, are adjoints of the composite. -/
theorem HasAllAdjoints.comp {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (hf : HasAllAdjoints f)
    (hg : HasAllAdjoints g) : HasAllAdjoints (f ≫ g) := by
  refine ⟨fun x z k => ∃ (y : B) (f' : x ⟶ y) (g' : y ⟶ z),
    HasAllAdjoints f' ∧ HasAllAdjoints g' ∧ k = f' ≫ g', ?_, b, f, g, hf, hg, rfl⟩
  rintro x z _ ⟨y, f', g', ⟨P, hP, hPf⟩, ⟨Q, hQ, hQg⟩, rfl⟩
  obtain ⟨⟨lf, hlf, ⟨adjlf⟩⟩, ⟨rf, hrf, ⟨adjrf⟩⟩⟩ := hP f' hPf
  obtain ⟨⟨lg, hlg, ⟨adjlg⟩⟩, ⟨rg, hrg, ⟨adjrg⟩⟩⟩ := hQ g' hQg
  exact ⟨⟨lg ≫ lf, ⟨y, lg, lf, ⟨Q, hQ, hlg⟩, ⟨P, hP, hlf⟩, rfl⟩, ⟨adjlg.comp adjlf⟩⟩,
    ⟨rg ≫ rf, ⟨y, rg, rf, ⟨Q, hQ, hrg⟩, ⟨P, hP, hrf⟩, rfl⟩, ⟨adjrf.comp adjrg⟩⟩⟩

/-- The objects of the adjunctible part `B^adj` of the bicategory `B`: the objects of `B`. -/
def AdjunctiblePart (B : Type u) [Bicategory.{w, v} B] : Type u :=
  B

namespace AdjunctiblePart

/-- The object of `B^adj` given by an object of `B`. -/
def of (a : B) : AdjunctiblePart B :=
  a

/-- The object of `B` under an object of `B^adj`. -/
def obj (x : AdjunctiblePart B) : B :=
  x

/-- The adjunctible part `B^adj` of a bicategory `B`: the largest subbicategory of `B` in which
every 1-cell has a left adjoint and a right adjoint.  Its objects are the objects of `B`, its
1-cells are the 1-cells of `B` with all adjoints (`CategoryTheory.Bicategory.HasAllAdjoints`), and
its 2-cells are all the 2-cells of `B` between them; the identities, the compositions, the
whiskerings, the associators and the unitors are those of `B`.

See more: pstragowski-dualizable-objects-bicategories p.28
See more: pstragowski-dualizable-objects-bicategories p.28 -/
instance bicategory : Bicategory.{w, v} (AdjunctiblePart B) :=
  letI : CategoryStruct.{v} (AdjunctiblePart B) :=
    { Hom := fun x y => {f : x.obj ⟶ y.obj // HasAllAdjoints f}
      id := fun x => ⟨𝟙 x.obj, HasAllAdjoints.id _⟩
      comp := fun f g => ⟨f.1 ≫ g.1, f.2.comp g.2⟩ }
  letI : ∀ x y : AdjunctiblePart B, Category.{w} (x ⟶ y) := fun _ _ =>
    { Hom := fun f g => f.1 ⟶ g.1
      id := fun f => 𝟙 f.1
      comp := fun η θ => η ≫ θ }
  { whiskerLeft := fun f _ _ η => f.1 ◁ η
    whiskerRight := fun η h => η ▷ h.1
    associator := fun f g h =>
      ⟨(α_ f.1 g.1 h.1).hom, (α_ f.1 g.1 h.1).inv, (α_ f.1 g.1 h.1).hom_inv_id,
        (α_ f.1 g.1 h.1).inv_hom_id⟩
    leftUnitor := fun f =>
      ⟨(λ_ f.1).hom, (λ_ f.1).inv, (λ_ f.1).hom_inv_id, (λ_ f.1).inv_hom_id⟩
    rightUnitor := fun f =>
      ⟨(ρ_ f.1).hom, (ρ_ f.1).inv, (ρ_ f.1).hom_inv_id, (ρ_ f.1).inv_hom_id⟩
    whiskerLeft_id := fun f g => Bicategory.whiskerLeft_id f.1 g.1
    whiskerLeft_comp := fun f _ _ _ η θ => Bicategory.whiskerLeft_comp f.1 η θ
    id_whiskerLeft := fun η => Bicategory.id_whiskerLeft η
    comp_whiskerLeft := fun f g _ _ η => Bicategory.comp_whiskerLeft f.1 g.1 η
    id_whiskerRight := fun f g => Bicategory.id_whiskerRight f.1 g.1
    comp_whiskerRight := fun η θ i => Bicategory.comp_whiskerRight η θ i.1
    whiskerRight_id := fun η => Bicategory.whiskerRight_id η
    whiskerRight_comp := fun η g h => Bicategory.whiskerRight_comp η g.1 h.1
    whisker_assoc := fun f _ _ η h => Bicategory.whisker_assoc f.1 η h.1
    whisker_exchange := fun η θ => Bicategory.whisker_exchange η θ
    pentagon := fun f g h i => Bicategory.pentagon f.1 g.1 h.1 i.1
    triangle := fun f g => Bicategory.triangle f.1 g.1 }

end AdjunctiblePart

end CategoryTheory.Bicategory
