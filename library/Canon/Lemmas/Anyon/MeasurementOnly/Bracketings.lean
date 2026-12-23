import Canon.Anyon.MeasurementOnly.ChargeObj
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Bracketings of a row of charges

The product of a row of charges does not depend on the brackets: by Mac Lane's coherence theorem
every bracketed word in the charges, with units anywhere, is canonically isomorphic to
`Anyon.chargeTensor` of its letters.

## Main results

* `Anyon.existsUnique_iso_chargeTensor`: the canonical isomorphisms.
* `Anyon.nonempty_iso_chargeObj`: the products of the charges at points on a line.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Anyon

open FreeMonoidalCategory (project)

section Words

variable {A : Type u}

/-- The letters of a bracketed word, from left to right. -/
def letters : FreeMonoidalCategory A → List A
  | .of x => [x]
  | .unit => []
  | .tensor X Y => letters X ++ letters Y

/-- The word bracketed to the right, with the unit at its end. -/
def rightWord : List A → FreeMonoidalCategory A
  | [] => 𝟙_ (FreeMonoidalCategory A)
  | x :: l => FreeMonoidalCategory.of x ⊗ rightWord l

/-- The letters of the word bracketed to the right. -/
@[simp]
theorem letters_rightWord : ∀ l : List A, letters (rightWord l) = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (letters_rightWord l)

/-- Canonical morphisms keep the letters. -/
theorem letters_eq_of_hom {X Y : FreeMonoidalCategory A} (f : X ⟶ Y) : letters X = letters Y := by
  induction f using FreeMonoidalCategory.Hom.inductionOn with
  | id X => rfl
  | α_hom X Y Z => exact List.append_assoc _ _ _
  | α_inv X Y Z => exact (List.append_assoc _ _ _).symm
  | l_hom X => rfl
  | l_inv X => rfl
  | ρ_hom X => exact List.append_nil _
  | ρ_inv X => exact (List.append_nil _).symm
  | comp f g hf hg => exact hf.trans hg
  | whiskerLeft X f hf => exact congrArg (letters X ++ ·) hf
  | whiskerRight f Z hf => exact congrArg (· ++ letters Z) hf

/-- The product of two words bracketed to the right. -/
def appendHom : ∀ l m : List A, rightWord l ⊗ rightWord m ⟶ rightWord (l ++ m)
  | [], m => (λ_ (rightWord m)).hom
  | x :: l, m => (α_ (FreeMonoidalCategory.of x) (rightWord l) (rightWord m)).hom ≫
      FreeMonoidalCategory.of x ◁ appendHom l m

/-- Every word can be bracketed to the right. -/
def toRight : ∀ X : FreeMonoidalCategory A, X ⟶ rightWord (letters X)
  | .of x => (ρ_ (FreeMonoidalCategory.of x)).inv
  | .unit => 𝟙 _
  | .tensor X Y => (toRight X ⊗ₘ toRight Y) ≫ appendHom (letters X) (letters Y)

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of the charges of a word bracketed to the right. -/
theorem project_rightWord : ∀ l : List C, (project (id : C → C)).obj (rightWord l) = chargeTensor l
  | [] => rfl
  | x :: l => congrArg (x ⊗ ·) (project_rightWord l)

/-- **The product of a row of charges does not depend on the brackets.** The products of all
bracketed words in the charges, with units anywhere, have isomorphisms to `chargeTensor` of their
letters that commute with all associators and unitors and are the identity on the words bracketed
to the right. There is exactly one such family. -/
theorem existsUnique_iso_chargeTensor :
    ∃! e : ∀ X : FreeMonoidalCategory C, (project (id : C → C)).obj X ≅ chargeTensor (letters X),
      (∀ (X Y : FreeMonoidalCategory C) (f : X ⟶ Y), ∃ h : letters X = letters Y,
        (project id).map f ≫ (e Y).hom = (e X).hom ≫ eqToHom (congrArg chargeTensor h)) ∧
      ∀ l : List C, ∃ h : (project id).obj (rightWord l) = chargeTensor (letters (rightWord l)),
        (e (rightWord l)).hom = eqToHom h := by
  refine ⟨fun X => (project id).mapIso ((Groupoid.isoEquivHom X _).symm (toRight X)) ≪≫
    eqToIso (project_rightWord (letters X)), ⟨fun X Y f => ⟨letters_eq_of_hom f, ?_⟩, fun l =>
      ⟨(project_rightWord l).trans (congrArg chargeTensor (letters_rightWord l).symm), ?_⟩⟩,
    fun e' he' => funext fun X => Iso.ext ?_⟩
  · have h : f ≫ toRight Y =
        toRight X ≫ eqToHom (congrArg rightWord (letters_eq_of_hom f)) := Subsingleton.elim _ _
    have h' := congrArg (project (id : C → C)).map h
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map] at h'
    change (project id).map f ≫ (project id).map (toRight Y) ≫
        eqToHom (project_rightWord (letters Y)) =
      ((project id).map (toRight X) ≫ eqToHom (project_rightWord (letters X))) ≫ eqToHom _
    rw [reassoc_of% h', eqToHom_trans, Category.assoc, eqToHom_trans]
  · have h : toRight (rightWord l) = eqToHom (congrArg rightWord (letters_rightWord l).symm) :=
      Subsingleton.elim _ _
    change (project id).map (toRight (rightWord l)) ≫ eqToHom (project_rightWord _) = _
    rw [h, eqToHom_map, eqToHom_trans]
  · obtain ⟨h, hX⟩ := he'.1 X _ (toRight X)
    obtain ⟨h', hl⟩ := he'.2 (letters X)
    rw [hl] at hX
    change _ = (project id).map (toRight X) ≫ eqToHom (project_rightWord _)
    rw [← cancel_mono (eqToHom (congrArg chargeTensor h)), ← hX, Category.assoc, eqToHom_trans]

/-- **The product of the charges at points on a line** is isomorphic to every product of these
charges in this order, with any brackets and units. -/
theorem nonempty_iso_chargeObj {N : ℕ} (x : Fin N → C) {X : FreeMonoidalCategory C}
    (h : letters X = List.ofFn x) : Nonempty ((project (id : C → C)).obj X ≅ chargeObj x) := by
  obtain ⟨e, -, -⟩ := existsUnique_iso_chargeTensor (C := C)
  exact ⟨e X ≪≫ eqToIso (congrArg chargeTensor h)⟩

end Anyon
