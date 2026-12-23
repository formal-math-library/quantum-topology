/-
Words of slabs with the same presented classes.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.PresentedSlots
import Canon.Lemmas.Kontsevich.Combinatorial.WordEq

/-!
# Words with the same classes

Two words of slabs may have different morphisms and still present the same classes in every place
of a longer word.  A morphism which is put together from words and coherences is that of the
words in succession.

## Main definitions

* `FiniteTypeFoundations.SameClasses`: words that replace each other in every place.
* `FiniteTypeFoundations.IsWordMap`: a morphism is that of a word.

## Main results

* `FiniteTypeFoundations.SameClasses.presentsWord`: the classes of two such words agree.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open Kontsevich.Plat (WordEq)
open FiniteTypeFoundations.LinkedRings (SlotEq)

noncomputable section

namespace FiniteTypeFoundations

variable {X Y Z : List Bool} {W W' U V V' : List (Slab RibbonCat.sig)}

/-- Two words from `X` to `Y` present, in every place of a word, the same classes. -/
def SameClasses (X Y : List Bool) (W W' : List (Slab RibbonCat.sig)) : Prop :=
  ∃ (h : IsPath X W Y) (h' : IsPath X W' Y), ∀ (g f : ℕ) (v u : List Bool),
    SlotEq (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x})
      (ofWord W h) (ofWord W' h')

namespace SameClasses

/-- A typed word has the classes of itself. -/
theorem refl (h : IsPath X W Y) : SameClasses X Y W W := ⟨h, h, fun _ _ _ _ => .of_eq rfl⟩

/-- Words with one morphism have the same classes. -/
theorem of_wordEq (e : WordEq X Y W W') : SameClasses X Y W W' := by
  obtain ⟨h, h', e⟩ := e
  exact ⟨h, h', fun _ _ _ _ => .of_eq e⟩

/-- The relation is symmetric. -/
theorem symm (e : SameClasses X Y W W') : SameClasses X Y W' W := by
  obtain ⟨h, h', e⟩ := e
  exact ⟨h', h, fun g f v u => (e g f v u).symm⟩

/-- The relation is transitive. -/
theorem trans (e : SameClasses X Y W W') (e' : SameClasses X Y W' U) : SameClasses X Y W U := by
  obtain ⟨h, _, e⟩ := e
  obtain ⟨_, h'', e'⟩ := e'
  exact ⟨h, h'', fun g f v u => (e g f v u).trans (e' g f v u)⟩

/-- Parts in succession. -/
theorem append (e : SameClasses X Y W W') (e' : SameClasses Y Z V V') :
    SameClasses X Z (W ++ V) (W' ++ V') := by
  obtain ⟨h, h', e⟩ := e
  obtain ⟨k, k', e'⟩ := e'
  refine ⟨h.append k, h'.append k', fun g f v u => ?_⟩
  rw [ofWord_append h k, ofWord_append h' k']
  exact (e g f v u).comp (e' g f v u)

/-- Replacing a final part. -/
theorem append_left (h : IsPath X W Y) (e : SameClasses Y Z V V') :
    SameClasses X Z (W ++ V) (W ++ V') :=
  (refl h).append e

/-- Replacing an initial part. -/
theorem append_right (e : SameClasses X Y W W') (h : IsPath Y V Z) :
    SameClasses X Z (W ++ V) (W' ++ V) :=
  e.append (refl h)

/-- Passive strands on the left. -/
theorem addLeft (L : List Bool) (e : SameClasses X Y W W') :
    SameClasses (L ++ X) (L ++ Y) (W.map (Slab.addLeft L)) (W'.map (Slab.addLeft L)) := by
  obtain ⟨h, h', e⟩ := e
  refine ⟨h.addLeft L, h'.addLeft L, fun g f v u => ?_⟩
  rw [ofWord_map_addLeft L h, ofWord_map_addLeft L h']
  exact (e g f v u).whiskerLeft (ofList L)

/-- Passive strands on the right. -/
theorem addRight (R : List Bool) (e : SameClasses X Y W W') :
    SameClasses (X ++ R) (Y ++ R) (W.map (Slab.addRight R)) (W'.map (Slab.addRight R)) := by
  obtain ⟨h, h', e⟩ := e
  refine ⟨h.addRight R, h'.addRight R, fun g f v u => ?_⟩
  rw [ofWord_map_addRight R h, ofWord_map_addRight R h']
  exact (e g f v u).whiskerRight (ofList R)

/-- **The classes presented by two such words agree.** -/
theorem presentsWord {v u : List Bool} {g f : ℕ} {x : CobordismClass g f}
    (e : SameClasses v u W W') (hx : PresentsWord v u W x) : PresentsWord v u W' x := by
  obtain ⟨h, h', e⟩ := e
  have key : ∀ φ : ofList v ⟶ ofList u,
      ((λ_ (ofList v)).inv ≫ (ρ_ (𝟙_ RibbonCat ⊗ ofList v)).inv) ≫
        (𝟙_ RibbonCat ◁ φ) ▷ 𝟙_ RibbonCat ≫
          ((ρ_ (𝟙_ RibbonCat ⊗ ofList u)).hom ≫ (λ_ (ofList u)).hom) = φ := fun φ => by
    simp
  have he := e g f v u (𝟙_ RibbonCat) (𝟙_ RibbonCat)
    ((λ_ (ofList v)).inv ≫ (ρ_ (𝟙_ RibbonCat ⊗ ofList v)).inv)
    ((ρ_ (𝟙_ RibbonCat ⊗ ofList u)).hom ≫ (λ_ (ofList u)).hom)
  simp only [key] at he
  obtain ⟨W₀, h₀, he₀, hW₀⟩ := (Set.ext_iff.1 he x).1 ⟨W, h, rfl, hx⟩
  exact hW₀.congr h' fun _ => he₀

end SameClasses

/-- The morphism `φ` is that of the word `W`. -/
def IsWordMap (W : List (Slab RibbonCat.sig)) {X Y : List Bool} (φ : ofList X ⟶ ofList Y) :
    Prop :=
  ∃ h : IsPath X W Y, φ = ofWord W h

namespace IsWordMap

/-- The empty word is the identity. -/
theorem id : IsWordMap [] (𝟙 (ofList X)) := ⟨rfl, rfl⟩

/-- An equality of objects is the empty word. -/
theorem eqToHom {h : ofList X = ofList Y} : IsWordMap [] (CategoryTheory.eqToHom h) := by
  obtain rfl : X = Y := h
  exact ⟨rfl, rfl⟩

/-- An associator is the empty word. -/
theorem assoc_hom : IsWordMap [] (X := (X ++ Y) ++ Z) (Y := X ++ (Y ++ Z))
    (α_ (ofList X) (ofList Y) (ofList Z)).hom :=
  ⟨List.append_assoc _ _ _, rfl⟩

/-- An inverse associator is the empty word. -/
theorem assoc_inv : IsWordMap [] (X := X ++ (Y ++ Z)) (Y := (X ++ Y) ++ Z)
    (α_ (ofList X) (ofList Y) (ofList Z)).inv :=
  ⟨(List.append_assoc _ _ _).symm, rfl⟩

/-- Words in succession. -/
theorem comp {φ : ofList X ⟶ ofList Y} {ψ : ofList Y ⟶ ofList Z} (h : IsWordMap W φ)
    (h' : IsWordMap V ψ) : IsWordMap (W ++ V) (φ ≫ ψ) := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  exact ⟨h.append h', (ofWord_append h h').symm⟩

/-- Passive strands on the left. -/
theorem whiskerLeft (L : List Bool) {φ : ofList X ⟶ ofList Y} (h : IsWordMap W φ) :
    IsWordMap (W.map (Slab.addLeft L)) (X := L ++ X) (Y := L ++ Y) (ofList L ◁ φ) := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨h.addLeft L, (ofWord_map_addLeft L h _).symm⟩

/-- Passive strands on the right. -/
theorem whiskerRight (R : List Bool) {φ : ofList X ⟶ ofList Y} (h : IsWordMap W φ) :
    IsWordMap (W.map (Slab.addRight R)) (X := X ++ R) (Y := Y ++ R) (φ ▷ ofList R) := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨h.addRight R, (ofWord_map_addRight R h _).symm⟩

/-- A word with the same slabs. -/
theorem congr {φ : ofList X ⟶ ofList Y} (h : IsWordMap W φ) (e : W = W') : IsWordMap W' φ :=
  e ▸ h

/-- Equal morphisms give words with the same morphism. -/
theorem wordEq {φ : ofList X ⟶ ofList Y} (h : IsWordMap W φ) (h' : IsWordMap W' φ) :
    WordEq X Y W W' := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', e⟩ := h'
  exact ⟨h, h', e⟩

/-- Replaceable morphisms give words with the same classes. -/
theorem sameClasses {φ ψ : ofList X ⟶ ofList Y} (h : IsWordMap W φ) (h' : IsWordMap W' ψ)
    (e : ∀ (g f : ℕ) (v u : List Bool),
      SlotEq (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x}) φ ψ) :
    SameClasses X Y W W' := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  exact ⟨h, h', e⟩

end IsWordMap

end FiniteTypeFoundations

end
