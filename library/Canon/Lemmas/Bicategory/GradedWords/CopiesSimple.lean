import Canon.Lemmas.Bicategory.GradedWords.Copies
import Canon.Lemmas.Bicategory.GradedWords.Lines
import Canon.Lemmas.Bicategory.GradedWords.Simple

/-!
# Simple objects and simple 1-morphisms of the copies of the 2-category of words

In the 2-category of copies of the 2-category of words along a function `φ`, a 1-morphism is
a zero object exactly when its word is, and it is simple exactly when its word is: the simple
1-morphisms from `x` to `y` are, up to isomorphism, the lines of the degrees, and there are
none unless `φ x = φ y`.  Two objects are equivalent exactly when they have the same label,
and every object is simple.

## Main results

* `GradedWords.Copies.simple_iff`: the simple 1-morphisms are those with a simple word.
* `GradedWords.Copies.eq_of_not_isZero`: a non-zero 1-morphism joins two objects with the same
  label.
* `GradedWords.Copies.nonempty_equivalence_iff`: two objects are equivalent exactly when they
  have the same label.
* `GradedWords.Copies.isSimple`: every object is simple.
-/

universe u v w w'

open CategoryTheory Bicategory Limits

namespace GradedWords.Copies

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  {Q : Type w} {R : Type w'} {φ : Q → R}

/-- A 1-morphism is a zero object exactly when its word is. -/
theorem isZero_iff {x y : Copies G k φ} (V : x ⟶ y) : IsZero V ↔ IsZero V.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  rfl

/-- A 1-morphism which is not zero joins two objects with the same label. -/
theorem eq_of_not_isZero {x y : Copies G k φ} {V : x ⟶ y} (hV : ¬IsZero V) :
    φ x.as = φ y.as :=
  not_not.1 fun h => hV ((isZero_iff V).2 (V.isZero h))

/-- The composite of a zero 1-morphism with any 1-morphism is zero. -/
theorem isZero_comp_left {x y z : Copies G k φ} {V : x ⟶ y} (W : y ⟶ z) (hV : IsZero V) :
    IsZero (V ≫ W) :=
  (isZero_iff _).2 (isZero_append_left W.obj ((isZero_iff V).1 hV))

/-- The 1-morphism of a word, between two objects with the same label. -/
abbrev ofEq {x y : Copies G k φ} (h : φ x.as = φ y.as) (W : Word G k) : x ⟶ y :=
  ⟨W, fun h' => absurd h h'⟩

/-- The functor to the category of words which forgets the two objects. -/
def forget (x y : Copies G k φ) : (x ⟶ y) ⥤ Word G k where
  obj V := V.obj
  map f := f

instance (x y : Copies G k φ) : (forget x y).Faithful :=
  ⟨fun h => h⟩

instance (x y : Copies G k φ) : (forget x y).Full :=
  ⟨fun f => ⟨f, rfl⟩⟩

/-- Between two objects with the same label, the 1-morphisms form the category of words. -/
theorem isEquivalence_forget {x y : Copies G k φ} (h : φ x.as = φ y.as) :
    (forget x y).IsEquivalence where
  essSurj := ⟨fun W => ⟨ofEq h W, ⟨Iso.refl _⟩⟩⟩

/-- The simple 1-morphisms are those with a simple word. -/
theorem simple_iff {x y : Copies G k φ} (V : x ⟶ y) : Simple V ↔ Simple V.obj := by
  constructor
  · intro hV
    have := isEquivalence_forget (eq_of_not_isZero (Simple.not_isZero V))
    exact simple_obj (forget x y) V
  · intro hV
    have h : φ x.as = φ y.as := not_not.1 fun h => Simple.not_isZero V.obj (V.isZero h)
    have := isEquivalence_forget (G := G) (k := k) h
    exact (simple_obj_iff (forget x y) V).1 hV

/-- The identity 1-morphisms are simple. -/
theorem simple_id (x : Copies G k φ) : Simple (𝟙 x) :=
  (simple_iff _).2 simple_nil

/-- The identity 1-morphisms are not zero. -/
theorem not_isZero_id (x : Copies G k φ) : ¬IsZero (𝟙 x) :=
  haveI := simple_id (G := G) (k := k) x
  Simple.not_isZero (𝟙 x)

/-- The line of a degree between two objects with the same label is simple. -/
theorem simple_ofEq_line {x y : Copies G k φ} (h : φ x.as = φ y.as) (g : G) :
    Simple (ofEq (G := G) (k := k) h (line g)) :=
  (simple_iff _).2 (simple_line g)

/-- A simple 1-morphism is isomorphic to the line of a degree. -/
theorem exists_line_iso_of_simple {x y : Copies G k φ} (V : x ⟶ y) [hV : Simple V] :
    ∃ g : G, Nonempty ((line g : Word G k) ≅ V.obj) :=
  haveI := (simple_iff V).1 hV
  GradedWords.exists_line_iso_of_simple V.obj

/-- Two objects with the same label are equivalent, through the empty word. -/
def equivalenceOfEq {x y : Copies G k φ} (h : φ x.as = φ y.as) : Bicategory.Equivalence x y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := ofEq h Word.nil) (g := ofEq h.symm Word.nil)
    (Iso.refl _) (Iso.refl _)

/-- Equivalent objects have the same label. -/
theorem eq_of_equivalence {x y : Copies G k φ} (e : Bicategory.Equivalence x y) :
    φ x.as = φ y.as := by
  by_contra h
  have h0 : IsZero e.hom := (isZero_iff _).2 (e.hom.isZero h)
  exact not_isZero_id x ((isZero_comp_left e.inv h0).of_iso e.unit)

/-- Two objects are equivalent exactly when they have the same label. -/
theorem nonempty_equivalence_iff {x y : Copies G k φ} :
    Nonempty (Bicategory.Equivalence x y) ↔ φ x.as = φ y.as :=
  ⟨fun ⟨e⟩ => eq_of_equivalence e, fun h => ⟨equivalenceOfEq h⟩⟩

/-- A fully faithful 1-morphism has exactly one multi-index. -/
theorem exists_Ix_eq_singleton_of_isFullyFaithful {A X : Copies G k φ} (V : A ⟶ X)
    (hV : IsFullyFaithful V) : ∃ x : List (G × ℕ), Ix V.obj.letters = {x} := by
  obtain ⟨hfull, hfaith⟩ := hV A
  have hmap : ∀ (ψ : (Word.nil : Word G k) ⟶ Word.nil) (u v : List (G × ℕ)),
      ((postcomp A V).map (X := 𝟙 A) (Y := 𝟙 A) ψ).toFun u v =
        ψ.toFun [] [] * (if u = v ∧ u ∈ Ix V.obj.letters then 1 else 0) :=
    fun ψ u v => by
    change (tensorHom ψ (𝟙 V.obj)).toFun u v = _
    rw [tensorHom_toFun]
    rfl
  have hne : (Ix V.obj.letters).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 : (postcomp A V).map (𝟙 (𝟙 A)) = (postcomp A V).map 0 := by
      apply hom_ext_valid
      intro u hu
      change u ∈ Ix V.obj.letters at hu
      rw [hempty] at hu
      exact absurd hu (Finset.notMem_empty u)
    have h2 := congrArg (fun ψ : (Word.nil : Word G k) ⟶ Word.nil => ψ.toFun [] [])
      ((postcomp A V).map_injective h1)
    change (if ([] : List (G × ℕ)) = [] ∧ [] ∈ Ix (Word.nil : Word G k).letters then (1 : k)
      else 0) = 0 at h2
    rw [if_pos ⟨rfl, mem_Ix_nil.2 rfl⟩] at h2
    exact one_ne_zero h2
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
  by_contra hyx
  obtain ⟨ψ, hψ⟩ := (postcomp A V).map_surjective (X := 𝟙 A) (Y := 𝟙 A)
    (unitHom V.obj V.obj hx hx rfl)
  have h1 := hmap ψ x x
  have h2 := hmap ψ y y
  rw [hψ] at h1 h2
  simp only [unitHom, and_self, if_true, hx, hy, mul_one, hyx, if_false] at h1 h2
  rw [← h1] at h2
  exact zero_ne_one h2

/-- Every object is simple: it is not a zero object, its identity 1-morphism being the empty
word, and a fully faithful 1-morphism into it has one multi-index, so it is invertible. -/
theorem isSimple (X : Copies G k φ) : IsSimple X := by
  refine ⟨fun h => not_isZero_id X (h.isZero (𝟙 X)), fun A V hV => Or.inr ?_⟩
  obtain ⟨x, hx⟩ := exists_Ix_eq_singleton_of_isFullyFaithful V hV
  have hφ : φ A.as = φ X.as := not_not.1 fun h =>
    haveI := simple_of_Ix_eq_singleton (k := k) hx
    Simple.not_isZero V.obj (V.isZero h)
  have e₁ : (Word.nil : Word G k) ≅ V.obj.append (line (-deg x)) :=
    isoOfIxEqSingleton Ix_nil_eq (Ix_append_eq_singleton hx (Ix_line _)) (by simp)
  have e₂ : (line (-deg x) : Word G k).append V.obj ≅ Word.nil :=
    isoOfIxEqSingleton (Ix_append_eq_singleton (Ix_line _) hx) Ix_nil_eq (by simp)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := V) (g := ofEq hφ.symm (line (-deg x)))
    (isoMk e₁) (isoMk e₂), ⟨Iso.refl _⟩⟩

end GradedWords.Copies
