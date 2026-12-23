import Canon.Lemmas.ComplementaryLemmas.ArithmeticTheory.Gluing
import Canon.RepresentationTheory.GeometricLanglands.ArithmeticQFT
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# An arithmetic theory with values in linear categories

To a place `v` of an arithmetic 3-manifold the theory assigns the category of the finite-dimensional
vector spaces graded by the 2-torsion `ℤ/2` of the Brauer group of `F_v`, with the line in degree
zero as the vacuum.  To the complement of a finite set `S` of places it assigns the functor that
sends spaces `V_v` to the direct sum, over the classes of the complement, of the tensor products of
the parts of the `V_v` in the degrees given by the class.  A class is a family of elements of `ℤ/2`
with sum zero.

## Main definitions and results

* `ComplementaryLemmas.ArithmeticTheory.theory X`: this theory.
* `ComplementaryLemmas.ArithmeticTheory.finrank_closedValue`: its value on `X` has dimension one.
-/

universe u

open CategoryTheory ArithmeticTopology

namespace ComplementaryLemmas.ArithmeticTheory

section

variable {P : Type u} [DecidableEq P] {S : Finset P} {E : Type u} [Field E] {A : Type u}

/-- Equal functors to graded vector spaces have equal matrices. -/
theorem map_val_congr {C : Type*} [Category C] {F G : C ⥤ GradedSpace E A} (h : F = G) {x y : C}
    (f : x ⟶ y) : (F.map f).1 = (G.map f).1 := by
  subst h
  rfl

variable [AddCommMonoid A]

variable (S E A) in
/-- The extension of a family by the vacuum at a new place. -/
abbrev extendVacuum (w : P) :
    (∀ _ : S, GradedSpace E A) ⥤ (∀ _ : ↥(insert w S), GradedSpace E A) :=
  extendByVacuum (fun _ => Cat.of (GradedSpace E A)) (fun _ => vacuum E A) S w

/-- It puts the vacuum at the new place. -/
theorem isExtension_extendVacuum (w : P) : IsExtension (extendVacuum S E A w) where
  obj x v := extendByVacuum_obj (fun _ => Cat.of (GradedSpace E A)) (fun _ => vacuum E A) S w x v
  map {x y} f v := by
    by_cases h : v.1 ∈ S
    · rw [dif_pos h]
      exact map_val_congr (dif_pos h) f
    · rw [dif_neg h]
      exact map_val_congr (dif_neg h) f

/-- The equality of the values before and after a puncture is filled. -/
theorem span_eq {w : P} (hw : w ∉ S) (x : ∀ _ : S, GradedSpace E A) :
    span E (classes S x) = span E (classes (insert w S) ((extendVacuum S E A w).obj x)) :=
  congrArg (span E) ((isExtension_extendVacuum w).classes_eq hw x)

end

/-- Two composites of transports agree. -/
theorem eqToHom_comp₃ {C : Type*} [Category C] {a b c d b' : C} (p : a = b) (q : b = c)
    (r : c = d) (p' : a = b') (q' : b' = d) :
    eqToHom p ≫ eqToHom q ≫ eqToHom r = eqToHom p' ≫ eqToHom q' := by
  simp

/-- The theory that sends graded vector spaces at the punctures to the part of degree zero of their
tensor product. -/
noncomputable def theory (X : ArithmeticThreeManifold.{0}) : FourDimensionalQFT.{0, 0, 0} ℚ X where
  cat _ := Cat.of (GradedSpace ℚ (ZMod 2))
  preadditive _ := inferInstanceAs (Preadditive (GradedSpace ℚ (ZMod 2)))
  linear _ := inferInstanceAs (Linear ℚ (GradedSpace ℚ (ZMod 2)))
  vacuum _ := vacuum ℚ (ZMod 2)
  value S := value S ℚ (ZMod 2)
  exists_multilinear _ x y := ⟨valueMap _ ℚ (ZMod 2) x y, fun _ => rfl⟩
  glue _ w hw := (isExtension_extendVacuum w).glue hw
  glue_comm S w w' hw hw' hne x := by
    have h₁ := span_eq (E := ℚ) (A := ZMod 2) hw x
    have h₂ := span_eq (E := ℚ) (A := ZMod 2) hw' x
    have h₃ := span_eq (E := ℚ) (A := ZMod 2)
      (fun h => (Finset.mem_insert.1 h).elim hne.symm hw' : w' ∉ insert w S)
      ((extendVacuum S ℚ (ZMod 2) w).obj x)
    have h₄ := span_eq (E := ℚ) (A := ZMod 2)
      (fun h => (Finset.mem_insert.1 h).elim hne hw : w ∉ insert w' S)
      ((extendVacuum S ℚ (ZMod 2) w').obj x)
    exact eqToHom_comp₃ h₁ h₃ (h₃.symm.trans (h₁.symm.trans (h₂.trans h₄))) h₂ h₄

/-- The dimension of the span of a finite set of classes. -/
theorem finrank_span {P : Type u} {E : Type u} [Field E] (T : Set (P → ℕ)) [Finite T] :
    Module.finrank E (span E T) = Nat.card T := by
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card, ← Module.finrank_finsupp_self E]
  exact (Finsupp.supportedEquivFinsupp T).finrank_eq

/-- The value of `X` itself has dimension one. -/
theorem finrank_closedValue (X : ArithmeticThreeManifold.{0}) :
    Module.finrank ℚ (theory X).closedValue = 1 := by
  have h (x : ∀ _ : (∅ : Finset X.Point), GradedSpace ℚ (ZMod 2)) :
      classes (∅ : Finset X.Point) x = {0} := by
    ext s
    change s ∈ box ∅ _ ∧ _ = _ ↔ _
    rw [mem_box]
    simp [funext_iff]
  have h' : Module.finrank ℚ (span ℚ ({0} : Set (X.Point → ℕ))) = 1 := by
    rw [finrank_span]
    simp
  exact (congrArg (fun T => Module.finrank ℚ (span ℚ T)) (h _)).trans h'

end ComplementaryLemmas.ArithmeticTheory
