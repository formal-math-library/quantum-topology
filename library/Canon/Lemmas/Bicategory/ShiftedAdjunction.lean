/-
Adjunctions between shifted 1-morphisms of a graded bicategory.
-/
import Canon.Bicategory.Shifted
import Canon.Lemmas.Bicategory.Graded
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions between shifted 1-morphisms

In a graded bicategory the unit and the counit of an adjunction between `f` and `g` are in
general not of degree zero, so that `g` is not a right adjoint of `f` among the 1-morphisms
without shift and the 2-morphisms that preserve the degree.  If the unit has degree `n` and the
counit has degree `-n`, then `g{t}` is a right adjoint of `f{s}` in the bicategory of shifted
1-morphisms whenever `s + t = -n`.

* `CategoryTheory.Bicategory.Shifted.adjunction`: the adjunction between `f{s}` and `g{t}`.
* `CategoryTheory.Bicategory.Shifted.nonempty_adjunction_shift_iff`: `g{t}` is a right adjoint
  of `f{s}` exactly when `g` is a right adjoint of `f` by a unit of degree `-(s + t)` and a
  counit of degree `s + t`.
-/

namespace CategoryTheory.Bicategory.Shifted

universe w v u

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- An adjunction between `f` and `g` in a graded bicategory whose unit has degree `n` and
whose counit has degree `-n` is an adjunction between the shifted 1-morphisms `f{s}` and `g{t}`
for all integers `s` and `t` with `s + t = -n`: with these shifts the unit and the counit
preserve the degree. -/
noncomputable def adjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Adjunction f g) {n : ℤ}
    (hu : adj.unit ∈ Grading.deg (𝟙 a) (f ≫ g) n)
    (hc : adj.counit ∈ Grading.deg (g ≫ f) (𝟙 b) (-n)) {s t : ℤ} (hst : s + t = -n) :
    Adjunction (shift f s) (shift g t) where
  unit := ⟨adj.unit, Grading.mem_of_eq (show n = 0 - (s + t) by omega) hu⟩
  counit := ⟨adj.counit, Grading.mem_of_eq (show -n = t + s - 0 by omega) hc⟩
  left_triangle := Subtype.ext adj.left_triangle
  right_triangle := Subtype.ext adj.right_triangle

/-- The underlying 2-morphisms of the unit and the counit of an adjunction between two shifted
1-morphisms `f{s}` and `g{t}` are the unit and the counit of an adjunction between `f` and
`g`. -/
def adjunctionOfShift {a b : B} {f : a ⟶ b} {g : b ⟶ a} {s t : ℤ}
    (adj : Adjunction (shift f s) (shift g t)) : Adjunction f g where
  unit := adj.unit.1
  counit := adj.counit.1
  left_triangle := congrArg Subtype.val adj.left_triangle
  right_triangle := congrArg Subtype.val adj.right_triangle

/-- The shifted 1-morphism `g{t}` is a right adjoint of `f{s}` in the bicategory of shifted
1-morphisms exactly when `g` is a right adjoint of `f` by an adjunction whose unit has degree
`-(s + t)` and whose counit has degree `s + t`. -/
theorem nonempty_adjunction_shift_iff {a b : B} {f : a ⟶ b} {g : b ⟶ a} {s t : ℤ} :
    Nonempty (Adjunction (shift f s) (shift g t)) ↔
      ∃ adj : Adjunction f g, adj.unit ∈ Grading.deg (𝟙 a) (f ≫ g) (-(s + t)) ∧
        adj.counit ∈ Grading.deg (g ≫ f) (𝟙 b) (s + t) := by
  constructor
  · rintro ⟨adj⟩
    exact ⟨adjunctionOfShift adj, Grading.mem_of_eq (show 0 - (s + t) = -(s + t) by omega)
      adj.unit.2, Grading.mem_of_eq (show t + s - 0 = s + t by omega) adj.counit.2⟩
  · rintro ⟨adj, hu, hc⟩
    exact ⟨adjunction adj hu (Grading.mem_of_eq (neg_neg _).symm hc) (neg_neg _).symm⟩

end CategoryTheory.Bicategory.Shifted
