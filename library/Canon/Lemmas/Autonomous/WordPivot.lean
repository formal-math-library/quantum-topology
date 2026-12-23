/-
Double duals in the category of words of boxes, cups and caps.
-/
import Canon.CategoryTheory.Dagger.Pivotal
import Canon.Lemmas.Autonomous.WordDual
import Canon.Lemmas.Autonomous.WordMirror
import Canon.Lemmas.CategoryTheory.DoubleDual

/-!
# Double duals of planar diagrams

If the duality of strands is an involution, then every list of strands is its own double dual.  So
there is a pivot of empty words.  It is compatible with tensor products and adjoints, and natural at
cups and caps.

## Main results

* `Autonomous.WordCat.pivotIso`: the pivot.
* `Autonomous.WordCat.dagger_coevaluation`: the adjoint of a coevaluation.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Autonomous.WordCat

variable {S : Sig.{u}} [Mirror S]

/-- The strands that have a given strand as dual. -/
theorem dual_symm (x : S.Label) : S.dual.symm x = S.dual x :=
  S.dual.symm_apply_eq.mpr (Mirror.dual_dual x).symm

/-- The dual of the dual of a list of strands is the list. -/
@[simp] theorem turn_turn (l : List S.Label) : turn (turn l) = l := by
  simp [turn, Function.comp_def, dual_symm]

/-- The isomorphism between an object and its double dual: they have the same strands. -/
def pivotIso (X : Obj S) : X ≅ ᘁ(ᘁX) :=
  isoOfEq (by rw [leftDual_as_eq_turn, leftDual_as_eq_turn, turn_turn])

/-- The pivot of a tensor product. -/
theorem pivotIso_tensor (X Y : Obj S) : (pivotIso (X ⊗ Y)).hom =
    ((pivotIso X).hom ⊗ₘ (pivotIso Y).hom) ≫ DoubleDual.comparison X Y := by
  rw [DoubleDual.comparison, leftDualTensorIso_eq, leftDualTensorIso_eq, leftAdjointMate_isoOfEq]
  rfl

/-- The mirror image of the nested cups of a list of strands are the nested caps of its dual. -/
theorem mirror_cups (l : List S.Label) : Mirror.word (cups l) = caps (turn l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : turn (x :: l) = turn l ++ [S.dual x] := by simp [turn, dual_symm]
    rw [h, caps_append, ← ih]
    simp [cups, Mirror.word, caps, Mirror.gen, Slab.addLeft, Slab.addRight, dual_symm,
      Mirror.dual_dual]

/-- The adjoint of the coevaluation of an object is the evaluation of its dual. -/
theorem dagger_coevaluation (X : Obj S) :
    (η_ (ᘁX) X)† = (ᘁX : Obj S) ◁ (pivotIso X).hom ≫ ε_ (ᘁ(ᘁX)) (ᘁX) := by
  obtain ⟨_, h₁⟩ := exists_coevaluation_eq X
  obtain ⟨_, h₂⟩ := exists_evaluation_eq (ᘁX : Obj S)
  rw [h₁, h₂]
  exact homMk_congr (by
    simp [Word.mirror, mirror_cups, leftDual_as_eq_turn, Word.comp, Word.whiskerLeft, Word.ofEq])

omit [Mirror S] in
/-- The morphism of a word of one generator is the morphism of the generator, between objects with
the right strands. -/
theorem homMk_singleton (g : Gen S) {X Y : Obj S} (h : IsPath X.as [⟨[], g, []⟩] Y.as) :
    homMk ⟨_, h⟩ = (isoOfEq (Y := Obj.mk g.dom) (by simpa [Slab.src] using h.1)).hom ≫ genHom g ≫
      (isoOfEq (X := Obj.mk g.cod) (by simpa [Slab.tgt, IsPath] using h.2)).hom := rfl

/-- The pivot is natural at cups. -/
theorem pivotIso_naturality_cup (x : S.Label) :
    genHom (.cup x) ≫ (pivotIso _).hom = (pivotIso _).hom ≫ ᘁ(ᘁ(genHom (.cup x))) := by
  obtain ⟨_, h₁⟩ := exists_leftAdjointMate_cup x
  obtain ⟨_, h₂⟩ := exists_leftAdjointMate_cap (S.dual.symm x)
  rw [h₁, homMk_singleton, comp_leftAdjointMate, comp_leftAdjointMate, leftAdjointMate_isoOfEq,
    leftAdjointMate_isoOfEq, h₂]
  exact homMk_congr (by simp [Word.comp, Word.gen, Word.ofEq, dual_symm])

/-- The pivot is natural at caps. -/
theorem pivotIso_naturality_cap (x : S.Label) :
    genHom (.cap x) ≫ (pivotIso _).hom = (pivotIso _).hom ≫ ᘁ(ᘁ(genHom (.cap x))) := by
  obtain ⟨_, h₁⟩ := exists_leftAdjointMate_cap x
  obtain ⟨_, h₂⟩ := exists_leftAdjointMate_cup (S.dual.symm x)
  rw [h₁, homMk_singleton, comp_leftAdjointMate, comp_leftAdjointMate, leftAdjointMate_isoOfEq,
    leftAdjointMate_isoOfEq, h₂]
  exact homMk_congr (by simp [Word.comp, Word.gen, Word.ofEq, dual_symm])

end Autonomous.WordCat
