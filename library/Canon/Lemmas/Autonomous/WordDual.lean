/-
Duals in the category of words of boxes, cups and caps.
-/
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.PivotUnit
import Canon.Lemmas.Autonomous.WordFree
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal

/-!
# Duals of planar diagrams

In the category of words of boxes, cups and caps the evaluation and the coevaluation of an object
are nested caps and nested cups.  The isomorphism between the dual of a tensor product and the
tensor product of the duals is an empty word, and cups and caps are dual to each other.

## Main results

* `Autonomous.WordCat.exists_evaluation_eq`, `Autonomous.WordCat.exists_coevaluation_eq`: nested
  caps and cups.
* `Autonomous.WordCat.leftDualTensorIso_eq`: the dual of a tensor product.
* `Autonomous.WordCat.exists_leftAdjointMate_cup`, `Autonomous.WordCat.exists_leftAdjointMate_cap`:
  the duals of cups and caps.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Autonomous.WordCat

variable {S : Sig.{u}}

/-- The strands of the left dual of an object: the dual strands, read backwards. -/
def turn (l : List S.Label) : List S.Label := (l.map S.dual.symm).reverse

/-- The dual of a concatenation is the concatenation of the duals, in reverse order. -/
theorem turn_append (l m : List S.Label) : turn (l ++ m) = turn m ++ turn l := by simp [turn]

/-- The strands of the chosen left dual of an object. -/
theorem leftDual_as_eq_turn (X : Obj S) : (ᘁX : Obj S).as = turn X.as := leftDual_as X

section Evaluation

/-- A morphism that is the class of a typed word with given slabs is the class of these slabs. -/
theorem exists_eq_homMk {X Y : Obj S} {f : X ⟶ Y} {w : Word X Y} {u : List (Slab S)}
    (h : f = homMk w) (hu : w.slabs = u) : ∃ hu, f = homMk ⟨u, hu⟩ := by
  subst hu
  exact ⟨w.isPath, h⟩

/-- The nested caps between a list of strands and its dual. -/
def caps : List S.Label → List (Slab S)
  | [] => []
  | x :: l => (caps l).map (Slab.addLeft [x] ∘ Slab.addRight [S.dual.symm x]) ++
      [⟨[], .cap (S.dual.symm x), []⟩]

/-- The nested caps of a concatenation are those of the second list, inside those of the first. -/
theorem caps_append (l m : List S.Label) :
    caps (l ++ m) = (caps m).map (Slab.addLeft l ∘ Slab.addRight (turn l)) ++ caps l := by
  induction l with
  | nil => simp [caps, turn]
  | cons x l ih => simp [caps, ih, Function.comp_def, Slab.addLeft, Slab.addRight, turn]

/-- The nested cups between the dual of a list of strands and the list. -/
def cups : List S.Label → List (Slab S)
  | [] => []
  | x :: l => cups l ++ [⟨turn l, .cup (S.dual.symm x), l⟩]

/-- The evaluation of an object consists of nested caps. -/
theorem exists_evaluation_eq (X : Obj S) : ∃ h, ε_ (ᘁX : Obj S) X = homMk ⟨caps X.as, h⟩ := by
  suffices H : ∀ l : List S.Label,
      ∃ h, ε_ (ᘁ(Obj.mk l : Obj S)) (Obj.mk l) = homMk ⟨caps l, h⟩ from H X.as
  intro l
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨h, e⟩ := ih
    let _ := exactPairingOfEq (S := S) _ x (S.dual.apply_symm_apply x)
    have h' : ε_ (ᘁ(Obj.mk (x :: l) : Obj S)) (Obj.mk (x :: l)) =
      ε_ ((ᘁ(Obj.mk l : Obj S)) ⊗ (Obj.mk [S.dual.symm x]))
        ((Obj.mk [x] : Obj S) ⊗ (Obj.mk l : Obj S)) := rfl
    rw [ExactPairing.tensor_evaluation_eq, e] at h'
    refine exists_eq_homMk h' ?_
    simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.gen, Word.ofEq, caps]

/-- The coevaluation of an object consists of nested cups. -/
theorem exists_coevaluation_eq (X : Obj S) :
    ∃ h, η_ (ᘁX : Obj S) X = homMk ⟨cups X.as, h⟩ := by
  suffices H : ∀ l : List S.Label,
      ∃ h, η_ (ᘁ(Obj.mk l : Obj S)) (Obj.mk l) = homMk ⟨cups l, h⟩ from H X.as
  intro l
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨h, e⟩ := ih
    let _ := exactPairingOfEq (S := S) _ x (S.dual.apply_symm_apply x)
    have h' : η_ (ᘁ(Obj.mk (x :: l) : Obj S)) (Obj.mk (x :: l)) =
      η_ ((ᘁ(Obj.mk l : Obj S)) ⊗ (Obj.mk [S.dual.symm x]))
        ((Obj.mk [x] : Obj S) ⊗ (Obj.mk l : Obj S)) := rfl
    rw [ExactPairing.tensor_coevaluation, e] at h'
    refine exists_eq_homMk h' ?_
    simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.gen, Word.ofEq, cups,
      Slab.addLeft, Slab.addRight, leftDual_as_eq_turn]

end Evaluation

section EmptyWords

/-- Objects with the same list of strands are isomorphic, through the empty word. -/
def isoOfEq {X Y : Obj S} (h : X.as = Y.as) : X ≅ Y where
  hom := homMk (Word.ofEq h)
  inv := homMk (Word.ofEq h.symm)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The dual of an empty word is an empty word. -/
theorem leftAdjointMate_isoOfEq {X Y : Obj S} (h : X.as = Y.as) :
    (ᘁ(isoOfEq h).hom) = (isoOfEq ((leftDual_as_eq_turn Y).trans
      ((congrArg turn h.symm).trans (leftDual_as_eq_turn X).symm))).hom := by
  obtain rfl : X = Y := Obj.ext h
  exact leftAdjointMate_id

/-- The dual of a tensor product has the strands of the tensor product of the duals, in reverse
order. -/
theorem leftDual_tensor_as (X Y : Obj S) :
    (ᘁ(X ⊗ Y) : Obj S).as = ((ᘁY : Obj S) ⊗ (ᘁX : Obj S)).as := by
  rw [leftDual_as_eq_turn, tensor_as, tensor_as, leftDual_as_eq_turn, leftDual_as_eq_turn,
    turn_append]

/-- The isomorphism between the dual of a tensor product and the tensor product of the duals is an
empty word. -/
theorem leftDualTensorIso_eq (X Y : Obj S) :
    leftDualTensorIso X Y = isoOfEq (leftDual_tensor_as X Y) := by
  obtain ⟨_, hX⟩ := exists_evaluation_eq X
  obtain ⟨_, hY⟩ := exists_evaluation_eq Y
  obtain ⟨_, hXY⟩ := exists_evaluation_eq (X ⊗ Y)
  refine Iso.ext (PivotalUnit.eq_of_whisker_comp_ev (Y := X ⊗ Y) ?_)
  rw [PivotalUnit.whisker_leftDualTensorIso_hom, ExactPairing.tensor_evaluation_eq, hX, hY, hXY]
  exact homMk_congr ((caps_append X.as Y.as).trans (by
    simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.ofEq, leftDual_as_eq_turn]))

end EmptyWords

section CupsCaps

/-- The dual of a cup is a cap. -/
theorem exists_leftAdjointMate_cup (x : S.Label) :
    ∃ h, (ᘁ(genHom (.cup x) : (_ : Obj S) ⟶ _)) =
      homMk ⟨[⟨[], .cap (S.dual.symm x), []⟩], h⟩ := by
  obtain ⟨_, h₁⟩ := exists_evaluation_eq (Obj.mk (Gen.cup x).dom : Obj S)
  obtain ⟨_, h₂⟩ := exists_evaluation_eq (Obj.mk (Gen.cup x).cod : Obj S)
  refine ⟨?_, PivotalUnit.eq_of_whisker_comp_ev (Y := (Obj.mk (Gen.cup x).dom : Obj S)) ?_⟩
  · rw [leftDual_as_eq_turn, leftDual_as_eq_turn]
    simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod, turn]
  · rw [leftAdjointMate_comp_evaluation, h₁, h₂]
    refine homMk_sound ?_
    simp only [Word.comp, Word.whiskerRight, leftDual_as_eq_turn]
    simpa [Word.whiskerLeft, Word.gen, caps, Slab.addLeft, Slab.addRight, Gen.dom, Gen.cod,
      turn] using Step.mk [] [⟨[], .cap (S.dual.symm x), []⟩] (Basic.zig [] [S.dual.symm x] x)

/-- The dual of a cap is a cup. -/
theorem exists_leftAdjointMate_cap (x : S.Label) :
    ∃ h, (ᘁ(genHom (.cap x) : (_ : Obj S) ⟶ _)) =
      homMk ⟨[⟨[], .cup (S.dual.symm x), []⟩], h⟩ := by
  obtain ⟨_, h₁⟩ := exists_evaluation_eq (Obj.mk (Gen.cap x).dom : Obj S)
  obtain ⟨_, h₂⟩ := exists_evaluation_eq (Obj.mk (Gen.cap x).cod : Obj S)
  refine ⟨?_, PivotalUnit.eq_of_whisker_comp_ev (Y := (Obj.mk (Gen.cap x).dom : Obj S)) ?_⟩
  · rw [leftDual_as_eq_turn, leftDual_as_eq_turn]
    simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod, turn]
  · rw [leftAdjointMate_comp_evaluation, h₁, h₂]
    refine (homMk_sound ?_).symm
    simp only [Word.comp, Word.whiskerRight, leftDual_as_eq_turn]
    simpa [Word.whiskerLeft, Word.gen, caps, Slab.addLeft, Slab.addRight, Gen.dom, Gen.cod,
      turn] using Step.mk [] [⟨[], .cap x, []⟩] (Basic.zag [S.dual x] [] (S.dual.symm x))

end CupsCaps

end Autonomous.WordCat
