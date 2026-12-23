import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Conjugating by a coloured path

In a braided crossed category a pair `P`, `P'` with `P` of degree `g` around an object `Z` may be
evaluated after `P` has passed `Z`, which leaves `Z` moved by `g`.  In the open book of a braid the
pair is the path from the bottom of the page to a slot, traversed there and back.  The result is
natural in the path, multiplicative in it, and a crossing is the passing of a longer path.

## Main definitions

* `DefectTQFT.conjEval`, `DefectTQFT.conjCoev`: `P ⊗ (Z ⊗ P')` and the moved object.

## Main results

* `DefectTQFT.conjCoev_conjEval`: there and back is the loop of the pair.
* `DefectTQFT.conjEval_congr`: the result is natural in the path.
* `DefectTQFT.conjEval_nested`: nested paths compose by the action.
* `DefectTQFT.whiskerLeft_conjEval_braiding`: passing a moved object is passing with the path.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace DefectTQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g h : G} {P P' : C}

/-- A path and its reverse around `Z`, evaluated after the path has passed `Z`. -/
def conjEval (hP : S.grading.component g P) (ev : P ⊗ P' ⟶ 𝟙_ C) (Z : C) :
    P ⊗ (Z ⊗ P') ⟶ (S.action.F g).obj Z :=
  (α_ P Z P').inv ≫ (S.braiding g P hP Z).hom ▷ P' ≫ (α_ _ P P').hom ≫
    (S.action.F g).obj Z ◁ ev ≫ (ρ_ _).hom

/-- A path and its reverse are coevaluated beside the moved `Z` and the path is moved back. -/
def conjCoev (hP : S.grading.component g P) (cv : 𝟙_ C ⟶ P ⊗ P') (Z : C) :
    (S.action.F g).obj Z ⟶ P ⊗ (Z ⊗ P') :=
  (ρ_ _).inv ≫ (S.action.F g).obj Z ◁ cv ≫ (α_ _ P P').inv ≫
    (S.braiding g P hP Z).inv ▷ P' ≫ (α_ P Z P').hom

/-- Moving a pair out and back is its loop. -/
theorem conjCoev_conjEval [MonoidalPreadditive C] [MonoidalLinear k C]
    (hP : S.grading.component g P) (cv : 𝟙_ C ⟶ P ⊗ P') (ev : P ⊗ P' ⟶ 𝟙_ C) {d : k}
    (hd : cv ≫ ev = d • 𝟙 (𝟙_ C)) (Z : C) :
    conjCoev S hP cv Z ≫ conjEval S hP ev Z = d • 𝟙 ((S.action.F g).obj Z) := by
  calc conjCoev S hP cv Z ≫ conjEval S hP ev Z
      = (ρ_ _).inv ≫ (S.action.F g).obj Z ◁ (cv ≫ ev) ≫ (ρ_ _).hom := by
        simp [conjCoev, conjEval]
    _ = _ := by simp [hd]

/-- The evaluation is natural in the object in the middle. -/
@[reassoc]
theorem conjEval_natural (hP : S.grading.component g P) (ev : P ⊗ P' ⟶ 𝟙_ C) {Z Z' : C}
    (f : Z ⟶ Z') :
    P ◁ (f ▷ P') ≫ conjEval S hP ev Z' = conjEval S hP ev Z ≫ (S.action.F g).map f := by
  calc P ◁ (f ▷ P') ≫ conjEval S hP ev Z'
      = (α_ P Z P').inv ≫ (P ◁ f ≫ (S.braiding g P hP Z').hom) ▷ P' ≫ (α_ _ P P').hom ≫
          (S.action.F g).obj Z' ◁ ev ≫ (ρ_ _).hom := by simp [conjEval]
    _ = (α_ P Z P').inv ≫ (S.braiding g P hP Z).hom ▷ P' ≫ (α_ _ P P').hom ≫
          ((S.action.F g).map f ▷ (P ⊗ P') ≫ (S.action.F g).obj Z' ◁ ev) ≫ (ρ_ _).hom := by
        rw [S.braiding_naturality_right]; simp
    _ = _ := by rw [← whisker_exchange]; simp [conjEval]

/-- **The evaluation is natural in the path.** -/
theorem conjEval_congr {Q Q' : C} (hP : S.grading.component g P)
    (hQ : S.grading.component g Q) (evP : P ⊗ P' ⟶ 𝟙_ C) (evQ : Q ⊗ Q' ⟶ 𝟙_ C) (f : P ⟶ Q)
    (f' : Q' ⟶ P') (hf : f ▷ Q' ≫ evQ = P ◁ f' ≫ evP) (Z : C) :
    f ▷ (Z ⊗ Q') ≫ conjEval S hQ evQ Z = P ◁ (Z ◁ f') ≫ conjEval S hP evP Z := by
  calc f ▷ (Z ⊗ Q') ≫ conjEval S hQ evQ Z
      = (α_ P Z Q').inv ≫ (f ▷ Z ≫ (S.braiding g Q hQ Z).hom) ▷ Q' ≫ (α_ _ Q Q').hom ≫
          (S.action.F g).obj Z ◁ evQ ≫ (ρ_ _).hom := by simp [conjEval]
    _ = (α_ P Z Q').inv ≫ (S.braiding g P hP Z).hom ▷ Q' ≫ (α_ _ P Q').hom ≫
          (S.action.F g).obj Z ◁ (f ▷ Q' ≫ evQ) ≫ (ρ_ _).hom := by
        rw [S.braiding_naturality_left g hP hQ]; simp
    _ = (α_ P Z Q').inv ≫ ((S.braiding g P hP Z).hom ▷ Q' ≫
          ((S.action.F g).obj Z ⊗ P) ◁ f') ≫ (α_ _ P P').hom ≫
            (S.action.F g).obj Z ◁ evP ≫ (ρ_ _).hom := by rw [hf]; simp
    _ = _ := by rw [← whisker_exchange]; simp [conjEval]

/-- The braiding of a product of two paths, one after the other. -/
theorem braiding_tensor_hom {Q : C} (hP : S.grading.component g P)
    (hQ : S.grading.component h Q) (Z : C) :
    (S.braiding (g * h) (P ⊗ Q) (S.grading.tensor_mem hP hQ) Z).hom =
      (α_ P Q Z).hom ≫ P ◁ (S.braiding h Q hQ Z).hom ≫ (α_ P _ Q).inv ≫
        (S.braiding g P hP _).hom ▷ Q ≫ (α_ _ P Q).hom ≫
          ((S.action.γ g h).hom.app Z :
            (S.action.F g).obj ((S.action.F h).obj Z) ⟶ _) ▷ (P ⊗ Q) := by
  rw [← reassoc_of% S.hexagon_reverse g h P Q hP hQ Z]
  simp

/-- **Nested paths compose by the action.** -/
theorem conjEval_nested {Q Q' : C} (hP : S.grading.component g P)
    (hQ : S.grading.component h Q) (evP : P ⊗ P' ⟶ 𝟙_ C) (evQ : Q ⊗ Q' ⟶ 𝟙_ C) (Z : C) :
    P ◁ (conjEval S hQ evQ Z ▷ P') ≫ conjEval S hP evP _ ≫ (S.action.γ g h).hom.app Z =
      (𝟙 _ ⊗≫ conjEval S (S.grading.tensor_mem hP hQ)
        (𝟙 ((P ⊗ Q) ⊗ (Q' ⊗ P')) ⊗≫ P ◁ evQ ▷ P' ⊗≫ evP) Z) := by
  set γ : (S.action.F g).obj ((S.action.F h).obj Z) ⟶ (S.action.F (g * h)).obj Z :=
    (S.action.γ g h).hom.app Z with hγ
  set bQ := (S.braiding h Q hQ Z).hom with hbQ
  set bP := (S.braiding g P hP ((S.action.F h).obj Z)).hom with hbP
  calc P ◁ (conjEval S hQ evQ Z ▷ P') ≫ conjEval S hP evP _ ≫ γ
      = 𝟙 _ ⊗≫ (P ◁ bQ) ▷ (Q' ⊗ P') ⊗≫ ((P ⊗ (S.action.F h).obj Z) ◁ (evQ ▷ P') ≫
          bP ▷ (𝟙_ C ⊗ P')) ⊗≫ (((S.action.F g).obj ((S.action.F h).obj Z)) ◁ evP ≫
            γ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp only [conjEval, ← hbQ, ← hbP]; monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ bQ) ▷ (Q' ⊗ P') ⊗≫ bP ▷ ((Q ⊗ Q') ⊗ P') ⊗≫
          ((S.action.F g).obj ((S.action.F h).obj Z) ◁
            (P ◁ evQ ▷ P' ⊗≫ evP) ≫ γ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ bQ) ▷ (Q' ⊗ P') ⊗≫ bP ▷ ((Q ⊗ Q') ⊗ P') ⊗≫
          (γ ▷ (P ⊗ ((Q ⊗ Q') ⊗ P')) ≫ (S.action.F (g * h)).obj Z ◁
            (P ◁ evQ ▷ P' ⊗≫ evP)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by rw [conjEval, braiding_tensor_hom S hP hQ, ← hγ]; monoidal

/-- **Passing a moved object** is passing with its path. -/
theorem whiskerLeft_conjEval_braiding {W : C} (hW : S.grading.component g W)
    (hP : S.grading.component h P) (ev : P ⊗ P' ⟶ 𝟙_ C) (Z : C) :
    W ◁ conjEval S hP ev Z ≫ (S.braiding g W hW _).hom ≫ (S.action.γ g h).hom.app Z ▷ W =
      𝟙 _ ⊗≫ (S.braiding (g * h) (W ⊗ P) (S.grading.tensor_mem hW hP) Z).hom ▷ P' ⊗≫
        ((S.action.F (g * h)).obj Z ⊗ W) ◁ ev ⊗≫ 𝟙 _ := by
  set γ : (S.action.F g).obj ((S.action.F h).obj Z) ⟶ (S.action.F (g * h)).obj Z :=
    (S.action.γ g h).hom.app Z with hγ
  set bP := (S.braiding h P hP Z).hom with hbP
  set bW := (S.braiding g W hW ((S.action.F h).obj Z)).hom with hbW
  calc W ◁ conjEval S hP ev Z ≫ bW ≫ γ ▷ W
      = 𝟙 _ ⊗≫ W ◁ bP ▷ P' ⊗≫ ((W ⊗ (S.action.F h).obj Z) ◁ ev ≫ bW ▷ 𝟙_ C) ⊗≫
          (γ ▷ W) ⊗≫ 𝟙 _ := by simp only [conjEval, ← hbP]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ bP ▷ P' ⊗≫ bW ▷ (P ⊗ P') ⊗≫
          (((S.action.F g).obj ((S.action.F h).obj Z) ⊗ W) ◁ ev ≫ (γ ▷ W) ▷ 𝟙_ C) ⊗≫
            𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ bP ▷ P' ⊗≫ bW ▷ (P ⊗ P') ⊗≫
          ((γ ▷ W) ▷ (P ⊗ P') ≫ ((S.action.F (g * h)).obj Z ⊗ W) ◁ ev) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by rw [braiding_tensor_hom S hW hP, ← hγ]; monoidal

end DefectTQFT

end
