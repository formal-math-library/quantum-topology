import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjunctions in a bicategory from factorisations of 2-cells

Let `S : a ⟶ e` and `T : b ⟶ e` be 1-morphisms of a bicategory.  If the 2-cells from `s ≫ S` to
`t ≫ T` factor in one way through a 2-cell `P : S ⟶ F ≫ T`, and in one way through a 2-cell
`Q : G ≫ S ⟶ T`, then `F` is left adjoint to `G`.
-/

open CategoryTheory Bicategory

namespace ComplementaryLemmas

/-- Two 1-morphisms `F`, `G` with 2-cells `P : S ⟶ F ≫ T` and `Q : G ≫ S ⟶ T` through which 2-cells
from `s ≫ S` to `t ≫ T` factor in one way are adjoint. -/
theorem exists_adjunction_of_factor {B : Type*} [Bicategory B] {a b e : B} {S : a ⟶ e} {T : b ⟶ e}
    {F : a ⟶ b} {G : b ⟶ a} (P : S ⟶ F ≫ T) (Q : G ≫ S ⟶ T)
    (hQ : ∀ {c : B} (s : c ⟶ a) (t : c ⟶ b), Function.Bijective fun m : s ⟶ t ≫ G =>
      m ▷ S ≫ (α_ t G S).hom ≫ t ◁ Q)
    (hP : ∀ {c : B} (s : c ⟶ a) (t : c ⟶ b), Function.Bijective fun m : s ≫ F ⟶ t =>
      s ◁ P ≫ (α_ s F T).inv ≫ m ▷ T) :
    ∃ A : Bicategory.Adjunction F G,
      A.unit ▷ S ≫ (α_ F G S).hom ≫ F ◁ Q = (λ_ S).hom ≫ P := by
  obtain ⟨η, hη⟩ := (hQ (𝟙 a) F).2 ((λ_ S).hom ≫ P)
  obtain ⟨ε, hε⟩ := (hP G (𝟙 b)).2 (Q ≫ (λ_ T).inv)
  dsimp only at hη hε
  have hε' : G ◁ P ≫ (α_ G F T).inv ≫ ε ▷ T ≫ (λ_ T).hom = Q := by
    have := congrArg (· ≫ (λ_ T).hom) hε
    simpa using this
  refine ⟨⟨η, ε, ?_, ?_⟩, hη⟩
  · rw [← cancel_mono (ρ_ F).hom]
    apply (hP (𝟙 a) F).1
    dsimp only
    calc _ = 𝟙 _ ⊗≫ (𝟙 a ◁ P ≫ η ▷ (F ≫ T)) ⊗≫ F ◁ (ε ▷ T ≫ (λ_ T).hom) ⊗≫ 𝟙 _ := by
          simp only [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ η ▷ S ⊗≫ F ◁ (G ◁ P ≫ (α_ G F T).inv ≫ ε ▷ T ≫ (λ_ T).hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (η ▷ S ≫ (α_ F G S).hom ≫ F ◁ Q) ⊗≫ 𝟙 _ := by
          rw [hε']; bicategory
      _ = _ := by rw [hη]; bicategory
  · rw [← cancel_epi (ρ_ G).inv]
    apply (hQ G (𝟙 b)).1
    dsimp only
    calc _ = 𝟙 _ ⊗≫ G ◁ (η ▷ S) ⊗≫ (ε ▷ (G ≫ S) ≫ 𝟙 b ◁ Q) ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ G ◁ (η ▷ S ≫ (α_ F G S).hom ≫ F ◁ Q) ⊗≫ (ε ▷ T ≫ (λ_ T).hom) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (G ◁ P ≫ (α_ G F T).inv ≫ ε ▷ T ≫ (λ_ T).hom) ⊗≫ 𝟙 _ := by
          rw [hη]; bicategory
      _ = _ := by rw [hε']; bicategory

end ComplementaryLemmas
