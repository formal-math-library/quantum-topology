import Canon.CategoryTheory.Monoidal.DavydovYetter
import Canon.CategoryTheory.Monoidal.TensorCategory.CategorificationEquivalence


noncomputable section

universe v u

open CategoryTheory MonoidalCategory Finset

namespace CategoryTheory.MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]

structure FormalAssociator where
  a : ℕ → ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)
  a_zero : ∀ X Y Z : C, a 0 X Y Z = (α_ X Y Z).hom
  naturality : ∀ (n : ℕ) {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    ((f ⊗ₘ g) ⊗ₘ h) ≫ a n X' Y' Z' = a n X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))
  pentagon : ∀ (n : ℕ) (X Y Z W : C),
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
      a p.1 X Y Z ▷ W ≫ a q.1 X (Y ⊗ Z) W ≫ X ◁ a q.2 Y Z W =
    ∑ p ∈ antidiagonal n, a p.1 (X ⊗ Y) Z W ≫ a p.2 X Y (Z ⊗ W)

structure FormalTwist where
  g : ℕ → ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y
  g_zero : ∀ X Y : C, g 0 X Y = 𝟙 (X ⊗ Y)
  naturality : ∀ (n : ℕ) {X X' Y Y' : C} (f : X ⟶ X') (f' : Y ⟶ Y'),
    (f ⊗ₘ f') ≫ g n X' Y' = g n X Y ≫ (f ⊗ₘ f')

variable {C}

def FormalTwist.IsGaugeFrom (t : FormalTwist C) (a a' : FormalAssociator C) : Prop :=
  ∀ (n : ℕ) (X Y Z : C),
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
      t.g p.1 X Y ▷ Z ≫ t.g q.1 (X ⊗ Y) Z ≫ a'.a q.2 X Y Z =
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
      a.a p.1 X Y Z ≫ X ◁ t.g q.1 Y Z ≫ t.g q.2 X (Y ⊗ Z)

variable (C) [MonoidalPreadditive C]

def FormalAssociator.constant : FormalAssociator C where
  a
    | 0, X, Y, Z => (α_ X Y Z).hom
    | _ + 1, _, _, _ => 0
  a_zero _ _ _ := rfl
  naturality n := by
    cases n with
    | zero => intros; exact associator_naturality _ _ _
    | succ n => intros; simp
  pentagon
    | 0, X, Y, Z, W => by simp [MonoidalCategory.pentagon]
    | n + 1, X, Y, Z, W => by
      refine (sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_).trans
        (sum_eq_zero fun p hp => ?_).symm
      · obtain ⟨i, j⟩ := p
        obtain ⟨l, m⟩ := q
        rw [mem_antidiagonal] at hp hq
        dsimp only at hp hq ⊢
        rcases i with _ | i <;> rcases l with _ | l <;> rcases m with _ | m <;>
          first | omega | simp
      · obtain ⟨i, j⟩ := p
        rw [mem_antidiagonal] at hp
        dsimp only at hp ⊢
        rcases i with _ | i <;> rcases j with _ | j <;> first | omega | simp

variable {C}

def FormalAssociator.IsTrivial (a : FormalAssociator C) : Prop :=
  ∃ t : FormalTwist C, t.IsGaugeFrom a (FormalAssociator.constant C)

def FormalAssociator.firstOrderClass (a : FormalAssociator C) : DavydovYetterFamily C 3 :=
  fun X => (α_ (X 0) (X 1) (X 2)).inv ≫ a.a 1 (X 0) (X 1) (X 2)


@[simp] lemma FormalAssociator.constant_a_zero (X Y Z : C) :
    (FormalAssociator.constant C).a 0 X Y Z = (α_ X Y Z).hom := rfl

@[simp] lemma FormalAssociator.constant_a_succ (n : ℕ) (X Y Z : C) :
    (FormalAssociator.constant C).a (n + 1) X Y Z = 0 := rfl

end CategoryTheory.MonoidalCategory
