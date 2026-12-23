/-
Objects of a bicategory that are, or are not, direct sums of finitely many simple objects.
-/
import Canon.CategoryTheory.Bicategory.Linear.Presemisimple
import Canon.Lemmas.Bicategory.Presemisimple.DirectSum

/-!
# Direct sums of finitely many simple objects

A direct sum of two objects of a bicategory, in the sense of
`CategoryTheory.Bicategory.BinaryDirectSum`, is a direct sum of the family of its two summands
in the sense used for presemisimple 2-categories.  So the point of a direct sum of two simple
objects is a direct sum of finitely many simple objects, with two summands.

In the other direction, in a bicategory without simple objects only the objects whose identity
1-morphism is zero are direct sums of finitely many simple objects.

## Main results

* `CategoryTheory.Bicategory.BinaryDirectSum.exists_isDirectSum_simples`
* `CategoryTheory.Bicategory.not_exists_isDirectSum_of_forall_not_isSimple`
-/

namespace CategoryTheory.Bicategory

open Limits

universe w v u

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]

namespace BinaryDirectSum

variable {X₁ X₂ : C} (S : BinaryDirectSum X₁ X₂)

/-- The family of the two summands of a direct sum. -/
def summand (X₁ X₂ : C) : Fin 2 → C
  | 0 => X₁
  | 1 => X₂

/-- The inclusions of the two summands of a direct sum, as a family. -/
def inclusion : ∀ i : Fin 2, summand X₁ X₂ i ⟶ S.pt
  | 0 => S.ι₁
  | 1 => S.ι₂

/-- The projections to the two summands of a direct sum, as a family. -/
def projection : ∀ i : Fin 2, S.pt ⟶ summand X₁ X₂ i
  | 0 => S.π₁
  | 1 => S.π₂

/-- The bicone of a direct sum of two objects, as a bicone on the family of the two 1-morphisms
`π i ≫ ι i`. -/
def familyBicone : Bicone fun i : Fin 2 => S.projection i ≫ S.inclusion i where
  pt := S.bicone.pt
  π
    | 0 => S.bicone.fst
    | 1 => S.bicone.snd
  ι
    | 0 => S.bicone.inl
    | 1 => S.bicone.inr
  ι_π
    | 0, 0 => by rw [dif_pos rfl, eqToHom_refl]; exact S.bicone.inl_fst
    | 0, 1 => by rw [dif_neg (by decide)]; exact S.bicone.inl_snd
    | 1, 0 => by rw [dif_neg (by decide)]; exact S.bicone.inr_fst
    | 1, 1 => by rw [dif_pos rfl, eqToHom_refl]; exact S.bicone.inr_snd

/-- The point of a direct sum of two simple objects is a direct sum of finitely many simple
objects, namely of the two summands. -/
theorem exists_isDirectSum_simples (h₁ : IsSimple X₁) (h₂ : IsSimple X₂) :
    ∃ (n : ℕ) (Y : Fin n → C), (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y S.pt := by
  refine ⟨2, summand X₁ X₂, ?_, S.inclusion, S.projection, ?_, ?_, S.familyBicone,
    ⟨isBilimitOfTotal _ ?_⟩, ⟨S.biconeIso⟩⟩
  · exact Fin.forall_fin_two.2 ⟨h₁, h₂⟩
  · exact Fin.forall_fin_two.2 ⟨⟨S.ιπ₁⟩, ⟨S.ιπ₂⟩⟩
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun _ => ?_, fun h => absurd rfl h⟩⟩
    · exact S.isZero_ι₁_π₂
    · exact S.isZero_ι₂_π₁
  · rw [Fin.sum_univ_two]
    exact IsBilimit.binary_total S.isBilimit

end BinaryDirectSum

/-- In a bicategory without simple objects, an object whose identity 1-morphism is not zero is
not a direct sum of finitely many simple objects: the sum of the empty family has a zero
identity, and every other sum has a simple summand. -/
theorem not_exists_isDirectSum_of_forall_not_isSimple {X : C} (h : ∀ Y : C, ¬IsSimple Y)
    (hX : ¬IsZero (𝟙 X)) :
    ¬∃ (n : ℕ) (Y : Fin n → C), (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y X := by
  rintro ⟨n, Y, hY, ι, π, -, -, b, ⟨hb⟩, ⟨e⟩⟩
  cases n with
  | zero => exact hX ((isZero_pt_of_isBilimit_of_isEmpty hb).of_iso e.symm)
  | succ n => exact h _ (hY 0)

end CategoryTheory.Bicategory
