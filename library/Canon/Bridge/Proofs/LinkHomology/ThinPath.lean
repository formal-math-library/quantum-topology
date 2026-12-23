/-
Sequences of morphisms in a category with at most one morphism between two objects.
-/
import Canon.Burnside.ChainLength
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Data.List.OfFn

/-!
# Sequences of morphisms in a thin category

In a category with at most one morphism between any two objects a sequence of composable
morphisms is determined by the list of its objects. A strictly decreasing list of vertices is
turned into such a sequence.

## Main results

* `Burnside.path_eq_of_objects_eq`: two sequences with the same objects are equal.
* `Burnside.pathThrough`: the sequence through a list of objects.
-/

universe v u

open CategoryTheory

namespace Burnside

variable {C : Type u} [Category.{v} C]

/-- The objects of a sequence of composable morphisms after the first, the last one first. -/
def pathObjects {x : C} : ∀ {y : C}, Quiver.Path x y → List C
  | _, .nil => []
  | y, .cons p _ => y :: pathObjects p

/-- The number of the objects after the first is the length of the sequence. -/
theorem length_pathObjects {x : C} : ∀ {y : C} (p : Quiver.Path x y),
    (pathObjects p).length = p.length
  | _, .nil => rfl
  | _, .cons p _ => congrArg (· + 1) (length_pathObjects p)

/-- The objects of a concatenation are those of the two parts. -/
theorem pathObjects_comp {x y : C} (p : Quiver.Path x y) : ∀ {z : C} (q : Quiver.Path y z),
    pathObjects (p.comp q) = pathObjects q ++ pathObjects p
  | _, .nil => rfl
  | z, .cons q _ => congrArg (z :: ·) (pathObjects_comp p q)

/-- The last object of a sequence is the first of its list of objects. -/
theorem head?_pathObjects {x : C} : ∀ {y : C} (p : Quiver.Path x y),
    (pathObjects p).head?.getD x = y
  | _, .nil => rfl
  | _, .cons _ _ => rfl

/-- **A sequence of morphisms in a thin category is determined by its objects.** -/
theorem path_eq_of_objects_eq [Quiver.IsThin C] {x : C} :
    ∀ {y : C} (p q : Quiver.Path x y), pathObjects p = pathObjects q → p = q := by
  intro y p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons q f => exact nomatch h
  | cons p f ih =>
    intro q h
    cases q with
    | nil => exact nomatch h
    | cons q g =>
      obtain ⟨-, h'⟩ := List.cons_eq_cons.1 h
      obtain rfl : _ = _ := (head?_pathObjects p).symm.trans
        ((congrArg (fun l : List C => l.head?.getD x) h').trans (head?_pathObjects q))
      rw [ih q h', Subsingleton.elim f g]

/-- The sequence of `m + 1` morphisms from `x` through the objects `c 0, …, c (m - 1)` to `y`,
for morphisms `first` and `later` between consecutive ones. -/
def pathThrough : ∀ {m : ℕ} {x y : C} (c : Fin m → C)
    (_ : ∀ i j : Fin m, i < j → (c i ⟶ c j)) (_ : ∀ i, x ⟶ c i) (_ : ∀ i, c i ⟶ y) (_ : x ⟶ y),
    Quiver.Path x y
  | 0, _, _, _, _, _, _, f => f.toPath
  | m + 1, _, _, c, between, first, last, _ =>
    (pathThrough (fun i : Fin m => c i.castSucc)
      (fun i j h => between i.castSucc j.castSucc h) (fun i => first i.castSucc)
      (fun i => between i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
      (first (Fin.last m))).cons (last (Fin.last m))

/-- The sequence through `m` objects has `m + 1` morphisms. -/
theorem length_pathThrough : ∀ {m : ℕ} {x y : C} (c : Fin m → C)
    (h₁ : ∀ i j : Fin m, i < j → (c i ⟶ c j)) (h₂ : ∀ i, x ⟶ c i) (h₃ : ∀ i, c i ⟶ y) (f : x ⟶ y),
    (pathThrough c h₁ h₂ h₃ f).length = m + 1
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, _ => congrArg (· + 1) (length_pathThrough _ _ _ _ _)

/-- The objects of the sequence through a list are those of the list and the last one. -/
theorem pathObjects_pathThrough : ∀ {m : ℕ} {x y : C} (c : Fin m → C)
    (h₁ : ∀ i j : Fin m, i < j → (c i ⟶ c j)) (h₂ : ∀ i, x ⟶ c i) (h₃ : ∀ i, c i ⟶ y) (f : x ⟶ y),
    pathObjects (pathThrough c h₁ h₂ h₃ f) = y :: (List.ofFn c).reverse
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, _, _, c, _, _, _, _ => by
    rw [pathThrough, pathObjects, pathObjects_pathThrough, List.ofFn_succ_last (f := c),
      List.reverse_append]
    rfl

end Burnside
