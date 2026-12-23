import Canon.Burnside.CubePlus
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the category `2^n_+`

The number of objects; the morphisms between two vertices, from a vertex to `∗` and out of
`∗`; the three objects of `2^1_+`, which form the diagram `∗ ← 1 → 0`; the cube as a full
subcategory; the symmetry that exchanges `∗` with the terminal vertex `(0, …, 0)`; the absence
of isomorphisms other than identities; and the functor to the cube.
-/

namespace Burnside

namespace CubePlusSanity

open CategoryTheory

open CubePlus (vertex toCube)

variable {n : ℕ}

/-- The vertex `(0, …, 0)` of the cube. -/
def zero (n : ℕ) : Cube n := ⟨fun _ => false⟩

/-- The objects of `2^n_+` are the vertices of the cube and one more object. -/
def objEquiv (n : ℕ) : CubePlus n ≃ Option (Fin n → Bool) where
  toFun
    | .vertex v => some v.vertex
    | .star => none
  invFun
    | some s => vertex ⟨s⟩
    | none => .star
  left_inv x := by cases x <;> rfl
  right_inv s := by cases s <;> rfl

/-- Value. The category `2^n_+` has `2^n + 1` objects. -/
theorem card_cubePlus (n : ℕ) : Nat.card (CubePlus n) = 2 ^ n + 1 := by
  rw [Nat.card_congr (objEquiv n), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fun]
  simp

/-- Value. The category `2^0_+` has two objects. -/
theorem card_cubePlus_zero : Nat.card (CubePlus 0) = 2 := by
  rw [card_cubePlus]
  rfl

/-- Property. There is at most one morphism between two objects. -/
theorem subsingleton_hom (x y : CubePlus n) : Subsingleton (x ⟶ y) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

/-- Property. Between two vertices of the cube, `2^n_+` has a morphism exactly when the cube
category has one. -/
theorem nonempty_hom_vertex_iff (v w : Cube n) :
    Nonempty (vertex v ⟶ vertex w) ↔ Nonempty (v ⟶ w) :=
  ⟨fun ⟨f⟩ => f.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩

/-- Property. There is a morphism from a vertex `v` to a vertex `w` exactly when `w` is
coordinatewise at most `v`. -/
theorem nonempty_hom_vertex_iff_le (v w : Cube n) :
    Nonempty (vertex v ⟶ vertex w) ↔ w.vertex ≤ v.vertex :=
  ⟨fun ⟨f⟩ => let ⟨g⟩ := f.down.down; g.down.down, fun h => ⟨⟨⟨⟨⟨⟨h⟩⟩⟩⟩⟩⟩⟩

/-- A vertex is `(0, …, 0)` exactly when no coordinate of it is `1`. -/
theorem eq_zero_iff (v : Cube n) : v = zero n ↔ ∀ i, v.vertex i = false := by
  obtain ⟨v⟩ := v
  exact ⟨fun h i => congrFun (congrArg Cube.vertex h) i,
    fun h => congrArg Cube.mk (funext h)⟩

/-- Property. There is a morphism from a vertex `v` to `∗` exactly when some coordinate of `v`
is `1`. -/
theorem nonempty_hom_vertex_star_iff (v : Cube n) :
    Nonempty (vertex v ⟶ CubePlus.star) ↔ ∃ i, v.vertex i = true := by
  constructor
  · rintro ⟨f⟩
    by_contra h
    exact f.down.down ((eq_zero_iff v).2 fun i => by
      cases hi : v.vertex i
      · rfl
      · exact absurd ⟨i, hi⟩ h)
  · rintro ⟨i, hi⟩
    refine ⟨⟨⟨fun h => ?_⟩⟩⟩
    rw [(eq_zero_iff v).1 h i] at hi
    exact Bool.noConfusion hi

/-- Non-example. There is no morphism from the vertex `(0, …, 0)` to `∗`. -/
theorem isEmpty_hom_zero_star (n : ℕ) : IsEmpty (vertex (zero n) ⟶ CubePlus.star) :=
  ⟨fun f => f.down.down rfl⟩

/-- Non-example. There is no morphism from `∗` to a vertex of the cube. -/
theorem isEmpty_hom_star_vertex (w : Cube n) : IsEmpty ((CubePlus.star : CubePlus n) ⟶ vertex w) :=
  ⟨fun f => f.down.down⟩

/-- Property. The only morphism from `∗` to `∗` is the identity. -/
theorem hom_star_star (f : (CubePlus.star : CubePlus n) ⟶ CubePlus.star) : f = 𝟙 CubePlus.star :=
  (subsingleton_hom _ _).elim _ _

/-- Example. In `2^1_+` the vertex `1` has a morphism to the vertex `0` and a morphism to `∗`:
the category `2^1_+` is the diagram `∗ ← 1 → 0`. -/
theorem nonempty_hom_one :
    Nonempty (vertex (⟨fun _ => true⟩ : Cube 1) ⟶ vertex ⟨fun _ => false⟩) ∧
      Nonempty (vertex (⟨fun _ => true⟩ : Cube 1) ⟶ CubePlus.star) :=
  ⟨(nonempty_hom_vertex_iff_le _ _).2 fun _ => Bool.false_le _,
    (nonempty_hom_vertex_star_iff _).2 ⟨0, rfl⟩⟩

/-- Non-example. In `2^1_+` there are no morphisms between the vertex `0` and `∗`, in either
direction, and none from `0` or from `∗` to the vertex `1`. -/
theorem isEmpty_hom_one :
    IsEmpty (vertex (⟨fun _ => false⟩ : Cube 1) ⟶ CubePlus.star) ∧
      IsEmpty ((CubePlus.star : CubePlus 1) ⟶ vertex ⟨fun _ => false⟩) ∧
      IsEmpty (vertex (⟨fun _ => false⟩ : Cube 1) ⟶ vertex ⟨fun _ => true⟩) ∧
      IsEmpty ((CubePlus.star : CubePlus 1) ⟶ vertex ⟨fun _ => true⟩) :=
  ⟨isEmpty_hom_zero_star 1, isEmpty_hom_star_vertex _,
    ⟨fun f => absurd ((nonempty_hom_vertex_iff_le _ _).1 ⟨f⟩ 0) (by decide)⟩,
    isEmpty_hom_star_vertex _⟩

/-- Example. In `2^2_+` the vertices `(1, 0)`, `(0, 1)` and `(1, 1)` have a morphism to `∗`. -/
theorem nonempty_hom_star_two :
    Nonempty (vertex (⟨![true, false]⟩ : Cube 2) ⟶ CubePlus.star) ∧
      Nonempty (vertex (⟨![false, true]⟩ : Cube 2) ⟶ CubePlus.star) ∧
      Nonempty (vertex (⟨![true, true]⟩ : Cube 2) ⟶ CubePlus.star) :=
  ⟨(nonempty_hom_vertex_star_iff _).2 ⟨0, rfl⟩, (nonempty_hom_vertex_star_iff _).2 ⟨1, rfl⟩,
    (nonempty_hom_vertex_star_iff _).2 ⟨0, rfl⟩⟩

/-- Value. In `2^0_+` the only morphisms are the identities: there is none between the vertex
and `∗`. -/
theorem hom_zero (x y : CubePlus 0) : Nonempty (x ⟶ y) ↔ x = y := by
  have hv : ∀ v : Cube 0, v = zero 0 := fun v => (eq_zero_iff v).2 fun i => i.elim0
  constructor
  · rintro ⟨f⟩
    cases x with
    | vertex v =>
      cases y with
      | vertex w => rw [hv v, hv w]
      | star => exact (f.down.down (hv v)).elim
    | star =>
      cases y with
      | vertex w => exact f.down.down.elim
      | star => rfl
  · rintro rfl
    exact ⟨𝟙 x⟩

/-- The cube category inside `2^n_+`. -/
def incl (n : ℕ) : Cube n ⥤ CubePlus n where
  obj := vertex
  map f := ⟨⟨⟨f⟩⟩⟩

/-- Property. The cube category `2^n` is a full subcategory of `2^n_+`: the inclusion of the
vertices is a fully faithful functor, injective on objects. -/
theorem incl_fullyFaithful (n : ℕ) :
    (incl n).Full ∧ (incl n).Faithful ∧ Function.Injective (incl n).obj :=
  ⟨⟨fun f => ⟨⟨⟨(nonempty_hom_vertex_iff_le _ _).1 ⟨f⟩⟩⟩, rfl⟩⟩, ⟨fun {v w} f g _ => by
      obtain ⟨⟨_⟩⟩ := f
      obtain ⟨⟨_⟩⟩ := g
      rfl⟩,
    fun _ _ h => Option.some.inj h⟩

/-- The exchange of `∗` with the vertex `(0, …, 0)`. -/
noncomputable def swap (n : ℕ) : CubePlus n → CubePlus n
  | .vertex v => open Classical in if v = zero n then .star else vertex v
  | .star => vertex (zero n)

/-- The exchange of `∗` with the vertex `(0, …, 0)` is an involution. -/
theorem swap_swap (x : CubePlus n) : swap n (swap n x) = x := by
  cases x with
  | vertex v =>
    by_cases h : v = zero n
    · simp [swap, h]
    · simp [swap, h]
  | star => simp [swap]

/-- A vertex `w` with a morphism from `(0, …, 0)` is `(0, …, 0)`. -/
theorem eq_zero_of_le {w : Cube n} (h : ∀ i, w.vertex i ≤ (zero n).vertex i) : w = zero n :=
  (eq_zero_iff w).2 fun i => le_antisymm (h i) (Bool.false_le _)

/-- The exchange of `∗` with the vertex `(0, …, 0)` carries morphisms to morphisms. -/
theorem swap_hom {x y : CubePlus n} (f : x ⟶ y) : Nonempty (swap n x ⟶ swap n y) := by
  cases x with
  | vertex v =>
    cases y with
    | vertex w =>
      by_cases hv : v = zero n
      · have hw : w = zero n := eq_zero_of_le (hv ▸ (nonempty_hom_vertex_iff_le _ _).1 ⟨f⟩)
        simp only [swap, hv, hw, if_true]
        exact ⟨𝟙 _⟩
      · by_cases hw : w = zero n
        · simp only [swap, hv, hw, if_true, if_false]
          exact ⟨⟨⟨hv⟩⟩⟩
        · simp only [swap, hv, hw, if_false]
          exact ⟨f⟩
    | star =>
      have hv : v ≠ zero n := f.down.down
      simp only [swap, hv, if_false]
      exact (nonempty_hom_vertex_iff_le _ _).2 fun _ => Bool.false_le _
  | star =>
    cases y with
    | vertex w => exact f.down.down.elim
    | star => exact ⟨𝟙 _⟩

/-- Property. In `2^n_+` the terminal vertex `(0, …, 0)` of the cube is doubled: the exchange
of `∗` with the vertex `(0, …, 0)` is a bijection of the objects under which the pairs of
objects joined by a morphism are the same. -/
theorem exists_equiv_swap (n : ℕ) :
    ∃ e : CubePlus n ≃ CubePlus n, e CubePlus.star = vertex (zero n) ∧ e (vertex (zero n)) = CubePlus.star ∧
      (∀ v : Cube n, v ≠ zero n → e (vertex v) = vertex v) ∧
      ∀ x y : CubePlus n, Nonempty (x ⟶ y) ↔ Nonempty (e x ⟶ e y) := by
  refine ⟨⟨swap n, swap n, swap_swap, swap_swap⟩, rfl, by simp [swap],
    fun v hv => by simp [swap, hv], fun x y => ⟨fun ⟨f⟩ => swap_hom f, fun ⟨f⟩ => ?_⟩⟩
  have h := swap_hom f
  change Nonempty (swap n (swap n x) ⟶ swap n (swap n y)) at h
  rwa [swap_swap, swap_swap] at h

/-- Property. The category `2^n_+` has no isomorphisms other than identities: isomorphic
objects are equal. -/
theorem eq_of_iso {x y : CubePlus n} (e : x ≅ y) : x = y := by
  cases x with
  | vertex v =>
    cases y with
    | vertex w =>
      obtain ⟨v⟩ := v
      obtain ⟨w⟩ := w
      exact congrArg vertex (congrArg Cube.mk
        (le_antisymm ((nonempty_hom_vertex_iff_le _ _).1 ⟨e.inv⟩)
          ((nonempty_hom_vertex_iff_le _ _).1 ⟨e.hom⟩)))
    | star => exact e.inv.down.down.elim
  | star =>
    cases y with
    | vertex w => exact e.hom.down.down.elim
    | star => rfl

/-- Property. The functor from `2^n_+` to the cube is the identity on the vertices and sends
`∗` to the vertex `(0, …, 0)`; with the inclusion of the cube it composes to the identity on
objects. -/
theorem toCube_obj (n : ℕ) :
    (∀ v : Cube n, (toCube n).obj (vertex v) = v) ∧ (toCube n).obj CubePlus.star = zero n ∧
      ∀ v : Cube n, (incl n ⋙ toCube n).obj v = v :=
  ⟨fun _ => rfl, rfl, fun _ => rfl⟩

end CubePlusSanity

end Burnside
