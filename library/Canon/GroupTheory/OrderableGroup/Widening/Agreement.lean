import Canon.GroupTheory.OrderableGroup
import Mathlib.Order.Defs.Unbundled
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic

/-!
# Left orderings and positive cones in the wording of the source

The definitions of `Canon.GroupTheory.OrderableGroup` are compared with their written-out
forms: exactly one of three alternatives holds, for a strict total order and for a positive
cone, and the positive cones are the cones of the left orderings.
-/

namespace Group

/-- A relation `r` is a strict total order in the sense of `IsStrictTotalOrder` exactly when it
is transitive and, for all `x` and `y`, at least one of `r x y`, `r y x`, `x = y` holds and no
two of them hold together. -/
theorem isStrictTotalOrder_iff_source {α : Type*} (r : α → α → Prop) :
    IsStrictTotalOrder α r ↔ (∀ x y z, r x y → r y z → r x z) ∧
      ∀ x y, (r x y ∨ r y x ∨ x = y) ∧ ¬ (r x y ∧ r y x) ∧ ¬ (r x y ∧ x = y) ∧
        ¬ (r y x ∧ x = y) := by
  constructor
  · intro h
    refine ⟨fun x y z => h.trans x y z, fun x y => ⟨?_, ?_, ?_, ?_⟩⟩
    · by_cases hxy : r x y
      · exact Or.inl hxy
      by_cases hyx : r y x
      · exact Or.inr (Or.inl hyx)
      exact Or.inr (Or.inr (h.trichotomous x y hxy hyx))
    · rintro ⟨hxy, hyx⟩
      exact h.irrefl x (h.trans _ _ _ hxy hyx)
    · rintro ⟨hxy, rfl⟩
      exact h.irrefl x hxy
    · rintro ⟨hyx, rfl⟩
      exact h.irrefl x hyx
  · rintro ⟨htr, hex⟩
    exact
      { trichotomous := fun x y hxy hyx => by
          rcases (hex x y).1 with h | h | h
          · exact absurd h hxy
          · exact absurd h hyx
          · exact h
        irrefl := fun x hx => (hex x x).2.2.1 ⟨hx, rfl⟩
        trans := htr }

variable {G : Type*} [Group G]

/-- A relation `r` on a group is a left ordering exactly when it is transitive, for all `x`
and `y` exactly one of `r x y`, `r y x`, `x = y` holds, and `r g h` implies
`r (f * g) (f * h)`. -/
theorem isLeftOrdering_iff_source (r : G → G → Prop) :
    IsLeftOrdering r ↔ (∀ x y z, r x y → r y z → r x z) ∧
      (∀ x y, (r x y ∨ r y x ∨ x = y) ∧ ¬ (r x y ∧ r y x) ∧ ¬ (r x y ∧ x = y) ∧
        ¬ (r y x ∧ x = y)) ∧ ∀ f g h : G, r g h → r (f * g) (f * h) := by
  rw [IsLeftOrdering, isStrictTotalOrder_iff_source, and_assoc]

/-- A group is left-orderable exactly when some relation on it is transitive, satisfies
exactly one of `r x y`, `r y x`, `x = y` for all `x` and `y`, and is invariant under
multiplication on the left. -/
theorem isLeftOrderable_iff_source (G : Type*) [Group G] :
    IsLeftOrderable G ↔ ∃ r : G → G → Prop, (∀ x y z, r x y → r y z → r x z) ∧
      (∀ x y, (r x y ∨ r y x ∨ x = y) ∧ ¬ (r x y ∧ r y x) ∧ ¬ (r x y ∧ x = y) ∧
        ¬ (r y x ∧ x = y)) ∧ ∀ f g h : G, r g h → r (f * g) (f * h) :=
  exists_congr fun r => isLeftOrdering_iff_source r

/-- A subset `P` of a group is a positive cone exactly when it is closed under products and,
for every `g`, at least one of `g = 1`, `g ∈ P`, `g⁻¹ ∈ P` holds and no two of them hold
together. -/
theorem isPositiveCone_iff_source (P : Set G) :
    IsPositiveCone P ↔ (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) ∧
      ∀ g : G, (g = 1 ∨ g ∈ P ∨ g⁻¹ ∈ P) ∧ ¬ (g = 1 ∧ g ∈ P) ∧ ¬ (g = 1 ∧ g⁻¹ ∈ P) ∧
        ¬ (g ∈ P ∧ g⁻¹ ∈ P) := by
  constructor
  · rintro ⟨hmul, h1, hinv, htot⟩
    refine ⟨hmul, fun g => ⟨htot g, ?_, ?_, ?_⟩⟩
    · rintro ⟨rfl, hg⟩
      exact h1 hg
    · rintro ⟨rfl, hg⟩
      rw [inv_one] at hg
      exact h1 hg
    · rintro ⟨hg, hg'⟩
      exact hinv g hg hg'
  · rintro ⟨hmul, hex⟩
    exact ⟨hmul, fun h => (hex 1).2.1 ⟨rfl, h⟩, fun g hg hg' => (hex g).2.2.2 ⟨hg, hg'⟩,
      fun g => (hex g).1⟩

/-- A subset `P` of a group is a positive cone exactly when it is the positive cone of some
left ordering: a positive cone is the positive cone of its own cone order, and the set of the
elements above `1` for a left ordering is a positive cone. -/
theorem isPositiveCone_iff_exists_isLeftOrdering (P : Set G) :
    IsPositiveCone P ↔ ∃ r : G → G → Prop, IsLeftOrdering r ∧ P = positiveCone r := by
  constructor
  · intro hP
    obtain ⟨hmul, h1, hinv, htot⟩ := hP
    refine ⟨ConeOrder P, ⟨{ trichotomous := ?_, irrefl := ?_, trans := ?_ }, ?_⟩, ?_⟩
    · intro g h hgh hhg
      simp only [coneOrder_iff] at hgh hhg
      rcases htot (g⁻¹ * h) with e | e | e
      · exact inv_mul_eq_one.mp e
      · exact absurd e hgh
      · exact absurd (by simpa only [mul_inv_rev, inv_inv] using e) hhg
    · intro g hg
      simp only [coneOrder_iff, inv_mul_cancel] at hg
      exact h1 hg
    · intro a b c hab hbc
      simp only [coneOrder_iff] at hab hbc ⊢
      simpa only [mul_assoc, mul_inv_cancel_left] using hmul _ hab _ hbc
    · intro f g h hgh
      simp only [coneOrder_iff] at hgh ⊢
      simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hgh
    · ext g
      simp only [mem_positiveCone, coneOrder_iff, inv_one, one_mul]
  · rintro ⟨r, ⟨hr, hinv⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb
      simp only [mem_positiveCone] at ha hb ⊢
      have h := hinv a 1 b hb
      rw [mul_one] at h
      exact hr.trans _ _ _ ha h
    · intro h
      rw [mem_positiveCone] at h
      exact hr.irrefl _ h
    · intro g hg hg'
      simp only [mem_positiveCone] at hg hg'
      have h := hinv g 1 g⁻¹ hg'
      rw [mul_one, mul_inv_cancel] at h
      exact hr.irrefl _ (hr.trans _ _ _ hg h)
    · intro g
      simp only [mem_positiveCone]
      by_cases h1 : r 1 g
      · exact Or.inr (Or.inl h1)
      by_cases h2 : r g 1
      · have h := hinv g⁻¹ g 1 h2
        rw [inv_mul_cancel, mul_one] at h
        exact Or.inr (Or.inr h)
      exact Or.inl (hr.trichotomous _ _ h1 h2).symm

end Group
