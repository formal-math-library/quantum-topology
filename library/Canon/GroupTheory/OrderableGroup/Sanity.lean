import Canon.GroupTheory.OrderableGroup
import Canon.OrderedGroup.Orderable
import Canon.Lemmas.OrderedGroup.KleinBottle
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Group

/-!
# Tests for left orderings and positive cones

The usual order of the integers is a left ordering and the positive integers are a positive
cone; the Klein bottle group has a left ordering that is not invariant on the right. Relations
that are not strict, not total or not invariant on the left are not left orderings, and subsets
that contain `1`, miss an element together with its inverse, or contain both, are not positive
cones. The group with two elements has neither a left ordering nor a positive cone.

The definitions are compared with the wording of the source: a transitive relation for which
exactly one of `x < y`, `y < x`, `x = y` holds, and a subset closed under products for which
exactly one of `g = 1`, `g ∈ P`, `g⁻¹ ∈ P` holds. The cone order of a positive cone is a left
ordering, the positive cone of a left ordering is a positive cone, the two constructions are
inverse to each other, and a group is left-orderable exactly when it has a positive cone.
-/

namespace Group

namespace OrderableGroupSanity

variable {G : Type*} [Group G]

/-! ### The wording of the source -/

/-- A relation is a left ordering exactly when it is transitive, any two elements `x`, `y`
satisfy exactly one of `x < y`, `y < x`, `x = y`, and it is invariant under multiplication on
the left. -/
theorem isLeftOrdering_iff_trans_exactlyOne (r : G → G → Prop) :
    IsLeftOrdering r ↔ (∀ x y z : G, r x y → r y z → r x z) ∧
      (∀ x y : G, (r x y ∧ ¬r y x ∧ x ≠ y) ∨ (¬r x y ∧ r y x ∧ x ≠ y) ∨
        (¬r x y ∧ ¬r y x ∧ x = y)) ∧ ∀ f g h : G, r g h → r (f * g) (f * h) := by
  constructor
  · rintro ⟨hr, hl⟩
    have hirr : ∀ a, ¬r a a := fun a => hr.irrefl a
    have htr : ∀ a b c, r a b → r b c → r a c := fun a b c => hr.trans a b c
    refine ⟨htr, fun x y => ?_, hl⟩
    by_cases h1 : r x y
    · refine Or.inl ⟨h1, fun h2 => hirr _ (htr _ _ _ h1 h2), ?_⟩
      rintro rfl
      exact hirr _ h1
    · by_cases h2 : r y x
      · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
        rintro rfl
        exact hirr _ h2
      · exact Or.inr (Or.inr ⟨h1, h2, hr.trichotomous _ _ h1 h2⟩)
  · rintro ⟨htr, htri, hl⟩
    refine ⟨LeftInvariantOrder.isStrictTotalOrder_of r (fun a h => ?_) htr (fun a b => ?_), hl⟩
    · rcases htri a a with h' | h' | h'
      · exact h'.2.2 rfl
      · exact h'.2.2 rfl
      · exact h'.1 h
    · rcases htri a b with h' | h' | h'
      · exact Or.inl h'.1
      · exact Or.inr (Or.inr h'.2.1)
      · exact Or.inr (Or.inl h'.2.2)

/-- A subset is a positive cone exactly when it is closed under products and every element `g`
satisfies exactly one of `g = 1`, `g ∈ P`, `g⁻¹ ∈ P`. -/
theorem isPositiveCone_iff_mul_exactlyOne (P : Set G) :
    IsPositiveCone P ↔ (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) ∧
      ∀ g : G, (g = 1 ∧ g ∉ P ∧ g⁻¹ ∉ P) ∨ (g ≠ 1 ∧ g ∈ P ∧ g⁻¹ ∉ P) ∨
        (g ≠ 1 ∧ g ∉ P ∧ g⁻¹ ∈ P) := by
  constructor
  · rintro ⟨hmul, hone, hinv, htot⟩
    refine ⟨hmul, fun g => ?_⟩
    by_cases hg : g = 1
    · subst hg
      exact Or.inl ⟨rfl, hone, by rwa [inv_one]⟩
    · rcases htot g with h | h | h
      · exact absurd h hg
      · exact Or.inr (Or.inl ⟨hg, h, hinv g h⟩)
      · exact Or.inr (Or.inr ⟨hg, fun h' => hinv g h' h, h⟩)
  · rintro ⟨hmul, htri⟩
    refine ⟨hmul, ?_, fun g hg hg' => ?_, fun g => ?_⟩
    · rcases htri 1 with h | h | h
      · exact h.2.1
      · exact absurd rfl h.1
      · exact absurd rfl h.1
    · rcases htri g with h | h | h
      · exact h.2.1 hg
      · exact h.2.2 hg'
      · exact h.2.1 hg
    · rcases htri g with h | h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inl h.2.1)
      · exact Or.inr (Or.inr h.2.2)

/-- A positive cone does not contain `1`. -/
theorem one_notMem_of_isPositiveCone {P : Set G} (hP : IsPositiveCone P) : (1 : G) ∉ P :=
  hP.2.1

/-! ### The two constructions -/

/-- For every subset `P`, an element `g` is above `1` in the cone order of `P` exactly when it
lies in `P`. -/
theorem coneOrder_one_left (P : Set G) (g : G) : ConeOrder P 1 g ↔ g ∈ P := by
  rw [coneOrder_iff, inv_one, one_mul]

/-- The cone order of every subset is invariant under multiplication on the left. -/
theorem coneOrder_mul_left (P : Set G) (f g h : G) :
    ConeOrder P (f * g) (f * h) ↔ ConeOrder P g h := by
  rw [coneOrder_iff, coneOrder_iff, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The positive cone of the cone order of any subset `P` is `P`. -/
theorem positiveCone_coneOrder (P : Set G) : positiveCone (ConeOrder P) = P := by
  ext g
  rw [mem_positiveCone, coneOrder_one_left]

/-- The cone order of the positive cone of a relation that is invariant under multiplication
on the left is the relation. -/
theorem coneOrder_positiveCone (r : G → G → Prop)
    (hl : ∀ f g h : G, r g h → r (f * g) (f * h)) : ConeOrder (positiveCone r) = r := by
  funext g h
  refine propext ⟨fun hgh => ?_, fun hgh => ?_⟩
  · have h1 := hl g _ _ ((mem_positiveCone r _).1 hgh)
    rwa [mul_one, mul_inv_cancel_left] at h1
  · have h1 := hl g⁻¹ _ _ hgh
    rw [inv_mul_cancel] at h1
    exact h1

/-- The cone order of a positive cone is a left ordering. -/
theorem isLeftOrdering_coneOrder {P : Set G} (hP : IsPositiveCone P) :
    IsLeftOrdering (ConeOrder P) := by
  obtain ⟨hmul, hone, hinv, htot⟩ := hP
  refine ⟨LeftInvariantOrder.isStrictTotalOrder_of _ (fun a h => ?_) (fun a b c hab hbc => ?_)
    (fun a b => ?_), fun f g h hgh => (coneOrder_mul_left P f g h).2 hgh⟩
  · rw [coneOrder_iff, inv_mul_cancel] at h
    exact hone h
  · rw [coneOrder_iff] at hab hbc ⊢
    have h := hmul _ hab _ hbc
    rwa [mul_assoc, mul_inv_cancel_left] at h
  · rcases htot (a⁻¹ * b) with h | h | h
    · exact Or.inr (Or.inl (inv_mul_eq_one.mp h))
    · exact Or.inl h
    · refine Or.inr (Or.inr ?_)
      rwa [mul_inv_rev, inv_inv] at h

/-- The positive cone of a left ordering is a positive cone. -/
theorem isPositiveCone_positiveCone {r : G → G → Prop} (hr : IsLeftOrdering r) :
    IsPositiveCone (positiveCone r) := by
  obtain ⟨hs, hl⟩ := hr
  have hirr : ∀ a, ¬r a a := fun a => hs.irrefl a
  have htr : ∀ a b c, r a b → r b c → r a c := fun a b c => hs.trans a b c
  have hinv : ∀ g, r 1 g⁻¹ ↔ r g 1 := LeftInvariantOrder.one_lt_inv_iff hl
  refine ⟨fun a ha b hb => ?_, fun h => hirr 1 h, fun g hg hg' => ?_, fun g => ?_⟩
  · have h1 := hl a 1 b hb
    rw [mul_one] at h1
    exact htr _ _ _ ha h1
  · exact hirr 1 (htr _ _ _ hg ((hinv g).1 hg'))
  · by_cases h1 : r 1 g
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : r g 1
      · exact Or.inr (Or.inr ((hinv g).2 h2))
      · exact Or.inl (hs.trichotomous _ _ h1 h2).symm

/-- A subset is a positive cone exactly when its cone order is a left ordering. -/
theorem isPositiveCone_iff_isLeftOrdering_coneOrder (P : Set G) :
    IsPositiveCone P ↔ IsLeftOrdering (ConeOrder P) := by
  refine ⟨isLeftOrdering_coneOrder, fun h => ?_⟩
  have h1 := isPositiveCone_positiveCone h
  rwa [positiveCone_coneOrder] at h1

/-- A group is left-orderable exactly when it has a positive cone. -/
theorem isLeftOrderable_iff_exists_isPositiveCone :
    IsLeftOrderable G ↔ ∃ P : Set G, IsPositiveCone P :=
  ⟨fun ⟨r, hr⟩ => ⟨positiveCone r, isPositiveCone_positiveCone hr⟩,
    fun ⟨P, hP⟩ => ⟨ConeOrder P, isLeftOrdering_coneOrder hP⟩⟩

/-- The set of the inverses of the elements of a positive cone is a positive cone. -/
theorem isPositiveCone_inv {P : Set G} (hP : IsPositiveCone P) :
    IsPositiveCone {g : G | g⁻¹ ∈ P} := by
  obtain ⟨hmul, hone, hinv, htot⟩ := hP
  refine ⟨fun a ha b hb => ?_, ?_, fun g hg hg' => ?_, fun g => ?_⟩
  · change (a * b)⁻¹ ∈ P
    rw [mul_inv_rev]
    exact hmul _ hb _ ha
  · change (1 : G)⁻¹ ∉ P
    rwa [inv_one]
  · exact hinv _ hg hg'
  · rcases htot g with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inr ?_)
      change g⁻¹⁻¹ ∈ P
      rwa [inv_inv]
    · exact Or.inr (Or.inl h)

/-! ### Properties of left orderings -/

/-- For a left ordering an element is above `1` exactly when its inverse is below `1`. -/
theorem one_lt_iff_inv_lt_one {r : G → G → Prop} (hr : IsLeftOrdering r) (g : G) :
    r 1 g ↔ r g⁻¹ 1 := by
  have h := LeftInvariantOrder.one_lt_inv_iff hr.2 g⁻¹
  rwa [inv_inv] at h

/-- For a left ordering the product of two elements above `1` is above `1`. -/
theorem one_lt_mul {r : G → G → Prop} (hr : IsLeftOrdering r) {g h : G} (hg : r 1 g)
    (hh : r 1 h) : r 1 (g * h) :=
  (isPositiveCone_positiveCone hr).1 g hg h hh

/-- The opposite of a left ordering is a left ordering. -/
theorem isLeftOrdering_swap {r : G → G → Prop} (hr : IsLeftOrdering r) :
    IsLeftOrdering (fun g h => r h g) := by
  obtain ⟨hs, hl⟩ := hr
  refine ⟨LeftInvariantOrder.isStrictTotalOrder_of _ (fun a => hs.irrefl a)
    (fun a b c hab hbc => hs.trans _ _ _ hbc hab) (fun a b => ?_), fun f g h hgh => hl f _ _ hgh⟩
  by_cases h1 : r b a
  · exact Or.inl h1
  · by_cases h2 : r a b
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (hs.trichotomous _ _ h2 h1))

/-- A left ordering is invariant under multiplication on the right exactly when it is
invariant under conjugation. -/
theorem mul_right_iff_conj {r : G → G → Prop} (hr : IsLeftOrdering r) :
    (∀ f g h : G, r g h → r (g * f) (h * f)) ↔
      ∀ f g h : G, r g h → r (f * g * f⁻¹) (f * h * f⁻¹) := by
  constructor
  · intro h1 f g h hgh
    exact h1 f⁻¹ _ _ (hr.2 f _ _ hgh)
  · intro h1 f g h hgh
    have h2 := hr.2 f _ _ (h1 f⁻¹ g h hgh)
    simpa only [inv_inv, mul_assoc, mul_inv_cancel_left] using h2

/-- A group with a left ordering has no torsion. -/
theorem eq_one_of_pow_eq_one (h : IsLeftOrderable G) {g : G} {k : ℕ} (hk : k ≠ 0)
    (hg : g ^ k = 1) : g = 1 := by
  obtain ⟨r, hs, hl⟩ := h
  exact LeftInvariantOrder.eq_one_of_pow_eq_one hl hk hg

/-- A subgroup of a left-orderable group is left-orderable. -/
theorem isLeftOrderable_subgroup (h : IsLeftOrderable G) (H : Subgroup G) :
    IsLeftOrderable H := by
  obtain ⟨r, hs, hl⟩ := h
  refine ⟨fun a b => r a b, LeftInvariantOrder.isStrictTotalOrder_of _ (fun a => hs.irrefl _)
    (fun a b c => hs.trans _ _ _) (fun a b => ?_), fun f g h hgh => hl f g h hgh⟩
  by_cases h1 : r a b
  · exact Or.inl h1
  · by_cases h2 : r b a
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (Subtype.ext (hs.trichotomous _ _ h1 h2)))

/-- The notion agrees with `Group.LeftOrderable`. -/
theorem isLeftOrderable_iff_leftOrderable : IsLeftOrderable G ↔ LeftOrderable G :=
  Iff.rfl

/-- A group is left-orderable exactly when it has a strict total order that is invariant under
multiplication on the right. -/
theorem isLeftOrderable_iff_exists_rightInvariant :
    IsLeftOrderable G ↔ ∃ r : G → G → Prop, IsStrictTotalOrder G r ∧
      ∀ f g h : G, r g h → r (g * f) (h * f) := by
  constructor
  · rintro ⟨r, hs, hl⟩
    obtain ⟨r', h3, h4, _⟩ := LeftInvariantOrder.exists_rightInvariant hl
    exact ⟨r', h3, h4⟩
  · rintro ⟨r, hs, hr⟩
    refine ⟨fun g h => r h⁻¹ g⁻¹, LeftInvariantOrder.isStrictTotalOrder_of _
      (fun a => hs.irrefl _) (fun a b c hab hbc => hs.trans _ _ _ hbc hab) (fun a b => ?_),
      fun f g h hgh => ?_⟩
    · by_cases h3 : r b⁻¹ a⁻¹
      · exact Or.inl h3
      · by_cases h4 : r a⁻¹ b⁻¹
        · exact Or.inr (Or.inr h4)
        · exact Or.inr (Or.inl (inv_injective (hs.trichotomous _ _ h4 h3)))
    · change r (f * h)⁻¹ (f * g)⁻¹
      rw [mul_inv_rev, mul_inv_rev]
      exact hr f⁻¹ _ _ hgh

/-! ### The integers -/

/-- The usual order of the integers is a left ordering. -/
theorem isLeftOrdering_lt_int : IsLeftOrdering (fun a b : Multiplicative ℤ => a < b) :=
  ⟨LeftInvariantOrder.isStrictTotalOrder_of _ (fun a => lt_irrefl a) (fun _ _ _ => lt_trans)
    (fun a b => lt_trichotomy a b), fun f _ _ h => mul_lt_mul_right h f⟩

/-- The integers are left-orderable. -/
theorem isLeftOrderable_int : IsLeftOrderable (Multiplicative ℤ) :=
  ⟨_, isLeftOrdering_lt_int⟩

/-- The positive cone of the usual order of the integers is the set of the positive
integers. -/
theorem positiveCone_lt_int :
    positiveCone (fun a b : Multiplicative ℤ => a < b) =
      {g : Multiplicative ℤ | 0 < Multiplicative.toAdd g} :=
  rfl

/-- The positive integers are a positive cone. -/
theorem isPositiveCone_pos_int :
    IsPositiveCone {g : Multiplicative ℤ | 0 < Multiplicative.toAdd g} := by
  rw [← positiveCone_lt_int]
  exact isPositiveCone_positiveCone isLeftOrdering_lt_int

/-- The cone order of the positive integers is the usual order. -/
theorem coneOrder_pos_int (a b : Multiplicative ℤ) :
    ConeOrder {g : Multiplicative ℤ | 0 < Multiplicative.toAdd g} a b ↔ a < b := by
  rw [← positiveCone_lt_int, coneOrder_positiveCone _ fun f _ _ h => mul_lt_mul_right h f]

/-- In the cone order of the positive integers `2` is below `5`, and `5` is not below `2`. -/
theorem coneOrder_pos_int_two_five :
    ConeOrder {g : Multiplicative ℤ | 0 < Multiplicative.toAdd g} (Multiplicative.ofAdd 2)
        (Multiplicative.ofAdd 5) ∧
      ¬ConeOrder {g : Multiplicative ℤ | 0 < Multiplicative.toAdd g} (Multiplicative.ofAdd 5)
        (Multiplicative.ofAdd 2) := by
  rw [coneOrder_pos_int, coneOrder_pos_int]
  decide

/-- The relation `≤` of the integers is not a left ordering: it is not strict. -/
theorem not_isLeftOrdering_le_int : ¬IsLeftOrdering (fun a b : Multiplicative ℤ => a ≤ b) :=
  fun h => h.1.irrefl 1 le_rfl

/-- The empty relation on the integers is not a left ordering: it is not total. -/
theorem not_isLeftOrdering_empty_int :
    ¬IsLeftOrdering (fun _ _ : Multiplicative ℤ => False) := by
  intro h
  have h1 := h.1.trichotomous (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd (1 : ℤ))
    id id
  exact absurd h1 (by decide)

/-- The non-negative integers are not a positive cone: they contain the identity. -/
theorem not_isPositiveCone_nonneg_int :
    ¬IsPositiveCone {g : Multiplicative ℤ | 0 ≤ Multiplicative.toAdd g} :=
  fun h => h.2.1 (le_refl (0 : ℤ))

/-- The non-zero integers are not a positive cone: they contain `1` and `-1`. -/
theorem not_isPositiveCone_ne_zero_int :
    ¬IsPositiveCone {g : Multiplicative ℤ | Multiplicative.toAdd g ≠ 0} := by
  intro h
  exact h.2.2.1 (Multiplicative.ofAdd 1) (by decide) (by decide)

/-- The integers greater than `1` are not a positive cone: they contain neither `1` nor
`-1`. -/
theorem not_isPositiveCone_one_lt_int :
    ¬IsPositiveCone {g : Multiplicative ℤ | 1 < Multiplicative.toAdd g} := by
  intro h
  rcases h.2.2.2 (Multiplicative.ofAdd 1) with h1 | h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- The set of the integers that are `1` or less than `-1` is not a positive cone: it holds
exactly one of `n`, `-n` for every `n ≠ 0`, but it is not closed under addition. -/
theorem not_isPositiveCone_not_closed_int :
    ¬IsPositiveCone
      {g : Multiplicative ℤ | Multiplicative.toAdd g = 1 ∨ Multiplicative.toAdd g < -1} := by
  intro h
  have h1 := h.1 (Multiplicative.ofAdd 1) (Or.inl rfl) (Multiplicative.ofAdd 1) (Or.inl rfl)
  rcases h1 with h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- The empty set is not a positive cone of the integers. -/
theorem not_isPositiveCone_empty_int : ¬IsPositiveCone (∅ : Set (Multiplicative ℤ)) := by
  intro h
  rcases h.2.2.2 (Multiplicative.ofAdd 1) with h1 | h1 | h1
  · exact absurd h1 (by decide)
  · exact h1
  · exact h1

/-! ### Groups with torsion, and the trivial group -/

/-- The group with two elements is not left-orderable. -/
theorem not_isLeftOrderable_zmod_two : ¬IsLeftOrderable (Multiplicative (ZMod 2)) := by
  intro h
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    eq_one_of_pow_eq_one h (k := 2) (by norm_num) (by decide)
  exact absurd h1 (by decide)

/-- No relation on the group with two elements is a left ordering. -/
theorem not_isLeftOrdering_zmod_two (r : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Prop) :
    ¬IsLeftOrdering r :=
  fun h => not_isLeftOrderable_zmod_two ⟨r, h⟩

/-- No subset of the group with two elements is a positive cone. -/
theorem not_isPositiveCone_zmod_two (P : Set (Multiplicative (ZMod 2))) : ¬IsPositiveCone P :=
  fun h => not_isLeftOrderable_zmod_two (isLeftOrderable_iff_exists_isPositiveCone.2 ⟨P, h⟩)

/-- In a trivial group the empty set is a positive cone, and it is the only one. -/
theorem isPositiveCone_iff_eq_empty_of_subsingleton [Subsingleton G] (P : Set G) :
    IsPositiveCone P ↔ P = ∅ := by
  constructor
  · intro h
    ext g
    rw [Subsingleton.elim g 1]
    simp [h.2.1]
  · rintro rfl
    exact ⟨fun a ha => absurd ha (Set.notMem_empty a), Set.notMem_empty 1,
      fun g hg => absurd hg (Set.notMem_empty g), fun g => Or.inl (Subsingleton.elim g 1)⟩

/-- A trivial group is left-orderable. -/
theorem isLeftOrderable_of_subsingleton [Subsingleton G] : IsLeftOrderable G :=
  isLeftOrderable_iff_exists_isPositiveCone.2
    ⟨∅, (isPositiveCone_iff_eq_empty_of_subsingleton ∅).2 rfl⟩

/-! ### The Klein bottle group -/

/-- The cone of the Klein bottle group is a positive cone. -/
theorem isPositiveCone_kleinBottle : IsPositiveCone KleinBottleGroup.cone :=
  (isPositiveCone_iff_mul_exactlyOne _).2
    ⟨KleinBottleGroup.cone_mul, KleinBottleGroup.cone_trichotomy⟩

/-- The cone order of the Klein bottle group is a left ordering. -/
theorem isLeftOrdering_coneOrder_kleinBottle :
    IsLeftOrdering (ConeOrder KleinBottleGroup.cone) :=
  isLeftOrdering_coneOrder isPositiveCone_kleinBottle

/-- The Klein bottle group is left-orderable. -/
theorem isLeftOrderable_kleinBottle : IsLeftOrderable KleinBottleGroup :=
  ⟨_, isLeftOrdering_coneOrder_kleinBottle⟩

/-- The generator `y` of the Klein bottle group lies in its cone, and `y⁻¹` does not. -/
theorem y_mem_cone_kleinBottle :
    KleinBottleGroup.y ∈ KleinBottleGroup.cone ∧ KleinBottleGroup.y⁻¹ ∉ KleinBottleGroup.cone :=
  ⟨Or.inr ⟨rfl, by decide⟩, isPositiveCone_kleinBottle.2.2.1 _ (Or.inr ⟨rfl, by decide⟩)⟩

/-- In the Klein bottle group an element is above `1` for the cone order exactly when its
second coordinate is positive, or its second coordinate is zero and its first coordinate is
positive. -/
theorem coneOrder_kleinBottle_one_left (g : KleinBottleGroup) :
    ConeOrder KleinBottleGroup.cone 1 g ↔
      0 < Multiplicative.toAdd g.right ∨
        (Multiplicative.toAdd g.right = 0 ∧ 0 < Multiplicative.toAdd g.left) := by
  rw [coneOrder_one_left]
  exact Iff.rfl

/-- The generators `x` and `y` of the Klein bottle group satisfy `x * y * x⁻¹ = y⁻¹`; in the
cone order `x` is below `x * y`, and `y * x` is below `x`. -/
theorem coneOrder_kleinBottle_x :
    KleinBottleGroup.x * KleinBottleGroup.y * KleinBottleGroup.x⁻¹ = KleinBottleGroup.y⁻¹ ∧
      ConeOrder KleinBottleGroup.cone KleinBottleGroup.x
        (KleinBottleGroup.x * KleinBottleGroup.y) ∧
      ConeOrder KleinBottleGroup.cone (KleinBottleGroup.y * KleinBottleGroup.x)
        KleinBottleGroup.x := by
  refine ⟨KleinBottleGroup.x_mul_y_mul_x_inv, ?_, ?_⟩
  · rw [coneOrder_iff, inv_mul_cancel_left]
    exact y_mem_cone_kleinBottle.1
  · have h : (KleinBottleGroup.y * KleinBottleGroup.x)⁻¹ * KleinBottleGroup.x =
        KleinBottleGroup.x⁻¹ * KleinBottleGroup.y⁻¹ * KleinBottleGroup.x := by group
    have h2 : KleinBottleGroup.x⁻¹ * KleinBottleGroup.y⁻¹ * KleinBottleGroup.x =
        KleinBottleGroup.y := by
      rw [← KleinBottleGroup.x_mul_y_mul_x_inv]
      group
    rw [coneOrder_iff, h, h2]
    exact y_mem_cone_kleinBottle.1

/-- The cone order of the Klein bottle group is not invariant under multiplication on the
right: `1` is below `y`, and `1 * x⁻¹` is not below `y * x⁻¹`. -/
theorem coneOrder_kleinBottle_not_mul_right :
    ConeOrder KleinBottleGroup.cone 1 KleinBottleGroup.y ∧
      ¬ConeOrder KleinBottleGroup.cone (1 * KleinBottleGroup.x⁻¹)
        (KleinBottleGroup.y * KleinBottleGroup.x⁻¹) := by
  refine ⟨(coneOrder_one_left _ _).2 y_mem_cone_kleinBottle.1, fun h => ?_⟩
  rw [coneOrder_iff, one_mul, inv_inv, ← mul_assoc, KleinBottleGroup.x_mul_y_mul_x_inv] at h
  exact y_mem_cone_kleinBottle.2 h

/-- The cone of the Klein bottle group is not invariant under conjugation: it contains `y` and
not `x * y * x⁻¹`. -/
theorem isPositiveCone_kleinBottle_not_conj :
    IsPositiveCone KleinBottleGroup.cone ∧ KleinBottleGroup.y ∈ KleinBottleGroup.cone ∧
      KleinBottleGroup.x * KleinBottleGroup.y * KleinBottleGroup.x⁻¹ ∉ KleinBottleGroup.cone := by
  refine ⟨isPositiveCone_kleinBottle, y_mem_cone_kleinBottle.1, ?_⟩
  rw [KleinBottleGroup.x_mul_y_mul_x_inv]
  exact y_mem_cone_kleinBottle.2

/-- The relation `h * g⁻¹ ∈ P` of the cone `P` of the Klein bottle group is not a left
ordering: it is not invariant under multiplication on the left. -/
theorem not_isLeftOrdering_right_kleinBottle :
    ¬IsLeftOrdering (fun g h : KleinBottleGroup => h * g⁻¹ ∈ KleinBottleGroup.cone) := by
  intro h
  have h0 : KleinBottleGroup.y * (1 : KleinBottleGroup)⁻¹ ∈ KleinBottleGroup.cone := by
    rw [inv_one, mul_one]
    exact y_mem_cone_kleinBottle.1
  have h1 : KleinBottleGroup.x * KleinBottleGroup.y * (KleinBottleGroup.x * 1)⁻¹ ∈
      KleinBottleGroup.cone := h.2 KleinBottleGroup.x 1 KleinBottleGroup.y h0
  rw [mul_one, KleinBottleGroup.x_mul_y_mul_x_inv] at h1
  exact y_mem_cone_kleinBottle.2 h1

end OrderableGroupSanity

end Group
