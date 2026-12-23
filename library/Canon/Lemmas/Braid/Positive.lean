import Canon.Braid.Positive
import Canon.Lemmas.Braid.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# First lemmas on positive braids

The defining relations of the positive braid monoid, its universal property
(`Braid.PositiveBraidMonoid.lift`), the word length, the comparison homomorphism to the braid
group (`Braid.PositiveBraidMonoid.toBraidGroup`), whose range is the submonoid of positive
braids, and membership of the Garside element in that submonoid.
-/

namespace Braid

namespace PositiveBraidMonoid

variable {n : ℕ}

/-- The one-letter word `i` represents the generator `σ i`. -/
@[simp]
theorem mk_of (i : Fin (n - 1)) : mk n (FreeMonoid.of i) = σ i :=
  rfl

/-- Every element of the positive braid monoid is represented by a positive word. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  PresentedMonoid.surjective_mk

/-- To prove a property of all elements of the positive braid monoid it is enough to prove it
for the classes of positive words. -/
theorem induction_on {C : PositiveBraidMonoid n → Prop} (b : PositiveBraidMonoid n)
    (h : ∀ w : FreeMonoid (Fin (n - 1)), C (mk n w)) : C b := by
  obtain ⟨w, rfl⟩ := mk_surjective n b
  exact h w

/-- Two positive words related by one of Artin's relations represent the same element. -/
theorem mk_eq_mk_of_rel {u v : FreeMonoid (Fin (n - 1))} (h : artinMonoidRel n u v) :
    mk n u = mk n v :=
  PresentedMonoid.mk_eq_mk_of_rel h

/-- Two positive words represent the same element exactly when they are related by the
congruence that Artin's relations generate. -/
theorem mk_eq_mk_iff {u v : FreeMonoid (Fin (n - 1))} :
    mk n u = mk n v ↔ conGen (artinMonoidRel n) u v :=
  PresentedMonoid.mk_eq_mk_iff

/-- Far commutation: `σ i` and `σ j` commute when `i + 2 ≤ j`. -/
theorem σ_comm {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    σ i * σ j = σ j * σ i := by
  have h1 : mk n (FreeMonoid.of i * FreeMonoid.of j) = mk n (FreeMonoid.of j * FreeMonoid.of i) :=
    mk_eq_mk_of_rel (Or.inl ⟨i, j, h, rfl, rfl⟩)
  simpa using h1

/-- Far commutation, with the larger index first. -/
theorem σ_comm' {i j : Fin (n - 1)} (h : j.val + 2 ≤ i.val) :
    σ i * σ j = σ j * σ i :=
  (σ_comm h).symm

/-- The braid relation between neighbouring generators. -/
theorem σ_braid {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    σ i * σ j * σ i = σ j * σ i * σ j := by
  have h1 : mk n (FreeMonoid.of i * FreeMonoid.of j * FreeMonoid.of i) =
      mk n (FreeMonoid.of j * FreeMonoid.of i * FreeMonoid.of j) :=
    mk_eq_mk_of_rel (Or.inr ⟨i, j, h, rfl, rfl⟩)
  simpa using h1

/-- The universal property of the presentation: elements of a monoid that satisfy far
commutation and the braid relation define a homomorphism from the positive braid monoid. -/
def lift {M : Type*} [Monoid M] (f : Fin (n - 1) → M)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    PositiveBraidMonoid n →* M :=
  PresentedMonoid.lift (rels := artinMonoidRel n) f (by
    rintro u v (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · simpa using hcomm i j h
    · simpa using hbraid i j h)

@[simp]
theorem lift_σ {M : Type*} [Monoid M] (f : Fin (n - 1) → M)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (i : Fin (n - 1)) : lift f hcomm hbraid (σ i) = f i :=
  PresentedMonoid.lift_of (rels := artinMonoidRel n) f _

/-- The lift of a family, evaluated on the class of a positive word, is the value of the
word. -/
@[simp]
theorem lift_mk {M : Type*} [Monoid M] (f : Fin (n - 1) → M)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (w : FreeMonoid (Fin (n - 1))) : lift f hcomm hbraid (mk n w) = FreeMonoid.lift f w :=
  rfl

/-- Two homomorphisms from a positive braid monoid that agree on the generators are equal. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {φ ψ : PositiveBraidMonoid n →* M}
    (h : ∀ i : Fin (n - 1), φ (σ i) = ψ (σ i)) : φ = ψ :=
  PresentedMonoid.ext (artinMonoidRel n) h

/-- The generators generate the positive braid monoid. -/
theorem closure_range_σ (n : ℕ) :
    Submonoid.closure (Set.range (σ : Fin (n - 1) → PositiveBraidMonoid n)) = ⊤ :=
  PresentedMonoid.closure_range_of _

/-- The word length on the positive braid monoid, as a homomorphism to the natural numbers
written multiplicatively: every generator has length one. It exists because Artin's relations
preserve the length of words. -/
def length (n : ℕ) : PositiveBraidMonoid n →* Multiplicative ℕ :=
  lift (fun _ => Multiplicative.ofAdd 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

@[simp]
theorem length_σ (i : Fin (n - 1)) : length n (σ i) = Multiplicative.ofAdd 1 :=
  lift_σ _ _ _ i

/-- The length of the class of a positive word is the number of its letters. -/
theorem length_mk (w : FreeMonoid (Fin (n - 1))) :
    length n (mk n w) = Multiplicative.ofAdd w.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a w ih =>
    rw [map_mul, map_mul, ih, mk_of, length_σ, FreeMonoid.length_mul, FreeMonoid.length_of,
      ofAdd_add]

/-- The comparison homomorphism from the positive braid monoid to the braid group, which sends
each generator to the Artin generator of the same index. -/
def toBraidGroup (n : ℕ) : PositiveBraidMonoid n →* BraidGroup n :=
  lift BraidGroup.σ (fun _ _ h => BraidGroup.σ_comm h)
    (fun _ _ h => BraidGroup.σ_braid h)

@[simp]
theorem toBraidGroup_σ (i : Fin (n - 1)) : toBraidGroup n (σ i) = BraidGroup.σ i :=
  lift_σ _ _ _ i

/-- The comparison homomorphism sends the class of a positive word to the braid that the word
represents. -/
theorem toBraidGroup_mk (w : FreeMonoid (Fin (n - 1))) :
    toBraidGroup n (mk n w) = BraidGroup.mk n (FreeMonoid.lift FreeGroup.of w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a w ih => simp [ih]

end PositiveBraidMonoid

variable {n : ℕ}

/-- Every Artin generator is a positive braid. -/
theorem σ_mem_positiveSubmonoid (i : Fin (n - 1)) : BraidGroup.σ i ∈ positiveSubmonoid n :=
  Submonoid.subset_closure (Set.mem_range_self i)

/-- The range of the comparison homomorphism from the positive braid monoid is the submonoid
of positive braids. -/
theorem mrange_toBraidGroup (n : ℕ) :
    MonoidHom.mrange (PositiveBraidMonoid.toBraidGroup n) = positiveSubmonoid n := by
  rw [MonoidHom.mrange_eq_map, ← PositiveBraidMonoid.closure_range_σ, MonoidHom.map_mclosure,
    positiveSubmonoid, ← Set.range_comp]
  congr 2

/-- A braid is positive exactly when it is represented by a word without inverse letters. -/
theorem mem_positiveSubmonoid_iff {b : BraidGroup n} :
    b ∈ positiveSubmonoid n ↔
      ∃ w : FreeMonoid (Fin (n - 1)), BraidGroup.mk n (FreeMonoid.lift FreeGroup.of w) = b := by
  rw [← mrange_toBraidGroup, MonoidHom.mem_mrange]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := PositiveBraidMonoid.mk_surjective n x
    exact ⟨w, (PositiveBraidMonoid.toBraidGroup_mk w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨PositiveBraidMonoid.mk n w, PositiveBraidMonoid.toBraidGroup_mk w⟩

/-- A product of Artin generators is a positive braid. -/
theorem prod_map_σ_mem_positiveSubmonoid (l : List (Fin (n - 1))) :
    (l.map BraidGroup.σ).prod ∈ positiveSubmonoid n :=
  list_prod_mem (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact σ_mem_positiveSubmonoid i)

/-- Every descending run of generators is a positive braid. -/
theorem descendingRun_mem_positiveSubmonoid (k : Fin (n - 1)) :
    descendingRun k ∈ positiveSubmonoid n :=
  prod_map_σ_mem_positiveSubmonoid _

/-- The Garside element is a positive braid. -/
theorem garside_mem_positiveSubmonoid (n : ℕ) : garside n ∈ positiveSubmonoid n :=
  list_prod_mem (by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
    exact descendingRun_mem_positiveSubmonoid k)

end Braid
