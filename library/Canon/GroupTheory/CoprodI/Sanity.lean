import Canon.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.ZMod.Defs

universe u

open Equiv

namespace Monoid.CoprodI.Sanity

/-- The transpositions `(0 1)` and `(1 2)` of `Fin 3` do not commute (helper fact). -/
lemma swap_mul_swap_ne :
    swap (0 : Fin 3) 1 * swap 1 2 ≠ swap 1 2 * swap 0 1 := by
  decide

/-- Two distinct generators of a free group do not commute (helper fact). -/
lemma freeGroup_of_mul_of_ne {α : Type*} {i j : α} (hij : i ≠ j) :
    FreeGroup.of i * FreeGroup.of j ≠ FreeGroup.of j * FreeGroup.of i := by
  classical
  intro h
  have := congrArg (FreeGroup.lift fun k => if k = i then swap (0 : Fin 3) 1 else swap 1 2) h
  simp [hij.symm] at this
  exact swap_mul_swap_ne this

/-- A commutative group has no basis with two distinct elements (helper fact). -/
lemma subsingleton_of_basis {ι G : Type*} [CommGroup G] (b : FreeGroupBasis ι G) :
    Subsingleton ι := by
  refine ⟨fun i j => by_contra fun hij => freeGroup_of_mul_of_ne hij ?_⟩
  simpa using congrArg b.repr (mul_comm (b i) (b j))

/-- Every element of the free group on the empty type is `1` (helper fact). -/
lemma freeGroup_eq_one {α : Type*} [IsEmpty α] (x : FreeGroup α) : x = 1 := by
  induction x using FreeGroup.induction_on with
  | C1 => rfl
  | of i => exact isEmptyElim i
  | inv_of i _ => exact isEmptyElim i
  | mul x y hx hy => rw [hx, hy, mul_one]

/-- The homomorphism `ℤ ∗ ℤ → S₃` sending `a ↦ (0 1)` and `b ↦ (1 2)`. -/
noncomputable def toPerm : IntFreeProdInt →* Perm (Fin 3) :=
  Monoid.CoprodI.lift fun i => zpowersHom _ (if i = 0 then swap 0 1 else swap 1 2)

/-- The homomorphism `ℤ ∗ ℤ → ℤ` that is the identity on the first factor and trivial on the
second. -/
noncomputable def toFirst : IntFreeProdInt →* Multiplicative ℤ :=
  Monoid.CoprodI.lift fun i => if i = 0 then MonoidHom.id _ else 1

/-- Test (indexed form of `1 ∗ G ≅ G`): if every factor other than `G i₀` is trivial, the
inclusion of `G i₀` into the free product is bijective. Catches a free product that adds
spurious elements (e.g. free words in all letters without the factor relations) or loses some.
Catalogue: ht-def-free-product-of-groups. -/
theorem of_bijective_of_subsingleton {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → Subsingleton (G i)) :
    Function.Bijective (Monoid.CoprodI.of (M := G) (i := i₀)) := by
  refine ⟨Monoid.CoprodI.of_injective i₀, fun m => ?_⟩
  induction m using Monoid.CoprodI.induction_on with
  | one => exact ⟨1, map_one _⟩
  | of i x =>
    by_cases hi : i = i₀
    · subst hi; exact ⟨x, rfl⟩
    · have := h i hi
      exact ⟨1, by rw [map_one, Subsingleton.elim x 1, map_one]⟩
  | mul x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' * y', map_mul _ _ _⟩

/-- Degenerate case: the free product of the empty family is trivial. Catches a construction that
adjoins a free generator or a base element even when there are no factors.
Catalogue: ht-def-free-product-of-groups. -/
theorem subsingleton_of_isEmpty {ι : Type*} [IsEmpty ι] (G : ι → Type*) [∀ i, Group (G i)] :
    Subsingleton (Monoid.CoprodI G) := by
  have key : ∀ m : Monoid.CoprodI G, m = 1 := fun m =>
    Monoid.CoprodI.induction_on m rfl (fun i _ => (IsEmpty.false i).elim)
      (fun x y hx hy => by rw [hx, hy, mul_one])
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- Non-instance: the free product of two copies of `ℤ` is not commutative, so the free product
is not the direct product (or direct sum) of the factors. Catches `∗` defined as `×`.
Catalogue: ht-def-free-product-of-groups. -/
theorem not_commutative : ¬ ∀ x y : IntFreeProdInt, x * y = y * x := fun h =>
  swap_mul_swap_ne <| by
    simpa [toPerm, IntFreeProdInt.a, IntFreeProdInt.b] using congrArg toPerm
      (h IntFreeProdInt.a IntFreeProdInt.b)

/-- The generators `a` and `b` of `ℤ ∗ ℤ` do not commute. Catches `ℤ ∗ ℤ` built as `ℤ × ℤ`, or
`a`, `b` both placed in the same factor. Catalogue: ht-con-free-product-of-groups. -/
theorem a_mul_b_ne : IntFreeProdInt.a * IntFreeProdInt.b ≠ IntFreeProdInt.b * IntFreeProdInt.a :=
  fun h => swap_mul_swap_ne <| by
    simpa [toPerm, IntFreeProdInt.a, IntFreeProdInt.b] using congrArg toPerm h

/-- `a` has infinite order: `aⁿ ≠ 1` for `n ≠ 0`. Catches factors that are finite cyclic
(`ZMod n`) rather than `ℤ`, or a generator that is not `1 ∈ ℤ`.
Catalogue: ht-con-free-product-of-groups. -/
theorem a_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : IntFreeProdInt.a ^ n ≠ 1 := by
  intro h
  have := congrArg toFirst h
  simp [toFirst, IntFreeProdInt.a] at this
  exact hn this

/-- The identity of `ℤ ∗ ℤ` corresponds to the empty reduced word. Catches a reduced-word
bijection that is not based at the empty word. Catalogue: ht-con-free-product-of-groups. -/
theorem equivWord_one : IntFreeProdInt.equivWord 1 = Monoid.CoprodI.Word.empty :=
  one_smul IntFreeProdInt _

/-- `ℤ` is a free group (the free group on one generator). Catches a predicate that
requires two or more generators, or excludes abelian groups. Catalogue: ht-def-free-group. -/
theorem isFreeGroup_int : IsFreeGroup (Multiplicative ℤ) :=
  IsFreeGroup.ofMulEquiv (G := FreeGroup Unit) FreeGroup.mulEquivIntOfUnique

/-- Degenerate case: the trivial group is free (on the empty set). Catches a predicate requiring
a nonempty basis. Catalogue: ht-def-free-group. -/
theorem isFreeGroup_punit : IsFreeGroup PUnit.{u + 1} :=
  (FreeGroupBasis.ofRepr (ι := PEmpty.{u + 1}) (G := PUnit.{u + 1})
    { toFun := fun _ => 1, invFun := fun _ => PUnit.unit, left_inv := fun _ => rfl,
      right_inv := fun x => (freeGroup_eq_one x).symm,
      map_mul' := fun _ _ => (mul_one 1).symm }).isFreeGroup

/-- Hatcher's definition: `ℤ ∗ ℤ`, a free product of copies of `ℤ`, is free.
Catalogue: ht-def-free-group. -/
theorem isFreeGroup_intFreeProdInt : IsFreeGroup IntFreeProdInt := by
  have := isFreeGroup_int
  infer_instance

/-- Non-instance: `ℤ/2` is not free. Catches a predicate that only asks for a generating set
(every group is generated by its elements) instead of a basis. Catalogue: ht-def-free-group. -/
theorem not_isFreeGroup_zmod_two : ¬ IsFreeGroup (Multiplicative (ZMod 2)) := by
  intro hG
  let b := IsFreeGroup.basis (Multiplicative (ZMod 2))
  by_cases hι : Nonempty (IsFreeGroup.Generators (Multiplicative (ZMod 2)))
  · obtain ⟨i⟩ := hι
    have h2 : ∀ x : Multiplicative (ZMod 2), x ^ 2 = 1 := by decide
    have : FreeGroup.of i ^ 2 = (1 : FreeGroup _) ^ 2 := by
      rw [← b.repr_apply_coe, ← map_pow, h2, map_one, one_pow]
    exact FreeGroup.of_ne_one i (pow_left_injective two_ne_zero this)
  · rw [not_nonempty_iff] at hι
    exact absurd (b.repr.injective ((freeGroup_eq_one _).trans (freeGroup_eq_one _).symm))
      (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)

/-- The basis of `ℤ` coming from `FreeGroup Unit ≃* ℤ` is the element `1 ∈ ℤ`. Catches a
coercion `ι → G` that forgets to invert `repr`, or a wrong generator.
Catalogue: ht-def-basis-of-a-free-group. -/
theorem basis_int_apply :
    FreeGroupBasis.ofRepr FreeGroup.mulEquivIntOfUnique.symm () = Multiplicative.ofAdd (1 : ℤ) :=
  rfl

/-- Non-instance: `ℤ` has no basis with two elements (two basis elements would not commute).
Catches a basis notion that is just a generating family.
Catalogue: ht-def-basis-of-a-free-group. -/
theorem isEmpty_basis_bool_int : IsEmpty (FreeGroupBasis Bool (Multiplicative ℤ)) :=
  ⟨fun b => Bool.false_ne_true ((subsingleton_of_basis b).elim _ _)⟩

/-- Degenerate case: the trivial group has no basis indexed by a nonempty type (its basis is
empty). Catches a basis allowed to contain `1`. Catalogue: ht-def-basis-of-a-free-group. -/
theorem isEmpty_basis_punit (ι : Type*) [Nonempty ι] : IsEmpty (FreeGroupBasis ι PUnit) := by
  refine ⟨fun b => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply FreeGroup.of_ne_one i
  rw [← b.repr_apply_coe, Subsingleton.elim (b i) 1, map_one]

attribute [local instance] isFreeGroup_int isFreeGroup_punit

/-- Degenerate case: the trivial group has rank `0`. Catches a rank off by one, or a rank counting
elements of the group. Catalogue: ht-def-rank-of-a-free-group. -/
theorem rank_punit : IsFreeGroup.rank PUnit.{u + 1} = 0 := by
  rw [IsFreeGroup.rank, Cardinal.mk_eq_zero_iff, ← not_nonempty_iff]
  intro _
  exact (isEmpty_basis_punit _).false (IsFreeGroup.basis PUnit.{u + 1})

/-- `ℤ` has rank `1`. Catches a rank recording the number of elements, a rank off by one,
or a rank of `ℤ` read off a non-basis generating set. Catalogue: ht-def-rank-of-a-free-group. -/
theorem rank_int : IsFreeGroup.rank (Multiplicative ℤ) = 1 := by
  let b := IsFreeGroup.basis (Multiplicative ℤ)
  rw [IsFreeGroup.rank, Cardinal.eq_one_iff_unique]
  refine ⟨subsingleton_of_basis b, by_contra fun h => ?_⟩
  rw [not_nonempty_iff] at h
  exact absurd (b.repr.injective ((freeGroup_eq_one _).trans (freeGroup_eq_one _).symm))
    (show Multiplicative.ofAdd (1 : ℤ) ≠ 1 by decide)

end Monoid.CoprodI.Sanity
