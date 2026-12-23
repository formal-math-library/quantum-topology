import Canon.Braid.Basic
import Canon.Lemmas.Braid.ArtinType
import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.Dehornoy.BiOrder
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Braid.PositiveEmbedding
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.OrderedGroup.Orderable

/-!
# Tests for Artin's braid groups

The braid groups on at most one strand are trivial, the one on two strands is infinite cyclic,
and those on at least three strands are not commutative. The defining relations hold, and the
presentation has the expected universal property. The generators are pairwise distinct, pairwise
conjugate and of infinite order, so that the abelianisation is given by the exponent sum. The
braid group maps onto the symmetric group, with a kernel of index `n!`. The generators are the
band generators of neighbouring strands, and the band generators with their relations present
the same group. Words are read from left to right, with `true` marking a generator and `false`
its inverse. Adding the squares of the generators as relations gives the symmetric group, and the
group with the far commutation relations alone is a different group. On two strands the pure
braids are the powers of the square of the generator. The braid group is bi-orderable on two
strands only, and from three strands on roots are not unique.
Two words without inverse letters represent the same braid exactly when they represent the same
element of the positive braid monoid. On two strands the cube of the generator closes to the
right-handed trefoil, and the cube of its inverse to the left-handed one. The braid group acts
faithfully on a free group by Artin's automorphisms.
-/

namespace Braid.BasicSanity

open BraidGroup

open scoped Manifold

/-! ### Small cases -/

/-- With no strand there is only the trivial braid. -/
theorem subsingleton_zero : Subsingleton (BraidGroup 0) :=
  subsingleton_of_le_one (by norm_num)

/-- With one strand there is only the trivial braid. -/
theorem subsingleton_one : Subsingleton (BraidGroup 1) :=
  subsingleton_of_le_one (by norm_num)

/-- The braid group on two strands is infinite cyclic: an isomorphism with the integers. -/
noncomputable def twoStrands : BraidGroup 2 ≃* Multiplicative ℤ :=
  twoEquivInt

/-- The isomorphism of the braid group on two strands with the integers sends the generator
to `1`. -/
theorem twoStrands_σ : twoStrands (σ 0 : BraidGroup 2) = Multiplicative.ofAdd 1 :=
  exponentSum_σ (n := 2) 0

/-- Two braids on two strands commute. -/
theorem two_comm (a b : BraidGroup 2) : a * b = b * a :=
  twoStrands.injective (by rw [map_mul, map_mul, mul_comm])

/-- The two generators of the braid group on three strands do not commute. -/
theorem three_not_comm : (σ 0 : BraidGroup 3) * σ 1 ≠ σ 1 * σ 0 :=
  σ_zero_mul_σ_one_ne (n := 3) le_rfl

/-- A braid group on at least three strands is not commutative. -/
theorem not_comm_of_three_le (n : ℕ) (hn : 3 ≤ n) : ¬ ∀ a b : BraidGroup n, a * b = b * a :=
  fun h => σ_zero_mul_σ_one_ne hn (h _ _)

/-! ### The defining relations and the universal property -/

/-- Generators whose indices differ by at least two commute. -/
theorem far_comm (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (σ i : BraidGroup n) * σ j = σ j * σ i :=
  σ_comm h

/-- On four strands the first and the third generator commute. -/
theorem four_far_comm : (σ 0 : BraidGroup 4) * σ 2 = σ 2 * σ 0 :=
  σ_comm (by decide)

/-- Neighbouring generators satisfy the braid relation. -/
theorem braid_rel (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    (σ i : BraidGroup n) * σ j * σ i = σ j * σ i * σ j :=
  σ_braid h

/-- The braid relation on three strands. -/
theorem three_braid_rel : (σ 0 : BraidGroup 3) * σ 1 * σ 0 = σ 1 * σ 0 * σ 1 :=
  σ_braid (by decide)

/-- The universal property of the presentation: elements of a group that commute when far
apart and satisfy the braid relation when neighbours are the images of the generators under
exactly one homomorphism. -/
theorem existsUnique_hom (n : ℕ) (G : Type) [Group G] (f : Fin (n - 1) → G)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    ∃! φ : BraidGroup n →* G, ∀ i, φ (σ i) = f i :=
  ⟨lift f hcomm hbraid, lift_σ f hcomm hbraid, fun _ hφ => hom_ext fun i => by
    rw [hφ i, lift_σ]⟩

/-- The generators generate the braid group. -/
theorem closure_generators (n : ℕ) :
    Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) = ⊤ :=
  closure_range_σ n

/-! ### The generators -/

/-- Distinct indices give distinct generators. -/
theorem generators_injective (n : ℕ) : Function.Injective (σ : Fin (n - 1) → BraidGroup n) :=
  σ_injective n

/-- A generator has infinite order; in particular its square is not trivial, unlike the square
of a transposition. -/
theorem generator_pow_ne_one (n : ℕ) (i : Fin (n - 1)) (k : ℕ) (hk : k ≠ 0) :
    (σ i : BraidGroup n) ^ k ≠ 1 :=
  σ_pow_ne_one i hk

/-- Any two generators are conjugate. -/
theorem generators_conj (n : ℕ) (i j : Fin (n - 1)) : IsConj (σ i : BraidGroup n) (σ j) :=
  isConj_σ i j

/-- The permutation of the first generator on three strands exchanges the first two points. -/
theorem three_toPerm_σ_zero : toPerm 3 (σ 0) = Equiv.swap 0 1 :=
  toPerm_σ_eq_swap (n := 3) 0

/-- The permutation of the generator `σ i` is the transposition of the points `i` and `i + 1`. -/
theorem toPerm_generator (n : ℕ) (i : Fin (n - 1)) (a b : Fin n) (ha : a.val = i.val)
    (hb : b.val = i.val + 1) : toPerm n (σ i) = Equiv.swap a b := by
  rw [toPerm_σ_eq_swap]
  congr 1 <;> exact Fin.ext (by simp [ha, hb])

/-- The first generator on two strands has exponent sum `1`. -/
theorem two_exponentSum_σ_zero : exponentSum 2 (σ 0) = Multiplicative.ofAdd 1 :=
  exponentSum_σ (n := 2) 0

/-- The commutator subgroup is the kernel of the exponent sum, so that the abelianisation of
the braid group is given by the exponent sum. -/
theorem commutator_eq_ker (n : ℕ) : commutator (BraidGroup n) = (exponentSum n).ker :=
  (ker_exponentSum n).symm

/-- There is a homomorphism from the braid group to the integers that sends every generator to
`1`, and its kernel is the commutator subgroup. -/
theorem exists_hom_int (n : ℕ) :
    ∃ e : BraidGroup n →* Multiplicative ℤ,
      (∀ i : Fin (n - 1), e (σ i) = Multiplicative.ofAdd 1) ∧
      e.ker = commutator (BraidGroup n) :=
  ⟨exponentSum n, exponentSum_σ, ker_exponentSum n⟩

/-- A homomorphism from the braid group to a commutative group takes the same value on all
generators. -/
theorem map_generators_eq (n : ℕ) (A : Type) [CommGroup A] (φ : BraidGroup n →* A)
    (i j : Fin (n - 1)) : φ (σ i) = φ (σ j) :=
  map_σ_eq φ i j

/-- Inverting every generator preserves Artin's relations: some automorphism of the braid group
sends each generator to its inverse. So the presentation alone does not tell which of the two
crossings of neighbouring strands a generator stands for. -/
theorem exists_mulEquiv_inv (n : ℕ) :
    ∃ f : BraidGroup n ≃* BraidGroup n, ∀ i : Fin (n - 1), f (σ i) = (σ i)⁻¹ := by
  have hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      (σ i : BraidGroup n)⁻¹ * (σ j)⁻¹ = (σ j)⁻¹ * (σ i)⁻¹ := fun i j h => by
    rw [← mul_inv_rev, ← mul_inv_rev, σ_comm h]
  have hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      (σ i : BraidGroup n)⁻¹ * (σ j)⁻¹ * (σ i)⁻¹ = (σ j)⁻¹ * (σ i)⁻¹ * (σ j)⁻¹ := fun i j h => by
    have h1 := congrArg (fun b : BraidGroup n => b⁻¹) (σ_braid h)
    simpa [mul_assoc] using h1
  have hφ : (lift (fun i => (σ i : BraidGroup n)⁻¹) hcomm hbraid).comp
      (lift (fun i => (σ i : BraidGroup n)⁻¹) hcomm hbraid) = MonoidHom.id _ :=
    hom_ext fun i => by simp
  exact ⟨MonoidHom.toMulEquiv _ _ hφ hφ, fun i => lift_σ _ hcomm hbraid i⟩

/-! ### The symmetric group -/

/-- Every permutation of `n` points is the permutation of a braid on `n` strands. -/
theorem toPerm_onto (n : ℕ) : Function.Surjective (toPerm n) :=
  toPerm_surjective n

/-- The braids with trivial permutation form a subgroup of index `n!`. -/
theorem ker_toPerm_index (n : ℕ) : (toPerm n).ker.index = n.factorial :=
  index_ker_toPerm n

/-- There is a homomorphism from the braid group on `n` strands onto the symmetric group on `n`
points that sends each generator to the transposition of two neighbouring points, and its kernel
has index `n!`. -/
theorem exists_hom_perm (n : ℕ) :
    ∃ φ : BraidGroup n →* Equiv.Perm (Fin n),
      (∀ (i : Fin (n - 1)) (a b : Fin n), a.val = i.val → b.val = i.val + 1 →
        φ (σ i) = Equiv.swap a b) ∧
      Function.Surjective φ ∧ φ.ker.index = n.factorial :=
  ⟨toPerm n, toPerm_generator n, toPerm_surjective n, index_ker_toPerm n⟩

/-- A braid group on at least two strands is infinite, unlike the symmetric group. -/
theorem infinite_of_two_le (n : ℕ) (hn : 2 ≤ n) : Infinite (BraidGroup n) :=
  Infinite.of_injective (fun k : ℤ => (σ ⟨0, by omega⟩ : BraidGroup n) ^ k) (σ_zpow_injective _)

/-! ### Band generators -/

/-- The generator `σ i` is the band generator of the neighbouring strands `i` and `i + 1`. -/
theorem σ_eq_band (n : ℕ) (i : Fin (n - 1)) :
    (σ i : BraidGroup n) = band (⟨i.val + 1, by omega⟩ : Fin n) ⟨i.val, by omega⟩ :=
  (band_succ i).symm

/-- The band generators and their two families of relations present the same group: a family of
elements of a group, indexed by the pairs of strands, that satisfies these relations is the image
of the band generators under exactly one homomorphism from the braid group. -/
theorem existsUnique_hom_of_band_relations (n : ℕ) (G : Type) [Group G] (f : Fin n → Fin n → G)
    (hcomm : ∀ t s r q : Fin n, s < t → q < r →
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
      f t s * f r q = f r q * f t s)
    (h₁ : ∀ t s r : Fin n, r < s → s < t → f t s * f s r = f t r * f t s)
    (h₂ : ∀ t s r : Fin n, r < s → s < t → f t r * f t s = f s r * f t r) :
    ∃! φ : BraidGroup n →* G, ∀ t s : Fin n, s < t → φ (band t s) = f t s :=
  existsUnique_hom_band f hcomm h₁ h₂

/-! ### Words -/

/-- Every braid is represented by a word. -/
theorem mk_onto (n : ℕ) : Function.Surjective (mk n) :=
  mk_surjective n

/-- The word with the single letter `i` represents the generator `σ i`. -/
theorem mk_letter (n : ℕ) (i : Fin (n - 1)) : mk n (FreeGroup.mk [(i, true)]) = σ i :=
  rfl

/-- The word with the single letter `i`, inverted, represents the inverse of `σ i`. -/
theorem mk_inv_letter (n : ℕ) (i : Fin (n - 1)) : mk n (FreeGroup.mk [(i, false)]) = (σ i)⁻¹ := by
  have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
  rw [h, map_inv]
  rfl

/-- A word is read from left to right. -/
theorem three_mk_word :
    mk 3 (FreeGroup.mk [(0, true), (1, false), (0, true)]) = σ 0 * (σ 1)⁻¹ * σ 0 := by
  have h : (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, false), (0, true)]) =
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 := rfl
  rw [h, map_mul, map_mul, map_inv]
  rfl

/-- The braid of a word is the product of its letters, read from left to right: a letter marked
`true` contributes its generator, a letter marked `false` the inverse of its generator. -/
theorem mk_word (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk w) = (w.map fun x => cond x.2 (σ x.1) (σ x.1)⁻¹).prod := by
  induction w with
  | nil => exact map_one (mk n)
  | cons x w ih =>
    have h : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := rfl
    rw [h, map_mul, ih, List.map_cons, List.prod_cons]
    rcases x with ⟨i, _ | _⟩
    · rw [mk_inv_letter]; rfl
    · rfl

/-- The braid of a concatenation of two words is the product of their braids. -/
theorem mk_append (n : ℕ) (v w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk (v ++ w)) = mk n (FreeGroup.mk v) * mk n (FreeGroup.mk w) := by
  rw [← map_mul, FreeGroup.mul_mk]

/-- Inserting a letter followed by its inverse into a word does not change its braid. -/
theorem mk_insert_cancel (n : ℕ) (v w : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    mk n (FreeGroup.mk (v ++ (i, true) :: (i, false) :: w)) = mk n (FreeGroup.mk (v ++ w)) := by
  simp [mk_word]

/-- The two words of the braid relation represent the same braid, though they are distinct
reduced words. -/
theorem three_mk_braid_words :
    mk 3 (FreeGroup.mk [(0, true), (1, true), (0, true)]) =
      mk 3 (FreeGroup.mk [(1, true), (0, true), (1, true)]) :=
  three_braid_rel

/-- The words `0 1` and `1 0` represent distinct braids on three strands. -/
theorem three_mk_ne :
    mk 3 (FreeGroup.mk [(0, true), (1, true)]) ≠ mk 3 (FreeGroup.mk [(1, true), (0, true)]) :=
  three_not_comm

/-- The exponent sum of the braid of a word counts its letters with signs. -/
theorem three_exponentSum_mk_word :
    exponentSum 3 (mk 3 (FreeGroup.mk [(0, true), (1, false), (0, true)])) =
      Multiplicative.ofAdd 1 := by
  rw [three_mk_word]
  simp

/-- The exponent sum of a word: a homomorphism to the integers that sends every generator to `1`
sends the braid of a word to the number of its letters marked `true` minus the number of its
letters marked `false`. -/
theorem map_mk_eq_sub (n : ℕ) (e : BraidGroup n →* Multiplicative ℤ)
    (he : ∀ i : Fin (n - 1), e (σ i) = Multiplicative.ofAdd 1) (w : List (Fin (n - 1) × Bool)) :
    e (mk n (FreeGroup.mk w)) =
      Multiplicative.ofAdd ((w.countP fun x => x.2 : ℤ) - w.countP fun x => !x.2) := by
  induction w with
  | nil => exact map_one (e.comp (mk n))
  | cons x w ih =>
    have h : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := rfl
    rw [h, map_mul, map_mul, ih]
    rcases x with ⟨i, _ | _⟩
    · have hi : e (mk n (FreeGroup.mk [(i, false)])) = Multiplicative.ofAdd (-1) := by
        have h' : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h', map_inv, mk_of, map_inv, he, ofAdd_neg]
      rw [hi, ← ofAdd_add]
      congr 1
      simp
      ring
    · have hi : e (mk n (FreeGroup.mk [(i, true)])) = Multiplicative.ofAdd 1 := he i
      rw [hi, ← ofAdd_add]
      congr 1
      simp
      ring

/-- The permutation of a word on three strands. When the first generator goes to the transposition
of the first two of three points and the second generator to that of the last two, the word `0 1`
goes to the cycle `0 ↦ 1 ↦ 2 ↦ 0`; the word `1 0` goes to its inverse. -/
theorem three_map_mk_eq_finRotate (φ : BraidGroup 3 →* Equiv.Perm (Fin 3))
    (h₀ : φ (σ 0) = Equiv.swap 0 1) (h₁ : φ (σ 1) = Equiv.swap 1 2) :
    φ (mk 3 (FreeGroup.mk [(0, true), (1, true)])) = finRotate 3 ∧
      φ (mk 3 (FreeGroup.mk [(1, true), (0, true)])) = (finRotate 3)⁻¹ := by
  have h (i j : Fin (3 - 1)) : φ (mk 3 (FreeGroup.mk [(i, true), (j, true)])) =
      φ (σ i) * φ (σ j) := map_mul φ (σ i) (σ j)
  rw [h, h, h₀, h₁]
  decide

/-! ### Consequences of the braid relation -/

/-- For neighbouring generators the braid relation moves a conjugation across:
`σ i * σ j * (σ i)⁻¹ = (σ j)⁻¹ * σ i * σ j` and
`σ i * (σ j)⁻¹ * (σ i)⁻¹ = (σ j)⁻¹ * (σ i)⁻¹ * σ j`. -/
theorem conj_neighbours (n : ℕ) (i j : Fin (n - 1))
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (σ i : BraidGroup n) * σ j * (σ i)⁻¹ = (σ j)⁻¹ * σ i * σ j ∧
      (σ i : BraidGroup n) * (σ j)⁻¹ * (σ i)⁻¹ = (σ j)⁻¹ * (σ i)⁻¹ * σ j := by
  have hb : (σ i : BraidGroup n) * σ j * σ i = σ j * σ i * σ j := by
    rcases h with h | h
    · exact braid_rel n i j h
    · exact (braid_rel n j i h).symm
  constructor
  · calc (σ i : BraidGroup n) * σ j * (σ i)⁻¹
        = (σ j)⁻¹ * (σ j * σ i * σ j) * (σ i)⁻¹ := by group
      _ = (σ j)⁻¹ * (σ i * σ j * σ i) * (σ i)⁻¹ := by rw [hb]
      _ = (σ j)⁻¹ * σ i * σ j := by group
  · calc (σ i : BraidGroup n) * (σ j)⁻¹ * (σ i)⁻¹
        = (σ j)⁻¹ * (σ i)⁻¹ * (σ i * σ j * σ i) * (σ j)⁻¹ * (σ i)⁻¹ := by group
      _ = (σ j)⁻¹ * (σ i)⁻¹ * (σ j * σ i * σ j) * (σ j)⁻¹ * (σ i)⁻¹ := by rw [hb]
      _ = (σ j)⁻¹ * (σ i)⁻¹ * σ j := by group

/-- Two distinct reduced words for one braid on three strands: the first generator twice, then
the inverse of the second and the inverse of the first; and the inverse of the second, the
inverse of the first, then the second twice. -/
theorem three_mk_conj_words :
    mk 3 (FreeGroup.mk [(0, true), (0, true), (1, false), (0, false)]) =
      mk 3 (FreeGroup.mk [(1, false), (0, false), (1, true), (1, true)]) := by
  have h := (conj_neighbours 3 0 1 (Or.inl rfl)).2
  rw [mk_word, mk_word]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true, cond_false,
    mul_one]
  calc (σ 0 : BraidGroup 3) * (σ 0 * ((σ 1)⁻¹ * (σ 0)⁻¹))
      = σ 0 * (σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹) := by group
    _ = σ 0 * ((σ 1)⁻¹ * (σ 0)⁻¹ * σ 1) := by rw [h]
    _ = σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 := by group
    _ = (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 * σ 1 := by rw [h]
    _ = (σ 1)⁻¹ * ((σ 0)⁻¹ * (σ 1 * σ 1)) := by group

/-- The same pair of words as products of generators: on three strands
`σ 0 * σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹ = (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 * σ 1`. -/
theorem three_conj_words :
    (σ 0 * σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹ : BraidGroup 3) = (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 * σ 1 := by
  have h := (conj_neighbours 3 0 1 (Or.inl rfl)).2
  calc (σ 0 * σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹ : BraidGroup 3)
      = σ 0 * (σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹) := by group
    _ = σ 0 * ((σ 1)⁻¹ * (σ 0)⁻¹ * σ 1) := by rw [h]
    _ = σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 := by group
    _ = (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 * σ 1 := by rw [h]

/-! ### The Coxeter quotient and the right-angled group -/

/-- Adding the relations `σ i ^ 2 = 1` to Artin's presentation gives the symmetric group, the
Coxeter group of the braid group: a braid has trivial permutation exactly when it lies in the
normal subgroup generated by the squares of the Artin generators. -/
theorem ker_toPerm_eq_normalClosure_sq (n : ℕ) :
    (toPerm n).ker =
      Subgroup.normalClosure (Set.range fun i : Fin (n - 1) => (σ i : BraidGroup n) ^ 2) := by
  apply le_antisymm
  · rcases n with _ | m
    · intro x _
      have := subsingleton_zero
      rw [Subsingleton.elim x 1]
      exact Subgroup.one_mem _
    · set N : Subgroup (BraidGroup (m + 1)) := Subgroup.normalClosure
        (Set.range fun i : Fin (m + 1 - 1) => (σ i : BraidGroup (m + 1)) ^ 2)
      have hsq : ∀ i : Fin (m + 1 - 1), (σ i : BraidGroup (m + 1)) ^ 2 ∈ N := fun i =>
        Subgroup.subset_normalClosure ⟨i, rfl⟩
      let q : BraidGroup (m + 1) →* BraidGroup (m + 1) ⧸ N := QuotientGroup.mk' N
      obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_lift_of_coxeter_relations
        (H := BraidGroup (m + 1) ⧸ N) (n := m) (fun i => q (σ (i : Fin (m + 1 - 1))))
        (fun i => by
          rw [← map_mul, ← pow_two]
          exact (QuotientGroup.eq_one_iff _).2 (hsq i))
        (fun i j h => by
          rw [← map_mul, ← map_mul, σ_comm (n := m + 1) (i := i) (j := j) (by omega)])
        (fun i j h => by
          rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
            σ_braid (n := m + 1) (i := i) (j := j) h])
      have hcomp : φ.comp (toPerm (m + 1)) = q := by
        refine hom_ext fun i => ?_
        rw [MonoidHom.comp_apply, toPerm_σ_eq_swap]
        exact hφ i
      intro x hx
      have hx1 : q x = 1 := by
        rw [← hcomp, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]
      exact (QuotientGroup.eq_one_iff x).1 hx1
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, toPerm_σ_eq_swap, pow_two,
      Equiv.swap_mul_self]

/-- The group presented by the far commutation relations alone, the right-angled Artin group of
the braid group, does not satisfy the braid relation: for at least three strands no homomorphism
from the braid group to it sends each Artin generator to the generator with the same index. -/
theorem not_exists_hom_rightAngled (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ φ : BraidGroup n →* PresentedGroup
        {r : FreeGroup (Fin (n - 1)) | ∃ i j : Fin (n - 1), i.val + 2 ≤ j.val ∧
          r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹},
      ∀ i : Fin (n - 1), φ (σ i) = PresentedGroup.of i := by
  rintro ⟨φ, hφ⟩
  let f : Fin (n - 1) → Multiplicative ℤ := fun i =>
    Multiplicative.ofAdd (if i.val = 0 then 1 else 0)
  have hf : ∀ r ∈ {r : FreeGroup (Fin (n - 1)) | ∃ i j : Fin (n - 1), i.val + 2 ≤ j.val ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹},
      FreeGroup.lift f r = 1 := by
    rintro _ ⟨i, j, _, rfl⟩
    rw [map_mul, map_mul, map_inv, map_mul, mul_comm (FreeGroup.lift f (FreeGroup.of j)),
      mul_inv_cancel]
  have h := congrArg (fun x => Multiplicative.toAdd (PresentedGroup.toGroup hf (φ x)))
    (σ_braid (n := n) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl)
  simp [hφ, f] at h

/-- The right-angled Artin group of the braid group is a different group: for at least three
strands it is not isomorphic to the braid group. Its first two generators are independent in
its abelianisation, whereas every homomorphism from the braid group to the integers is a power
of the exponent sum. -/
theorem isEmpty_mulEquiv_rightAngled (n : ℕ) (hn : 3 ≤ n) :
    IsEmpty (BraidGroup n ≃* PresentedGroup
        {r : FreeGroup (Fin (n - 1)) | ∃ i j : Fin (n - 1), i.val + 2 ≤ j.val ∧
          r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹}) := by
  refine ⟨fun e => ?_⟩
  have hab : ∀ f : Fin (n - 1) → Multiplicative ℤ,
      ∀ r ∈ {r : FreeGroup (Fin (n - 1)) | ∃ i j : Fin (n - 1), i.val + 2 ≤ j.val ∧
        r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹},
      FreeGroup.lift f r = 1 := by
    rintro f _ ⟨i, j, _, rfl⟩
    rw [map_mul, map_mul, map_inv, map_mul, mul_comm (FreeGroup.lift f (FreeGroup.of j)),
      mul_inv_cancel]
  have key : ∀ (χ : BraidGroup n →* Multiplicative ℤ) (β : BraidGroup n),
      Multiplicative.toAdd (χ β) =
        Multiplicative.toAdd (χ (σ ⟨0, by omega⟩)) * Multiplicative.toAdd (exponentSum n β) := by
    intro χ β
    have hχ : χ = (zpowGroupHom (Multiplicative.toAdd (χ (σ ⟨0, by omega⟩)))).comp
        (exponentSum n) := by
      refine hom_ext fun i => ?_
      rw [MonoidHom.comp_apply, exponentSum_σ, map_generators_eq n _ χ i ⟨0, by omega⟩,
        zpowGroupHom_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    conv_lhs => rw [hχ]
    rw [MonoidHom.comp_apply, zpowGroupHom_apply, toAdd_zpow, smul_eq_mul]
  let f₀ : Fin (n - 1) → Multiplicative ℤ := fun i =>
    Multiplicative.ofAdd (if i.val = 0 then 1 else 0)
  let f₁ : Fin (n - 1) → Multiplicative ℤ := fun i =>
    Multiplicative.ofAdd (if i.val = 1 then 1 else 0)
  let χ₀ : BraidGroup n →* Multiplicative ℤ :=
    (PresentedGroup.toGroup (hab f₀)).comp e.toMonoidHom
  let χ₁ : BraidGroup n →* Multiplicative ℤ :=
    (PresentedGroup.toGroup (hab f₁)).comp e.toMonoidHom
  have v₀ : χ₀ (e.symm (PresentedGroup.of ⟨0, by omega⟩)) = Multiplicative.ofAdd 1 := by
    simp [χ₀, f₀]
  have v₁ : χ₀ (e.symm (PresentedGroup.of ⟨1, by omega⟩)) = 1 := by
    simp [χ₀, f₀]
  have v₂ : χ₁ (e.symm (PresentedGroup.of ⟨1, by omega⟩)) = Multiplicative.ofAdd 1 := by
    simp [χ₁, f₁]
  have h₀ := key χ₀ (e.symm (PresentedGroup.of ⟨0, by omega⟩))
  have h₁ := key χ₀ (e.symm (PresentedGroup.of ⟨1, by omega⟩))
  have h₂ := key χ₁ (e.symm (PresentedGroup.of ⟨1, by omega⟩))
  rw [v₀, toAdd_ofAdd] at h₀
  rw [v₁, toAdd_one] at h₁
  rw [v₂, toAdd_ofAdd] at h₂
  rcases mul_eq_zero.1 h₁.symm with h | h
  · rw [h, zero_mul] at h₀
    exact one_ne_zero h₀
  · rw [h, mul_zero] at h₂
    exact one_ne_zero h₂

/-! ### Pure braids on two strands -/

/-- On two strands the braids with trivial permutation, the pure braids, are the powers of the
square of the generator. -/
theorem two_ker_toPerm :
    (toPerm 2).ker = Subgroup.zpowers ((σ 0 : BraidGroup 2) ^ 2) := by
  rw [ker_toPerm_eq_normalClosure_sq]
  have hr : (Set.range fun i : Fin (2 - 1) => (σ i : BraidGroup 2) ^ 2) =
      {(σ 0 : BraidGroup 2) ^ 2} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i = 0 := Fin.ext (by omega)
      rw [hi]
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [hr]
  have hn : (Subgroup.zpowers ((σ 0 : BraidGroup 2) ^ 2)).Normal :=
    ⟨fun x hx g => by rwa [two_comm g x, mul_inv_cancel_right]⟩
  apply le_antisymm
  · exact Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers _))
  · rw [Subgroup.zpowers_le]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)

/-- The square of the generator on two strands has infinite order: its powers are pairwise
distinct, so that the group of pure braids on two strands is infinite cyclic. -/
theorem two_sq_zpow_injective :
    Function.Injective fun k : ℤ => ((σ 0 : BraidGroup 2) ^ 2) ^ k := by
  intro k l h
  have h' : (σ 0 : BraidGroup 2) ^ (2 * k) = σ 0 ^ (2 * l) := by
    simpa only [zpow_mul, zpow_ofNat] using h
  have := σ_zpow_injective (n := 2) 0 h'
  omega

/-! ### Orders and roots -/

/-- For neighbouring generators the braid `σ i * σ j * σ i` conjugates `σ i * (σ j)⁻¹` to
`σ j * (σ i)⁻¹`, its inverse, and these two braids are distinct. -/
theorem conj_mul_inv_neighbours (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    σ i * σ j * σ i * (σ i * (σ j)⁻¹) * (σ i * σ j * σ i)⁻¹ = (σ j * (σ i)⁻¹ : BraidGroup n) ∧
      (σ i * (σ j)⁻¹ : BraidGroup n) ≠ σ j * (σ i)⁻¹ :=
  ⟨conj_σ_mul_inv_eq h, σ_mul_inv_ne h⟩

/-- The braid group on two strands is bi-orderable. -/
theorem biOrderable_two : Group.BiOrderable (BraidGroup 2) :=
  exists_biInvariant_two

/-- A braid group on at least three strands is not bi-orderable. -/
theorem not_biOrderable_of_three_le (n : ℕ) (hn : 3 ≤ n) : ¬ Group.BiOrderable (BraidGroup n) := by
  rintro ⟨lt, hlt, hl, hr⟩
  exact false_of_biInvariant hn hl hr

/-- Roots are not unique: for neighbouring generators the distinct braids `σ i * σ j` and
`σ j * σ i` have the same cube. -/
theorem pow_three_eq_neighbours (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    ((σ i * σ j) ^ 3 : BraidGroup n) = (σ j * σ i) ^ 3 ∧
      (σ i * σ j : BraidGroup n) ≠ σ j * σ i := by
  have hb := braid_rel n i j h
  constructor
  · have e₁ : ((σ i * σ j) ^ 3 : BraidGroup n) = σ i * σ j * σ i * (σ j * σ i * σ j) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have e₂ : ((σ j * σ i) ^ 3 : BraidGroup n) = σ j * σ i * σ j * (σ i * σ j * σ i) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e₁, e₂, hb]
  · intro hc
    rw [hc] at hb
    have hij : i = j := generators_injective n (mul_left_cancel hb)
    rw [hij] at h
    omega

/-! ### Positive words -/

/-- Garside's theorem on positive words: two words without inverse letters represent the same
braid exactly when they represent the same element of the positive braid monoid, the monoid
presented by Artin's generators and relations. -/
theorem mk_positive_eq_iff (n : ℕ) (u v : List (Fin (n - 1))) :
    mk n (FreeGroup.mk (u.map fun i => (i, true))) =
        mk n (FreeGroup.mk (v.map fun i => (i, true))) ↔
      PositiveBraidMonoid.mk n (FreeMonoid.ofList u) =
        PositiveBraidMonoid.mk n (FreeMonoid.ofList v) := by
  have h : ∀ w : List (Fin (n - 1)), mk n (FreeGroup.mk (w.map fun i => (i, true))) =
      FreeMonoid.lift (σ : Fin (n - 1) → BraidGroup n) (FreeMonoid.ofList w) := by
    intro w
    rw [mk_word, List.map_map, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]
    rfl
  rw [h u, h v, PositiveBraidMonoid.lift_σ_eq_lift_σ_iff, PositiveBraidMonoid.lift_σ_eq_mk,
    PositiveBraidMonoid.lift_σ_eq_mk]

/-! ### The action on a free group -/

/-- Artin's representation. The braid group on `n` strands is the group generated by the
automorphisms `x_i ↦ x_i x_{i+1} x_i⁻¹`, `x_{i+1} ↦ x_i` of the free group on `x_0, …, x_{n-1}`,
which fix the other free generators: an injective homomorphism sends `σ i` to the automorphism with
index `i`. -/
theorem exists_injective_mulAut_freeGroup (n : ℕ) :
    ∃ ρ : BraidGroup n →* MulAut (FreeGroup (Fin n)), Function.Injective ρ ∧
      ∀ i : Fin (n - 1),
        ρ (σ i) (.of ⟨i, by omega⟩) =
          .of ⟨i, by omega⟩ * .of ⟨i + 1, by omega⟩ * (.of ⟨i, by omega⟩)⁻¹ ∧
        ρ (σ i) (.of ⟨i + 1, by omega⟩) = .of ⟨i, by omega⟩ ∧
        ∀ j : Fin n, j.val ≠ i → j.val ≠ i + 1 → ρ (σ i) (.of j) = .of j := by
  simpa using exists_artinPower n one_ne_zero

/-! ### The picture of a generator -/

/-- The crossing of a generator. On two strands the cube of the generator closes to the knot
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)`, the right-handed trefoil. -/
theorem exists_isClosure_σ_zero_pow_three :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, K 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), -Real.sin (3 * t)]) ∧
        IsClosure ((σ 0 : BraidGroup 2) ^ 3) K :=
  ⟨Knot.rightTrefoil, fun _ => rfl, ClosedBraid.isClosure_rightTrefoil⟩

/-- The cube of the inverse of the generator on two strands closes to the mirror image
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` of that knot, the left-handed trefoil. -/
theorem exists_isClosure_σ_zero_inv_pow_three :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, K 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) ∧
        IsClosure ((σ 0 : BraidGroup 2)⁻¹ ^ 3) K :=
  ⟨Knot.leftTrefoil, fun _ => rfl, ClosedBraid.isClosure_leftTrefoil⟩

end Braid.BasicSanity
