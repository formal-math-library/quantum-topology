import Canon.Garside.Basic
import Canon.Lemmas.Garside.Graded
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Garside.SummitValues
import Canon.Lemmas.Braid.ClassicalGarside
import Canon.Lemmas.Braid.DualSummit
import Canon.Lemmas.Braid.BandInvariants
import Canon.Lemmas.Braid.DualGarsideValues

/-!
# Tests for the notions of a Garside structure

The notions are tested in general, on the integers with the atom `1` and `Δ = 2`, on the
integers with the two atoms `1` and `2` and with the two atoms `2` and `3`, on the infinite
dihedral group, and on the braid groups with the Artin generators and the half twist and with
the band generators and the element `δ`.
-/

namespace Garside.BasicSanity

open Multiplicative

/-! ### General properties -/

section General

variable {G : Type*} [Group G]

/-- A simple element is a positive left divisor of `Δ`: it is positive and `Δ` is its product
with a positive element. -/
theorem mem_simples_iff_exists_mul (S : Set G) (Δ A : G) :
    A ∈ simples S Δ ↔
      A ∈ Submonoid.closure S ∧ ∃ B ∈ Submonoid.closure S, Δ = A * B := by
  constructor
  · rintro ⟨hA, hB⟩
    exact ⟨hA, A⁻¹ * Δ, hB, by group⟩
  · rintro ⟨hA, B, hB, rfl⟩
    exact ⟨hA, by simpa using hB⟩

/-- The simple elements are positive. -/
theorem simples_subset_closure (S : Set G) (Δ : G) :
    simples S Δ ⊆ Submonoid.closure S :=
  fun _ h => h.1

/-- The identity is simple exactly when `Δ` is positive. -/
theorem one_mem_simples_iff (S : Set G) (Δ : G) :
    (1 : G) ∈ simples S Δ ↔ Δ ∈ Submonoid.closure S := by
  constructor
  · rintro ⟨-, h⟩
    simpa using h
  · intro h
    exact ⟨one_mem _, by simpa using h⟩

/-- The element `Δ` is simple exactly when it is positive. -/
theorem delta_mem_simples_iff (S : Set G) (Δ : G) :
    Δ ∈ simples S Δ ↔ Δ ∈ Submonoid.closure S := by
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, by simp⟩

/-- The identity has length `0`. -/
theorem positiveLength_one (S : Set G) : positiveLength S (1 : G) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], rfl, by simp, rfl⟩)

/-- The length of a product of elements of `S` is at most the number of factors. -/
theorem positiveLength_prod_le (S : Set G) (l : List G) (hl : ∀ y ∈ l, y ∈ S) :
    positiveLength S l.prod ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, rfl⟩

/-- The length of a positive element is the length of some word that represents it. -/
theorem exists_list_length_eq_positiveLength (S : Set G) (x : G)
    (hx : x ∈ Submonoid.closure S) :
    ∃ l : List G, l.length = positiveLength S x ∧ (∀ y ∈ l, y ∈ S) ∧ l.prod = x := by
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  exact Nat.sInf_mem (s := {k : ℕ | ∃ l' : List G, l'.length = k ∧ (∀ y ∈ l', y ∈ S) ∧
    l'.prod = l.prod}) ⟨l.length, l, rfl, hl, rfl⟩

/-- An element that is not positive has length `0`, the default value. -/
theorem positiveLength_eq_zero_of_notMem (S : Set G) (x : G)
    (hx : x ∉ Submonoid.closure S) : positiveLength S x = 0 :=
  Graded.sInf_length_eq_zero hx

/-- A positive element has length `0` only if it is the identity. -/
theorem positiveLength_eq_zero_iff (S : Set G) (x : G) (hx : x ∈ Submonoid.closure S) :
    positiveLength S x = 0 ↔ x = 1 := by
  constructor
  · intro h
    obtain ⟨l, hl, -, rfl⟩ := exists_list_length_eq_positiveLength S x hx
    rw [h] at hl
    rw [List.length_eq_zero_iff.mp hl, List.prod_nil]
  · rintro rfl
    exact positiveLength_one S

/-- The length is subadditive on positive elements. -/
theorem positiveLength_mul_le (S : Set G) (x y : G) (hx : x ∈ Submonoid.closure S)
    (hy : y ∈ Submonoid.closure S) :
    positiveLength S (x * y) ≤ positiveLength S x + positiveLength S y := by
  obtain ⟨l, hl, hlS, rfl⟩ := exists_list_length_eq_positiveLength S x hx
  obtain ⟨m, hm, hmS, rfl⟩ := exists_list_length_eq_positiveLength S y hy
  rw [← hl, ← hm, ← List.prod_append, ← List.length_append]
  exact positiveLength_prod_le S (l ++ m) fun z hz =>
    (List.mem_append.mp hz).elim (hlS z) (hmS z)

/-- For a homomorphism to the integers with value `1` on `S`, the length of a positive element
is its image. -/
theorem positiveLength_eq_toNat (S : Set G) (d : G →* Multiplicative ℤ)
    (hd : ∀ s ∈ S, d s = ofAdd 1) (x : G) (hx : x ∈ Submonoid.closure S) :
    (positiveLength S x : ℤ) = toAdd (d x) := by
  have h := Graded.sInf_length_eq hd hx
  have h0 := Graded.toAdd_map_nonneg hd hx
  unfold positiveLength
  rw [h, Int.toNat_of_nonneg h0]

/-- If some power of `Δ` is a left divisor of `W` and the exponents of such powers are bounded
above, then the infimum of `W` is the greatest integer `r` such that `W = Δ ^ r * Z` with `Z`
positive. -/
theorem isGreatest_inf (S : Set G) (Δ W : G)
    (hne : {r : ℤ | ∃ Z ∈ Submonoid.closure S, W = Δ ^ r * Z}.Nonempty)
    (hbdd : BddAbove {r : ℤ | ∃ Z ∈ Submonoid.closure S, W = Δ ^ r * Z}) :
    IsGreatest {r : ℤ | ∃ Z ∈ Submonoid.closure S, W = Δ ^ r * Z} (inf S Δ W) := by
  have hset : {r : ℤ | ∃ Z ∈ Submonoid.closure S, W = Δ ^ r * Z} =
      {r : ℤ | (Δ ^ r)⁻¹ * W ∈ Submonoid.closure S} := by
    ext r
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      simpa using hZ
    · intro h
      exact ⟨(Δ ^ r)⁻¹ * W, h, by group⟩
  rw [hset] at hne hbdd ⊢
  exact ⟨Int.csSup_mem hne hbdd, fun r hr => le_csSup hbdd hr⟩

/-- If `W` is a left divisor of some power of `Δ` and the exponents of such powers are bounded
below, then the supremum of `W` is the least integer `s` such that `Δ ^ s = W * Z` with `Z`
positive. -/
theorem isLeast_sup (S : Set G) (Δ W : G)
    (hne : {s : ℤ | ∃ Z ∈ Submonoid.closure S, Δ ^ s = W * Z}.Nonempty)
    (hbdd : BddBelow {s : ℤ | ∃ Z ∈ Submonoid.closure S, Δ ^ s = W * Z}) :
    IsLeast {s : ℤ | ∃ Z ∈ Submonoid.closure S, Δ ^ s = W * Z} (sup S Δ W) := by
  have hset : {s : ℤ | ∃ Z ∈ Submonoid.closure S, Δ ^ s = W * Z} =
      {s : ℤ | W⁻¹ * Δ ^ s ∈ Submonoid.closure S} := by
    ext s
    constructor
    · rintro ⟨Z, hZ, h⟩
      change W⁻¹ * Δ ^ s ∈ Submonoid.closure S
      rw [h]
      simpa using hZ
    · intro h
      exact ⟨W⁻¹ * Δ ^ s, h, by group⟩
  rw [hset] at hne hbdd ⊢
  exact ⟨Int.csInf_mem hne hbdd, fun s hs => csInf_le hbdd hs⟩

/-- The elements of the super summit set of `W` are conjugates of `W`. -/
theorem isConj_of_mem_superSummitSet (S : Set G) (Δ W V : G)
    (h : V ∈ superSummitSet S Δ W) : IsConj W V :=
  h.1

/-- Conjugate elements have the same super summit set. -/
theorem superSummitSet_eq_of_isConj (S : Set G) (Δ W W' : G) (h : IsConj W W') :
    superSummitSet S Δ W' = superSummitSet S Δ W := by
  ext V
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h.trans h1, fun V' hV' => h2 V' (h.symm.trans hV'),
      fun V' hV' => h3 V' (h.symm.trans hV')⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h.symm.trans h1, fun V' hV' => h2 V' (h.trans hV'),
      fun V' hV' => h3 V' (h.trans hV')⟩

/-- An element of the super summit set has the same super summit set. -/
theorem superSummitSet_eq_of_mem (S : Set G) (Δ W V : G) (h : V ∈ superSummitSet S Δ W) :
    superSummitSet S Δ V = superSummitSet S Δ W :=
  superSummitSet_eq_of_isConj S Δ W V h.1

/-- An element of the super summit set has at least the infimum and at most the supremum of
every conjugate. -/
theorem inf_le_of_mem_superSummitSet (S : Set G) (Δ W V g : G)
    (h : V ∈ superSummitSet S Δ W) :
    inf S Δ (g * W * g⁻¹) ≤ inf S Δ V ∧ sup S Δ V ≤ sup S Δ (g * W * g⁻¹) :=
  ⟨h.2.1 _ (isConj_iff.mpr ⟨g, rfl⟩), h.2.2 _ (isConj_iff.mpr ⟨g, rfl⟩)⟩

/-- The canonical length is at most the number of factors of any factorisation of the element
into the power of `Δ` given by the infimum and simple elements. -/
theorem canonicalLength_le_length (S : Set G) (Δ W : G) (l : List G)
    (hl : ∀ A ∈ l, A ∈ simples S Δ) (hW : W = Δ ^ inf S Δ W * l.prod) :
    canonicalLength S Δ W ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, hW⟩

/-- A simple element `Δ` followed by a simple element is a left-weighted pair: every simple
element divides `Δ` on the left. -/
theorem isLeftWeighted_delta (S : Set G) (Δ B : G) (hB : B ∈ simples S Δ) :
    IsLeftWeighted S Δ Δ B := by
  have hΔ : Δ ∈ Submonoid.closure S := by
    have := Submonoid.mul_mem _ hB.1 hB.2
    rwa [mul_inv_cancel_left] at this
  exact ⟨(delta_mem_simples_iff S Δ).mpr hΔ, hB, fun A' hA' _ => hA'.2⟩

/-- A simple element followed by `1` is a left-weighted pair. -/
theorem isLeftWeighted_one_right (S : Set G) (Δ A : G) (hA : A ∈ simples S Δ) :
    IsLeftWeighted S Δ A 1 := by
  have hΔ : Δ ∈ Submonoid.closure S := by
    have := Submonoid.mul_mem _ hA.1 hA.2
    rwa [mul_inv_cancel_left] at this
  exact ⟨hA, (one_mem_simples_iff S Δ).mpr hΔ, fun A' _ h => by rwa [mul_one] at h⟩

/-- A pair whose product is a simple element is left-weighted only if the inverse of its second
member is positive: the product itself is a simple left divisor, so it divides the first
member. -/
theorem inv_mem_of_isLeftWeighted_of_mul_mem_simples (S : Set G) (Δ A B : G)
    (h : IsLeftWeighted S Δ A B) (hAB : A * B ∈ simples S Δ) : B⁻¹ ∈ Submonoid.closure S := by
  have h1 := h.2.2 (A * B) hAB (by rw [inv_mul_cancel]; exact Submonoid.one_mem _)
  rwa [mul_inv_rev, inv_mul_cancel_right] at h1

/-- The members of a left-weighted pair are determined by the product, when `1` is the only
positive element with a positive inverse: the first member is the greatest simple left divisor
of the product. -/
theorem eq_of_isLeftWeighted_of_mul_eq (S : Set G) (Δ A B A' B' : G)
    (hS : ∀ x ∈ Submonoid.closure S, x⁻¹ ∈ Submonoid.closure S → x = 1)
    (h : IsLeftWeighted S Δ A B) (h' : IsLeftWeighted S Δ A' B') (heq : A * B = A' * B') :
    A = A' ∧ B = B' := by
  have h1 : A'⁻¹ * A ∈ Submonoid.closure S :=
    h.2.2 A' h'.1 (by rw [heq, inv_mul_cancel_left]; exact h'.2.1.1)
  have h2 : A⁻¹ * A' ∈ Submonoid.closure S :=
    h'.2.2 A h.1 (by rw [← heq, inv_mul_cancel_left]; exact h.2.1.1)
  have h3 : A'⁻¹ * A = 1 := hS _ h1 (by rwa [mul_inv_rev, inv_inv])
  have hA : A = A' := by
    rw [inv_mul_eq_one] at h3
    exact h3.symm
  subst hA
  exact ⟨rfl, mul_left_cancel heq⟩

/-- A left-canonical form without factors is a power of `Δ`. -/
theorem isLeftCanonicalForm_nil_iff (S : Set G) (Δ W : G) (u : ℤ) :
    IsLeftCanonicalForm S Δ W u [] ↔ W = Δ ^ u := by
  simp [IsLeftCanonicalForm]

/-- A left-canonical form with one factor. -/
theorem isLeftCanonicalForm_singleton_iff (S : Set G) (Δ W A : G) (u : ℤ) :
    IsLeftCanonicalForm S Δ W u [A] ↔
      (A ∈ simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ) ∧ W = Δ ^ u * A := by
  simp [IsLeftCanonicalForm]

/-- A left-canonical form with two factors: both are simple and neither `1` nor `Δ`, and the
pair is left-weighted. -/
theorem isLeftCanonicalForm_pair_iff (S : Set G) (Δ W A B : G) (u : ℤ) :
    IsLeftCanonicalForm S Δ W u [A, B] ↔
      (A ∈ simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ) ∧ (B ∈ simples S Δ ∧ B ≠ 1 ∧ B ≠ Δ) ∧
        IsLeftWeighted S Δ A B ∧ W = Δ ^ u * (A * B) := by
  simp [IsLeftCanonicalForm, and_assoc]

/-- Neighbouring factors of a left-canonical form are left-weighted. -/
theorem isLeftWeighted_of_isLeftCanonicalForm (S : Set G) (Δ W A B : G) (u : ℤ)
    (l₁ l₂ : List G) (h : IsLeftCanonicalForm S Δ W u (l₁ ++ A :: B :: l₂)) :
    IsLeftWeighted S Δ A B := by
  have h2 := h.2.1
  rw [List.isChain_append] at h2
  exact (List.isChain_cons_cons.mp h2.2.1).1

/-- Elements that are not conjugate have disjoint super summit sets. -/
theorem superSummitSet_disjoint_of_not_isConj (S : Set G) (Δ W W' : G) (h : ¬ IsConj W W') :
    Disjoint (superSummitSet S Δ W) (superSummitSet S Δ W') := by
  rw [Set.disjoint_left]
  intro V hV hV'
  exact h ((isConj_of_mem_superSummitSet S Δ W V hV).trans
    (isConj_of_mem_superSummitSet S Δ W' V hV').symm)

end General

/-! ### The integers with the atom `1` and `Δ = 2` -/

section Integers

/-- The positive elements are the non-negative integers. -/
theorem int_mem_closure_iff (x : Multiplicative ℤ) :
    x ∈ Submonoid.closure {ofAdd (1 : ℤ)} ↔ 0 ≤ toAdd x :=
  Graded.mem_closure_ofAdd_one_iff

/-- The simple elements are `0`, `1` and `2`. -/
theorem int_simples :
    simples {ofAdd (1 : ℤ)} (ofAdd 2) = {ofAdd 0, ofAdd 1, ofAdd 2} := by
  ext A
  obtain ⟨a, rfl⟩ := ofAdd.surjective A
  have h2 : (ofAdd a)⁻¹ * ofAdd (2 : ℤ) ∈ Submonoid.closure {ofAdd (1 : ℤ)} ↔ a ≤ 2 := by
    have := Graded.inv_mul_zpow_mem_closure_ofAdd_one_iff (m := 2) (k := a) (s := 1)
    simpa using this
  change (ofAdd a ∈ Submonoid.closure {ofAdd (1 : ℤ)} ∧
    (ofAdd a)⁻¹ * ofAdd (2 : ℤ) ∈ Submonoid.closure {ofAdd (1 : ℤ)}) ↔ _
  rw [h2, Graded.mem_closure_ofAdd_one_iff, toAdd_ofAdd]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ofAdd.injective.eq_iff]
  omega

/-- The infimum of `k` is the integral part of `k / 2`. -/
theorem int_inf (k : ℤ) : inf {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd k) = k / 2 := by
  have hΔ : ofAdd (2 : ℤ) ∈ Submonoid.closure {ofAdd (1 : ℤ)} :=
    Graded.mem_closure_ofAdd_one_iff.mpr (by simp)
  refine Graded.sSup_setOf_mem_eq hΔ ?_ ?_
  · rw [Graded.zpow_inv_mul_mem_closure_ofAdd_one_iff]
    omega
  · rw [Graded.zpow_inv_mul_mem_closure_ofAdd_one_iff]
    omega

/-- The supremum of `k` is `k / 2` rounded up. -/
theorem int_sup (k : ℤ) : sup {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd k) = (k + 1) / 2 := by
  have hΔ : ofAdd (2 : ℤ) ∈ Submonoid.closure {ofAdd (1 : ℤ)} :=
    Graded.mem_closure_ofAdd_one_iff.mpr (by simp)
  refine Graded.sInf_setOf_mem_eq hΔ ?_ ?_
  · rw [Graded.inv_mul_zpow_mem_closure_ofAdd_one_iff]
    omega
  · rw [Graded.inv_mul_zpow_mem_closure_ofAdd_one_iff]
    omega

/-- The length of a non-negative integer is the integer itself, and the length of a negative
integer is `0`. -/
theorem int_positiveLength (k : ℤ) : positiveLength {ofAdd (1 : ℤ)} (ofAdd k) = k.toNat := by
  by_cases hk : 0 ≤ k
  · have hx : ofAdd k ∈ Submonoid.closure {ofAdd (1 : ℤ)} :=
      Graded.mem_closure_ofAdd_one_iff.mpr hk
    exact Graded.sInf_length_eq (d := MonoidHom.id _) (fun s hs => by simpa using hs) hx
  · have hx : ofAdd k ∉ Submonoid.closure {ofAdd (1 : ℤ)} := fun h =>
      hk (Graded.mem_closure_ofAdd_one_iff.mp h)
    rw [positiveLength_eq_zero_of_notMem _ _ hx]
    omega

/-- The canonical length of `k` is `0` if `k` is even and `1` if `k` is odd. -/
theorem int_canonicalLength (k : ℤ) :
    canonicalLength {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd k) = (k % 2).toNat := by
  unfold canonicalLength
  rw [int_inf]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [h]
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], rfl, by simp, ?_⟩)
    apply toAdd.injective
    rw [List.prod_nil, mul_one, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul]
    omega
  · rw [h]
    have h1 : (1 : ℕ) ∈ {s : ℕ | ∃ l : List (Multiplicative ℤ), l.length = s ∧
        (∀ A ∈ l, A ∈ simples {ofAdd (1 : ℤ)} (ofAdd 2)) ∧
        ofAdd k = ofAdd (2 : ℤ) ^ (k / 2) * l.prod} := by
      refine ⟨[ofAdd 1], rfl, ?_, ?_⟩
      · intro A hA
        rw [List.mem_singleton] at hA
        rw [hA, int_simples]
        simp
      · apply toAdd.injective
        rw [List.prod_singleton, toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd,
          smul_eq_mul]
        omega
    have h0 : (0 : ℕ) ∉ {s : ℕ | ∃ l : List (Multiplicative ℤ), l.length = s ∧
        (∀ A ∈ l, A ∈ simples {ofAdd (1 : ℤ)} (ofAdd 2)) ∧
        ofAdd k = ofAdd (2 : ℤ) ^ (k / 2) * l.prod} := by
      rintro ⟨l, hl, -, hk⟩
      rw [List.length_eq_zero_iff.mp hl, List.prod_nil, mul_one] at hk
      have := congrArg toAdd hk
      rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul] at this
      omega
    have hle := Nat.sInf_le h1
    have hmem := Nat.sInf_mem (Set.nonempty_of_mem h1)
    have hne : sInf {s : ℕ | ∃ l : List (Multiplicative ℤ), l.length = s ∧
        (∀ A ∈ l, A ∈ simples {ofAdd (1 : ℤ)} (ofAdd 2)) ∧
        ofAdd k = ofAdd (2 : ℤ) ^ (k / 2) * l.prod} ≠ 0 := fun h => h0 (h ▸ hmem)
    change _ = 1
    omega

/-- A pair of integers is left-weighted exactly when both members are `0`, `1` or `2` and the
first is `2` or the second is `0`: otherwise the first member can be enlarged by `1`. -/
theorem int_isLeftWeighted_iff (a b : ℤ) :
    IsLeftWeighted {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd a) (ofAdd b) ↔
      (0 ≤ a ∧ a ≤ 2) ∧ (0 ≤ b ∧ b ≤ 2) ∧ (a = 2 ∨ b = 0) := by
  have hs : ∀ c : ℤ, ofAdd c ∈ simples {ofAdd (1 : ℤ)} (ofAdd 2) ↔ 0 ≤ c ∧ c ≤ 2 := by
    intro c
    rw [int_simples]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ofAdd.injective.eq_iff]
    omega
  constructor
  · rintro ⟨ha, hb, h⟩
    rw [hs] at ha hb
    refine ⟨ha, hb, ?_⟩
    by_contra hne
    have h1 := h (ofAdd (a + 1)) ((hs _).2 (by omega))
      ((int_mem_closure_iff _).2 (by simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]; omega))
    have h2 := (int_mem_closure_iff _).1 h1
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at h2
    omega
  · rintro ⟨ha, hb, h⟩
    refine ⟨(hs a).2 ha, (hs b).2 hb, fun A' hA' hdiv => ?_⟩
    obtain ⟨c, rfl⟩ := ofAdd.surjective A'
    rw [hs] at hA'
    rw [int_mem_closure_iff] at hdiv ⊢
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at hdiv ⊢
    omega

/-- The pair `(2, 1)` is left-weighted: every simple element divides `2`. -/
theorem int_isLeftWeighted_two_one :
    IsLeftWeighted {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd 2) (ofAdd 1) :=
  (int_isLeftWeighted_iff 2 1).2 (by norm_num)

/-- The pair `(1, 1)` is not left-weighted, since `2` divides `1 + 1` and does not divide
`1`. -/
theorem int_not_isLeftWeighted_one_one :
    ¬ IsLeftWeighted {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd 1) (ofAdd 1) := fun h => by
  have := (int_isLeftWeighted_iff 1 1).1 h
  omega

/-- The pair `(1, 2)` is not left-weighted either. -/
theorem int_not_isLeftWeighted_one_two :
    ¬ IsLeftWeighted {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd 1) (ofAdd 2) := fun h => by
  have := (int_isLeftWeighted_iff 1 2).1 h
  omega

/-- The pair `(2, 3)` is not left-weighted: its second member is not a simple element. -/
theorem int_not_isLeftWeighted_two_three :
    ¬ IsLeftWeighted {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd 2) (ofAdd 3) := fun h => by
  have := (int_isLeftWeighted_iff 2 3).1 h
  omega

/-- With the two atoms `2` and `3` and `Δ = 6`, no simple element is longer than `4 = 2 + 2`:
the simple elements are `0`, `2`, `3`, `4` and `6 = 3 + 3`, of lengths `0`, `1`, `1`, `2`
and `2`. -/
theorem int_two_three_positiveLength_le_four (A' : Multiplicative ℤ)
    (hA' : A' ∈ simples {ofAdd (2 : ℤ), ofAdd (3 : ℤ)} (ofAdd 6)) :
    positiveLength {ofAdd (2 : ℤ), ofAdd (3 : ℤ)} A' ≤
      positiveLength {ofAdd (2 : ℤ), ofAdd (3 : ℤ)} (ofAdd 4) := by
  have hcl : ∀ x ∈ Submonoid.closure {ofAdd (2 : ℤ), ofAdd (3 : ℤ)},
      toAdd x = 0 ∨ 2 ≤ toAdd x := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem s hs =>
      rcases hs with rfl | rfl
      · simp
      · simp
    | one => simp
    | mul x y _ _ ihx ihy =>
      rw [toAdd_mul]
      omega
  have hlen4 : 2 ≤ positiveLength {ofAdd (2 : ℤ), ofAdd (3 : ℤ)} (ofAdd 4) := by
    unfold positiveLength
    apply le_csInf
    · exact ⟨2, [ofAdd 2, ofAdd 2], rfl, by simp, rfl⟩
    · rintro k ⟨l, rfl, hl, hprod⟩
      match l, hl, hprod with
      | [], _, hprod => exact absurd (congrArg toAdd hprod) (by simp)
      | [y], hl, hprod =>
        have hy := hl y (by simp)
        rw [List.prod_singleton] at hprod
        rw [hprod] at hy
        rcases hy with hy | hy
        · exact absurd (congrArg toAdd hy) (by simp)
        · exact absurd (congrArg toAdd hy) (by simp)
      | _ :: _ :: _, _, _ => simp
  obtain ⟨a, rfl⟩ := ofAdd.surjective A'
  have ha := hcl _ hA'.1
  have ha' := hcl _ hA'.2
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at ha ha'
  refine le_trans ?_ hlen4
  unfold positiveLength
  have hcases : a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact le_trans (b := 0) (Nat.sInf_le ⟨[], rfl, by simp, rfl⟩) (by norm_num)
  · exact le_trans (b := 1) (Nat.sInf_le ⟨[ofAdd 2], rfl, by simp, rfl⟩) (by norm_num)
  · exact le_trans (b := 1) (Nat.sInf_le ⟨[ofAdd 3], rfl, by simp, rfl⟩) (by norm_num)
  · exact Nat.sInf_le ⟨[ofAdd 2, ofAdd 2], rfl, by simp, rfl⟩
  · exact Nat.sInf_le ⟨[ofAdd 3, ofAdd 3], rfl, by simp, rfl⟩

/-- With the two atoms `2` and `3` and `Δ = 6`, the pair `(4, 2)` is not left-weighted: `6`
divides `4 + 2` and does not divide `4`. By `int_two_three_positiveLength_le_four` no simple
element is longer than `4`, so the condition is one of divisibility and not of length. -/
theorem int_two_three_not_isLeftWeighted_four_two :
    ¬ IsLeftWeighted {ofAdd (2 : ℤ), ofAdd (3 : ℤ)} (ofAdd 6) (ofAdd 4) (ofAdd 2) := by
  intro h
  have h6 : ofAdd (6 : ℤ) ∈ simples {ofAdd (2 : ℤ), ofAdd (3 : ℤ)} (ofAdd 6) := by
    refine ⟨?_, by rw [inv_mul_cancel]; exact Submonoid.one_mem _⟩
    have e : ofAdd (6 : ℤ) = ofAdd 3 * ofAdd 3 := rfl
    rw [e]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  have h1 := h.2.2 _ h6 (by
    have e : (ofAdd (6 : ℤ))⁻¹ * (ofAdd 4 * ofAdd 2) = 1 := rfl
    rw [e]
    exact Submonoid.one_mem _)
  have hle : Submonoid.closure {ofAdd (2 : ℤ), ofAdd (3 : ℤ)} ≤
      Submonoid.closure {ofAdd (1 : ℤ)} := by
    rw [Submonoid.closure_le]
    rintro x (rfl | rfl)
    · exact (int_mem_closure_iff _).2 (by simp)
    · exact (int_mem_closure_iff _).2 (by simp)
  have h2 := (int_mem_closure_iff _).1 (hle h1)
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at h2
  omega

/-- Every integer `k` has exactly one left-canonical form: the exponent is the integral part of
`k / 2`, and there is one factor `1` if `k` is odd and none if `k` is even. -/
theorem int_isLeftCanonicalForm_iff (k u : ℤ) (l : List (Multiplicative ℤ)) :
    IsLeftCanonicalForm {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd k) u l ↔
      u = k / 2 ∧ l = List.replicate (k % 2).toNat (ofAdd 1) := by
  constructor
  · rintro ⟨hl, hchain, hW⟩
    have hall : ∀ A ∈ l, A = ofAdd (1 : ℤ) := by
      intro A hA
      obtain ⟨hs, h1, h2⟩ := hl A hA
      rw [int_simples] at hs
      rcases hs with rfl | rfl | rfl
      · exact absurd rfl h1
      · rfl
      · exact absurd rfl h2
    have hlen : l = [] ∨ l = [ofAdd (1 : ℤ)] := by
      match l, hall, hchain with
      | [], _, _ => exact Or.inl rfl
      | [a], hall, _ => exact Or.inr (by rw [hall a (by simp)])
      | a :: b :: l', hall, hchain =>
        have ha := hall a (by simp)
        have hb := hall b (by simp)
        rw [ha, hb] at hchain
        exact absurd (List.isChain_cons_cons.mp hchain).1 int_not_isLeftWeighted_one_one
    have hk := congrArg toAdd hW
    rcases hlen with rfl | rfl
    · rw [List.prod_nil, mul_one, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul] at hk
      have h0 : k % 2 = 0 := by omega
      rw [h0]
      exact ⟨by omega, rfl⟩
    · rw [List.prod_singleton, toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd,
        smul_eq_mul] at hk
      have h1 : k % 2 = 1 := by omega
      rw [h1]
      exact ⟨by omega, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · rw [h]
      refine ⟨by simp, by simp, ?_⟩
      apply toAdd.injective
      simp only [Int.toNat_zero, List.replicate_zero, List.prod_nil, mul_one, toAdd_zpow,
        toAdd_ofAdd, smul_eq_mul]
      omega
    · rw [h]
      refine ⟨?_, by simp, ?_⟩
      · intro A hA
        have hA' : A = ofAdd (1 : ℤ) := by simpa using hA
        rw [hA', int_simples]
        refine ⟨by simp, ?_, ?_⟩
        · exact fun h => by simpa using congrArg toAdd h
        · exact fun h => by simpa using congrArg toAdd h
      · apply toAdd.injective
        simp only [Int.toNat_one, List.replicate_one, List.prod_singleton, toAdd_mul, toAdd_zpow,
          toAdd_ofAdd, smul_eq_mul]
        omega

/-- The element `Δ = 2` is not its own left-canonical factor: the left-canonical form of `2`
is `Δ ^ 1` without factors. -/
theorem int_not_isLeftCanonicalForm_delta :
    ¬ IsLeftCanonicalForm {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd 2) 0 [ofAdd 2] := by
  rw [int_isLeftCanonicalForm_iff]
  rintro ⟨h, -⟩
  omega

/-- Two factors `1` are not a left-canonical form of `2`. -/
theorem int_not_isLeftCanonicalForm_one_one :
    ¬ IsLeftCanonicalForm {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd 2) 0 [ofAdd 1, ofAdd 1] := by
  rw [int_isLeftCanonicalForm_iff]
  rintro ⟨h, -⟩
  omega

/-- The identity is not a left-canonical factor: the left-canonical form of `0` has no
factors. -/
theorem int_not_isLeftCanonicalForm_one :
    ¬ IsLeftCanonicalForm {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd 0) 0 [ofAdd 0] := by
  rw [int_isLeftCanonicalForm_iff]
  rintro ⟨-, h⟩
  simp at h

/-- With `Δ = 3`, the integer `2` is simple, so its canonical length is `1`, not its length `2`
as a sum of atoms. -/
theorem int_canonicalLength_delta_three :
    canonicalLength {ofAdd (1 : ℤ)} (ofAdd 3) (ofAdd 2) = 1 := by
  have hinf : inf {ofAdd (1 : ℤ)} (ofAdd 3) (ofAdd 2) = 0 := by
    have h := Graded.sSup_zpow_inv_mul_ofAdd 3 2 (by norm_num)
    rw [show (2 : ℤ) / 3 = 0 by norm_num] at h
    exact h
  unfold canonicalLength
  rw [hinf]
  have h1 : (1 : ℕ) ∈ {s : ℕ | ∃ l : List (Multiplicative ℤ), l.length = s ∧
      (∀ A ∈ l, A ∈ simples {ofAdd (1 : ℤ)} (ofAdd 3)) ∧
      ofAdd (2 : ℤ) = ofAdd (3 : ℤ) ^ (0 : ℤ) * l.prod} := by
    refine ⟨[ofAdd 2], rfl, ?_, by simp⟩
    intro A hA
    rw [List.mem_singleton] at hA
    rw [hA]
    exact (Graded.ofAdd_mem_and_inv_mul_mem_iff 2 3).mpr ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℕ) ∉ {s : ℕ | ∃ l : List (Multiplicative ℤ), l.length = s ∧
      (∀ A ∈ l, A ∈ simples {ofAdd (1 : ℤ)} (ofAdd 3)) ∧
      ofAdd (2 : ℤ) = ofAdd (3 : ℤ) ^ (0 : ℤ) * l.prod} := by
    rintro ⟨l, hl, -, hk⟩
    rw [List.length_eq_zero_iff.mp hl, List.prod_nil, mul_one, zpow_zero] at hk
    simpa using congrArg toAdd hk
  have hle := Nat.sInf_le h1
  have hmem := Nat.sInf_mem (Set.nonempty_of_mem h1)
  have hne : sInf {s : ℕ | ∃ l : List (Multiplicative ℤ), l.length = s ∧
      (∀ A ∈ l, A ∈ simples {ofAdd (1 : ℤ)} (ofAdd 3)) ∧
      ofAdd (2 : ℤ) = ofAdd (3 : ℤ) ^ (0 : ℤ) * l.prod} ≠ 0 := fun h => h0 (h ▸ hmem)
  omega

/-- In a commutative group the super summit set of an element is the element alone. -/
theorem int_superSummitSet (k : ℤ) :
    superSummitSet {ofAdd (1 : ℤ)} (ofAdd 2) (ofAdd k) = {ofAdd k} := by
  ext V
  constructor
  · rintro ⟨h, -, -⟩
    exact (isConj_iff_eq.mp h).symm
  · intro hV
    rw [Set.mem_singleton_iff.mp hV]
    refine ⟨IsConj.refl _, fun V' hV' => ?_, fun V' hV' => ?_⟩
    · rw [← isConj_iff_eq.mp hV']
    · rw [← isConj_iff_eq.mp hV']

/-- With the two atoms `1` and `2`, the length of `2` is `1`: the length counts the factors of
a shortest word. -/
theorem int_positiveLength_two_atoms :
    positiveLength {ofAdd (1 : ℤ), ofAdd (2 : ℤ)} (ofAdd (2 : ℤ)) = 1 := by
  have h1 : positiveLength {ofAdd (1 : ℤ), ofAdd (2 : ℤ)} (ofAdd (2 : ℤ)) ≤ 1 :=
    positiveLength_prod_le _ [ofAdd (2 : ℤ)] (by simp)
  have h0 : positiveLength {ofAdd (1 : ℤ), ofAdd (2 : ℤ)} (ofAdd (2 : ℤ)) ≠ 0 := by
    intro h
    have hx : ofAdd (2 : ℤ) ∈ Submonoid.closure {ofAdd (1 : ℤ), ofAdd (2 : ℤ)} :=
      Submonoid.subset_closure (by simp)
    have := (positiveLength_eq_zero_iff _ _ hx).mp h
    simpa using congrArg toAdd this
  omega

end Integers

/-! ### The infinite dihedral group with the rotation by `1` as its atom -/

section Dihedral

open DihedralGroup

/-- The infimum of the rotation by `j` is `j`. -/
theorem dihedral_inf (j : ℤ) :
    inf {r (1 : ZMod 0)} (r 1) (r (Int.cast j : ZMod 0)) = j :=
  Graded.sSup_r_one_zpow_inv_mul_r j

/-- The supremum of the rotation by `j` is `j`. -/
theorem dihedral_sup (j : ℤ) :
    sup {r (1 : ZMod 0)} (r 1) (r (Int.cast j : ZMod 0)) = j :=
  Graded.sInf_r_inv_mul_r_one_zpow j

/-- The rotation by `1` has infimum `1`. -/
theorem dihedral_inf_r_one : inf {r (1 : ZMod 0)} (r 1) (r (1 : ZMod 0)) = 1 := by
  have h := dihedral_inf 1
  rwa [Int.cast_one] at h

/-- The rotation by `-1` has infimum `-1`. -/
theorem dihedral_inf_r_neg_one : inf {r (1 : ZMod 0)} (r 1) (r (-1 : ZMod 0)) = -1 := by
  have h := dihedral_inf (-1)
  rwa [Int.cast_neg, Int.cast_one] at h

/-- The rotation by `1` has supremum `1`. -/
theorem dihedral_sup_r_one : sup {r (1 : ZMod 0)} (r 1) (r (1 : ZMod 0)) = 1 := by
  have h := dihedral_sup 1
  rwa [Int.cast_one] at h

/-- The rotation by `-1` has supremum `-1`. -/
theorem dihedral_sup_r_neg_one : sup {r (1 : ZMod 0)} (r 1) (r (-1 : ZMod 0)) = -1 := by
  have h := dihedral_sup (-1)
  rwa [Int.cast_neg, Int.cast_one] at h

/-- The conjugates of the rotation by `1` are the rotations by `1` and by `-1`. -/
theorem dihedral_isConj_r_one_iff (V : DihedralGroup 0) :
    IsConj (r (1 : ZMod 0)) V ↔ V = r 1 ∨ V = r (-1) := by
  have h := Graded.isConj_r_iff 1 V
  rwa [Int.cast_neg, Int.cast_one] at h

/-- The infimum and the supremum cannot always be optimised at once: of the two conjugates of
the rotation by `1`, one has the greater infimum and the other the smaller supremum, so the
super summit set is empty. -/
theorem dihedral_superSummitSet_eq_empty :
    superSummitSet {r (1 : ZMod 0)} (r 1) (r (1 : ZMod 0)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun V hV => ?_
  obtain ⟨hconj, hinf, hsup⟩ := hV
  have hc : IsConj (r (1 : ZMod 0)) (r (-1 : ZMod 0)) :=
    (dihedral_isConj_r_one_iff _).mpr (Or.inr rfl)
  rcases (dihedral_isConj_r_one_iff V).mp hconj with rfl | rfl
  · have h := hsup _ hc
    rw [dihedral_sup_r_one, dihedral_sup_r_neg_one] at h
    omega
  · have h := hinf _ (IsConj.refl _)
    rw [dihedral_inf_r_one, dihedral_inf_r_neg_one] at h
    omega

end Dihedral

/-! ### Left divisors and right divisors in the braid group on three strands -/

section LeftRight

open Braid Braid.BraidGroup

/-- The generator `σ 0` is a left divisor of `σ 0 * σ 1`. -/
theorem σ_zero_mem_simples_σ_zero_mul_σ_one :
    (σ 0 : BraidGroup 3) ∈ simples (Set.range σ) (σ 0 * σ 1) :=
  ⟨Submonoid.subset_closure ⟨0, rfl⟩, by
    rw [inv_mul_cancel_left]
    exact Submonoid.subset_closure ⟨1, rfl⟩⟩

/-- The generator `σ 1` is a right divisor of `σ 0 * σ 1`, but not a left divisor: the simple
elements are the left divisors. -/
theorem σ_one_notMem_simples_σ_zero_mul_σ_one :
    (σ 1 : BraidGroup 3) ∉ simples (Set.range σ) (σ 0 * σ 1) := by
  rintro ⟨-, h⟩
  have hd : ∀ s ∈ Set.range (σ : Fin (3 - 1) → BraidGroup 3),
      exponentSum 3 s = ofAdd 1 := by
    rintro _ ⟨i, rfl⟩
    exact exponentSum_σ i
  have h1 : toAdd (exponentSum 3 ((σ 1 : BraidGroup 3)⁻¹ * (σ 0 * σ 1))) = 1 := by
    rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, toAdd_exponentSum_mul,
      toAdd_exponentSum_σ, toAdd_exponentSum_σ]
    norm_num
  obtain ⟨i, hi⟩ := Graded.mem_of_toAdd_map_eq_one hd h h1
  have hi' : (σ 1 : BraidGroup 3) * σ i = σ 0 * σ 1 := by
    rw [hi, mul_inv_cancel_left]
  fin_cases i
  · exact σ_zero_mul_σ_one_ne (n := 3) le_rfl hi'.symm
  · have h01 : (σ 1 : BraidGroup 3) = σ 0 := mul_right_cancel hi'
    exact absurd (σ_injective 3 h01) (by decide)

end LeftRight
/-! ### The braid groups with the Artin generators and the half twist -/

section Classical

open Braid Braid.BraidGroup

/-- The simple elements are the positive braids `A` with `Δ_n = A * B` for a positive braid
`B`: the left divisors of `Δ_n`. -/
theorem classical_mem_simples_iff (n : ℕ) (A : BraidGroup n) :
    A ∈ simples (Set.range σ) (garside n) ↔
      A ∈ positiveSubmonoid n ∧ ∃ B ∈ positiveSubmonoid n, garside n = A * B :=
  mem_simples_iff_exists_mul _ _ _

/-- The left divisors of `Δ_n` are its right divisors. -/
theorem classical_mem_simples_iff_mul_inv_mem (n : ℕ) (hn : 2 ≤ n) (A : BraidGroup n) :
    A ∈ simples (Set.range σ) (garside n) ↔
      A ∈ positiveSubmonoid n ∧ garside n * A⁻¹ ∈ positiveSubmonoid n :=
  (summitHyp n hn).mem_simples_iff_mul_inv_mem

/-- The identity is simple. -/
theorem classical_one_mem_simples (n : ℕ) :
    (1 : BraidGroup n) ∈ simples (Set.range σ) (garside n) :=
  Braid.one_mem_simples n

/-- The half twist is simple. -/
theorem classical_garside_mem_simples (n : ℕ) :
    garside n ∈ simples (Set.range σ) (garside n) :=
  Braid.garside_mem_simples n

/-- The Artin generators are simple. -/
theorem classical_σ_mem_simples (n : ℕ) (i : Fin (n - 1)) :
    σ i ∈ simples (Set.range σ) (garside n) :=
  Braid.σ_mem_simples i

/-- The square of a generator is not simple: two strands cross twice. -/
theorem classical_σ_mul_σ_notMem_simples (n : ℕ) (i : Fin (n - 1)) :
    σ i * σ i ∉ simples (Set.range σ) (garside n) :=
  Braid.σ_mul_σ_notMem_simples i

/-- The product of two distinct generators is simple. -/
theorem classical_σ_mul_σ_mem_simples (n : ℕ) (i j : Fin (n - 1)) (hij : i ≠ j) :
    σ i * σ j ∈ simples (Set.range σ) (garside n) :=
  Braid.σ_mul_σ_mem_simples hij

/-- There are `n!` simple elements. -/
theorem classical_ncard_simples (n : ℕ) :
    (simples (Set.range (σ : Fin (n - 1) → BraidGroup n)) (garside n)).ncard = n.factorial :=
  Braid.ncard_simples n

/-- A simple element is determined by its permutation. -/
theorem classical_toPerm_injOn_simples (n : ℕ) :
    Set.InjOn (toPerm n) (simples (Set.range (σ : Fin (n - 1) → BraidGroup n)) (garside n)) :=
  Braid.toPerm_injOn_simples n

/-- Every permutation is the permutation of a simple element. -/
theorem classical_exists_mem_simples_toPerm_eq (n : ℕ) (v : Equiv.Perm (Fin n)) :
    ∃ A ∈ simples (Set.range (σ : Fin (n - 1) → BraidGroup n)) (garside n), toPerm n A = v :=
  Braid.exists_mem_simples_toPerm_eq v

/-- The permutation braids are the positive braids in which any two strands cross at most once:
the number of crossings, which is the exponent sum, equals the number of pairs of strands that
the permutation of the braid puts in the opposite order. -/
theorem classical_mem_simples_iff_exponentSum_eq_card (n : ℕ) (A : BraidGroup n) :
    A ∈ simples (Set.range σ) (garside n) ↔ A ∈ positiveSubmonoid n ∧
      toAdd (exponentSum n A) = ((Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ toPerm n A p.2 < toPerm n A p.1).card : ℤ) :=
  Braid.mem_simples_iff_invCount

/-- A generator has length `1`. -/
theorem classical_positiveLength_σ (n : ℕ) (i : Fin (n - 1)) :
    positiveLength (Set.range σ) (σ i : BraidGroup n) = 1 :=
  Braid.positiveLength_σ i

/-- The half twist has length `n (n - 1) / 2`. -/
theorem classical_positiveLength_garside (n : ℕ) :
    positiveLength (Set.range σ) (garside n) = n * (n - 1) / 2 :=
  Braid.positiveLength_garside n

/-- The length of a positive braid is its exponent sum. -/
theorem classical_natCast_positiveLength (n : ℕ) (x : BraidGroup n)
    (hx : x ∈ positiveSubmonoid n) :
    (positiveLength (Set.range σ) x : ℤ) = toAdd (exponentSum n x) :=
  Braid.natCast_positiveLength_of_mem hx

/-- The inverse of a generator is not positive; its length is the default value `0`. -/
theorem classical_positiveLength_σ_inv (n : ℕ) (i : Fin (n - 1)) :
    positiveLength (Set.range σ) (σ i : BraidGroup n)⁻¹ = 0 :=
  Braid.positiveLength_σ_inv i

/-- The infimum of a braid `W` on at least two strands is the greatest integer `r` such that
`W = Δ_n ^ r * Z` for a positive braid `Z`. -/
theorem classical_isGreatest_inf (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    IsGreatest {r : ℤ | ∃ Z ∈ positiveSubmonoid n, W = garside n ^ r * Z}
      (inf (Set.range σ) (garside n) W) :=
  (summitHyp n hn).isGreatest_inf W

/-- The supremum of a braid `W` on at least two strands is the least integer `s` such that
`Δ_n ^ s = W * Z` for a positive braid `Z`. -/
theorem classical_isLeast_sup (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    IsLeast {s : ℤ | ∃ Z ∈ positiveSubmonoid n, garside n ^ s = W * Z}
      (sup (Set.range σ) (garside n) W) :=
  (summitHyp n hn).isLeast_sup W

/-- The infimum is at most the supremum. -/
theorem classical_inf_le_sup (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    inf (Set.range σ) (garside n) W ≤ sup (Set.range σ) (garside n) W :=
  (summitHyp n hn).inf_le_sup W

/-- The braids of non-negative infimum are the positive braids. -/
theorem classical_inf_nonneg_iff (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    0 ≤ inf (Set.range σ) (garside n) W ↔ W ∈ positiveSubmonoid n :=
  (summitHyp n hn).inf_nonneg_iff W

/-- The supremum of a braid is the opposite of the infimum of its inverse. -/
theorem classical_sup_eq_neg_inf_inv (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    sup (Set.range σ) (garside n) W = -inf (Set.range σ) (garside n) W⁻¹ :=
  (summitHyp n hn).sup_eq_neg_inf_inv W

/-- The infimum of `Δ_n ^ k` is `k`. -/
theorem classical_inf_garside_zpow (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    inf (Set.range σ) (garside n) (garside n ^ k) = k :=
  Braid.inf_garside_zpow hn k

/-- The supremum of `Δ_n ^ k` is `k`. -/
theorem classical_sup_garside_zpow (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    sup (Set.range σ) (garside n) (garside n ^ k) = k :=
  Braid.sup_garside_zpow hn k

/-- After the greatest power of `Δ_n` has been split off from a braid, what remains is not of
the form `Z₁ * Δ_n * Z₂` with `Z₁` and `Z₂` positive. -/
theorem classical_zpow_inf_inv_mul_ne_mul_garside_mul (n : ℕ) (hn : 2 ≤ n) (W Z₁ Z₂ : BraidGroup n)
    (h₁ : Z₁ ∈ Submonoid.closure (Set.range (σ (n := n))))
    (h₂ : Z₂ ∈ Submonoid.closure (Set.range (σ (n := n)))) :
    (garside n ^ inf (Set.range σ) (garside n) W)⁻¹ * W ≠ Z₁ * garside n * Z₂ :=
  (Braid.summitHyp n hn).zpow_inf_inv_mul_ne_mul_delta_mul W h₁ h₂

/-- The infimum is an invariant of the braid: two words that represent the same braid have the
same infimum. -/
theorem classical_inf_mk_eq_of_mk_eq (n : ℕ) (w w' : FreeGroup (Fin (n - 1)))
    (h : BraidGroup.mk n w = BraidGroup.mk n w') :
    inf (Set.range σ) (garside n) (BraidGroup.mk n w) =
      inf (Set.range σ) (garside n) (BraidGroup.mk n w') :=
  congrArg _ h

/-- Multiplication by `Δ_n ^ k` raises the infimum by `k`. -/
theorem classical_inf_garside_zpow_mul (n : ℕ) (hn : 2 ≤ n) (k : ℤ) (W : BraidGroup n) :
    inf (Set.range σ) (garside n) (garside n ^ k * W) = k + inf (Set.range σ) (garside n) W :=
  Braid.inf_garside_zpow_mul hn k W

/-- On at least three strands a generator has infimum `0`. -/
theorem classical_inf_σ (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    inf (Set.range σ) (garside n) (σ i) = 0 :=
  Braid.inf_σ hn i

/-- A generator has supremum `1`. -/
theorem classical_sup_σ (n : ℕ) (hn : 2 ≤ n) (i : Fin (n - 1)) :
    sup (Set.range σ) (garside n) (σ i) = 1 :=
  Braid.sup_σ hn i

/-- The inverse of a generator has infimum `-1`. -/
theorem classical_inf_σ_inv (n : ℕ) (hn : 2 ≤ n) (i : Fin (n - 1)) :
    inf (Set.range σ) (garside n) (σ i)⁻¹ = -1 :=
  Braid.inf_σ_inv hn i

/-- On at least three strands the inverse of a generator has supremum `0`. -/
theorem classical_sup_σ_inv (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    sup (Set.range σ) (garside n) (σ i)⁻¹ = 0 :=
  Braid.sup_σ_inv hn i

/-- On at least three strands the square of a generator has infimum `0`. -/
theorem classical_inf_σ_mul_σ (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    inf (Set.range σ) (garside n) (σ i * σ i) = 0 :=
  Braid.inf_σ_mul_σ hn i

/-- The square of a generator has supremum `2`. -/
theorem classical_sup_σ_mul_σ (n : ℕ) (hn : 2 ≤ n) (i : Fin (n - 1)) :
    sup (Set.range σ) (garside n) (σ i * σ i) = 2 :=
  Braid.sup_σ_mul_σ hn i

/-- On two strands the half twist is the generator, whose infimum is therefore `1`. -/
theorem classical_two_inf_σ : inf (Set.range σ) (garside 2) (σ 0 : BraidGroup 2) = 1 := by
  have h2 : garside 2 = (σ 0 : BraidGroup 2) := by
    unfold garside descendingRun
    simp [List.finRange_succ]
  have h := Braid.inf_garside_zpow (n := 2) le_rfl 1
  rwa [zpow_one, h2] at h

/-- On at most one strand every integer `r` satisfies the condition of the infimum, which
takes its default value `0`. -/
theorem classical_inf_of_le_one (n : ℕ) (hn : n ≤ 1) (W : BraidGroup n) :
    inf (Set.range σ) (garside n) W = 0 := by
  have hsub := subsingleton_of_le_one hn
  apply Int.csSup_of_not_bddAbove
  rintro ⟨b, hb⟩
  have hm : b + 1 ∈ {r : ℤ | (garside n ^ r)⁻¹ * W ∈
      Submonoid.closure (Set.range (σ : Fin (n - 1) → BraidGroup n))} := by
    change (garside n ^ (b + 1))⁻¹ * W ∈
      Submonoid.closure (Set.range (σ : Fin (n - 1) → BraidGroup n))
    rw [Subsingleton.elim ((garside n ^ (b + 1))⁻¹ * W) 1]
    exact one_mem _
  have := hb hm
  omega

/-- A power of the half twist has canonical length `0`. -/
theorem classical_canonicalLength_garside_zpow (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    canonicalLength (Set.range σ) (garside n) (garside n ^ k) = 0 :=
  Braid.canonicalLength_garside_zpow hn k

/-- On at least three strands a generator has canonical length `1`. -/
theorem classical_canonicalLength_σ (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    canonicalLength (Set.range σ) (garside n) (σ i) = 1 :=
  Braid.canonicalLength_σ hn i

/-- On at least three strands the square of a generator has canonical length `2`. -/
theorem classical_canonicalLength_σ_mul_σ (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    canonicalLength (Set.range σ) (garside n) (σ i * σ i) = 2 :=
  Braid.canonicalLength_σ_mul_σ hn i

/-- The supremum is the infimum plus the canonical length. -/
theorem classical_sup_eq_inf_add_canonicalLength (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    sup (Set.range σ) (garside n) W =
      inf (Set.range σ) (garside n) W + canonicalLength (Set.range σ) (garside n) W := by
  have h := (summitHyp n hn).canonicalLength_eq_sup_sub_inf W
  linarith

/-- The canonical length of a braid is attained, so it is not a default value: the braid is
the product of the power of `Δ_n` given by its infimum and exactly that many permutation
braids. -/
theorem classical_exists_list_length_eq_canonicalLength (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃ l : List (BraidGroup n), l.length = canonicalLength (Set.range σ) (garside n) W ∧
      (∀ A ∈ l, A ∈ simples (Set.range σ) (garside n)) ∧
      W = garside n ^ inf (Set.range σ) (garside n) W * l.prod := by
  have h := Braid.summitHyp n hn
  refine (h.exists_simples_iff W _).2 ?_
  have := h.canonicalLength_eq W
  omega

/-- The super summit set of a power of the half twist is that power alone. -/
theorem classical_superSummitSet_garside_zpow (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    superSummitSet (Set.range σ) (garside n) (garside n ^ k) = {garside n ^ k} :=
  Braid.superSummitSet_garside_zpow hn k

/-- On at least three strands the super summit set of a generator is the set of all
generators. -/
theorem classical_superSummitSet_σ (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    superSummitSet (Set.range σ) (garside n) (σ i) =
      Set.range (σ : Fin (n - 1) → BraidGroup n) := by
  rw [(summitHyp n (by omega)).superSummitSet_gen
    (le_trans (by norm_num) (three_le_toAdd_exponentSum_garside hn)) ⟨i, rfl⟩]
  ext V
  constructor
  · exact fun h => h.1
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j, rfl⟩, isConj_σ i j⟩

/-- On three strands the conjugate `σ 1 * σ 0 * (σ 1)⁻¹` of `σ 0` is not in the super summit
set of `σ 0`. -/
theorem classical_three_notMem_superSummitSet :
    (σ 1 : BraidGroup 3) * σ 0 * (σ 1)⁻¹ ∉ superSummitSet (Set.range σ) (garside 3) (σ 0) := by
  rw [classical_superSummitSet_σ 3 le_rfl]
  rintro ⟨j, hj⟩
  have hj' : (σ j : BraidGroup 3) * σ 1 = σ 1 * σ 0 := by
    rw [hj, inv_mul_cancel_right]
  fin_cases j
  · exact σ_zero_mul_σ_one_ne (n := 3) le_rfl hj'
  · have h01 : (σ 1 : BraidGroup 3) = σ 0 := mul_left_cancel hj'
    exact absurd (σ_injective 3 h01) (by decide)

/-- Every super summit set is not empty. -/
theorem classical_superSummitSet_nonempty (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    (superSummitSet (Set.range σ) (garside n) W).Nonempty :=
  (summitHyp n hn).superSummitSet_nonempty W

/-- Every super summit set is finite. -/
theorem classical_superSummitSet_finite (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    (superSummitSet (Set.range σ) (garside n) W).Finite :=
  (summitHyp n hn).superSummitSet_finite W

/-- A generator followed by itself is left-weighted. -/
theorem classical_isLeftWeighted_σ_σ (n : ℕ) (i : Fin (n - 1)) :
    IsLeftWeighted (Set.range σ) (garside n) (σ i) (σ i) :=
  Braid.isLeftWeighted_σ_σ i

/-- A generator followed by another one is not left-weighted, since their product is simple. -/
theorem classical_not_isLeftWeighted_σ_σ (n : ℕ) (i j : Fin (n - 1)) (hij : i ≠ j) :
    ¬ IsLeftWeighted (Set.range σ) (garside n) (σ i) (σ j) :=
  Braid.not_isLeftWeighted_σ_σ hij

/-- The form of Birman, Ko and Lee: a pair of permutation braids is left-weighted exactly when
no decomposition of its product into two permutation braids has a longer first factor. -/
theorem classical_isLeftWeighted_iff_positiveLength (n : ℕ) (hn : 2 ≤ n) (A B : BraidGroup n)
    (hA : A ∈ simples (Set.range σ) (garside n)) (hB : B ∈ simples (Set.range σ) (garside n)) :
    IsLeftWeighted (Set.range σ) (garside n) A B ↔
      ∀ A' B' : BraidGroup n, A' ∈ simples (Set.range σ) (garside n) →
        B' ∈ simples (Set.range σ) (garside n) → A' * B' = A * B →
          positiveLength (Set.range σ) A' ≤ positiveLength (Set.range σ) A :=
  (Braid.summitHyp n hn).isLeftWeighted_iff_forall_positiveLength_le hA hB

/-- The criterion of ElRifai and Morton: a pair of permutation braids is left-weighted as soon
as every left descent of the permutation of the second is a right descent of the permutation of
the first. -/
theorem classical_isLeftWeighted_of_perm (m : ℕ) (A B : BraidGroup (m + 1))
    (hA : A ∈ simples (Set.range σ) (garside (m + 1)))
    (hB : B ∈ simples (Set.range σ) (garside (m + 1)))
    (hperm : ∀ j : Fin m, (toPerm (m + 1) B)⁻¹ j.succ < (toPerm (m + 1) B)⁻¹ j.castSucc →
      toPerm (m + 1) A j.succ < toPerm (m + 1) A j.castSucc) :
    IsLeftWeighted (Set.range σ) (garside (m + 1)) A B :=
  Braid.isLeftWeighted_of_perm m hA hB hperm

/-- The least supremum in a conjugacy class is the opposite of the greatest infimum in the
class of the inverse (ElRifai and Morton). -/
theorem classical_sup_eq_neg_inf_of_mem_superSummitSet (n : ℕ) (hn : 2 ≤ n)
    (W V V' : BraidGroup n) (hV : V ∈ superSummitSet (Set.range σ) (garside n) W)
    (hV' : V' ∈ superSummitSet (Set.range σ) (garside n) W⁻¹) :
    sup (Set.range σ) (garside n) V = -inf (Set.range σ) (garside n) V' :=
  (Braid.summitHyp n hn).sup_eq_neg_inf_of_mem_superSummitSet hV hV'

/-- The left-canonical form of `Δ_n ^ k` has no factors. -/
theorem classical_isLeftCanonicalForm_garside_zpow (n : ℕ) (k : ℤ) :
    IsLeftCanonicalForm (Set.range σ) (garside n) (garside n ^ k) k [] :=
  Braid.isLeftCanonicalForm_garside_zpow n k

/-- On at least three strands a generator is its own left-canonical form. -/
theorem classical_isLeftCanonicalForm_σ (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    IsLeftCanonicalForm (Set.range σ) (garside n) (σ i) 0 [σ i] :=
  Braid.isLeftCanonicalForm_σ hn i

/-- On at least three strands the square of a generator has the left-canonical form with the
two factors `σ i`, `σ i`. -/
theorem classical_isLeftCanonicalForm_σ_mul_σ (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    IsLeftCanonicalForm (Set.range σ) (garside n) (σ i * σ i) 0 [σ i, σ i] :=
  Braid.isLeftCanonicalForm_σ_mul_σ hn i

/-- Two distinct generators are not the left-canonical form of their product. -/
theorem classical_not_isLeftCanonicalForm_σ_σ (n : ℕ) (i j : Fin (n - 1)) (hij : i ≠ j) :
    ¬ IsLeftCanonicalForm (Set.range σ) (garside n) (σ i * σ j) 0 [σ i, σ j] := by
  rw [isLeftCanonicalForm_pair_iff]
  rintro ⟨-, -, h, -⟩
  exact Braid.not_isLeftWeighted_σ_σ hij h

/-- The power of `Δ_n` stands on the left of the factors: on at least three strands the braid
`σ i * Δ_n`, which is `Δ_n * σ (n - 2 - i)`, has the left-canonical form with the exponent `1`
and the one factor `σ (n - 2 - i)`. -/
theorem classical_isLeftCanonicalForm_σ_mul_garside (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    IsLeftCanonicalForm (Set.range σ) (garside n) (σ i * garside n) 1 [σ i.rev] := by
  have h := classical_isLeftCanonicalForm_σ n hn i.rev
  rw [isLeftCanonicalForm_singleton_iff] at h ⊢
  exact ⟨h.1, by rw [zpow_one, Braid.σ_mul_garside]⟩

/-- On three strands `σ 1 * Δ_3 = Δ_3 * σ 0` has the left-canonical form with the exponent `1`
and the factor `σ 0`, and the factor is not `σ 1`: the power of `Δ_3` is not read on the
right. -/
theorem classical_three_isLeftCanonicalForm_σ_one_mul_garside :
    IsLeftCanonicalForm (Set.range σ) (garside 3) ((σ 1 : BraidGroup 3) * garside 3) 1 [σ 0] ∧
      ¬ IsLeftCanonicalForm (Set.range σ) (garside 3) ((σ 1 : BraidGroup 3) * garside 3) 1
        [σ 1] := by
  refine ⟨classical_isLeftCanonicalForm_σ_mul_garside 3 le_rfl 1, ?_⟩
  rw [isLeftCanonicalForm_singleton_iff]
  rintro ⟨-, h⟩
  rw [zpow_one, Braid.σ_mul_garside] at h
  exact absurd (σ_injective 3 (mul_left_cancel h)) (by decide)

/-- Every braid on at least two strands has exactly one left-canonical form. -/
theorem classical_existsUnique_isLeftCanonicalForm (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃! p : ℤ × List (BraidGroup n),
      IsLeftCanonicalForm (Set.range σ) (garside n) W p.1 p.2 :=
  (summitHyp n hn).existsUnique_isLeftCanonicalForm W

/-- The left-canonical form shows the infimum, the supremum and the canonical length. -/
theorem classical_inf_sup_of_isLeftCanonicalForm (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n)
    (u : ℤ) (l : List (BraidGroup n))
    (h : IsLeftCanonicalForm (Set.range σ) (garside n) W u l) :
    inf (Set.range σ) (garside n) W = u ∧ sup (Set.range σ) (garside n) W = u + l.length ∧
      canonicalLength (Set.range σ) (garside n) W = l.length :=
  ⟨(summitHyp n hn).inf_eq_of_isLeftCanonicalForm h,
    (summitHyp n hn).sup_eq_of_isLeftCanonicalForm h,
    (summitHyp n hn).canonicalLength_eq_of_isLeftCanonicalForm h⟩

/-- On three strands there are six simple elements: `1`, the two generators, their two
products and the half twist. -/
theorem classical_three_simples :
    simples (Set.range σ) (garside 3) =
      {1, (σ 0 : BraidGroup 3), σ 1, σ 0 * σ 1, σ 1 * σ 0, garside 3} :=
  Braid.simples_three

/-- On three strands the conjugate `σ 1 * σ 0 * (σ 1)⁻¹` of a generator is not simple: it is
not a positive braid. -/
theorem classical_three_band_notMem_simples :
    band (2 : Fin 3) 0 ∉ simples (Set.range σ) (garside 3) :=
  Braid.band_two_zero_notMem_simples

/-- On three strands the product of the two generators has canonical length `1`. -/
theorem classical_three_canonicalLength_σ_zero_mul_σ_one :
    canonicalLength (Set.range σ) (garside 3) ((σ 0 : BraidGroup 3) * σ 1) = 1 :=
  Braid.canonicalLength_σ_zero_mul_σ_one

/-- The worked example of Birman and Brendle on four strands, with the generators numbered
from `0`: the positive braid `σ₀σ₂σ₁²σ₀σ₂²σ₁σ₂σ₁` has the left-canonical form with no power
of `Δ` and the four factors `σ₀σ₂σ₁σ₀`, `σ₁σ₀σ₂σ₁`, `σ₁`, `σ₁`. -/
theorem classical_four_isLeftCanonicalForm_example :
    IsLeftCanonicalForm (Set.range σ) (garside 4)
      ((σ 0 : BraidGroup 4) * σ 2 * σ 1 * σ 1 * σ 0 * σ 2 * σ 2 * σ 1 * σ 2 * σ 1) 0
      [σ 0 * σ 2 * σ 1 * σ 0, σ 1 * σ 0 * σ 2 * σ 1, σ 1, σ 1] :=
  Braid.isLeftCanonicalForm_four_example

/-- The worked example on four strands has infimum `0`, supremum `4` and canonical
length `4`. -/
theorem classical_four_inf_sup_canonicalLength_example :
    inf (Set.range σ) (garside 4)
        ((σ 0 : BraidGroup 4) * σ 2 * σ 1 * σ 1 * σ 0 * σ 2 * σ 2 * σ 1 * σ 2 * σ 1) = 0 ∧
      sup (Set.range σ) (garside 4)
        ((σ 0 : BraidGroup 4) * σ 2 * σ 1 * σ 1 * σ 0 * σ 2 * σ 2 * σ 1 * σ 2 * σ 1) = 4 ∧
      canonicalLength (Set.range σ) (garside 4)
        ((σ 0 : BraidGroup 4) * σ 2 * σ 1 * σ 1 * σ 0 * σ 2 * σ 2 * σ 1 * σ 2 * σ 1) = 4 :=
  ⟨Braid.inf_four_example, Braid.sup_four_example, Braid.canonicalLength_four_example⟩

/-- A left-canonical form is left greedy: each factor is a longest permutation braid among
the left divisors of the product of the factors from it onwards, and every such left divisor
is a left divisor of that factor. -/
theorem classical_positiveLength_le_of_isLeftCanonicalForm (n : ℕ) (hn : 2 ≤ n)
    (W : BraidGroup n) (u : ℤ) (l₁ l₂ : List (BraidGroup n)) (A B : BraidGroup n)
    (h : IsLeftCanonicalForm (Set.range σ) (garside n) W u (l₁ ++ A :: l₂))
    (hB : B ∈ simples (Set.range σ) (garside n))
    (hBA : B⁻¹ * (A :: l₂).prod ∈ positiveSubmonoid n) :
    B⁻¹ * A ∈ positiveSubmonoid n ∧
      positiveLength (Set.range σ) B ≤ positiveLength (Set.range σ) A :=
  (summitHyp n hn).positiveLength_le_of_isLeftCanonicalForm h hB hBA

/-- The braids `Δ_n ^ r * T` with `T` positive that represent `W` are those with `r` at most the
infimum: the representation is not unique, and the infimum is its greatest exponent. -/
theorem classical_exists_eq_zpow_mul_iff_le_inf (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) (r : ℤ) :
    (∃ T ∈ positiveSubmonoid n, W = garside n ^ r * T) ↔
      r ≤ inf (Set.range σ) (garside n) W := by
  rw [(summitHyp n hn).le_inf_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rwa [inv_mul_cancel_left]
  · intro h
    exact ⟨_, h, (mul_inv_cancel_left _ _).symm⟩

/-- The symmetry `τ(X) = Δ_n⁻¹ * X * Δ_n` preserves the infimum and the supremum. -/
theorem classical_inf_sup_garside_inv_mul_mul_garside (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    inf (Set.range σ) (garside n) ((garside n)⁻¹ * W * garside n) =
        inf (Set.range σ) (garside n) W ∧
      sup (Set.range σ) (garside n) ((garside n)⁻¹ * W * garside n) =
        sup (Set.range σ) (garside n) W := by
  have h1 := (summitHyp n hn).inf_conj_zpow W (-1)
  have h2 := (summitHyp n hn).sup_conj_zpow W (-1)
  rw [zpow_neg, zpow_one, inv_inv] at h1 h2
  exact ⟨h1, h2⟩

/-- The exponent sum bounds the infimum: `inf W * (n (n - 1) / 2) ≤ e(V)` for every conjugate
`V` of `W`, since the exponent sum of `Δ_n` is `n (n - 1) / 2` and that of a positive braid is
not negative. So the infimum is bounded on a conjugacy class. -/
theorem classical_inf_mul_le_exponentSum_of_isConj (n : ℕ) (hn : 2 ≤ n) (W V : BraidGroup n)
    (h : IsConj W V) :
    inf (Set.range σ) (garside n) V * ((n * (n - 1) / 2 : ℕ) : ℤ) ≤
      toAdd (exponentSum n W) := by
  obtain ⟨⟨Z, hZ, hVZ⟩, -⟩ := Braid.isGreatest_inf hn V
  have hWV : exponentSum n W = exponentSum n V := by
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    rw [← hc, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  have h1 : toAdd (exponentSum n V) =
      inf (Set.range σ) (garside n) V * ((n * (n - 1) / 2 : ℕ) : ℤ) +
        toAdd (exponentSum n Z) := by
    conv_lhs => rw [hVZ]
    rw [toAdd_exponentSum_mul, Braid.toAdd_exponentSum_garside_zpow,
      Braid.toAdd_exponentSum_garside]
  have h2 := Braid.toAdd_exponentSum_nonneg hZ
  rw [hWV, h1]
  linarith

/-- Only finitely many conjugates of a braid have a greater infimum: such a conjugate is a power
of `Δ_n`, with exponent in a bounded range, times a positive braid of smaller exponent sum. -/
theorem classical_finite_isConj_inf_lt (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    {V : BraidGroup n | IsConj W V ∧
      inf (Set.range σ) (garside n) W < inf (Set.range σ) (garside n) V}.Finite :=
  ((summitHyp n hn).finite_isConj_le_inf W _).subset fun _ hV =>
    ⟨hV.1, Int.add_one_le_iff.2 hV.2⟩

/-- A permutation braid other than `Δ_n` is shorter than `Δ_n`. -/
theorem classical_positiveLength_lt_of_mem_simples (n : ℕ) (A : BraidGroup n)
    (hA : A ∈ simples (Set.range σ) (garside n)) (hne : A ≠ garside n) :
    positiveLength (Set.range σ) A < n * (n - 1) / 2 := by
  obtain ⟨hA1, hA2⟩ := hA
  have hB : A⁻¹ * garside n ≠ 1 := fun h => hne (inv_mul_eq_one.1 h)
  have hB0 : positiveLength (Set.range σ) (A⁻¹ * garside n) ≠ 0 := fun h =>
    hB ((positiveLength_eq_zero_iff _ _ hA2).1 h)
  have h1 := Braid.natCast_positiveLength_of_mem hA1
  have h2 := Braid.natCast_positiveLength_of_mem hA2
  have h3 : toAdd (exponentSum n A) + toAdd (exponentSum n (A⁻¹ * garside n)) =
      ((n * (n - 1) / 2 : ℕ) : ℤ) := by
    rw [← toAdd_exponentSum_mul, mul_inv_cancel_left, Braid.toAdd_exponentSum_garside]
  rw [← h1, ← h2] at h3
  have h4 : positiveLength (Set.range σ) A + positiveLength (Set.range σ) (A⁻¹ * garside n) =
      n * (n - 1) / 2 := by exact_mod_cast h3
  omega

/-- The half twist on four strands has length `6`. -/
theorem classical_four_positiveLength_garside :
    positiveLength (Set.range σ) (garside 4) = 6 :=
  Braid.positiveLength_garside 4

/-- Each factor of a left-canonical form is a permutation braid other than `1` and `Δ_n`, so
its length is positive and less than the length `n (n - 1) / 2` of `Δ_n`. -/
theorem classical_positiveLength_lt_of_isLeftCanonicalForm (n : ℕ) (W : BraidGroup n) (u : ℤ)
    (l : List (BraidGroup n)) (h : IsLeftCanonicalForm (Set.range σ) (garside n) W u l)
    (A : BraidGroup n) (hA : A ∈ l) :
    0 < positiveLength (Set.range σ) A ∧ positiveLength (Set.range σ) A < n * (n - 1) / 2 := by
  obtain ⟨hs, h1, hΔ⟩ := h.1 A hA
  exact ⟨Nat.pos_of_ne_zero fun h0 => h1 ((positiveLength_eq_zero_iff _ _ hs.1).1 h0),
    classical_positiveLength_lt_of_mem_simples n A hs hΔ⟩

/-- A permutation braid whose permutation is that of `Δ_n` is `Δ_n`. -/
theorem classical_eq_garside_of_toPerm_eq (n : ℕ) (A : BraidGroup n)
    (hA : A ∈ simples (Set.range σ) (garside n)) (h : toPerm n A = toPerm n (garside n)) :
    A = garside n :=
  Braid.toPerm_injOn_simples n hA (Braid.garside_mem_simples n) h

/-- Two braids are conjugate exactly when their super summit sets are equal. -/
theorem classical_isConj_iff_superSummitSet_eq (n : ℕ) (hn : 2 ≤ n) (W W' : BraidGroup n) :
    IsConj W W' ↔ superSummitSet (Set.range σ) (garside n) W =
      superSummitSet (Set.range σ) (garside n) W' := by
  refine ⟨fun h => (superSummitSet_eq_of_isConj _ _ W W' h).symm, fun h => ?_⟩
  obtain ⟨V, hV⟩ := (summitHyp n hn).superSummitSet_nonempty W
  exact (isConj_of_mem_superSummitSet _ _ W V hV).trans
    (isConj_of_mem_superSummitSet _ _ W' V (h ▸ hV)).symm

/-- The super summit set in terms of left-canonical forms: a braid with left-canonical form
`Δ_n ^ u * (A₁ ⋯ Aₖ)` is in the super summit set of `W` exactly when it is conjugate to `W`,
and `u` is greatest and `u + k` is least among the left-canonical forms of the conjugates of
`W`. -/
theorem classical_mem_superSummitSet_iff_of_isLeftCanonicalForm (n : ℕ) (hn : 2 ≤ n)
    (W V : BraidGroup n) (u : ℤ) (l : List (BraidGroup n))
    (h : IsLeftCanonicalForm (Set.range σ) (garside n) V u l) :
    V ∈ superSummitSet (Set.range σ) (garside n) W ↔ IsConj W V ∧
      ∀ (V' : BraidGroup n) (u' : ℤ) (l' : List (BraidGroup n)), IsConj W V' →
        IsLeftCanonicalForm (Set.range σ) (garside n) V' u' l' →
          u' ≤ u ∧ u + l.length ≤ u' + l'.length := by
  have hi := (summitHyp n hn).inf_eq_of_isLeftCanonicalForm h
  have hs := (summitHyp n hn).sup_eq_of_isLeftCanonicalForm h
  constructor
  · rintro ⟨hc, h1, h2⟩
    refine ⟨hc, fun V' u' l' hV' h' => ?_⟩
    have h3 := h1 V' hV'
    have h4 := h2 V' hV'
    rw [hi, (summitHyp n hn).inf_eq_of_isLeftCanonicalForm h'] at h3
    rw [hs, (summitHyp n hn).sup_eq_of_isLeftCanonicalForm h'] at h4
    exact ⟨h3, h4⟩
  · rintro ⟨hc, h1⟩
    refine ⟨hc, fun V' hV' => ?_, fun V' hV' => ?_⟩
    · obtain ⟨⟨u', l'⟩, h', -⟩ := (summitHyp n hn).existsUnique_isLeftCanonicalForm V'
      rw [hi, (summitHyp n hn).inf_eq_of_isLeftCanonicalForm h']
      exact (h1 V' u' l' hV' h').1
    · obtain ⟨⟨u', l'⟩, h', -⟩ := (summitHyp n hn).existsUnique_isLeftCanonicalForm V'
      rw [hs, (summitHyp n hn).sup_eq_of_isLeftCanonicalForm h']
      exact (h1 V' u' l' hV' h').2

/-- The neighbouring factors of the left-canonical form of the worked example on four strands
are left-weighted pairs. -/
theorem classical_four_isLeftWeighted_example :
    IsLeftWeighted (Set.range σ) (garside 4) ((σ 0 : BraidGroup 4) * σ 2 * σ 1 * σ 0)
        (σ 1 * σ 0 * σ 2 * σ 1) ∧
      IsLeftWeighted (Set.range σ) (garside 4) ((σ 1 : BraidGroup 4) * σ 0 * σ 2 * σ 1) (σ 1) ∧
      IsLeftWeighted (Set.range σ) (garside 4) (σ 1 : BraidGroup 4) (σ 1) :=
  ⟨Braid.four_first_second_isLeftWeighted, Braid.four_second_σ_isLeftWeighted,
    Braid.isLeftWeighted_σ_σ _⟩

/-- In the first factorisation `(σ₀σ₂σ₁)(σ₁σ₀σ₂)(σ₂σ₁σ₂)(σ₁)` of the worked example the second
and third factors are not a left-weighted pair: their product is `(σ₁σ₀σ₂σ₁)(σ₂σ₁)`, with a
longer permutation braid in front. -/
theorem classical_four_not_isLeftWeighted_example :
    ¬ IsLeftWeighted (Set.range σ) (garside 4) ((σ 1 : BraidGroup 4) * σ 0 * σ 2)
      (σ 2 * σ 1 * σ 2) := by
  rintro ⟨-, -, h⟩
  have h1 : ((σ 1 : BraidGroup 4) * σ 0 * σ 2 * σ 1)⁻¹ * (σ 1 * σ 0 * σ 2 * (σ 2 * σ 1 * σ 2)) =
      σ 2 * σ 1 := by
    rw [← σ_braid (n := 4) (i := 1) (j := 2) (by decide)]
    group
  have h2 : ((σ 1 : BraidGroup 4) * σ 0 * σ 2 * σ 1)⁻¹ * (σ 1 * σ 0 * σ 2) = (σ 1)⁻¹ := by
    group
  have h3 := h _ Braid.four_second_mem_simples (by
    rw [h1]
    exact Submonoid.mul_mem _ (σ_mem_positiveSubmonoid _) (σ_mem_positiveSubmonoid _))
  rw [h2] at h3
  refine Braid.notMem_positiveSubmonoid_of_exponentSum_neg ?_ h3
  rw [map_inv, toAdd_inv, toAdd_exponentSum_σ]
  norm_num

/-- The first factorisation `(σ₀σ₂σ₁)(σ₁σ₀σ₂)(σ₂σ₁σ₂)(σ₁)` of the worked example on four
strands, cut where two strands would cross a second time, is a factorisation of the braid, but
it is not a left-canonical form. -/
theorem classical_four_not_isLeftCanonicalForm_example (l : List (BraidGroup 4))
    (hl : l = [σ 0 * σ 2 * σ 1, σ 1 * σ 0 * σ 2, σ 2 * σ 1 * σ 2, σ 1]) :
    l.prod = σ 0 * σ 2 * σ 1 * σ 1 * σ 0 * σ 2 * σ 2 * σ 1 * σ 2 * σ 1 ∧
      ∀ u : ℤ, ¬ IsLeftCanonicalForm (Set.range σ) (garside 4) l.prod u l := by
  subst hl
  refine ⟨by simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc], ?_⟩
  rintro u ⟨-, hc, -⟩
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
  exact classical_four_not_isLeftWeighted_example hc.2.1

end Classical

/-! ### The braid groups with the band generators and the element `δ` -/

section Dual

open Braid Braid.BraidGroup

/-- The simple elements are the products `A` of band generators with `δ_n = A * B` for a
product `B` of band generators. -/
theorem dual_mem_simples_iff (n : ℕ) (A : BraidGroup n) :
    A ∈ simples (bandGenerators n) (dualGarside n) ↔
      A ∈ bandSubmonoid n ∧ ∃ B ∈ bandSubmonoid n, dualGarside n = A * B :=
  mem_simples_iff_exists_mul _ _ _

/-- The left divisors of `δ_n` are its right divisors. -/
theorem dual_mem_simples_iff_mul_inv_mem (n : ℕ) (hn : 2 ≤ n) (A : BraidGroup n) :
    A ∈ simples (bandGenerators n) (dualGarside n) ↔
      A ∈ bandSubmonoid n ∧ dualGarside n * A⁻¹ ∈ bandSubmonoid n :=
  (dualSummitHyp n hn).mem_simples_iff_mul_inv_mem

/-- The band generators are simple. -/
theorem dual_band_mem_simples (n : ℕ) (hn : 2 ≤ n) (t s : Fin n) (hst : s < t) :
    band t s ∈ simples (bandGenerators n) (dualGarside n) :=
  (dualSummitHyp n hn).gen_mem_simples ⟨t, s, hst, rfl⟩

/-- The Artin generators are simple for the band generators and `δ_n`. -/
theorem dual_σ_mem_simples (n : ℕ) (hn : 2 ≤ n) (i : Fin (n - 1)) :
    σ i ∈ simples (bandGenerators n) (dualGarside n) :=
  (dualSummitHyp n hn).gen_mem_simples (σ_mem_bandGenerators i)

/-- The identity is simple. -/
theorem dual_one_mem_simples (n : ℕ) (hn : 2 ≤ n) :
    (1 : BraidGroup n) ∈ simples (bandGenerators n) (dualGarside n) :=
  (one_mem_simples_iff _ _).mpr (dualSummitHyp n hn).delta_mem

/-- The element `δ_n` is simple. -/
theorem dual_dualGarside_mem_simples (n : ℕ) (hn : 2 ≤ n) :
    dualGarside n ∈ simples (bandGenerators n) (dualGarside n) :=
  (delta_mem_simples_iff _ _).mpr (dualSummitHyp n hn).delta_mem

/-- The length of a product of band generators is its exponent sum. -/
theorem dual_natCast_positiveLength (n : ℕ) (hn : 2 ≤ n) (x : BraidGroup n)
    (hx : x ∈ bandSubmonoid n) :
    (positiveLength (bandGenerators n) x : ℤ) = toAdd (exponentSum n x) :=
  (dualSummitHyp n hn).natCast_positiveLength hx

/-- A band generator has length `1`. -/
theorem dual_positiveLength_band (n : ℕ) (hn : 2 ≤ n) (t s : Fin n) (hst : s < t) :
    positiveLength (bandGenerators n) (band t s) = 1 := by
  have h := (dualSummitHyp n hn).natCast_positiveLength
    (Submonoid.subset_closure (⟨t, s, hst, rfl⟩ : band t s ∈ bandGenerators n))
  rw [DualGarside.toAdd_exponentSum_band hst] at h
  exact_mod_cast h

/-- The element `δ_n` has length `n - 1`. -/
theorem dual_positiveLength_dualGarside (n : ℕ) (hn : 2 ≤ n) :
    positiveLength (bandGenerators n) (dualGarside n) = n - 1 := by
  have h := (dualSummitHyp n hn).natCast_positiveLength (dualSummitHyp n hn).delta_mem
  rw [DualGarside.toAdd_exponentSum_dualGarside] at h
  exact_mod_cast h

/-- The infimum of a braid `W` on at least two strands is the greatest integer `r` such that
`W = δ_n ^ r * Z` for a product `Z` of band generators. -/
theorem dual_isGreatest_inf (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    IsGreatest {r : ℤ | ∃ Z ∈ bandSubmonoid n, W = dualGarside n ^ r * Z}
      (inf (bandGenerators n) (dualGarside n) W) :=
  (dualSummitHyp n hn).isGreatest_inf W

/-- The supremum of a braid `W` on at least two strands is the least integer `s` such that
`δ_n ^ s = W * Z` for a product `Z` of band generators. -/
theorem dual_isLeast_sup (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    IsLeast {s : ℤ | ∃ Z ∈ bandSubmonoid n, dualGarside n ^ s = W * Z}
      (sup (bandGenerators n) (dualGarside n) W) :=
  (dualSummitHyp n hn).isLeast_sup W

/-- The infimum is at most the supremum. -/
theorem dual_inf_le_sup (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    inf (bandGenerators n) (dualGarside n) W ≤ sup (bandGenerators n) (dualGarside n) W :=
  (dualSummitHyp n hn).inf_le_sup W

/-- The braids of non-negative infimum are the products of band generators. -/
theorem dual_inf_nonneg_iff (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    0 ≤ inf (bandGenerators n) (dualGarside n) W ↔ W ∈ bandSubmonoid n :=
  (dualSummitHyp n hn).inf_nonneg_iff W

/-- The supremum of a braid is the opposite of the infimum of its inverse. -/
theorem dual_sup_eq_neg_inf_inv (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    sup (bandGenerators n) (dualGarside n) W = -inf (bandGenerators n) (dualGarside n) W⁻¹ :=
  (dualSummitHyp n hn).sup_eq_neg_inf_inv W

/-- The infimum of `δ_n ^ k` is `k`. -/
theorem dual_inf_dualGarside_zpow (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    inf (bandGenerators n) (dualGarside n) (dualGarside n ^ k) = k :=
  (dualSummitHyp n hn).inf_zpow k

/-- The supremum of `δ_n ^ k` is `k`. -/
theorem dual_sup_dualGarside_zpow (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    sup (bandGenerators n) (dualGarside n) (dualGarside n ^ k) = k :=
  (dualSummitHyp n hn).sup_zpow k

/-- Multiplication by `δ_n ^ k` raises the infimum by `k`. -/
theorem dual_inf_dualGarside_zpow_mul (n : ℕ) (hn : 2 ≤ n) (k : ℤ) (W : BraidGroup n) :
    inf (bandGenerators n) (dualGarside n) (dualGarside n ^ k * W) =
      k + inf (bandGenerators n) (dualGarside n) W :=
  (dualSummitHyp n hn).inf_zpow_mul k W

/-- On at least three strands a band generator has infimum `0`. -/
theorem dual_inf_band (n : ℕ) (hn : 3 ≤ n) (t s : Fin n) (hst : s < t) :
    inf (bandGenerators n) (dualGarside n) (band t s) = 0 := by
  refine (dualSummitHyp n (by omega)).inf_gen ?_ ⟨t, s, hst, rfl⟩
  rw [DualGarside.toAdd_exponentSum_dualGarside]
  omega

/-- A band generator has supremum `1`. -/
theorem dual_sup_band (n : ℕ) (hn : 2 ≤ n) (t s : Fin n) (hst : s < t) :
    sup (bandGenerators n) (dualGarside n) (band t s) = 1 :=
  (dualSummitHyp n hn).sup_gen ⟨t, s, hst, rfl⟩

/-- The supremum is the infimum plus the canonical length. -/
theorem dual_sup_eq_inf_add_canonicalLength (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    sup (bandGenerators n) (dualGarside n) W =
      inf (bandGenerators n) (dualGarside n) W +
        canonicalLength (bandGenerators n) (dualGarside n) W := by
  have h := (dualSummitHyp n hn).canonicalLength_eq_sup_sub_inf W
  linarith

/-- The canonical length of a braid for the band generators and `δ` is attained: the braid is
the product of the power of `δ` given by its infimum and exactly that many canonical factors. -/
theorem dual_exists_list_length_eq_canonicalLength (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃ l : List (BraidGroup n),
      l.length = canonicalLength (bandGenerators n) (dualGarside n) W ∧
      (∀ A ∈ l, A ∈ simples (bandGenerators n) (dualGarside n)) ∧
      W = dualGarside n ^ inf (bandGenerators n) (dualGarside n) W * l.prod := by
  have h := dualSummitHyp n hn
  refine (h.exists_simples_iff W _).2 ?_
  have := h.canonicalLength_eq W
  omega

/-- The super summit set of a power of `δ_n` is that power alone. -/
theorem dual_superSummitSet_dualGarside_zpow (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    superSummitSet (bandGenerators n) (dualGarside n) (dualGarside n ^ k) =
      {dualGarside n ^ k} :=
  (dualSummitHyp n hn).superSummitSet_zpow k

/-- On at least three strands the super summit set of an Artin generator, for the band
generators and `δ_n`, is the set of all band generators. -/
theorem dual_superSummitSet_σ (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    superSummitSet (bandGenerators n) (dualGarside n) (σ i) = bandGenerators n := by
  have hΔ : (2 : ℤ) ≤ toAdd (exponentSum n (dualGarside n)) := by
    rw [DualGarside.toAdd_exponentSum_dualGarside]
    omega
  rw [(dualSummitHyp n (by omega)).superSummitSet_gen hΔ (σ_mem_bandGenerators i)]
  ext V
  constructor
  · exact fun h => h.1
  · rintro ⟨t, s, hst, rfl⟩
    exact ⟨⟨t, s, hst, rfl⟩, isConj_σ_band i (ne_of_gt hst)⟩

/-- On three strands there are three band generators: the two Artin generators and a
conjugate of `σ 0`. -/
theorem dual_three_bandGenerators :
    bandGenerators 3 = {(σ 0 : BraidGroup 3), σ 1, σ 1 * σ 0 * (σ 1)⁻¹} := by
  have h10 : band (1 : Fin 3) 0 = σ 0 := band_succ (n := 3) 0
  have h21 : band (2 : Fin 3) 1 = σ 1 := band_succ (n := 3) 1
  have h20 : band (2 : Fin 3) 0 = σ 1 * σ 0 * (σ 1)⁻¹ := by
    have h := band_succ_left (n := 3) (t := 1) (s := 0) (by decide) (by decide)
    rw [h10] at h
    exact h
  ext V
  constructor
  · rintro ⟨t, s, hst, rfl⟩
    fin_cases t <;> fin_cases s <;> first | exact absurd hst (by decide) | skip
    · left
      exact h10
    · right
      right
      exact h20
    · right
      left
      exact h21
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 0, by decide, h10.symm⟩
    · exact ⟨2, 1, by decide, h21.symm⟩
    · exact ⟨2, 0, by decide, h20.symm⟩

/-- On three strands the conjugate `σ 1 * σ 0 * (σ 1)⁻¹` of `σ 0` lies in the super summit set
of `σ 0` for the band generators and `δ`; it does not for the Artin generators and `Δ`. -/
theorem dual_three_mem_superSummitSet :
    (σ 1 : BraidGroup 3) * σ 0 * (σ 1)⁻¹ ∈
      superSummitSet (bandGenerators 3) (dualGarside 3) (σ 0) := by
  rw [dual_superSummitSet_σ 3 le_rfl, dual_three_bandGenerators]
  simp

/-- Every super summit set is not empty. -/
theorem dual_superSummitSet_nonempty (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    (superSummitSet (bandGenerators n) (dualGarside n) W).Nonempty :=
  (dualSummitHyp n hn).superSummitSet_nonempty W

/-- Every super summit set is finite. -/
theorem dual_superSummitSet_finite (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    (superSummitSet (bandGenerators n) (dualGarside n) W).Finite :=
  (dualSummitHyp n hn).superSummitSet_finite W

/-- Every braid on at least two strands has exactly one left-canonical form. -/
theorem dual_existsUnique_isLeftCanonicalForm (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃! p : ℤ × List (BraidGroup n),
      IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W p.1 p.2 :=
  (dualSummitHyp n hn).existsUnique_isLeftCanonicalForm W

/-- The left-canonical form shows the infimum, the supremum and the canonical length. -/
theorem dual_inf_sup_of_isLeftCanonicalForm (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n)
    (u : ℤ) (l : List (BraidGroup n))
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u l) :
    inf (bandGenerators n) (dualGarside n) W = u ∧
      sup (bandGenerators n) (dualGarside n) W = u + l.length ∧
      canonicalLength (bandGenerators n) (dualGarside n) W = l.length :=
  ⟨(dualSummitHyp n hn).inf_eq_of_isLeftCanonicalForm h,
    (dualSummitHyp n hn).sup_eq_of_isLeftCanonicalForm h,
    (dualSummitHyp n hn).canonicalLength_eq_of_isLeftCanonicalForm h⟩

/-- On three strands `σ 0 * σ 1` is simple for the Artin generators and `Δ`, but not for the
band generators and `δ = σ 1 * σ 0`. -/
theorem dual_three_σ_zero_mul_σ_one_notMem_simples :
    (σ 0 : BraidGroup 3) * σ 1 ∉ simples (bandGenerators 3) (dualGarside 3) := by
  rintro ⟨-, h⟩
  have hδ : dualGarside 3 = (σ 1 : BraidGroup 3) * σ 0 := by
    rw [dualGarside_eq_prod]
    rfl
  have h0 : toAdd (exponentSum 3 (((σ 0 : BraidGroup 3) * σ 1)⁻¹ * dualGarside 3)) = 0 := by
    rw [hδ, toAdd_exponentSum_mul, toAdd_exponentSum_inv, toAdd_exponentSum_mul,
      toAdd_exponentSum_mul, toAdd_exponentSum_σ, toAdd_exponentSum_σ]
    norm_num
  have h1 := DualGarside.eq_one_of_exponentSum_eq_zero h h0
  rw [hδ, inv_mul_eq_one] at h1
  exact σ_zero_mul_σ_one_ne (n := 3) le_rfl h1

/-- On three strands the pair `(σ 0, σ 1)` is left-weighted for the band generators and `δ`;
it is not for the Artin generators and `Δ`. -/
theorem dual_three_isLeftWeighted_σ_zero_σ_one :
    IsLeftWeighted (bandGenerators 3) (dualGarside 3) (σ 0 : BraidGroup 3) (σ 1) :=
  Braid.dual_isLeftWeighted_σ_zero_σ_one

/-- On three strands the pair `(σ 1, σ 0)` is not left-weighted for the band generators and
`δ`: its product is `δ`, which does not divide `σ 1`. -/
theorem dual_three_not_isLeftWeighted_σ_one_σ_zero :
    ¬ IsLeftWeighted (bandGenerators 3) (dualGarside 3) (σ 1 : BraidGroup 3) (σ 0) :=
  Braid.dual_not_isLeftWeighted_σ_one_σ_zero

/-- The form of Birman, Ko and Lee: a pair of canonical factors is left-weighted exactly when
no decomposition of its product into two canonical factors has a longer first factor. -/
theorem dual_isLeftWeighted_iff_positiveLength (n : ℕ) (hn : 2 ≤ n) (A B : BraidGroup n)
    (hA : A ∈ simples (bandGenerators n) (dualGarside n))
    (hB : B ∈ simples (bandGenerators n) (dualGarside n)) :
    IsLeftWeighted (bandGenerators n) (dualGarside n) A B ↔
      ∀ A' B' : BraidGroup n, A' ∈ simples (bandGenerators n) (dualGarside n) →
        B' ∈ simples (bandGenerators n) (dualGarside n) → A' * B' = A * B →
          positiveLength (bandGenerators n) A' ≤ positiveLength (bandGenerators n) A :=
  (dualSummitHyp n hn).isLeftWeighted_iff_forall_positiveLength_le hA hB

/-- The least supremum in a conjugacy class is the opposite of the greatest infimum in the
class of the inverse, for the band generators and `δ`. -/
theorem dual_sup_eq_neg_inf_of_mem_superSummitSet (n : ℕ) (hn : 2 ≤ n) (W V V' : BraidGroup n)
    (hV : V ∈ superSummitSet (bandGenerators n) (dualGarside n) W)
    (hV' : V' ∈ superSummitSet (bandGenerators n) (dualGarside n) W⁻¹) :
    sup (bandGenerators n) (dualGarside n) V = -inf (bandGenerators n) (dualGarside n) V' :=
  (dualSummitHyp n hn).sup_eq_neg_inf_of_mem_superSummitSet hV hV'

/-- On three strands the product `σ 0 * σ 1` has, for the band generators and `δ`, the
left-canonical form with the two factors `σ 0`, `σ 1`. -/
theorem dual_three_isLeftCanonicalForm_σ_zero_mul_σ_one :
    IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) 0
      [σ 0, σ 1] := by
  have hne : ∀ i : Fin (3 - 1), (σ i : BraidGroup 3) ≠ 1 ∧ σ i ≠ dualGarside 3 := by
    intro i
    constructor
    · intro h
      have h1 := congrArg (fun x => toAdd (exponentSum 3 x)) h
      simp at h1
    · intro h
      have h1 := congrArg (fun x => toAdd (exponentSum 3 x)) h
      simp only [toAdd_exponentSum_σ, DualGarside.toAdd_exponentSum_dualGarside] at h1
      norm_num at h1
  rw [isLeftCanonicalForm_pair_iff]
  exact ⟨⟨dual_σ_mem_simples 3 (by norm_num) 0, hne 0⟩,
    ⟨dual_σ_mem_simples 3 (by norm_num) 1, hne 1⟩, dual_three_isLeftWeighted_σ_zero_σ_one,
    by simp⟩

/-- On three strands the product `σ 0 * σ 1` has supremum `2` for the band generators and
`δ`. -/
theorem dual_three_sup_σ_zero_mul_σ_one :
    sup (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) = 2 := by
  have h := (dualSummitHyp 3 (by norm_num)).sup_eq_of_isLeftCanonicalForm
    dual_three_isLeftCanonicalForm_σ_zero_mul_σ_one
  simpa using h

/-- On three strands the product `σ 0 * σ 1` has supremum `1` for the Artin generators and
`Δ`: it is a simple element. -/
theorem classical_three_sup_σ_zero_mul_σ_one :
    sup (Set.range σ) (garside 3) ((σ 0 : BraidGroup 3) * σ 1) = 1 := by
  have hform : IsLeftCanonicalForm (Set.range σ) (garside 3) ((σ 0 : BraidGroup 3) * σ 1) 0
      [σ 0 * σ 1] := by
    rw [isLeftCanonicalForm_singleton_iff]
    refine ⟨⟨classical_σ_mul_σ_mem_simples 3 0 1 (by decide), ?_, ?_⟩, by simp⟩
    · intro h
      have h1 := congrArg (fun x => toAdd (exponentSum 3 x)) h
      simp at h1
    · intro h
      have h1 := congrArg (fun x => toAdd (exponentSum 3 x)) h
      have h3 := three_le_toAdd_exponentSum_garside (n := 3) le_rfl
      simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ] at h1
      omega
  have h := (summitHyp 3 (by norm_num)).sup_eq_of_isLeftCanonicalForm hform
  simpa using h

/-- On three strands there are five simple elements for the band generators and `δ`: `1`,
the three band generators and `δ`. -/
theorem dual_three_simples :
    simples (bandGenerators 3) (dualGarside 3) =
      {1, (σ 0 : BraidGroup 3), σ 1, band (2 : Fin 3) 0, dualGarside 3} :=
  Braid.dual_simples_three

/-- On three strands the number of simple elements for the band generators and `δ` is `5`,
the third Catalan number, against `3! = 6` for the Artin generators and `Δ`. -/
theorem dual_three_ncard_simples :
    (simples (bandGenerators 3) (dualGarside 3)).ncard = 5 :=
  Braid.dual_ncard_simples_three

/-- A power of `δ_n` has canonical length `0`. -/
theorem dual_canonicalLength_dualGarside_zpow (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    canonicalLength (bandGenerators n) (dualGarside n) (dualGarside n ^ k) = 0 :=
  Braid.dual_canonicalLength_dualGarside_zpow hn k

/-- On at least three strands a band generator has canonical length `1`. -/
theorem dual_canonicalLength_band (n : ℕ) (hn : 3 ≤ n) (t s : Fin n) (hst : s < t) :
    canonicalLength (bandGenerators n) (dualGarside n) (band t s) = 1 :=
  Braid.dual_canonicalLength_band hn hst

/-- On three strands the product `σ 0 * σ 1` has canonical length `2` for the band generators
and `δ`. -/
theorem dual_three_canonicalLength_σ_zero_mul_σ_one :
    canonicalLength (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) = 2 :=
  Braid.dual_canonicalLength_σ_zero_mul_σ_one

/-- A left-canonical form for the band generators and `δ` is left greedy: each factor is a
longest canonical factor among the left divisors of the product of the factors from it
onwards. -/
theorem dual_positiveLength_le_of_isLeftCanonicalForm (n : ℕ) (hn : 2 ≤ n)
    (W : BraidGroup n) (u : ℤ) (l₁ l₂ : List (BraidGroup n)) (A B : BraidGroup n)
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u (l₁ ++ A :: l₂))
    (hB : B ∈ simples (bandGenerators n) (dualGarside n))
    (hBA : B⁻¹ * (A :: l₂).prod ∈ bandSubmonoid n) :
    B⁻¹ * A ∈ bandSubmonoid n ∧
      positiveLength (bandGenerators n) B ≤ positiveLength (bandGenerators n) A :=
  (dualSummitHyp n hn).positiveLength_le_of_isLeftCanonicalForm h hB hBA

end Dual

end Garside.BasicSanity
