/-
Tests for primitive elements of a group.
-/
import Canon.GroupTheory.Primitive
import Canon.Manifold3.SlopeCurve
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold3.SlopeCurve
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Tests for `Group.IsPrimitive`

* general facts: the identity is not primitive, a primitive element has infinite order, proper
  powers are not primitive, the notion is invariant under inversion, conjugation and
  isomorphisms, and an element with a primitive image under a homomorphism is primitive;
* the form with natural exponents;
* the infinite cyclic group: the primitive elements are the two generators;
* the free abelian group of rank two: the primitive elements are the pairs of coprime integers;
* the fundamental group of the torus: the primitive classes are those with coprime winding
  numbers, and the classes of the curves `z ↦ (z ^ p, z ^ q)`, with `p` and `q` coprime, are
  primitive;
* a generator of a free group is primitive;
* groups without primitive elements: finite groups and the rationals.
-/

namespace Group.IsPrimitiveSanity

open Multiplicative

section General

variable {G H : Type*} [Group G] [Group H]

/-- The identity is not primitive: it is the zeroth power of itself. -/
theorem not_isPrimitive_one : ¬ IsPrimitive (1 : G) := by
  intro h
  have := h 1 0 (zpow_zero 1)
  omega

/-- A primitive element is not a square. -/
theorem not_isPrimitive_sq (b : G) : ¬ IsPrimitive (b ^ 2) := by
  intro h
  have := h b 2 (by rw [zpow_ofNat])
  omega

/-- A primitive element is not a power with a natural exponent at least two. -/
theorem not_isPrimitive_pow (b : G) {m : ℕ} (hm : 2 ≤ m) : ¬ IsPrimitive (b ^ m) := by
  intro h
  have := h b m (zpow_natCast b m)
  omega

/-- The inverse of a square is not primitive. -/
theorem not_isPrimitive_inv_sq (b : G) : ¬ IsPrimitive (b ^ 2)⁻¹ := by
  intro h
  have := h b (-2) (by rw [zpow_neg, zpow_ofNat])
  omega

/-- An element of finite order is not primitive. -/
theorem not_isPrimitive_of_isOfFinOrder {a : G} (ha : IsOfFinOrder a) : ¬ IsPrimitive a := by
  intro h
  obtain ⟨m, hm, hm'⟩ := isOfFinOrder_iff_pow_eq_one.1 ha
  have := h a (m + 1) (by rw [zpow_add, zpow_natCast, hm', one_mul, zpow_one])
  omega

/-- In a finite group no element is primitive. -/
theorem not_isPrimitive_of_finite [Finite G] (a : G) : ¬ IsPrimitive a :=
  not_isPrimitive_of_isOfFinOrder (isOfFinOrder_of_finite a)

/-- The form of the definition with natural exponents: an element is primitive exactly when it
is not the identity and is not the `m`-th power of any element for `m ≥ 2`. -/
theorem isPrimitive_iff_natPow (a : G) :
    IsPrimitive a ↔ a ≠ 1 ∧ ∀ (b : G) (m : ℕ), b ^ m = a → m = 1 := by
  constructor
  · intro h
    refine ⟨fun h1 => not_isPrimitive_one (h1 ▸ h), fun b m hb => ?_⟩
    have := h b m (by rw [zpow_natCast, hb])
    omega
  · rintro ⟨h1, h⟩ b n hb
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · left
      rw [zpow_natCast] at hb
      rw [h b m hb]
      rfl
    · right
      rw [zpow_neg, zpow_natCast, ← inv_pow] at hb
      rw [h b⁻¹ m hb]
      rfl

/-- The inverse of a primitive element is primitive. -/
theorem isPrimitive_inv_iff (a : G) : IsPrimitive a⁻¹ ↔ IsPrimitive a := by
  have key : ∀ c : G, IsPrimitive c → IsPrimitive c⁻¹ := by
    intro c h b n hb
    have h1 : b ^ (-n) = c := by rw [zpow_neg, hb, inv_inv]
    have := h b (-n) h1
    omega
  exact ⟨fun h => inv_inv a ▸ key _ h, key a⟩

/-- If the image of an element under a homomorphism is primitive, so is the element. -/
theorem isPrimitive_of_map (f : G →* H) {a : G} (h : IsPrimitive (f a)) : IsPrimitive a :=
  fun b n hb => h (f b) n (by rw [← map_zpow, hb])

/-- Isomorphisms preserve primitive elements. -/
theorem isPrimitive_mulEquiv_iff (e : G ≃* H) (a : G) : IsPrimitive (e a) ↔ IsPrimitive a := by
  refine ⟨isPrimitive_of_map e.toMonoidHom, fun h => ?_⟩
  apply isPrimitive_of_map e.symm.toMonoidHom
  show IsPrimitive (e.symm (e a))
  rwa [e.symm_apply_apply]

/-- Conjugation preserves primitive elements. -/
theorem isPrimitive_conj_iff (g a : G) : IsPrimitive (g * a * g⁻¹) ↔ IsPrimitive a :=
  isPrimitive_mulEquiv_iff (MulAut.conj g) a

/-- A primitive element generates a maximal cyclic subgroup: if it is a power of `b`, then `b`
is a power of it. -/
theorem mem_zpowers_of_isPrimitive {a b : G} (h : IsPrimitive a)
    (hb : a ∈ Subgroup.zpowers b) : b ∈ Subgroup.zpowers a := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hb
  rcases h b n hn with rfl | rfl
  · rw [zpow_one] at hn
    exact hn ▸ Subgroup.mem_zpowers a
  · rw [zpow_neg, zpow_one] at hn
    rw [← inv_inv b, hn]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers a)

end General

/-! ### The infinite cyclic group -/

/-- In the infinite cyclic group the primitive elements are the two generators. -/
theorem isPrimitive_ofAdd_int_iff (k : ℤ) :
    IsPrimitive (ofAdd k) ↔ k = 1 ∨ k = -1 := by
  constructor
  · intro h
    exact h (ofAdd 1) k (by rw [← ofAdd_zsmul]; simp)
  · intro hk b n hb
    have h1 : n * b.toAdd = k := by
      rw [← smul_eq_mul, ← toAdd_zpow, hb]
      rfl
    have h2 : IsUnit n := by
      apply isUnit_of_dvd_unit (Dvd.intro _ h1)
      rcases hk with rfl | rfl
      · exact isUnit_one
      · exact isUnit_one.neg
    exact Int.isUnit_iff.1 h2

/-- The generator `1` of the integers is primitive. -/
theorem isPrimitive_ofAdd_one : IsPrimitive (ofAdd (1 : ℤ)) :=
  (isPrimitive_ofAdd_int_iff 1).2 (Or.inl rfl)

/-- The integer `2` is not primitive. -/
theorem not_isPrimitive_ofAdd_two : ¬ IsPrimitive (ofAdd (2 : ℤ)) := by
  rw [isPrimitive_ofAdd_int_iff]
  omega

/-- The integer `0` is not primitive. -/
theorem not_isPrimitive_ofAdd_zero : ¬ IsPrimitive (ofAdd (0 : ℤ)) := by
  rw [isPrimitive_ofAdd_int_iff]
  omega

/-! ### The free abelian group of rank two -/

/-- In the free abelian group of rank two the primitive elements are the pairs of coprime
integers. -/
theorem isPrimitive_ofAdd_prod_iff (p q : ℤ) :
    IsPrimitive (ofAdd p, ofAdd q) ↔ IsCoprime p q := by
  constructor
  · intro h
    have h1 : ((Int.gcd p q : ℤ) = 1) ∨ ((Int.gcd p q : ℤ) = -1) := by
      apply h (ofAdd (p / Int.gcd p q), ofAdd (q / Int.gcd p q)) (Int.gcd p q)
      rw [Prod.pow_mk, ← ofAdd_zsmul, ← ofAdd_zsmul, smul_eq_mul, smul_eq_mul,
        Int.mul_ediv_cancel' (Int.gcd_dvd_left p q), Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)]
    rw [Int.isCoprime_iff_gcd_eq_one]
    omega
  · intro h b n hb
    have h1 : n * b.1.toAdd = p := by
      rw [← smul_eq_mul, ← toAdd_zpow, ← Prod.pow_fst, hb]
      rfl
    have h2 : n * b.2.toAdd = q := by
      rw [← smul_eq_mul, ← toAdd_zpow, ← Prod.pow_snd, hb]
      rfl
    exact Int.isUnit_iff.1 (h.isUnit_of_dvd' (Dvd.intro _ h1) (Dvd.intro _ h2))

/-- The pair `(2, 3)` is primitive. -/
theorem isPrimitive_ofAdd_two_three : IsPrimitive (ofAdd (2 : ℤ), ofAdd (3 : ℤ)) :=
  (isPrimitive_ofAdd_prod_iff 2 3).2 ⟨-1, 1, by norm_num⟩

/-- The pair `(2, 4)` is not primitive: it is twice `(1, 2)`. -/
theorem not_isPrimitive_ofAdd_two_four : ¬ IsPrimitive (ofAdd (2 : ℤ), ofAdd (4 : ℤ)) := by
  rw [isPrimitive_ofAdd_prod_iff, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- The pair `(0, 0)` is not primitive. -/
theorem not_isPrimitive_ofAdd_zero_zero : ¬ IsPrimitive (ofAdd (0 : ℤ), ofAdd (0 : ℤ)) := by
  rw [isPrimitive_ofAdd_prod_iff, Int.isCoprime_iff_gcd_eq_one]
  decide

/-! ### The fundamental group of the torus -/

/-- An element of the fundamental group of the torus `Circle × Circle` is primitive exactly when
its two winding numbers are coprime. -/
theorem isPrimitive_torus_iff {z w : Circle} (α : FundamentalGroup (Circle × Circle) (z, w)) :
    IsPrimitive α ↔
      IsCoprime (FundamentalGroup.torusEquiv z w α).1.toAdd
        (FundamentalGroup.torusEquiv z w α).2.toAdd := by
  rw [← isPrimitive_mulEquiv_iff (FundamentalGroup.torusEquiv z w) α]
  exact isPrimitive_ofAdd_prod_iff _ _

/-- The class of the loop on the torus winding `p` times around the first factor and `q` times
around the second is primitive exactly when `p` and `q` are coprime. -/
theorem isPrimitive_torusLoop_iff (a b : ℝ) (p q : ℤ) :
    IsPrimitive (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop a b p q))) ↔ IsCoprime p q := by
  rw [isPrimitive_torus_iff, FundamentalGroup.torusEquiv_torusLoop]
  rfl

/-- The slopes of the curve `z ↦ (z ^ p, z ^ q)` on the torus, with `p` and `q` coprime, are
primitive elements of the fundamental group. -/
theorem isPrimitive_of_isCurveOfSlope_torus {p q : ℤ} (hpq : IsCoprime p q) {z w : Circle}
    {α : FundamentalGroup (Circle × Circle) (z, w)}
    (h : Manifold3.IsCurveOfSlope α (Set.range fun u : Circle => (u ^ p, u ^ q))) :
    IsPrimitive α := by
  rw [isPrimitive_torus_iff]
  rcases (Torus.exists_embedding_range_slopeMap_iff hpq α).1 h.2 with h | h
  · rw [h]
    exact hpq
  · rw [h]
    exact hpq.neg_neg

/-! ### Free groups -/

/-- A generator of a free group is primitive. -/
theorem isPrimitive_freeGroup_of {ι : Type*} (i : ι) : IsPrimitive (FreeGroup.of i) := by
  apply isPrimitive_of_map (FreeGroup.lift fun _ : ι => ofAdd (1 : ℤ))
  rw [FreeGroup.lift_apply_of]
  exact isPrimitive_ofAdd_one

/-! ### The rationals -/

/-- The additive group of the rationals has no primitive element: every rational is twice
another. -/
theorem not_isPrimitive_ofAdd_rat (r : ℚ) : ¬ IsPrimitive (ofAdd r) := by
  intro h
  have h1 : ofAdd (r / 2) ^ (2 : ℤ) = ofAdd r := by
    rw [← ofAdd_zsmul]
    congr 1
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    ring
  have := h _ 2 h1
  omega

end Group.IsPrimitiveSanity
