import Canon.Algebra.Ring.MinimalCentralIdempotent
import Canon.RepresentationTheory.Modular.Block
import Canon.Skein.Hecke.RibbonCategory
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Ring.IsMinimalCentralIdempotent`

* Examples over `ℂ`, the field of the source: `1` in `ℂ`; `(1, 0)` and `(0, 1)` in `ℂ × ℂ`, where
  `1` is not minimal; the coordinate idempotents of `ℂ^ι`, which are all the minimal central
  idempotents there; the unit of a full matrix algebra, where the matrix unit `E₁₁` is a non-zero
  idempotent that is not central; `3` and `4` in the integers modulo `6`.
* The second form of the source: a non-zero central idempotent is minimal exactly when it is not
  the sum of two non-zero central idempotents with product zero.
* Properties: different minimal central idempotents have product zero; minimal central idempotents
  with sum `1` are all the minimal central idempotents of the ring; those of a product of two rings
  are those of the factors.
* The links with the other two forms of the notion in the library.
-/

namespace RingMinimalCentralIdempotentSanity

open Matrix

section General

variable {A : Type*} [Ring A]

/-- Zero is not a minimal central idempotent. -/
theorem not_zero : ¬ Ring.IsMinimalCentralIdempotent (0 : A) := fun h => h.ne_zero rfl

/-- The product of a central idempotent with an idempotent is an idempotent. -/
theorem isIdempotentElem_mul {e z : A} (he : IsIdempotentElem e) (hz : IsIdempotentElem z)
    (hc : e ∈ Set.center A) : IsIdempotentElem (e * z) := by
  have h : z * e = e * z := Semigroup.mem_center_iff.1 hc z
  change e * z * (e * z) = e * z
  rw [mul_assoc, ← mul_assoc z, h, mul_assoc, hz.eq, ← mul_assoc, he.eq]

/-- The second form of the source: a central idempotent `z ≠ 0` is minimal exactly when it is not
the sum of two non-zero central idempotents whose product is zero. -/
theorem iff_not_exists_add (z : A) : Ring.IsMinimalCentralIdempotent z ↔
    IsIdempotentElem z ∧ z ∈ Set.center A ∧ z ≠ 0 ∧
      ¬ ∃ e f : A, IsIdempotentElem e ∧ e ∈ Set.center A ∧ IsIdempotentElem f ∧ f ∈ Set.center A ∧
        e ≠ 0 ∧ f ≠ 0 ∧ e * f = 0 ∧ z = e + f := by
  constructor
  · rintro ⟨hz, hc, h0, hmin⟩
    refine ⟨hz, hc, h0, ?_⟩
    rintro ⟨e, f, he, hec, -, -, he0, hf0, hef, rfl⟩
    have hez : e * (e + f) = e := by rw [mul_add, he.eq, hef, add_zero]
    rcases hmin e he hec with h | h
    · exact he0 (hez ▸ h)
    · rw [hez] at h
      exact hf0 (left_eq_add.1 h)
  · rintro ⟨hz, hc, h0, hmin⟩
    refine ⟨hz, hc, h0, fun e he hec => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    have hze : z * e = e * z := Semigroup.mem_center_iff.1 hec z
    have hzz : z * (e * z) = e * z := by rw [← mul_assoc, hze, mul_assoc, hz.eq]
    have hzz' : e * z * z = e * z := by rw [mul_assoc, hz.eq]
    have hg : IsIdempotentElem (e * z) := isIdempotentElem_mul he hz hec
    refine hmin ⟨e * z, z - e * z, hg, Set.mul_mem_center hec hc, ?_,
      (Subring.center A).sub_mem hc (Set.mul_mem_center hec hc), hcon.1,
      fun h => hcon.2 (sub_eq_zero.1 h).symm, ?_, (add_sub_cancel _ _).symm⟩
    · change (z - e * z) * (z - e * z) = z - e * z
      rw [mul_sub, sub_mul, sub_mul, hz.eq, hzz, hzz', hg.eq, sub_self, sub_zero]
    · rw [mul_sub, hzz', hg.eq, sub_self]

/-- Two different minimal central idempotents have product zero. -/
theorem mul_eq_zero_of_ne {z w : A} (hz : Ring.IsMinimalCentralIdempotent z)
    (hw : Ring.IsMinimalCentralIdempotent w) (hne : z ≠ w) : z * w = 0 := by
  have hcomm : w * z = z * w := Semigroup.mem_center_iff.1 hz.mem_center w
  rcases hw.mul_eq z hz.isIdempotentElem hz.mem_center with h | h
  · exact h
  · rcases hz.mul_eq w hw.isIdempotentElem hw.mem_center with h' | h'
    · rw [← hcomm]
      exact h'
    · exact absurd (h'.symm.trans (hcomm.trans h)) hne

/-- Minimal central idempotents with sum `1` are all the minimal central idempotents of the ring:
a decomposition of `1` into minimal central idempotents has no further ones beside it. -/
theorem exists_eq_of_sum_eq_one {ι : Type*} [Fintype ι] {z : ι → A}
    (hz : ∀ i, Ring.IsMinimalCentralIdempotent (z i)) (hsum : ∑ i, z i = 1) {w : A}
    (hw : Ring.IsMinimalCentralIdempotent w) : ∃ i, w = z i := by
  by_contra hcon
  rw [not_exists] at hcon
  refine hw.ne_zero ?_
  rw [← mul_one w, ← hsum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_ne hw (hz i) (hcon i)

/-- The link with the form `IsMinimalCentralIdempotent` of the library, which asks that a central
idempotent `f` with `f * z = f` be `0` or `z`. -/
theorem iff_isMinimalCentralIdempotent (z : A) :
    Ring.IsMinimalCentralIdempotent z ↔ _root_.IsMinimalCentralIdempotent z := by
  constructor
  · rintro ⟨hz, hc, h0, hmin⟩
    refine ⟨hz, hc, h0, fun f hf hfc hfz => ?_⟩
    rcases hmin f hf hfc with h | h
    · exact .inl (hfz ▸ h)
    · exact .inr (hfz ▸ h)
  · rintro ⟨hz, hc, h0, hmin⟩
    refine ⟨hz, hc, h0, fun e he hec => ?_⟩
    exact hmin (e * z) (isIdempotentElem_mul he hz hec) (Set.mul_mem_center hec hc)
      (by rw [mul_assoc, hz.eq])

/-- The link with the block idempotents `IsBlockIdempotent` of the library. -/
theorem iff_isBlockIdempotent (z : A) :
    Ring.IsMinimalCentralIdempotent z ↔ IsBlockIdempotent z := by
  rw [iff_isMinimalCentralIdempotent]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

end General

section Products

variable {R S : Type*} [Ring R] [Ring S]

/-- The minimal central idempotents `(z, 0)` of a product of two rings are given by the minimal
central idempotents `z` of the first factor. -/
theorem prod_mk_zero_iff (z : R) :
    Ring.IsMinimalCentralIdempotent ((z, 0) : R × S) ↔ Ring.IsMinimalCentralIdempotent z := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h.isIdempotentElem.eq, Semigroup.mem_center_iff.2 fun a => ?_,
      fun h0 => h.ne_zero (by rw [h0]; rfl), fun e he hec => ?_⟩
    · exact congrArg Prod.fst (Semigroup.mem_center_iff.1 h.mem_center (a, 0))
    · have h1 : IsIdempotentElem ((e, 0) : R × S) := Prod.ext he.eq (mul_zero 0)
      have h2 : ((e, 0) : R × S) ∈ Set.center (R × S) := Semigroup.mem_center_iff.2 fun g =>
        Prod.ext (Semigroup.mem_center_iff.1 hec g.1) (by rw [Prod.snd_mul, Prod.snd_mul,
          mul_zero, zero_mul])
      rcases h.mul_eq (e, 0) h1 h2 with h3 | h3
      · exact .inl (congrArg Prod.fst h3)
      · exact .inr (congrArg Prod.fst h3)
  · intro h
    refine ⟨Prod.ext h.isIdempotentElem.eq (mul_zero 0), Semigroup.mem_center_iff.2 fun g =>
      Prod.ext (Semigroup.mem_center_iff.1 h.mem_center g.1) (by rw [Prod.snd_mul, Prod.snd_mul,
        mul_zero, zero_mul]), fun h0 => h.ne_zero (congrArg Prod.fst h0), fun e he hec => ?_⟩
    have h1 : IsIdempotentElem e.1 := congrArg Prod.fst he.eq
    have h2 : e.1 ∈ Set.center R := Semigroup.mem_center_iff.2 fun a =>
      congrArg Prod.fst (Semigroup.mem_center_iff.1 hec (a, 0))
    rcases h.mul_eq e.1 h1 h2 with h3 | h3
    · exact .inl (Prod.ext h3 (mul_zero e.2))
    · exact .inr (Prod.ext h3 (mul_zero e.2))

/-- The minimal central idempotents `(0, w)` of a product of two rings are given by the minimal
central idempotents `w` of the second factor. -/
theorem prod_zero_mk_iff (w : S) :
    Ring.IsMinimalCentralIdempotent ((0, w) : R × S) ↔ Ring.IsMinimalCentralIdempotent w := by
  constructor
  · intro h
    refine ⟨congrArg Prod.snd h.isIdempotentElem.eq, Semigroup.mem_center_iff.2 fun a => ?_,
      fun h0 => h.ne_zero (by rw [h0]; rfl), fun e he hec => ?_⟩
    · exact congrArg Prod.snd (Semigroup.mem_center_iff.1 h.mem_center (0, a))
    · have h1 : IsIdempotentElem ((0, e) : R × S) := Prod.ext (mul_zero 0) he.eq
      have h2 : ((0, e) : R × S) ∈ Set.center (R × S) := Semigroup.mem_center_iff.2 fun g =>
        Prod.ext (by rw [Prod.fst_mul, Prod.fst_mul, mul_zero, zero_mul])
          (Semigroup.mem_center_iff.1 hec g.2)
      rcases h.mul_eq (0, e) h1 h2 with h3 | h3
      · exact .inl (congrArg Prod.snd h3)
      · exact .inr (congrArg Prod.snd h3)
  · intro h
    refine ⟨Prod.ext (mul_zero 0) h.isIdempotentElem.eq, Semigroup.mem_center_iff.2 fun g =>
      Prod.ext (by rw [Prod.fst_mul, Prod.fst_mul, mul_zero, zero_mul])
        (Semigroup.mem_center_iff.1 h.mem_center g.2), fun h0 => h.ne_zero (congrArg Prod.snd h0),
      fun e he hec => ?_⟩
    have h1 : IsIdempotentElem e.2 := congrArg Prod.snd he.eq
    have h2 : e.2 ∈ Set.center S := Semigroup.mem_center_iff.2 fun a =>
      congrArg Prod.snd (Semigroup.mem_center_iff.1 hec (0, a))
    rcases h.mul_eq e.2 h1 h2 with h3 | h3
    · exact .inl (Prod.ext (mul_zero e.1) h3)
    · exact .inr (Prod.ext (mul_zero e.1) h3)

/-- In a product of two non-zero rings the unit is not a minimal central idempotent: its product
with the central idempotent `(1, 0)` is neither zero nor the unit. -/
theorem not_one_prod [Nontrivial R] [Nontrivial S] :
    ¬ Ring.IsMinimalCentralIdempotent (1 : R × S) := by
  intro h
  have h1 : IsIdempotentElem ((1, 0) : R × S) := Prod.ext (mul_one 1) (mul_zero 0)
  have h2 : ((1, 0) : R × S) ∈ Set.center (R × S) := Semigroup.mem_center_iff.2 fun g =>
    Prod.ext (by rw [Prod.fst_mul, Prod.fst_mul, mul_one, one_mul])
      (by rw [Prod.snd_mul, Prod.snd_mul, mul_zero, zero_mul])
  rcases h.mul_eq (1, 0) h1 h2 with h3 | h3
  · exact one_ne_zero (α := R) (by simpa using congrArg Prod.fst h3)
  · exact zero_ne_one (α := S) (by simpa using congrArg Prod.snd h3)

end Products

section Examples

/-- In a ring without zero divisors that is not the zero ring, for instance in a field, the unit
is a minimal central idempotent. -/
theorem one_of_isDomain {D : Type*} [Ring D] [IsDomain D] :
    Ring.IsMinimalCentralIdempotent (1 : D) :=
  ⟨IsIdempotentElem.one, Set.one_mem_center, one_ne_zero, fun e he _ => by
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 he with rfl | rfl
    · exact .inl (zero_mul 1)
    · exact .inr (one_mul 1)⟩

/-- The unit of the complex numbers is a minimal central idempotent. -/
theorem one_complex : Ring.IsMinimalCentralIdempotent (1 : ℂ) := one_of_isDomain

/-- The element `(1, 0)` of `ℂ × ℂ` is a minimal central idempotent. -/
theorem fst_complex : Ring.IsMinimalCentralIdempotent ((1, 0) : ℂ × ℂ) :=
  (prod_mk_zero_iff 1).2 one_complex

/-- The element `(0, 1)` of `ℂ × ℂ` is a minimal central idempotent. -/
theorem snd_complex : Ring.IsMinimalCentralIdempotent ((0, 1) : ℂ × ℂ) :=
  (prod_zero_mk_iff 1).2 one_complex

/-- The unit of `ℂ × ℂ` is a central idempotent that is not minimal. -/
theorem not_one_complex_prod : ¬ Ring.IsMinimalCentralIdempotent (1 : ℂ × ℂ) := not_one_prod

/-- The minimal central idempotents of the algebra `K^ι` of functions to a field are the
coordinate idempotents: the functions with the value `1` at one index and `0` elsewhere. -/
theorem pi_iff {ι K : Type*} [DecidableEq ι] [Field K] (z : ι → K) :
    Ring.IsMinimalCentralIdempotent z ↔ ∃ i, z = (Pi.single i 1 : ι → K) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h.ne_zero
    have hzi : z i = 1 :=
      (IsIdempotentElem.iff_eq_zero_or_one.1 (congrFun h.isIdempotentElem.eq i)).resolve_left hi
    have he : IsIdempotentElem (Pi.single i 1 : ι → K) := by
      change (Pi.single i 1 : ι → K) * Pi.single i 1 = Pi.single i 1
      rw [← Pi.single_mul, mul_one]
    refine ⟨i, ?_⟩
    rcases h.mul_eq _ he (Set.center_eq_univ (ι → K) ▸ Set.mem_univ _) with h0 | h0
    · have := congrFun h0 i
      rw [Pi.mul_apply, Pi.single_eq_same, hzi, mul_one, Pi.zero_apply] at this
      exact absurd this one_ne_zero
    · funext j
      by_cases hj : j = i
      · rw [hj, hzi, Pi.single_eq_same]
      · rw [← h0, Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul]
  · rintro ⟨i, rfl⟩
    have hmul : ∀ e : ι → K, e * (Pi.single i 1 : ι → K) = Pi.single i (e i) := fun e => by
      funext j
      by_cases hj : j = i
      · rw [hj, Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero]
    refine ⟨?_, Set.center_eq_univ (ι → K) ▸ Set.mem_univ _, fun h => ?_, fun e he _ => ?_⟩
    · change (Pi.single i 1 : ι → K) * Pi.single i 1 = Pi.single i 1
      rw [← Pi.single_mul, mul_one]
    · have := congrFun h i
      rw [Pi.single_eq_same, Pi.zero_apply] at this
      exact one_ne_zero this
    · rw [hmul]
      rcases IsIdempotentElem.iff_eq_zero_or_one.1 (congrFun he.eq i) with h0 | h0
      · exact .inl (by rw [h0, Pi.single_zero])
      · exact .inr (by rw [h0])

/-- In `ℂ³` there are exactly three minimal central idempotents. -/
theorem ncard_complex_three :
    {z : Fin 3 → ℂ | Ring.IsMinimalCentralIdempotent z}.ncard = 3 := by
  have h : {z : Fin 3 → ℂ | Ring.IsMinimalCentralIdempotent z} =
      Set.range fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℂ) := by
    ext z
    rw [Set.mem_ofPred_eq, pi_iff, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  have hinj : Function.Injective fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℂ) := fun i j hij => by
    by_contra hne
    have : (Pi.single i 1 : Fin 3 → ℂ) i = (Pi.single j 1 : Fin 3 → ℂ) i := congrFun hij i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    exact one_ne_zero this
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

/-- In the algebra of square matrices of a given non-zero size over a field, which is not
commutative from size two on, the unit is a minimal central idempotent: the central idempotents
are `0` and `1`. -/
theorem one_matrix {n K : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Field K] :
    Ring.IsMinimalCentralIdempotent (1 : Matrix n n K) := by
  refine ⟨IsIdempotentElem.one, Set.one_mem_center, one_ne_zero, fun e he hec => ?_⟩
  rw [Matrix.center_eq_range] at hec
  obtain ⟨c, rfl⟩ := hec
  have hc : c * c = c := Matrix.scalar_inj.1 ((map_mul (Matrix.scalar n) c c).trans he.eq)
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with h | h
  · exact .inl (by rw [h, map_zero, zero_mul])
  · exact .inr (by rw [h, map_one, one_mul])

/-- The matrix unit `E₁₁` of the complex `2 × 2` matrices is a non-zero idempotent whose product
with every central idempotent is zero or `E₁₁`. It is not central, so it is not a minimal central
idempotent. -/
theorem not_matrixUnit :
    IsIdempotentElem (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 ∧
      (∀ e : Matrix (Fin 2) (Fin 2) ℂ, IsIdempotentElem e → e ∈ Set.center _ →
        e * !![1, 0; 0, 0] = 0 ∨ e * !![1, 0; 0, 0] = !![1, 0; 0, 0]) ∧
      ¬ Ring.IsMinimalCentralIdempotent (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], fun h => ?_,
    fun e he hec => ?_, fun h => ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp at this
  · rcases one_matrix.mul_eq e he hec with h | h
    · rw [mul_one] at h
      exact .inl (by rw [h, zero_mul])
    · rw [mul_one] at h
      exact .inr (by rw [h, one_mul])
  · have h1 := Semigroup.mem_center_iff.1 h.mem_center
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    have := congrFun (congrFun h1 0) 1
    simp [Matrix.mul_apply] at this

/-- The minimal central idempotents of `M₂(ℂ) × ℂ`, a sum of two matrix algebras, are the units
`(1, 0)` and `(0, 1)` of the two summands. -/
theorem matrix_prod :
    Ring.IsMinimalCentralIdempotent ((1, 0) : Matrix (Fin 2) (Fin 2) ℂ × ℂ) ∧
      Ring.IsMinimalCentralIdempotent ((0, 1) : Matrix (Fin 2) (Fin 2) ℂ × ℂ) ∧
      ∀ w : Matrix (Fin 2) (Fin 2) ℂ × ℂ, Ring.IsMinimalCentralIdempotent w →
        w = (1, 0) ∨ w = (0, 1) := by
  have h1 : Ring.IsMinimalCentralIdempotent ((1, 0) : Matrix (Fin 2) (Fin 2) ℂ × ℂ) :=
    (prod_mk_zero_iff 1).2 one_matrix
  have h2 : Ring.IsMinimalCentralIdempotent ((0, 1) : Matrix (Fin 2) (Fin 2) ℂ × ℂ) :=
    (prod_zero_mk_iff 1).2 one_complex
  refine ⟨h1, h2, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_of_sum_eq_one (z := ![(1, 0), (0, 1)])
    (fun i => by fin_cases i <;> assumption)
    (by rw [Fin.sum_univ_two]; exact Prod.ext (add_zero 1) (zero_add 1)) hw
  fin_cases i
  · exact .inl hi
  · exact .inr hi

/-- In the integers modulo `6`, which are `ℤ/2 × ℤ/3`, the elements `3` and `4` are minimal
central idempotents, with sum `1` and product `0`, and `1` is not minimal. -/
theorem zmod_six :
    Ring.IsMinimalCentralIdempotent (3 : ZMod 6) ∧ Ring.IsMinimalCentralIdempotent (4 : ZMod 6) ∧
      ¬ Ring.IsMinimalCentralIdempotent (1 : ZMod 6) := by
  have h3 : IsIdempotentElem (3 : ZMod 6) := show (3 : ZMod 6) * 3 = 3 by decide
  have h4 : IsIdempotentElem (4 : ZMod 6) := show (4 : ZMod 6) * 4 = 4 by decide
  refine ⟨⟨h3, Set.center_eq_univ (ZMod 6) ▸ Set.mem_univ _, by decide, fun e he _ => ?_⟩,
    ⟨h4, Set.center_eq_univ (ZMod 6) ▸ Set.mem_univ _, by decide, fun e he _ => ?_⟩,
    fun h => ?_⟩
  · have h : ∀ e : ZMod 6, e * e = e → e * 3 = 0 ∨ e * 3 = 3 := by decide
    exact h e he
  · have h : ∀ e : ZMod 6, e * e = e → e * 4 = 0 ∨ e * 4 = 4 := by decide
    exact h e he
  · rcases h.mul_eq 3 h3 (Set.center_eq_univ (ZMod 6) ▸ Set.mem_univ _) with h0 | h0
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)

end Examples

end RingMinimalCentralIdempotentSanity
