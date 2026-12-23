import Canon.BMW.MinusTrace
import Canon.Lemmas.BMW.MinusTrace
import Canon.Lemmas.BMW.MinusBracket
import Canon.Lemmas.BMW.MinusPlus
import Canon.Lemmas.BMW.MinusTraceComm
import Canon.BMW.Tower
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Tests for the Markov trace on the Birman–Wenzl–Murakami algebras

* The tower: the standard maps `incl` send generators to generators, they are the only algebra
  maps that do, and under the isomorphism with the plus form they are the maps
  `BMWAlgebraB.incl` (`plusFormEquiv_incl`).
* The algebras `D_n(r, q)`: the relations of Tuba and Wenzl hold in
  `BWMAlgebra K r d (q⁻¹ - q) n` (`wenzl_relations`), and the parameters satisfy the condition of
  Goodman and Hauschild (`loopValue_condition`).
* What the rules give for every Markov trace: scalars, invariance under the standard maps, the
  Markov property, the value `r⁻¹ / d` on the inverse of a crossing, the values on two and on
  three strands, and uniqueness: the rules fix the Markov trace, on two strands by its values
  there and on every number of strands by induction along the tower (`isMarkovTrace_unique`).
* A real example: for `r = -q³` the trace of the Kauffman bracket, which comes from the
  Temperley–Lieb algebras, is a Markov trace (`isMarkovTrace_bracketTrace`); over `ℚ` with
  `q = 2` it has `d = -17 / 4` and the value `32 / 17` on a crossing.
* What fails: the characters `g ↦ q`, `e ↦ 0` do not form a Markov trace, and a Markov trace is
  not multiplicative, since its value on `E E` is `1`.
-/

namespace BWMAlgebra.MinusTraceSanity

/-! ### The tower -/

section tower

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {m n : ℕ}

/-- The standard map sends each generator to the generator with the same index. -/
theorem incl_generators (h : m ≤ n) (i : Fin (m - 1)) :
    incl lam δ z h (g lam δ z i : BWMAlgebra R lam δ z m) =
        g lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i) ∧
      incl lam δ z h (e lam δ z i) = e lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i) :=
  ⟨incl_g lam δ z h i, incl_e lam δ z h i⟩

/-- The standard map is the only algebra map which sends each generator to the generator with
the same index. -/
theorem existsUnique_incl (h : m ≤ n) :
    ∃! φ : BWMAlgebra R lam δ z m →ₐ[R] BWMAlgebra R lam δ z n,
      (∀ i, φ (g lam δ z i : BWMAlgebra R lam δ z m) =
        g lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i)) ∧
      ∀ i, φ (e lam δ z i) = e lam δ z (Fin.castLE (Nat.sub_le_sub_right h 1) i) :=
  ⟨incl lam δ z h, ⟨incl_g lam δ z h, incl_e lam δ z h⟩, fun _ hφ =>
    algHom_ext (fun i => (hφ.1 i).trans (incl_g lam δ z h i).symm)
      fun i => (hφ.2 i).trans (incl_e lam δ z h i).symm⟩

/-- Under the isomorphism with the plus form of Birman and Wenzl, over a ring with a unit `j` of
square `-1`, the standard maps are the maps `BMWAlgebraB.incl` of the tower of that form. -/
theorem plusFormEquiv_incl (a z j : Rˣ) (hj : (j : R) * j = -1) (h : m ≤ n)
    (x : BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) m) :
    plusFormEquiv a z j hj n
        (incl (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) h x) =
      BMWAlgebraB.incl a z h (plusFormEquiv a z j hj m x) := by
  have hc : (toPlus a z j hj n).comp
      (incl (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) h) =
      (BMWAlgebraB.incl a z h).comp (toPlus a z j hj m) := by
    refine algHom_ext (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_g, toPlus_g, toPlus_g, map_smul,
        BMWAlgebraB.incl, BMWAlgebraB.lift_g]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_e, toPlus_e, toPlus_e, map_neg,
        BMWAlgebraB.incl, BMWAlgebraB.lift_e]
  exact DFunLike.congr_fun hc x

end tower

/-! ### The algebras `D_n(r, q)` -/

section wenzl

variable {K : Type*} [Field K] (r q : Kˣ)

/-- The parameters of `D_n(r, q)` satisfy the condition `λ⁻¹ - λ = z (δ - 1)` of Goodman and
Hauschild, when `q - q⁻¹` is not zero. -/
theorem loopValue_condition (hq : (q : K) - (q : K)⁻¹ ≠ 0) :
    ((r⁻¹ : Kˣ) : K) - r = ((q : K)⁻¹ - q) * (loopValue (r : K) q - 1) := by
  have h1 : loopValue (r : K) q - 1 = ((r : K) - (r : K)⁻¹) / ((q : K) - (q : K)⁻¹) := by
    unfold loopValue
    ring
  have h2 : ((q : K) - (q : K)⁻¹) * (loopValue (r : K) q - 1) = (r : K) - (r : K)⁻¹ := by
    rw [h1, mul_div_cancel₀ _ hq]
  rw [Units.val_inv_eq_inv_val]
  linear_combination h2

/-- A value of the number `d`: for `r = -8` and `q = 2` it is `-17 / 4`. -/
theorem loopValue_rat : loopValue (-8 : ℚ) 2 = -17 / 4 := by
  norm_num [loopValue]

/-- The defining relations of Tuba and Wenzl hold in `BWMAlgebra K r d (q⁻¹ - q) n`:
`(q - q⁻¹) (1 - E_i) = T_i - T_i⁻¹`, `E_i T_i = r⁻¹ E_i`, and `E_i E_i = d E_i`. -/
theorem wenzl_relations (n : ℕ) (i : Fin (n - 1)) :
    ((q : K) - (q : K)⁻¹) • (1 - e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i) =
        (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) -
          ((g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i)⁻¹ :
            (BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n)ˣ) ∧
      e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i *
          (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i :
            BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) =
        ((r⁻¹ : Kˣ) : K) • e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i ∧
      e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i * e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i =
        loopValue (r : K) q • e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i := by
  refine ⟨?_, (relations r _ _).e_mul_g i, (relations r _ _).e_mul_e i⟩
  rw [(relations r _ _).skein i]
  module

/-- The second relation of Tuba and Wenzl, `E_i T_j E_i = r E_i` and `E_i T_j⁻¹ E_i = r⁻¹ E_i`
for neighbours `i`, `j`, when `q - q⁻¹` is not zero. -/
theorem wenzl_relations_neighbour (hq : (q : K) - (q : K)⁻¹ ≠ 0) (n : ℕ) (i j : Fin (n - 1))
    (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i *
          (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) j :
            BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) *
          e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i =
        (r : K) • e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i ∧
      e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i *
          (((g r (loopValue (r : K) q) ((q : K)⁻¹ - q) j)⁻¹ :
            (BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n)ˣ) :
            BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) *
          e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i =
        ((r⁻¹ : Kˣ) : K) • e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i := by
  have hd : Nat.dist i.val j.val = 1 := by unfold Nat.dist; omega
  have hr := relations r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n := n)
  refine ⟨hr.e_g_e i j hd, ?_⟩
  rw [g_inv_eq, mul_sub, sub_mul, hr.e_g_e i j hd, mul_smul_comm, smul_mul_assoc, mul_sub,
    sub_mul, hr.e_e_e i j hd, mul_one, hr.e_mul_e i]
  linear_combination (norm := module) (loopValue_condition r q hq).symm •
    e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i

end wenzl

/-! ### What the rules give -/

section rules

variable {K : Type*} [Field K] {r q : Kˣ}
  {tr tr' : ∀ n : ℕ, BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n →ₗ[K] K}

/-- A Markov trace is the identity on scalars: it is normalised on every algebra of the
tower. -/
theorem isMarkovTrace_algebraMap (h : IsMarkovTrace r q tr) (n : ℕ) (c : K) :
    tr n (algebraMap K (BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) c) = c :=
  h.map_algebraMap n c

/-- A Markov trace does not change under the standard map of the tower, and it has the Markov
property for the last crossing and for the last cup over a cap. -/
theorem isMarkovTrace_incl (h : IsMarkovTrace r q tr) (n : ℕ)
    (A : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1)) :
    tr (n + 2) (incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A) =
        tr (n + 1) A ∧
      tr (n + 2) (incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A *
          (g (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n) :
            BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 2))) =
        tr (n + 1) A * ((r : K) / loopValue (r : K) q) ∧
      tr (n + 2) (incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A *
          e (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n)) =
        tr (n + 1) A * (1 / loopValue (r : K) q) :=
  ⟨h.map_incl n A, h.map_incl_mul_g n A, h.map_incl_mul_e n A⟩

/-- The value of a Markov trace on the inverse of a crossing is `r⁻¹ / d`, when `q - q⁻¹` and
`d` are not zero: the rule that Tuba and Wenzl do not need to state. -/
theorem isMarkovTrace_g_inv (h : IsMarkovTrace r q tr) (hq : (q : K) - (q : K)⁻¹ ≠ 0)
    (hd : loopValue (r : K) q ≠ 0) (n : ℕ) (i : Fin (n - 1)) :
    tr n (((g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i)⁻¹ :
      (BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n)ˣ) :
      BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) =
      (r : K)⁻¹ / loopValue (r : K) q :=
  h.map_g_inv hq hd n i

/-- On three strands: the values of a Markov trace on the products of a generator on the first
two strands with a generator on the last two. -/
theorem isMarkovTrace_three (h : IsMarkovTrace r q tr) :
    tr 3 ((g (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨0, Nat.zero_lt_two⟩ :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 3) *
        (g (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨1, Nat.one_lt_two⟩ :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 3)) =
        ((r : K) / loopValue (r : K) q) ^ 2 ∧
      tr 3 (e (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨0, Nat.zero_lt_two⟩ *
        (g (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨1, Nat.one_lt_two⟩ :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 3)) =
        1 / loopValue (r : K) q * ((r : K) / loopValue (r : K) q) ∧
      tr 3 (e (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨0, Nat.zero_lt_two⟩ *
        e (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨1, Nat.one_lt_two⟩) =
        (1 / loopValue (r : K) q) ^ 2 := by
  have hg : (g (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨0, Nat.zero_lt_two⟩ :
      BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 3) =
      incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ 2)
        (g (n := 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨0, Nat.zero_lt_one⟩ :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 2) :=
    (incl_g r _ _ (Nat.le_succ 2) ⟨0, Nat.zero_lt_one⟩).symm
  have he : e (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨0, Nat.zero_lt_two⟩ =
      incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ 2)
        (e (n := 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨0, Nat.zero_lt_one⟩) :=
    (incl_e r _ _ (Nat.le_succ 2) ⟨0, Nat.zero_lt_one⟩).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hg]
    exact (h.map_incl_mul_g 1 _).trans (by rw [h.map_g, sq])
  · rw [he]
    exact (h.map_incl_mul_g 1 _).trans (by rw [h.map_e])
  · rw [he]
    exact (h.map_incl_mul_e 1 _).trans (by rw [h.map_e, sq])

/-- The rules agree with the relation `E_i T_j E_i = r E_i` on three strands: the product rule
gives the value `tr (E E) * tr T = r / d`, when `d` is not zero, and the relation gives the
value `r * tr E = r / d`. -/
theorem isMarkovTrace_e_g_e (h : IsMarkovTrace r q tr) (hd : loopValue (r : K) q ≠ 0) :
    tr 2 (e (n := 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨0, Nat.zero_lt_one⟩ *
          e (n := 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨0, Nat.zero_lt_one⟩) *
        tr 3 (g (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q) ⟨1, Nat.one_lt_two⟩ :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 3) =
      (r : K) * tr 3 (e (n := 3) r (loopValue (r : K) q) ((q : K)⁻¹ - q)
        ⟨0, Nat.zero_lt_two⟩) := by
  rw [(relations r _ _).e_mul_e, map_smul, h.map_e, h.map_g, h.map_e, smul_eq_mul,
    mul_one_div_cancel hd, one_mul, mul_one_div]

/-- A Markov trace is not multiplicative: its value on `E_i E_i` is `1`, when `d` is not zero,
and not the square `1 / d²` of its value on `E_i`. -/
theorem isMarkovTrace_e_mul_e (h : IsMarkovTrace r q tr) (hd : loopValue (r : K) q ≠ 0) (n : ℕ)
    (i : Fin (n - 1)) :
    tr n (e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i *
      e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i) = 1 := by
  rw [(relations r _ _).e_mul_e, map_smul, h.map_e, smul_eq_mul, mul_one_div_cancel hd]

/-- The value of a Markov trace on the algebra on two strands, which is spanned by `1`, `T` and
`E`. -/
theorem isMarkovTrace_two (h : IsMarkovTrace r q tr) (i : Fin (2 - 1))
    (x : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 2) :
    ∃ a b c : K, x = a • (1 : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 2) +
        b • (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 2) +
        c • e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i ∧
      tr 2 x = a + b * ((r : K) / loopValue (r : K) q) + c * (1 / loopValue (r : K) q) := by
  obtain ⟨a, b, c, rfl⟩ := exists_eq_of_two r (loopValue (r : K) q) ((q : K)⁻¹ - q) i x
  exact ⟨a, b, c, rfl, h.apply_two i a b c⟩

/-- The rules determine a Markov trace on the algebras on at most two strands. -/
theorem isMarkovTrace_unique_of_le_two (h : IsMarkovTrace r q tr) (h' : IsMarkovTrace r q tr')
    {n : ℕ} (hn : n ≤ 2) : tr n = tr' n :=
  h.eq_of_le_two h' hn

/-- The rules fix the Markov trace uniquely: two Markov traces for the same `r` and `q` are
equal, on every number of strands. -/
theorem isMarkovTrace_unique (h : IsMarkovTrace r q tr) (h' : IsMarkovTrace r q tr') :
    tr = tr' :=
  h.eq h'

end rules

/-! ### The trace of the Kauffman bracket, and what fails -/

section examples

variable {K : Type} [Field K] (q : Kˣ)

/-- A Markov trace, for `r = -q³`: the trace of the Kauffman bracket, the Markov trace of the
Temperley–Lieb algebras with loop value `d = -q² - q⁻²` after the map `T_i ↦ q + q⁻¹ e_i`,
`E_i ↦ e_i`, is a Markov trace when `q - q⁻¹` and `d` are not zero. -/
theorem isMarkovTrace_bracketTrace (hq : (q : K) - (q : K)⁻¹ ≠ 0)
    (hd : loopValue ((-q ^ 3 : Kˣ) : K) q ≠ 0) :
    IsMarkovTrace (-q ^ 3 : Kˣ) q
      (bracketTrace q (loopValue ((-q ^ 3 : Kˣ) : K) q) (sq_add_inv_sq_add_loop q hq)) :=
  ⟨bracketTrace_mul_comm q _ _, bracketTrace_one q _ _ hd, bracketTrace_g q _ _ hd,
    bracketTrace_e q _ _ hd, bracketTrace_mul_mul q _ _ hd⟩

/-- Over `ℚ` there is a Markov trace for `q = 2`, `r = -8`. -/
theorem exists_isMarkovTrace_rat :
    ∃ tr, IsMarkovTrace (-Units.mk0 (2 : ℚ) two_ne_zero ^ 3) (Units.mk0 (2 : ℚ) two_ne_zero)
      tr :=
  ⟨_, isMarkovTrace_bracketTrace (Units.mk0 (2 : ℚ) two_ne_zero)
    (by rw [Units.val_mk0]; norm_num)
    (by rw [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_mk0]; norm_num [loopValue])⟩

/-- Every Markov trace over `ℚ` for `q = 2`, `r = -8`, where `d = -17 / 4`, has the value
`32 / 17` at a crossing and `-4 / 17` at a cup over a cap. -/
theorem isMarkovTrace_rat_values (q : ℚˣ) (hq : (q : ℚ) = 2)
    {tr : ∀ n : ℕ, BWMAlgebra ℚ (-q ^ 3 : ℚˣ) (loopValue ((-q ^ 3 : ℚˣ) : ℚ) q)
      ((q : ℚ)⁻¹ - q) n →ₗ[ℚ] ℚ}
    (h : IsMarkovTrace (-q ^ 3 : ℚˣ) q tr) (n : ℕ) (i : Fin (n - 1)) :
    tr n (g (-q ^ 3 : ℚˣ) (loopValue ((-q ^ 3 : ℚˣ) : ℚ) q) ((q : ℚ)⁻¹ - q) i :
        BWMAlgebra ℚ (-q ^ 3 : ℚˣ) (loopValue ((-q ^ 3 : ℚˣ) : ℚ) q) ((q : ℚ)⁻¹ - q) n) =
        32 / 17 ∧
      tr n (e (-q ^ 3 : ℚˣ) (loopValue ((-q ^ 3 : ℚˣ) : ℚ) q) ((q : ℚ)⁻¹ - q) i) = -4 / 17 := by
  have hr : ((-q ^ 3 : ℚˣ) : ℚ) = -8 := by
    rw [Units.val_neg, Units.val_pow_eq_pow_val, hq]
    norm_num
  have hd : loopValue ((-q ^ 3 : ℚˣ) : ℚ) q = -17 / 4 := by
    rw [hr, hq]
    exact loopValue_rat
  refine ⟨?_, ?_⟩
  · rw [h.map_g, hd, hr]
    norm_num
  · rw [h.map_e, hd]
    norm_num

/-- The zero forms are not a Markov trace. -/
theorem not_isMarkovTrace_zero (r : Kˣ) : ¬ IsMarkovTrace r q fun _ => 0 := fun h => by
  have h1 := h.map_one 0
  rw [LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- The characters `T_i ↦ q`, `E_i ↦ 0` are normalised traces on the algebras of the tower, but
they do not form a Markov trace when `d` is not zero: rule (iii) fails. -/
theorem not_isMarkovTrace_heckeChar (r : Kˣ) (hd : loopValue (r : K) q ≠ 0)
    (hz : (q : K) - ((q⁻¹ : Kˣ) : K) = -((q : K)⁻¹ - q)) :
    ¬ IsMarkovTrace r q fun n =>
      (heckeChar r (loopValue (r : K) q) ((q : K)⁻¹ - q) q hz n).toLinearMap := fun h => by
  have h1 := h.map_e 2 ⟨0, Nat.zero_lt_one⟩
  rw [AlgHom.toLinearMap_apply, heckeChar_e] at h1
  exact one_div_ne_zero hd h1.symm

end examples

end BWMAlgebra.MinusTraceSanity
