import Canon.GroupTheory.FreeGroup.MilnorMap
import Canon.Algebra.Lie.BracketKernel
import Canon.Lemmas.GroupTheory.LieClass
import Canon.Lemmas.Algebra.Lie.BracketKernel
import Canon.Lemmas.Tangle.TwoHelixMilnor
import Canon.Lemmas.Tangle.TwoHelixWord
import Canon.Lemmas.Tangle.LongitudeLoop
import Canon.Lemmas.Tangle.ComplementPaths

/-!
# Tests for the Milnor map

The element `FreeGroup.milnorMap K k w = ∑_j a_j ⊗ ℓ_j` determines the class `ℓ_j` of every
`w j` and lies in `H ⊗ L_k(H)`. On families in `F_k` it is additive and depends only on the
classes modulo `F_{k+1}`. Values: the family of trivial longitudes gives zero; the longitudes
`x_1, x_0` of two strings that link once give the symmetric tensor `a_0 ⊗ a_1 + a_1 ⊗ a_0`, which
lies in `D_1(H)`; the family `x_1, 1`, which is not symmetric, gives `a_0 ⊗ a_1`, which does not;
the commutators `[x_2, x_1], [x_0, x_2], [x_1, x_0]`, the longitudes modulo `F_3` of the pure
braid whose closure is the Borromean rings, give the opposite of the cyclic sum
`∑ a_j ⊗ ⁅a_{j+1}, a_{j+2}⁆`, which lies in `D_2(H)` by the Jacobi identity.

The last section feeds it the longitudes of string links, as the source does: on the trivial
string link every family of words for the zero-framed longitudes modulo the second term of the
lower central series gives zero, and on the full twist of two strings with `m` turns every such
family gives `-m` times the symmetric tensor, the linking number of the two strings; for one
turn the words `x_0 x_1⁻¹ x_0⁻¹` and `x_0⁻¹` are such a family, modulo every term. These tests
take the string link property as a hypothesis; in the last two tests it is proved instead, for
the vertical strands and for the full twist with one turn over the points `1/4` and `3/4`, so
that the values `0` and `-(a_0 ⊗ a_1 + a_1 ⊗ a_0) ≠ 0` are values on string links that exist.
-/

namespace FreeGroup.milnorMap.Sanity

open TensorProduct FreeLieAlgebra

variable {K : Type*} [Field K] [CharZero K] {X : Type*} [Fintype X]

/-! ### What the element records -/

/-- The coefficient of `a_j` is the class of `w j`: the element determines the class of every
member of the family. -/
theorem coefficient_eq [DecidableEq X] (k : ℕ) (w : X → FreeGroup X) (j : X) :
    TensorProduct.lid K (FreeLieAlgebra K X)
        (LinearMap.rTensor (FreeLieAlgebra K X) (Finsupp.lapply j) (milnorMap K k w)) =
      lieClass K k (w j) := by
  rw [milnorMap, map_sum, map_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The element lies in `H ⊗ L_k(H)`, for every family. -/
theorem mem_range (k : ℕ) (w : X → FreeGroup X) :
    milnorMap K k w ∈ LinearMap.range
      (LinearMap.lTensor (X →₀ K) (FreeLieAlgebra.gradedPart K X k).subtype) := by
  refine Submodule.sum_mem _ fun j _ => ?_
  exact ⟨Finsupp.single j 1 ⊗ₜ[K] ⟨lieClass K k (w j), lieClass_mem k (w j)⟩, by simp⟩

/-- Value: trivial longitudes give zero. -/
theorem one_eq (k : ℕ) : milnorMap K k (fun _ : X => (1 : FreeGroup X)) = 0 := by
  simp [milnorMap, (leadsIn_one k).lieClass_eq]

/-- On families in `F_{k+1}` the Milnor map is additive: the product of two families goes to
the sum. -/
theorem mul_eq (k : ℕ) {w w' : X → FreeGroup X}
    (hw : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (hw' : ∀ j, w' j ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    milnorMap K (k + 1) (fun j => w j * w' j) =
      milnorMap K (k + 1) w + milnorMap K (k + 1) w' := by
  simp only [milnorMap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [((leadsIn_lieClass k (hw j)).mul (Nat.succ_pos k) (leadsIn_lieClass k (hw' j))).lieClass_eq,
    TensorProduct.tmul_add]

/-- On families in `F_{k+1}` the Milnor map sees only the classes modulo `F_{k+2}`: the element
of a family does not change when its members are multiplied by elements of `F_{k+2}`. -/
theorem mul_eq_of_mem (k : ℕ) {w c : X → FreeGroup X}
    (hw : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (hc : ∀ j, c j ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) :
    milnorMap K (k + 1) (fun j => w j * c j) = milnorMap K (k + 1) w := by
  simp only [milnorMap]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := leadsIn_lieClass (K := K) (k + 1) (hc j)
  have h0 : LeadsIn K X (k + 1) (c j) 0 :=
    ⟨GradedCompletion.degreeGE_antitone _ (Nat.le_succ _) h.1, Submodule.zero_mem _, by
      rw [map_zero, GradedCompletion.mem_degreeGE.mp h.1 (k + 1) (Nat.lt_succ_self _)]⟩
  rw [((leadsIn_lieClass k (hw j)).mul (Nat.succ_pos k) h0).lieClass_eq, add_zero]

/-! ### Two strings -/

/-- Value: the family `x_1, x_0`, the longitudes of two strings that link once, gives the
symmetric tensor `a_0 ⊗ a_1 + a_1 ⊗ a_0`. -/
theorem fin_two_eq :
    milnorMap K 1 ![FreeGroup.of (1 : Fin 2), FreeGroup.of 0] =
      Finsupp.single (0 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (1 : Fin 2) +
        Finsupp.single (1 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (0 : Fin 2) := by
  simp [milnorMap, Fin.sum_univ_two, (leadsIn_of (R := K) (1 : Fin 2)).lieClass_eq,
    (leadsIn_of (R := K) (0 : Fin 2)).lieClass_eq]

/-- The symmetric tensor of two strings that link once lies in `D_1(H)`. -/
theorem fin_two_mem :
    milnorMap K 1 ![FreeGroup.of (1 : Fin 2), FreeGroup.of 0] ∈
      FreeLieAlgebra.bracketKernelB K (Fin 2) 1 := by
  rw [milnorMap]
  refine sum_single_tmul_mem_bracketKernel _ _ _ (fun j _ => lieClass_mem 1 _) ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, (leadsIn_of (R := K) (1 : Fin 2)).lieClass_eq,
    (leadsIn_of (R := K) (0 : Fin 2)).lieClass_eq]
  rw [← lie_skew (FreeLieAlgebra.of K (0 : Fin 2)) (FreeLieAlgebra.of K (1 : Fin 2)),
    neg_add_cancel]

/-- A family that is not symmetric fails: `x_1, 1` gives `a_0 ⊗ a_1`, which is not in `D_1(H)`,
because `⁅a_0, a_1⁆` is not zero. -/
theorem fin_two_not_mem :
    milnorMap K 1 ![FreeGroup.of (1 : Fin 2), 1] ∉ FreeLieAlgebra.bracketKernelB K (Fin 2) 1 := by
  intro h
  have h0 := (mem_bracketKernel_iff_tensorBracket.mp h).2
  rw [milnorMap, map_sum] at h0
  simp [Fin.sum_univ_two, (leadsIn_of (R := K) (1 : Fin 2)).lieClass_eq,
    (leadsIn_one (R := K) (X := Fin 2) 1).lieClass_eq] at h0
  exact lie_of_of_ne_zero (R := K) (by decide : (0 : Fin 2) ≠ 1) h0

/-! ### Three strings -/

/-- Value: the commutators `[x_2, x_1], [x_0, x_2], [x_1, x_0]` of the meridians of three
strings, with `[g, h] = g h g⁻¹ h⁻¹`. These are, modulo `F_3`, the longitudes of the pure braid
on three strings that is the commutator of the full twist of the strings `0, 1` and the full
twist of the strings `1, 2` (its closure is the Borromean rings). They give the opposite of the
cyclic sum `a_0 ⊗ ⁅a_1, a_2⁆ + a_1 ⊗ ⁅a_2, a_0⁆ + a_2 ⊗ ⁅a_0, a_1⁆`. -/
theorem fin_three_eq :
    milnorMap K 2 ![FreeGroup.of (2 : Fin 3) * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹ *
          (FreeGroup.of 1)⁻¹,
        FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 2)⁻¹,
        FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹] =
      -(Finsupp.single (0 : Fin 3) (1 : K) ⊗ₜ[K]
          ⁅FreeLieAlgebra.of K (1 : Fin 3), FreeLieAlgebra.of K (2 : Fin 3)⁆ +
        Finsupp.single (1 : Fin 3) (1 : K) ⊗ₜ[K]
          ⁅FreeLieAlgebra.of K (2 : Fin 3), FreeLieAlgebra.of K (0 : Fin 3)⁆ +
        Finsupp.single (2 : Fin 3) (1 : K) ⊗ₜ[K]
          ⁅FreeLieAlgebra.of K (0 : Fin 3), FreeLieAlgebra.of K (1 : Fin 3)⁆) := by
  simp only [milnorMap, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ((leadsIn_of (R := K) (2 : Fin 3)).commutator (leadsIn_of (1 : Fin 3))).lieClass_eq,
    ((leadsIn_of (R := K) (0 : Fin 3)).commutator (leadsIn_of (2 : Fin 3))).lieClass_eq,
    ((leadsIn_of (R := K) (1 : Fin 3)).commutator (leadsIn_of (0 : Fin 3))).lieClass_eq]
  rw [← lie_skew (FreeLieAlgebra.of K (1 : Fin 3)) (FreeLieAlgebra.of K (2 : Fin 3)),
    ← lie_skew (FreeLieAlgebra.of K (2 : Fin 3)) (FreeLieAlgebra.of K (0 : Fin 3)),
    ← lie_skew (FreeLieAlgebra.of K (0 : Fin 3)) (FreeLieAlgebra.of K (1 : Fin 3)),
    TensorProduct.tmul_neg, TensorProduct.tmul_neg, TensorProduct.tmul_neg]
  abel

/-- The element of the three commutators lies in `D_2(H)`: its bracket vanishes by the Jacobi
identity. -/
theorem fin_three_mem :
    milnorMap K 2 ![FreeGroup.of (2 : Fin 3) * FreeGroup.of 1 * (FreeGroup.of 2)⁻¹ *
          (FreeGroup.of 1)⁻¹,
        FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 2)⁻¹,
        FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹] ∈
      FreeLieAlgebra.bracketKernelB K (Fin 3) 2 := by
  rw [milnorMap]
  refine sum_single_tmul_mem_bracketKernel _ _ _ (fun j _ => lieClass_mem 2 _) ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ((leadsIn_of (R := K) (2 : Fin 3)).commutator (leadsIn_of (1 : Fin 3))).lieClass_eq,
    ((leadsIn_of (R := K) (0 : Fin 3)).commutator (leadsIn_of (2 : Fin 3))).lieClass_eq,
    ((leadsIn_of (R := K) (1 : Fin 3)).commutator (leadsIn_of (0 : Fin 3))).lieClass_eq]
  rw [← lie_skew (FreeLieAlgebra.of K (2 : Fin 3)) (FreeLieAlgebra.of K (1 : Fin 3)),
    ← lie_skew (FreeLieAlgebra.of K (0 : Fin 3)) (FreeLieAlgebra.of K (2 : Fin 3)),
    ← lie_skew (FreeLieAlgebra.of K (1 : Fin 3)) (FreeLieAlgebra.of K (0 : Fin 3)),
    lie_neg, lie_neg, lie_neg, ← neg_add, ← neg_add, lie_jacobi, neg_zero]

/-! ### The longitudes of a string link -/

/-- The Milnor map of degree one of the trivial string link: for every family of words that
represent the zero-framed longitudes of the vertical strings modulo the second term of the lower
central series of the group of the string link, the element is zero. Such families exist: the
trivial words are one (`TangleB.isZeroFramedLongitudeWord_verticalStrands_one`). -/
theorem verticalStrands_eq_zero {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hL : (TangleB.verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p)
    {w : Fin n → FreeGroup (Fin n)} (hw : ∀ j, hL.IsZeroFramedLongitudeWord 1 j (w j)) :
    milnorMap K 1 w = 0 := by
  rw [milnorMap_one_eq_sum]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  have h0 : FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) (w j)) = 0 := by
    by_cases hij : i = j
    · subst hij
      have h1 := (hw i).1
      rwa [FreeGroup.lift_ofAdd_eq] at h1
    · have h1 := TangleB.verticalStrands_lift_of_isZeroFramedLongitudeWord hL hij le_rfl (hw j)
      rw [FreeGroup.lift_ofAdd_eq] at h1
      exact Multiplicative.ofAdd.injective h1
  rw [h0, zero_smul]

/-- The Milnor map of degree one of the full twist of two strings with `m` turns, whose strings
have linking number `-m`: for every family of words that represent the zero-framed longitudes of
the two strings modulo the second term of the lower central series of the group of the string
link, the element is `-m` times the symmetric tensor `a_0 ⊗ a_1 + a_1 ⊗ a_0`. -/
theorem twoHelix_eq {h : ℝ} {hh : 0 < h} {a : ℝ} {ha : Real.sin a = 0} {m : ℤ}
    (ham : a = m * (2 * Real.pi)) {p : Fin 2 → ℝ}
    (hL : (TangleB.twoHelix h hh a ha).IsStringLink p) {w : Fin 2 → FreeGroup (Fin 2)}
    (hw : ∀ j, hL.IsZeroFramedLongitudeWord 1 j (w j)) :
    milnorMap K 1 w =
      -(m : K) • (Finsupp.single (0 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (1 : Fin 2) +
        Finsupp.single (1 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (0 : Fin 2)) :=
  TangleB.milnorMap_one_twoHelix ham hL hw

/-- The Milnor map of degree one of the full twist of two strings lies in `D_1(H)`. -/
theorem twoHelix_mem {h : ℝ} {hh : 0 < h} {a : ℝ} {ha : Real.sin a = 0} {m : ℤ}
    (ham : a = m * (2 * Real.pi)) {p : Fin 2 → ℝ}
    (hL : (TangleB.twoHelix h hh a ha).IsStringLink p) {w : Fin 2 → FreeGroup (Fin 2)}
    (hw : ∀ j, hL.IsZeroFramedLongitudeWord 1 j (w j)) :
    milnorMap K 1 w ∈ FreeLieAlgebra.bracketKernelB K (Fin 2) 1 := by
  rw [twoHelix_eq ham hL hw, ← fin_two_eq]
  exact Submodule.smul_mem _ _ fin_two_mem

/-- Such families exist. For the full twist of two strings with one turn, the words
`x_j (x_0 x_1)⁻¹`, that is `x_0 x_1⁻¹ x_0⁻¹` and `x_0⁻¹`, represent the zero-framed longitudes
of the two strings modulo every term of the lower central series of the group of the string
link, and the Milnor map of degree one on them is the opposite of the symmetric tensor
`a_0 ⊗ a_1 + a_1 ⊗ a_0`. -/
theorem twoHelix_word_eq {h : ℝ} {hh : 0 < h} {p : Fin 2 → ℝ}
    (hL : (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi).IsStringLink p) :
    (∀ k j, hL.IsZeroFramedLongitudeWord k j
      (FreeGroup.of j * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹)) ∧
    milnorMap K 1 (fun j : Fin 2 => FreeGroup.of j * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹) =
      -(Finsupp.single (0 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (1 : Fin 2) +
        Finsupp.single (1 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (0 : Fin 2)) := by
  refine ⟨fun k j => TangleB.isZeroFramedLongitudeWord_mul_inv_twoHelix hL k j, ?_⟩
  rw [twoHelix_eq (m := 1) (by push_cast; ring) hL fun j =>
    TangleB.isZeroFramedLongitudeWord_mul_inv_twoHelix hL 1 j]
  push_cast
  module

/-! ### String links that are constructed, not assumed -/

/-- The vertical strands over distinct points `p i` of the open unit interval, in the box of unit
width, are a string link over these points. -/
theorem isStringLink_verticalStrands {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    (TangleB.verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p :=
  ⟨rfl, fun i => ⟨by simp [TangleB.verticalStrands_arc], by simp [TangleB.verticalStrands_arc]⟩⟩

/-- The full twist of two strands with one turn is a string link over the points `1/4` and
`3/4`. -/
theorem isStringLink_twoHelix (h : ℝ) (hh : 0 < h) :
    (TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi).IsStringLink ![1 / 4, 3 / 4] := by
  refine ⟨rfl, fun i => ⟨?_, ?_⟩⟩
  · fin_cases i <;> simp [TangleB.twoHelix_arc, TangleB.twoHelixRadius] <;> norm_num
  · fin_cases i <;> simp [TangleB.twoHelix_arc, TangleB.twoHelixRadius] <;> norm_num

/-- The Milnor map of the trivial string link, with nothing assumed: the vertical strands over
the points `p i`, each descending at constant speed, are a string link, the trivial words
represent their zero-framed longitudes modulo every term of the
lower central series, the Milnor map of every degree on the trivial words is zero, and in
degree one it is zero on every family of words for the longitudes. -/
theorem verticalStrands_milnorMap {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T : TangleB n 0, T.height = h ∧ (∀ i t, T.arc i t = (p i, 0, h * (1 - t))) ∧
      ∃ hL : T.IsStringLink p,
        (∀ k j, hL.IsZeroFramedLongitudeWord k j 1) ∧
        (∀ k, milnorMap K k (fun _ : Fin n => (1 : FreeGroup (Fin n))) = 0) ∧
        ∀ w : Fin n → FreeGroup (Fin n), (∀ j, hL.IsZeroFramedLongitudeWord 1 j (w j)) →
          milnorMap K 1 w = 0 := by
  refine ⟨TangleB.verticalStrands 1 h one_pos hh p hp hpw, rfl,
    TangleB.verticalStrands_arc 1 h one_pos hh p hp hpw,
    isStringLink_verticalStrands h hh p hp hpw, fun k j => ⟨_root_.map_one _, 1, _,
    TangleB.isParallel_verticalStrands h hh p hp hpw j one_pos le_rfl, ?_⟩, fun k => one_eq k,
    fun _ hw => verticalStrands_eq_zero h hh p hp hpw _ hw⟩
  rw [_root_.map_one, inv_one, one_mul, TangleB.IsStringLink.fromPath_longitudeLoop_eq_one _ _
    (fun _ => neg_neg_of_pos one_pos)
    fun _ hq => (TangleB.verticalStrands_carrier_snd h hh p hp hpw hq).ge, MulOpposite.op_one]
  exact Subgroup.one_mem _

/-- The Milnor map of the full twist of two strings with one turn, with nothing assumed: the
two strands that wind once around the axis `x = 1/2`, `y = 0` at the distance `1/4` while they
descend are a string link over `1/4` and `3/4`, the words `x_0 x_1⁻¹ x_0⁻¹` and `x_0⁻¹` represent
its zero-framed longitudes modulo every term of the lower central series, and the Milnor map of
degree one takes every family of words for the longitudes modulo the second term, this one
among them, to the opposite of the symmetric tensor `a_0 ⊗ a_1 + a_1 ⊗ a_0`, an element of
`D_1(H)` that is not zero. -/
theorem fullTwist_milnorMap (h : ℝ) (hh : 0 < h) :
    ∃ T : TangleB 2 0, T.height = h ∧
      (∀ t, T.arc 0 t = (1 / 2 + -(1 / 4) * Real.cos (2 * Real.pi * t),
        -(1 / 4) * Real.sin (2 * Real.pi * t), h * (1 - t))) ∧
      (∀ t, T.arc 1 t = (1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * t),
        1 / 4 * Real.sin (2 * Real.pi * t), h * (1 - t))) ∧
      ∃ hL : T.IsStringLink ![1 / 4, 3 / 4],
        (∀ k j, hL.IsZeroFramedLongitudeWord k j
          (FreeGroup.of j * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹)) ∧
        ∀ w : Fin 2 → FreeGroup (Fin 2), (∀ j, hL.IsZeroFramedLongitudeWord 1 j (w j)) →
          milnorMap K 1 w =
              -(Finsupp.single (0 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (1 : Fin 2) +
                Finsupp.single (1 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (0 : Fin 2)) ∧
            milnorMap K 1 w ∈ FreeLieAlgebra.bracketKernelB K (Fin 2) 1 ∧
            milnorMap K 1 w ≠ 0 := by
  refine ⟨TangleB.twoHelix h hh (2 * Real.pi) Real.sin_two_pi, rfl,
    fun t => by simp [TangleB.twoHelix_arc, TangleB.twoHelixRadius],
    fun t => by simp [TangleB.twoHelix_arc, TangleB.twoHelixRadius],
    isStringLink_twoHelix h hh,
    fun k j => TangleB.isZeroFramedLongitudeWord_mul_inv_twoHelix _ k j, fun w hw => ?_⟩
  have hval : milnorMap K 1 w =
      -(Finsupp.single (0 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (1 : Fin 2) +
        Finsupp.single (1 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (0 : Fin 2)) := by
    rw [twoHelix_eq (m := 1) (by push_cast; ring) (isStringLink_twoHelix h hh) hw]
    push_cast
    module
  refine ⟨hval, twoHelix_mem (m := 1) (by push_cast; ring) (isStringLink_twoHelix h hh) hw, ?_⟩
  intro h0
  have h1 := coefficient_eq (K := K) 1 w (0 : Fin 2)
  have h2 := h1
  rw [h0, map_zero, map_zero] at h1
  rw [twoHelix_eq (m := 1) (by push_cast; ring) (isStringLink_twoHelix h hh) hw] at h2
  simp only [Int.cast_one, map_smul, map_add, LinearMap.rTensor_tmul, Finsupp.lapply_apply,
    TensorProduct.lid_tmul, Finsupp.single_eq_same, one_smul] at h2
  rw [Finsupp.single_eq_of_ne (by decide), zero_smul, add_zero, ← h1, neg_smul, one_smul,
    neg_eq_zero] at h2
  exact FreeLieAlgebra.of_ne_zero (R := K) (1 : Fin 2) h2

end FreeGroup.milnorMap.Sanity
