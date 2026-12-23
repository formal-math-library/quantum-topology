/-
Tests for the Kashiwara–Vergne problem of type `(0, n + 1)`.
-/
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.GoldmanTuraev.Centre.Duflo
import Canon.Lemmas.GoldmanTuraev.Solutions.BchList
import Canon.Lemmas.GoldmanTuraev.Solutions.Conjugator
import Canon.Lemmas.GoldmanTuraev.Solutions.DufloTwoLetters
import Canon.Lemmas.GoldmanTuraev.Solutions.Iterated
import Canon.Lemmas.GoldmanTuraev.Solutions.NonHomomorphic
import Canon.Lemmas.KashiwaraVergne.DufloDegreeFour
import Canon.Lemmas.KashiwaraVergne.DufloDegreeTwo
import Canon.Lemmas.KashiwaraVergne.DufloUnique
import Canon.Lemmas.KashiwaraVergne.JacCocycle
import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Lemmas.KashiwaraVergne.SolutionExists

/-!
# Tests for the Kashiwara–Vergne problem of type `(0, n + 1)`

* The tangential derivations are all tuples of Lie series: the normalised ones and the tuples
  `c xᵢ`, uniquely; they are closed under the bracket of `tder(A)`, which `ρ` carries to the
  commutator, and the latter are those that act by zero, and are central. The bracket of `(y, 0)`
  and `(0, x)` is `([x, y], [x, y])`.
* The Jacobian is the class of the series of `KV.jac`, the last letters taken off: zero on the
  identity, `c |x₁ + ⋯ + xₙ|` on the tuples `c xᵢ`, and for the tuple `([x, y], 0)` the
  coefficient `-1` on `|x y|`, `1` on `|x y x y|` and `-4/3` on `|x y x y x y|`.  It satisfies
  `j(F⁻¹) = -F⁻¹ · j(F)`, and on Lie series the Jacobian of first letters is minus its antipode.
* `log (e^{x₁} ⋯ e^{xₙ})` is the nested Campbell–Hausdorff series, with the linear term
  `x₁ + ⋯ + xₙ` and the coefficients `±1/2` in degree two.
* The identity has a Duflo function and solves the problem in one letter only.  The tuple
  `(x y + y x, 0)` has the Duflo function `z²/2`; `(x, y)` and `([x, y], 0)` have none.
* For a solution the second equation says that `j(F)` is
  `|∑ h(xᵢ) - h(log (e^{x₁} ⋯ e^{xₙ}))|`; so a solution in the sense of Alekseev and Torossian
  is a solution here, and its `j(F)` is no `|h(x) + h(y) - h(x + y)|`.
* The iterated inverse is inverse to `F` for two letters and to `F^{2,3} F^{1,23}` for three.
* There are solutions in every number of letters.
* On the group of tuples, with the product `(F G)ₖ = Fₖ · F(Gₖ)` of conjugators, the Jacobian is
  a cocycle with linear term the divergence, and it is natural.  The tuples `c xₖ` act trivially
  and are not the unit; of the tuples with one automorphism one at most is a solution.
* In two letters the solutions are those of Alekseev and Torossian, with `h₂ = -1/48` and
  `h₄ = 1/5760`.
-/

noncomputable section

namespace GoldmanTuraev.KashiwaraVergneSanity

open KV GradedCompletion Finset

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
/-- Signs leave products of series. -/
private theorem neg_mul' (a b : Ass K (Fin n)) : -a * b = -(a * b) ∧ a * -b = -(a * b) :=
  ⟨neg_mul a b, mul_neg a b⟩

omit [CharZero K] in
/-- The powers of the derivation of the opposite tuple. -/
private theorem tupleDer_neg_pow (u : Fin n → Ass K (Fin n)) (m : ℕ) (f : Ass K (Fin n)) :
    (tupleDer (-u) ^ m) f = (-1 : K) ^ m • (tupleDer u ^ m) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (tupleDer (-u)), Module.End.mul_apply, ih, map_smul, tupleDer_neg,
      LinearMap.neg_apply, pow_succ' (tupleDer u), Module.End.mul_apply, pow_succ, mul_smul,
      neg_one_smul]

/-! ### Tangential derivations -/

omit [CharZero K] in
/-- Membership is that of every component in the Lie series. -/
theorem mem_tangentialDerivations_iff {u : Fin n → Ass K (Fin n)} :
    u ∈ tangentialDerivations K n ↔ ∀ i, u i ∈ lie K (Fin n) :=
  GoldmanTuraev.mem_tangentialDerivations_iff

omit [CharZero K] in
/-- The tuple `(x, 0)`, which acts by zero, is one. -/
theorem gen_mem_tangentialDerivations :
    (![Ass.gen 0, 0] : Fin 2 → Ass K (Fin 2)) ∈ tangentialDerivations K 2 :=
  mem_tangentialDerivations_iff.2 (Fin.forall_fin_two.2 ⟨gen_mem_lie 0, (lie K (Fin 2)).zero_mem⟩)

/-- The symmetric tuple `(x y + y x, 0)` is none. -/
theorem symTuple_not_mem_tangentialDerivations :
    (![Ass.gen 0 * Ass.gen 1 + Ass.gen 1 * Ass.gen 0, 0] : Fin 2 → Ass K (Fin 2)) ∉
      tangentialDerivations K 2 := fun h => by
  have e := congrArg (Ass.coeff [0, 1])
    (Ass.antipode_of_mem_lie (mem_tangentialDerivations_iff.1 h 0))
  simp [Ass.coeff_antipode, Ass.coeff_mul, Finset.sum_range_succ, Ass.coeff_gen] at e
  norm_num at e

omit [CharZero K] in
/-- They are closed under the bracket, and `ρ` carries the bracket to the commutator. -/
theorem bracket_mem_tangentialDerivations {u v : Fin n → Ass K (Fin n)}
    (hu : u ∈ tangentialDerivations K n) (hv : v ∈ tangentialDerivations K n) :
    letI : LieRing (Fin n → Ass K (Fin n)) := tderLieRing
    ⁅u, v⁆ ∈ tangentialDerivations K n ∧
      tupleDer ⁅u, v⁆ = tupleDer u * tupleDer v - tupleDer v * tupleDer u :=
  letI : LieRing (Fin n → Ass K (Fin n)) := tderLieRing
  letI : LieAlgebra K (Fin n → Ass K (Fin n)) := { lie_smul := tderLieRing_lie_smul }
  ⟨(tangentialDerivations K n).lie_mem hu hv, (tupleDer_mul_sub_mul u v).symm⟩

omit [CharZero K] in
/-- The bracket of all tuples satisfies the Jacobi identity, and `ρ` is a homomorphism on them. -/
theorem tder_jacobi_and_rho (u v w : Fin n → Ass K (Fin n)) :
    letI : LieRing (Fin n → Ass K (Fin n)) := tderLieRing
    ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅w, u⁆⁆ + ⁅w, ⁅u, v⁆⁆ = 0 ∧
      tupleDer ⁅u, v⁆ = ⁅tupleDer u, tupleDer v⁆ :=
  letI : LieRing (Fin n → Ass K (Fin n)) := tderLieRing
  ⟨lie_jacobi u v w, (tupleDer_mul_sub_mul u v).symm⟩

omit [CharZero K] in
/-- The bracket of `(y, 0)` and `(0, x)` is `([x, y], [x, y])`, their commutator by components
being zero: each derivation acts on the entry of the other tuple. -/
theorem lie_gen_tuples :
    letI : LieRing (Fin 2 → Ass K (Fin 2)) := tderLieRing
    ⁅(![Ass.gen 1, 0] : Fin 2 → Ass K (Fin 2)), (![0, Ass.gen 0] : Fin 2 → Ass K (Fin 2))⁆ =
      ![Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0,
        Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0] := by
  funext i
  change tupleDer _ _ - tupleDer _ _ + _ = _
  fin_cases i <;> simp [tupleDer_gen]

omit [CharZero K] in
/-- The tuples `c xᵢ`, which `ρ` kills, are central in `tder(A)`: the action of the other
derivation on `c xᵢ` cancels the commutator. -/
theorem lie_smul_gen_eq_zero (c : Fin n → K) (v : Fin n → Ass K (Fin n)) :
    letI : LieRing (Fin n → Ass K (Fin n)) := tderLieRing
    ⁅(fun i => c i • Ass.gen i : Fin n → Ass K (Fin n)), v⁆ = 0 := by
  have h : tupleDer (fun i => c i • Ass.gen i : Fin n → Ass K (Fin n)) = 0 :=
    (tupleDer_eq_zero_iff fun i => (lie K (Fin n)).smul_mem _ (gen_mem_lie i)).2
      fun i => ⟨c i, rfl⟩
  funext i
  change tupleDer _ _ - tupleDer _ _ + _ = (0 : Ass K (Fin n))
  simp [h, tupleDer_gen, smul_sub]

omit [CharZero K] in
/-- The normalised tuples of `KV.tder` are among them. -/
theorem tder_le_tangentialDerivations : tder K n ≤ tangentialDerivations K n :=
  fun _ hu => mem_tangentialDerivations_iff.2 fun i => (mem_tder_iff.1 hu i).1

omit [CharZero K] in
/-- Each is in exactly one way a normalised tuple and one of the tuples `c xᵢ`. -/
theorem existsUnique_sub_smul_gen_mem_tder {u : Fin n → Ass K (Fin n)}
    (hu : u ∈ tangentialDerivations K n) :
    ∃! c : Fin n → K, (fun i => u i - c i • Ass.gen i) ∈ tder K n := by
  refine ⟨fun i => Ass.coeff [i] (u i), mem_tder_iff.2 fun i =>
    ⟨sub_mem (mem_tangentialDerivations_iff.1 hu i)
      ((lie K (Fin n)).smul_mem _ (gen_mem_lie i)), by simp [Ass.coeff_gen]⟩,
    fun c hc => funext fun i => ?_⟩
  have e := (mem_tder_iff.1 hc i).2
  simp [Ass.coeff_gen, sub_eq_zero] at e
  exact e.symm

omit [CharZero K] in
/-- Those that act by zero are the tuples `c xᵢ`. -/
theorem tupleDer_eq_zero_iff_of_mem {u : Fin n → Ass K (Fin n)}
    (hu : u ∈ tangentialDerivations K n) :
    tupleDer u = 0 ↔ ∀ i, ∃ c : K, u i = c • Ass.gen i :=
  tupleDer_eq_zero_iff (mem_tangentialDerivations_iff.1 hu)

/-! ### The Jacobian -/

/-- The Jacobian is the class of the series of the Jacobian of `KV.jac`. -/
theorem jacobian_eq_jacRep (u : Fin n → Ass K (Fin n)) :
    jacobian u = Ass.cyclicClass (jacRep u) :=
  jacobian_eq_cyclicClass_jacRep u

/-- A representative of `KV.jac` without constant term gives the Jacobian. -/
theorem jacobian_eq_of_jac {u : Fin n → Ass K (Fin n)} {f : Ass K (Fin n)}
    (h : jac u = tr.mk f) (h0 : Ass.coeff [] f = 0) : jacobian u = Ass.cyclicClass f :=
  (jacobian_eq_cyclicClass_jacRep u).trans
    (cyclicClass_eq_of_mk_eq (by rw [← jac_eq_mk_jacRep, h]) (by rw [coeff_nil_jacRep, h0]))

/-- The Jacobian of first letters of a tuple of Lie series is minus its antipode. -/
theorem leftJacobian_eq {u : Fin n → Ass K (Fin n)} (hu : ∀ k, u k ∈ lie K (Fin n))
    (c : Cycle (Fin n)) :
    leftJacobian u c = -((-1 : K) ^ c.length * jacobian u c.reverse) := by
  rw [leftJacobian_eq_neg_cyclicClass_antipode hu, Pi.neg_apply,
    Ass.cyclicClass_antipode_apply, jacobian_eq_cyclicClass_jacRep]

/-- The cocycle rule for the inverse: `j(F⁻¹) = -F⁻¹ · j(F)`. -/
theorem jacobian_inverse {u : Fin n → Ass K (Fin n)} (hu : u ∈ tder K n) :
    jacobian (-u) = -Ass.cyclicClass (tanExp (-u) (jacRep u)) :=
  jacobian_neg hu

/-- The Jacobian of the identity is zero. -/
theorem jacobian_zero : jacobian (0 : Fin n → Ass K (Fin n)) = 0 := by
  rw [jacobian]
  have : (fun m : ℕ => ((m + 1).factorial : K)⁻¹ • (tupleDer (0 : Fin n → Ass K (Fin n)) ^ m)
      (∑ k, Ass.gen k * Ass.partialDeriv k ((0 : Fin n → Ass K (Fin n)) k))) = 0 := by
    funext m
    simp
  rw [this, map_zero, map_zero]

/-- The tuples `c xᵢ`, which act trivially, have Jacobian `c |x₁ + ⋯ + xₙ|`. -/
theorem jacobian_smul_gen (c : K) :
    jacobian (fun i : Fin n => c • Ass.gen i) =
      c • Ass.cyclicClass (∑ i : Fin n, (Ass.gen i : Ass K (Fin n))) := by
  have hz : tupleDer (fun i : Fin n => c • (Ass.gen i : Ass K (Fin n))) = 0 :=
    (tupleDer_eq_zero_iff fun k => (lie K (Fin n)).smul_mem c (gen_mem_lie k)).2 fun i => ⟨c, rfl⟩
  have hp : ∀ k : Fin n, Ass.partialDeriv k (Ass.gen k : Ass K (Fin n)) = 1 := fun k =>
    Ass.ext fun w => by
      rw [Ass.coeff_partialDeriv, Ass.coeff_gen, Ass.coeff_one]
      simp
  have hs : ∑ k : Fin n, Ass.gen k * Ass.partialDeriv k (c • (Ass.gen k : Ass K (Fin n))) =
      c • ∑ i : Fin n, Ass.gen i := by
    simp [hp, Finset.smul_sum]
  rw [jacobian, hs, hz, ← map_smul]
  refine congrArg _ (Ass.ext fun w => ?_)
  rw [Ass.coeff_sum, sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [zero_pow hm]
    simp
  · simp

/-- The tuple `([x, y], 0)`. -/
def lieTuple (K : Type*) [Field K] : Fin 2 → Ass K (Fin 2) :=
  ![Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0, 0]

omit [CharZero K] in
/-- Its divergence is `-|x y|`. -/
theorem lieTuple_div :
    ∑ k, Ass.gen k * Ass.partialDeriv k (lieTuple K k) = -(Ass.gen 0 * Ass.gen 1) := by
  refine Ass.ext fun w => ?_
  rcases w with - | ⟨y, - | ⟨z, - | ⟨t, w⟩⟩⟩
  · simp [Ass.coeff_gen_mul, Fin.sum_univ_two, lieTuple]
  all_goals fin_cases y
  all_goals simp [Ass.coeff_gen_mul, Fin.sum_univ_two, lieTuple, Ass.coeff_partialDeriv,
    Ass.coeff_gen]

omit [CharZero K] in
/-- The powers of its derivation on `x y` start in degree `2 + 2 m`. -/
theorem lieTuple_pow_coeff {w : List (Fin 2)} {m : ℕ} (h : w.length < 2 + m * 2) :
    Ass.coeff w ((tupleDer (lieTuple K) ^ m) (Ass.gen 0 * Ass.gen 1)) = 0 := by
  have h11 : ∀ i j : Fin 2, (Ass.gen i * Ass.gen j : Ass K (Fin 2)) ∈
      degreeGE (FreeAlgebra.gradedPart K (Fin 2)) 2 := fun i j =>
    Ass.mul_mem_degreeGE (m := 1) (n := 1) (Ass.gen_mem_degreeGE_one i) (Ass.gen_mem_degreeGE_one j)
  have hu : ∀ k, lieTuple K k ∈ degreeGE (FreeAlgebra.gradedPart K (Fin 2)) 2 :=
    Fin.forall_fin_two.2 ⟨Submodule.sub_mem _ (h11 0 1) (h11 1 0), Submodule.zero_mem _⟩
  have hp := tupleDer_pow_mem_degreeGE_mul (lieTuple K) hu m (h11 0 1)
  exact Ass.mem_degreeGE_iff_coeff.1 hp w h

/-- For `([x, y], 0)` the Jacobian has the coefficient `-1` on `|x y|`. -/
theorem jacobian_lie_xy : jacobian (lieTuple K) ↑([0, 1] : List (Fin 2)) = -1 := by
  have hl : (↑([0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 1], [1, 0]} := by decide
  have key : ∀ w : List (Fin 2), w.length = 2 →
      Ass.coeff w (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
        (tupleDer (lieTuple K) ^ m) (∑ k, Ass.gen k * Ass.partialDeriv k (lieTuple K k))) =
      -Ass.coeff w (Ass.gen 0 * Ass.gen 1) := fun w hw => by
    rw [Ass.coeff_sum, lieTuple_div, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm
      rw [map_neg, map_smul, map_neg, lieTuple_pow_coeff (by omega), neg_zero, smul_zero]
    · simp
  rw [jacobian, Ass.cyclicClass_apply, hl, Finset.sum_pair (by decide), key _ rfl, key _ rfl]
  simp [Ass.coeff_gen_mul, Ass.coeff_gen]

/-- It has the coefficient `1` on `|x y x y|`: the second term is `u · div u / 2`. -/
theorem jacobian_lie_xyxy : jacobian (lieTuple K) ↑([0, 1, 0, 1] : List (Fin 2)) = 1 := by
  have hl : (↑([0, 1, 0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 1, 0, 1], [1, 0, 1, 0]} := by decide
  have h1 : tupleDer (lieTuple K) (Ass.gen 0 * Ass.gen 1) =
      (Ass.gen 0 * (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0) -
        (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0) * Ass.gen 0) * Ass.gen 1 := by
    rw [tupleDer_mul, tupleDer_gen, tupleDer_gen]
    simp [lieTuple]
  have key : ∀ w : List (Fin 2), w.length = 4 →
      Ass.coeff w (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
        (tupleDer (lieTuple K) ^ m) (∑ k, Ass.gen k * Ass.partialDeriv k (lieTuple K k))) =
      -(Ass.coeff w (Ass.gen 0 * Ass.gen 1) +
        2⁻¹ * Ass.coeff w (tupleDer (lieTuple K) (Ass.gen 0 * Ass.gen 1))) := fun w hw => by
    rw [Ass.coeff_sum, lieTuple_div, Finset.sum_eq_add 0 1 (by norm_num)]
    · simp
      ring
    · intro m _ hm
      rw [map_neg, map_smul, map_neg, lieTuple_pow_coeff (by omega), neg_zero, smul_zero]
    · simp
    · simp [hw]
  rw [jacobian, Ass.cyclicClass_apply, hl, Finset.sum_pair (by decide), key _ rfl, key _ rfl, h1]
  simp [Ass.coeff_gen_mul, Ass.coeff_mul_gen, Ass.coeff_gen, sub_mul, mul_sub, map_sub]
  norm_num

/-- It has the coefficient `-4/3` on `|x y x y x y|`: the third term is `u · u · div u / 6`. -/
theorem jacobian_lie_xyxyxy :
    jacobian (lieTuple K) ↑([0, 1, 0, 1, 0, 1] : List (Fin 2)) = -(4 / 3) := by
  have hl : (↑([0, 1, 0, 1, 0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0]} := by decide
  have key : ∀ w : List (Fin 2), w.length = 6 →
      Ass.coeff w (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
        (tupleDer (lieTuple K) ^ m) (∑ k, Ass.gen k * Ass.partialDeriv k (lieTuple K k))) =
      -(Ass.coeff w (Ass.gen 0 * Ass.gen 1) +
        2⁻¹ * Ass.coeff w (tupleDer (lieTuple K) (Ass.gen 0 * Ass.gen 1)) +
        6⁻¹ * Ass.coeff w
          (tupleDer (lieTuple K) (tupleDer (lieTuple K) (Ass.gen 0 * Ass.gen 1)))) :=
    fun w hw => by
    rw [Ass.coeff_sum, lieTuple_div, hw]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_smul, map_neg,
      lieTuple_pow_coeff (w := w) (m := 3) (by omega), lieTuple_pow_coeff (w := w) (m := 4) (by omega),
      lieTuple_pow_coeff (w := w) (m := 5) (by omega), lieTuple_pow_coeff (w := w) (m := 6) (by omega)]
    simp [pow_succ, Nat.factorial]
    ring
  rw [jacobian, Ass.cyclicClass_apply, hl, Finset.sum_pair (by decide), key _ rfl, key _ rfl]
  simp [lieTuple, tupleDer_mul, tupleDer_gen, mul_sub, sub_mul, mul_add, mul_assoc,
    Ass.coeff_gen_mul, Ass.coeff_gen]
  norm_num

/-! ### The series `log (e^{x₁} ⋯ e^{xₙ})` -/

/-- In one letter it is the letter. -/
theorem bchList_one : bchList (K := K) 1 = Ass.gen 0 := by
  simp [bchList, List.ofFn_succ,
    log_exp (Ass.mem_degreeGE_iff.1 (Ass.gen_mem_degreeGE_one (0 : Fin 1)) 0 one_pos)]

/-- In two letters it is the Campbell–Hausdorff series. -/
theorem bchList_two : bchList (K := K) 2 = ch (Ass.gen 0) (Ass.gen 1) := by
  simp [bchList, ch, List.ofFn_succ]

/-- In three letters it is nested: `ch(x, ch(y, z))`. -/
theorem bchList_three' :
    bchList (K := K) 3 = ch (Ass.gen 0) (ch (Ass.gen 1) (Ass.gen 2)) :=
  bchList_three

/-- Its exponential is the product of the exponentials, in the order of the letters. -/
theorem exp_bchList' (n : ℕ) : exp (bchList n : Ass K (Fin n)) =
    (List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))).prod :=
  exp_bchList n

/-- In three letters: linear term `x + y + z`, and `1/2` on `x z`, `-1/2` on `z y`. -/
theorem coeff_bchList_three :
    Ass.coeff [2] (bchList 3 : Ass K (Fin 3)) = 1 ∧
      Ass.coeff [0, 2] (bchList 3 : Ass K (Fin 3)) = 1 / 2 ∧
      Ass.coeff [2, 1] (bchList 3 : Ass K (Fin 3)) = -(1 / 2) := by
  refine ⟨coeff_single_bchList 2, ?_, ?_⟩ <;> rw [coeff_pair_bchList] <;> simp [Fin.lt_def]

/-! ### The equations -/

/-- For `h = 1` every power of a letter is `1`, so `|n - 1|` is left at the empty word. -/
theorem dufloSeries_one (z : Ass K (Fin n)) :
    dufloSeries 1 z ↑([] : List (Fin n)) = (n : K) - 1 := by
  have hl : (↑([] : List (Fin n)) : Cycle (Fin n)).lists.toFinset = {[]} := by
    rw [Cycle.lists_coe, List.cyclicPermutations_nil]
    rfl
  rw [dufloSeries, Ass.cyclicClass_apply, hl, Finset.sum_singleton, map_sub, map_sum]
  simp [Ass.coeff_evalSeries, Finset.sum_range_succ, Ass.coeff_one]

/-- For `h = t²` and `z = x + y` it is `|x²| + |y²| - |(x + y)²| = -2|xy|`: the coefficient is `-2`
at `|xy|` and `0` at `|xx|`. -/
theorem dufloSeries_square :
    dufloSeries (PowerSeries.monomial 2 (1 : K)) (∑ i, Ass.gen i : Ass K (Fin 2))
        ↑([0, 1] : List (Fin 2)) = -2 ∧
      dufloSeries (PowerSeries.monomial 2 (1 : K)) (∑ i, Ass.gen i : Ass K (Fin 2))
        ↑([0, 0] : List (Fin 2)) = 0 := by
  have hl : (↑([0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset = {[0, 1], [1, 0]} := by decide
  have hl' : (↑([0, 0] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset = {[0, 0]} := by decide
  constructor <;> rw [dufloSeries, Ass.cyclicClass_apply] <;> simp only [hl, hl'] <;>
    simp [Fin.sum_univ_two,
    Ass.coeff_evalSeries, Finset.sum_range_succ, PowerSeries.coeff_monomial, pow_two,
    Ass.coeff_mul, Ass.coeff_gen, Ass.coeff_one] <;> norm_num

/-- The identity has the Duflo function `0`. -/
theorem hasDufloFunction_zero : HasDufloFunction (0 : Fin n → Ass K (Fin n)) :=
  ⟨0, by simp [jacobian_zero, dufloSeries, Ass.evalSeries, ← Pi.zero_def]⟩

/-- The identity solves the problem in one letter. -/
theorem isKVSolution_one : IsKVSolution (0 : Fin 1 → Ass K (Fin 1)) :=
  ⟨Submodule.zero_mem _,
    by simp [tanExp_zero, bchList_one], hasDufloFunction_zero⟩

/-- The identity does not solve the problem in two letters. -/
theorem not_isKVSolution_zero : ¬IsKVSolution (0 : Fin 2 → Ass K (Fin 2)) := by
  rintro ⟨-, h, -⟩
  rw [tanExp_zero, Module.End.one_apply] at h
  have h' := congrArg (Ass.coeff [0, 1]) h
  rw [coeff_pair_bchList] at h'
  simp [Fin.sum_univ_two, Ass.coeff_gen] at h'

/-- The tuple `(x, y)` has no Duflo function: linear terms cancel in `|h(x) + h(y) - h(x + y)|`. -/
theorem not_hasDufloFunction_gen :
    ¬HasDufloFunction (fun i : Fin 2 => (Ass.gen i : Ass K (Fin 2))) := by
  rintro ⟨h, hh⟩
  have e : (-fun i : Fin 2 => (Ass.gen i : Ass K (Fin 2))) =
      fun i => (-1 : K) • Ass.gen i := funext fun i => (neg_one_smul K _).symm
  rw [e, jacobian_smul_gen] at hh
  have hl : (↑([0] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset = {[0]} := by decide
  have h0 := congrFun hh ↑([0] : List (Fin 2))
  simp only [dufloSeries, Pi.smul_apply, Ass.cyclicClass_apply, hl, Finset.sum_singleton] at h0
  simp [Fin.sum_univ_two, Ass.coeff_evalSeries, Finset.sum_range_succ, Ass.coeff_gen,
    Ass.coeff_one] at h0

omit [CharZero K] in
/-- Every word of length `k`, and no other, has the coefficient `1` in `(x + y)^k`. -/
theorem coeff_add_gen_pow : ∀ (k : ℕ) (w : List (Fin 2)),
    Ass.coeff w ((Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2)) ^ k) = if w.length = k then 1 else 0
  | 0, w => by rw [pow_zero, Ass.coeff_one]; simp
  | k + 1, [] => by simp [pow_succ', add_mul, Ass.coeff_gen_mul]
  | k + 1, a :: w => by
    rw [pow_succ', add_mul, map_add, Ass.coeff_gen_mul, Ass.coeff_gen_mul]
    fin_cases a <;> simp [coeff_add_gen_pow k w]

omit [CharZero K] in
/-- On a cyclic word of length `4` with both letters `h(x) + h(y) - h(x + y)` takes the value
`-h₄` times the number of its words. -/
theorem cyclicClass_duflo_add (h : PowerSeries K) {l : List (Fin 2)} (hl : l.length = 4)
    (h0 : (0 : Fin 2) ∈ l) (h1 : (1 : Fin 2) ∈ l) :
    Ass.cyclicClass ((∑ i, Ass.evalSeries h (Ass.gen i)) - Ass.evalSeries h (∑ i, Ass.gen i))
        (l : Cycle (Fin 2)) =
      -((l : Cycle (Fin 2)).lists.toFinset.card • PowerSeries.coeff 4 h) := by
  rw [Ass.cyclicClass_apply, ← Finset.sum_const, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq, Cycle.coe_eq_coe] at hw
  have hwl : w.length = 4 := hw.perm.length_eq.trans hl
  have hg : ∀ (i : Fin 2) (k : ℕ), Ass.coeff w ((Ass.gen i : Ass K (Fin 2)) ^ k) = 0 := by
    intro i k
    rw [Ass.coeff_gen_pow, if_neg]
    rintro rfl
    exact absurd ((List.eq_of_mem_replicate (hw.mem_iff.2 h0)).trans
      (List.eq_of_mem_replicate (hw.mem_iff.2 h1)).symm) (by decide)
  rw [map_sub, Fin.sum_univ_two, Fin.sum_univ_two, map_add, Ass.coeff_evalSeries,
    Ass.coeff_evalSeries, Ass.coeff_evalSeries, hwl]
  simp [hg, coeff_add_gen_pow, hwl]

/-- The tuple `([x, y], 0)` has none: `|x x x y|` kills `h₄`, which `|x y x y|` needs. -/
theorem not_hasDufloFunction_lieTuple : ¬HasDufloFunction (lieTuple K) := by
  rintro ⟨h, hh⟩
  have hl4 : (↑([0, 0, 0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]} := by decide
  have hl5 : (↑([0, 1, 0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 1, 0, 1], [1, 0, 1, 0]} := by decide
  have hd : ∑ k, Ass.gen k * Ass.partialDeriv k ((-lieTuple K) k) = Ass.gen 0 * Ass.gen 1 := by
    simp only [Pi.neg_apply, map_neg, (neg_mul' _ _).2, Finset.sum_neg_distrib, lieTuple_div,
      neg_neg]
  have key : ∀ w : List (Fin 2), w.length = 4 →
      Ass.coeff w (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
        (tupleDer (-lieTuple K) ^ m) (∑ k, Ass.gen k * Ass.partialDeriv k ((-lieTuple K) k))) =
      -(2⁻¹ * Ass.coeff w (tupleDer (lieTuple K) (Ass.gen 0 * Ass.gen 1))) := fun w hw => by
    have hw0 : Ass.coeff w (Ass.gen 0 * Ass.gen 1 : Ass K (Fin 2)) = 0 := by
      match w, hw with
      | [a, b, c, d], _ => simp [Ass.coeff_gen_mul, Ass.coeff_gen]
    simp only [tupleDer_neg_pow]
    rw [Ass.coeff_sum, hd, hw, Finset.sum_eq_add 0 1 (by norm_num)]
    · simp [hw0]
    · intro m _ hm
      simp [lieTuple_pow_coeff (w := w) (m := m) (by omega)]
    · simp
    · simp
  have hlen : ∀ {l w : List (Fin 2)}, w ∈ (l : Cycle (Fin 2)).lists.toFinset →
      w.length = l.length := fun hw => by
    rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq, Cycle.coe_eq_coe] at hw
    exact hw.perm.length_eq
  have e4 := congrFun hh ↑([0, 0, 0, 1] : List (Fin 2))
  have e5 := congrFun hh ↑([0, 1, 0, 1] : List (Fin 2))
  rw [jacobian, dufloSeries, cyclicClass_duflo_add h rfl (by simp) (by simp), Ass.cyclicClass_apply,
    Finset.sum_congr rfl fun w hw => key w (hlen (l := [0, 0, 0, 1]) hw), hl4]
    at e4
  rw [jacobian, dufloSeries, cyclicClass_duflo_add h rfl (by simp) (by simp), Ass.cyclicClass_apply,
    Finset.sum_congr rfl fun w hw => key w (hlen (l := [0, 1, 0, 1]) hw), hl5]
    at e5
  have h1 : tupleDer (lieTuple K) (Ass.gen 0 * Ass.gen 1) =
      (Ass.gen 0 * (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0) -
        (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0) * Ass.gen 0) * Ass.gen 1 := by
    rw [tupleDer_mul, tupleDer_gen, tupleDer_gen]
    simp [lieTuple]
  simp [h1, Ass.coeff_gen_mul, Ass.coeff_mul_gen, Ass.coeff_gen, sub_mul, mul_sub] at e4
  simp [h1, e4, Ass.coeff_gen_mul, Ass.coeff_mul_gen, Ass.coeff_gen, sub_mul, mul_sub]
    at e5

/-- The tuple `(x y + y x, 0)`, which is not a tuple of Lie series. -/
def symTuple (K : Type*) [Field K] : Fin 2 → Ass K (Fin 2) :=
  ![Ass.gen 0 * Ass.gen 1 + Ass.gen 1 * Ass.gen 0, 0]

/-- The Jacobian of its inverse is exactly `-|x y|`: all later terms are commutators. -/
theorem jacobian_neg_symTuple :
    jacobian (-symTuple K) = -Ass.cyclicClass (Ass.gen 0 * Ass.gen 1 : Ass K (Fin 2)) := by
  have hy : tupleDer (symTuple K) (Ass.gen 1) = 0 := by simp [tupleDer_gen, symTuple]
  have hd : ∑ k, Ass.gen k * Ass.partialDeriv k ((-symTuple K) k) =
      -(Ass.gen 0 * Ass.gen 1) := by
    refine Ass.ext fun w => ?_
    rcases w with - | ⟨y, - | ⟨z, - | ⟨t, w⟩⟩⟩
    · simp [Ass.coeff_gen_mul, Fin.sum_univ_two, symTuple]
    all_goals fin_cases y
    all_goals simp [Ass.coeff_gen_mul, Fin.sum_univ_two, symTuple, Ass.coeff_partialDeriv,
      Ass.coeff_gen]
  have hs : ∀ m : ℕ, ∃ P : Ass K (Fin 2), (tupleDer (symTuple K) ^ (m + 1))
      (Ass.gen 0 * Ass.gen 1) = P * Ass.gen 1 - Ass.gen 1 * P := by
    intro m
    induction m with
    | zero =>
      refine ⟨Ass.gen 0 * Ass.gen 0 * Ass.gen 1, ?_⟩
      rw [zero_add, pow_one, tupleDer_mul, hy, tupleDer_gen]
      simp [symTuple, mul_add, add_mul, sub_mul, mul_assoc]
      abel
    | succ m ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨tupleDer (symTuple K) P, ?_⟩
      rw [pow_succ' _ (m + 1), Module.End.mul_apply, hP, map_sub, tupleDer_mul, tupleDer_mul, hy]
      simp
  have h0 : ∀ m, m ≠ 0 → Ass.cyclicClass ((tupleDer (symTuple K) ^ m)
      (Ass.gen 0 * Ass.gen 1 : Ass K (Fin 2))) = 0 := fun m hm => by
    obtain ⟨P, hP⟩ := hs (m - 1)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)] at hP
    rw [hP, map_sub, Ass.cyclicClass_mul_comm, sub_self]
  rw [jacobian, hd]
  ext c
  rw [cyclicClass_sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [map_smul, map_neg, map_neg, tupleDer_neg_pow, map_smul, h0 m hm, smul_zero, neg_zero,
      smul_zero, Pi.zero_apply]
  · simp

/-- Its Duflo function is `z²/2`: `|x² + y² - (x + y)²| = -2 |x y|`. -/
theorem hasDufloFunction_symTuple : HasDufloFunction (symTuple K) := by
  refine ⟨PowerSeries.monomial 2 2⁻¹, ?_⟩
  have hE : ∀ f : Ass K (Fin 2), Ass.coeff [] f = 0 →
      Ass.evalSeries (PowerSeries.monomial 2 2⁻¹) f = (2⁻¹ : K) • f ^ 2 := fun f hf => by
    refine Ass.ext fun w => ?_
    rw [Ass.coeff_evalSeries, map_smul, smul_eq_mul, Finset.sum_eq_single 2]
    · simp [PowerSeries.coeff_monomial]
    · intro m _ hm
      simp [PowerSeries.coeff_monomial, hm]
    · intro hw
      rcases w with - | ⟨a, - | ⟨b, w⟩⟩
      · simp [sq, Ass.coeff_mul, hf]
      · simp [sq, Ass.coeff_mul, Finset.sum_range_succ, hf]
      · exact absurd (Finset.mem_range.2 (by simp)) hw
  rw [jacobian_neg_symTuple, dufloSeries, Fin.sum_univ_two, Fin.sum_univ_two, hE _ (by simp [Ass.coeff_gen]),
    hE _ (by simp [Ass.coeff_gen]), hE _ (by simp [Ass.coeff_gen]), sq, sq, sq, add_mul, mul_add,
    mul_add]
  simp only [smul_add, map_sub, map_add, map_smul]
  rw [Ass.cyclicClass_mul_comm (Ass.gen 1) (Ass.gen 0)]
  module

/-- In one letter the tuple `(x)` is no solution: its Jacobian is not zero. -/
theorem not_isKVSolution_gen : ¬IsKVSolution (fun i : Fin 1 => (Ass.gen i : Ass K (Fin 1))) := by
  rintro ⟨-, -, h, hh⟩
  have e : (-fun i : Fin 1 => (Ass.gen i : Ass K (Fin 1))) =
      fun i => (-1 : K) • Ass.gen i := funext fun i => (neg_one_smul K _).symm
  rw [e, jacobian_smul_gen, dufloSeries, Fin.sum_univ_one, Fin.sum_univ_one, sub_self, map_zero] at hh
  have hl : (↑([0] : List (Fin 1)) : Cycle (Fin 1)).lists.toFinset = {[0]} := by decide
  have h0 := congrFun hh ↑([0] : List (Fin 1))
  simp only [Pi.smul_apply, Pi.zero_apply, Ass.cyclicClass_apply, hl, Finset.sum_singleton] at h0
  simp [Ass.coeff_gen] at h0

/-- In one letter the constant tuple `(1)`, which acts trivially, is no solution. -/
theorem not_isKVSolution_const : ¬IsKVSolution (fun _ : Fin 1 => (1 : Ass K (Fin 1))) := by
  rintro ⟨h, -⟩
  have h0 := coeff_nil_of_mem_lie (mem_tangentialDerivations_iff.1 h 0)
  simp [Ass.coeff_one] at h0

/-- With the first equation the second says that `j(F)` is
`|∑ h(xᵢ) - h(log (e^{x₁} ⋯ e^{xₙ}))|`. -/
theorem hasDufloFunction_iff_jacobian {u : Fin n → Ass K (Fin n)}
    (hu : ∀ i, u i ∈ lie K (Fin n)) (hb : bchList n ∈ lie K (Fin n))
    (hsum : tanExp u (∑ i, Ass.gen i) = bchList n) :
    HasDufloFunction u ↔ ∃ h : PowerSeries K, jacobian u = dufloSeries h (bchList n) :=
  (hasDufloFunction_iff hu hsum).trans (hasLeftDufloFunction_iff_jacobian hu hb)

/-- A solution of the generalized Kashiwara–Vergne problem of Alekseev and Torossian is a solution
of the problem of type `(0, 3)`. -/
theorem isKVSolution_of_isSolution {v : tder K 2} (hv : KV.IsSolution v) :
    IsKVSolution (v : Fin 2 → Ass K (Fin 2)) := by
  obtain ⟨heq, a, hX, ha⟩ := hv
  have hlie : ∀ i, (v : Fin 2 → Ass K (Fin 2)) i ∈ lie K (Fin 2) :=
    fun i => (mem_tder_iff.1 v.2 i).1
  have ha0 : PowerSeries.constantCoeff a = 0 := by
    simpa using PowerSeries.X_pow_dvd_iff.1 hX 0 (by norm_num)
  have hb : bchList 2 ∈ lie K (Fin 2) := by
    rw [bchList_two]
    exact ch_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)
  have hsum : tanExp (v : Fin 2 → Ass K (Fin 2)) (∑ i, Ass.gen i) = bchList 2 := by
    rw [Fin.sum_univ_two, bchList_two]
    exact heq
  refine ⟨mem_tangentialDerivations_iff.2 hlie, hsum, (hasDufloFunction_iff_jacobian hlie hb hsum).2 ⟨a, ?_⟩⟩
  rw [bchList_two, dufloSeries, Fin.sum_univ_two]
  exact jacobian_eq_of_jac ha (by simp [Ass.coeff_evalSeries, ha0])

/-- For such a solution `j(F)` itself is no `|h(x) + h(y) - h(x + y)|`: in degree four this would
remove the term `a₂/6`, and `a₂ = 1/48`. -/
theorem not_exists_jacobian_eq_add {v : tder K 2} (hv : KV.IsSolution v) :
    ¬∃ h : PowerSeries K, jacobian (v : Fin 2 → Ass K (Fin 2)) = Ass.cyclicClass
      ((∑ i, Ass.evalSeries h (Ass.gen i)) - Ass.evalSeries h (∑ i, Ass.gen i)) := by
  rintro ⟨h, hh⟩
  obtain ⟨heq, a, ha⟩ := hv
  have h2 : PowerSeries.coeff 2 a = 1 / 48 := coeff_two_of_isDufloFunction heq ha
  have ha0 : PowerSeries.constantCoeff a = 0 := by
    simpa using PowerSeries.X_pow_dvd_iff.1 ha.1 0 (by norm_num)
  rw [Fin.sum_univ_two, Fin.sum_univ_two,
    jacobian_eq_of_jac ha.2 (by simp [Ass.coeff_evalSeries, ha0])] at hh
  rw [coeff_two_eq_zero_of_cyclicClass_eq hh] at h2
  norm_num at h2

/-! ### The iterated inverse -/

/-- For one letter the iterated inverse is the identity. -/
theorem iteratedInverse_one (u : Fin 2 → Ass K (Fin 2)) : iteratedInverse 1 u = 1 := by
  simp [iteratedInverse]

/-- For two letters the iterated inverse is `F⁻¹ = exp (-u)`. -/
theorem iteratedInverse_two (u : Fin 2 → Ass K (Fin 2)) :
    iteratedInverse 2 u = tanExp (-u) := by
  have hins : ins (fun j : Fin 2 => if (j : ℕ) < (0 : ℕ) then none
      else if (j : ℕ) = (0 : ℕ) then some (0 : Fin 2) else some 1) u = u := by
    funext j
    have hs : (fun l : Fin 2 => ∑ i' ∈ Finset.univ.filter fun i' : Fin 2 =>
        (if (i' : ℕ) < (0 : ℕ) then none else if (i' : ℕ) = (0 : ℕ) then some (0 : Fin 2)
          else some 1) = some l, (Ass.gen i' : Ass K (Fin 2))) = Ass.gen := by
      funext l
      fin_cases l <;> simp [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp only [ins] <;> rw [hs] <;> simp [Ass.subst_gen_self]
  simp only [iteratedInverse, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Fin.val_zero, hins]

/-- For two letters it is inverse to `F`. -/
theorem iteratedInverse_two_mul (u : Fin 2 → Ass K (Fin 2)) :
    iteratedInverse 2 u * tanExp u = 1 := by
  rw [iteratedInverse_two, tanExp_neg_mul_tanExp]

/-- For three letters it is `(F^{1,23})⁻¹ (F^{2,3})⁻¹`. -/
theorem iteratedInverse_three (u : Fin 2 → Ass K (Fin 2)) :
    iteratedInverse 3 u =
      tanExp (-ins ![some 0, some 1, some 1] u) * tanExp (-ins ![none, some 0, some 1] u) := by
  have h0 : (fun j : Fin 3 => if (j : ℕ) < (0 : ℕ) then none
      else if (j : ℕ) = (0 : ℕ) then some (0 : Fin 2) else some 1) =
      ![some 0, some 1, some 1] := by funext j; fin_cases j <;> rfl
  have h1 : (fun j : Fin 3 => if (j : ℕ) < (1 : ℕ) then none
      else if (j : ℕ) = (1 : ℕ) then some (0 : Fin 2) else some 1) =
      ![none, some 0, some 1] := by funext j; fin_cases j <;> rfl
  simp only [iteratedInverse, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, h0, h1]

/-- For three letters it is inverse to `F^{(3)} = F^{2,3} F^{1,23}`. -/
theorem iteratedInverse_three_mul (u : Fin 2 → Ass K (Fin 2)) :
    iteratedInverse 3 u *
      (tanExp (ins ![none, some 0, some 1] u) * tanExp (ins ![some 0, some 1, some 1] u)) = 1 := by
  rw [iteratedInverse_three, mul_assoc, ← mul_assoc (tanExp (-ins ![none, some 0, some 1] u)),
    tanExp_neg_mul_tanExp, one_mul, tanExp_neg_mul_tanExp]

/-- For `u = (y, 0)` the iterated inverse sends `x` to `x - [x, y] + ⋯`. -/
theorem coeff_iteratedInverse_two :
    Ass.coeff [0, 1] (iteratedInverse 2 (![Ass.gen 1, 0] : Fin 2 → Ass K (Fin 2)) (Ass.gen 0)) =
      -1 := by
  rw [iteratedInverse_two, coeff_tanExp, show ([0, 1] : List (Fin 2)).length + 1 = 3 from rfl]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, Ass.coeff_gen,
    Ass.coeff_gen_mul, Ass.coeff_mul_gen, (neg_mul' _ _).1, (neg_mul' _ _).2]

/-- The inverse of a pair of Alekseev and Torossian gives, by the iterated inverse, a solution in
`n` letters. -/
theorem exists_isKVSolution_of_pair (n : ℕ) {Φ : Ass K (Fin 2)} {u : tder K 2} {a : PowerSeries K}
    (h : IsAlekseevTorossianPair Φ u a) :
    ∃ U : Fin n → Ass K (Fin n),
      tanExp (-U) = iteratedInverse n (-(u : Fin 2 → Ass K (Fin 2))) ∧ IsKVSolution U := by
  obtain ⟨U, -, h1, h2⟩ := exists_isKVSolution_iteratedInverse n h
  exact ⟨U, h1, h2⟩

/-- There are solutions in every number of letters. -/
theorem exists_isKVSolution (n : ℕ) : ∃ U : Fin n → Ass K (Fin n), IsKVSolution U := by
  obtain ⟨Φ, hΦ⟩ := exists_isDrinfeldSeries K
  obtain ⟨u, a, h⟩ := exists_isAlekseevTorossianPair hΦ
  obtain ⟨U, -, hU⟩ := exists_isKVSolution_of_pair n h
  exact ⟨U, hU⟩

/-! ### The group of tuples -/

/-- A change by multiples of the letters, which act trivially, adds their classes. -/
theorem jacobian_add_smul_gen (u : Fin n → Ass K (Fin n)) (c : Fin n → K) :
    jacobian (fun i => u i + c i • Ass.gen i) =
      jacobian u + Ass.cyclicClass (∑ i, c i • Ass.gen i : Ass K (Fin n)) := by
  have hgen : ∑ i, Ass.gen i * Ass.partialDeriv i (c i • Ass.gen i : Ass K (Fin n)) =
      ∑ i, c i • Ass.gen i := by
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, mul_smul_comm]
    congr 1
    refine (congrArg (Ass.gen i * ·) (Ass.ext fun w => ?_)).trans (mul_one _)
    rw [Ass.coeff_partialDeriv, Ass.coeff_gen, Ass.coeff_one]
    simp
  ext v
  rw [jacobian, jacobian, Pi.add_apply, cyclicClass_sum_apply, cyclicClass_sum_apply,
    tupleDer_add_smul_gen]
  simp only [map_add, mul_add, sum_add_distrib, hgen, smul_add, Pi.add_apply]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro m _ hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [map_smul, pow_succ, Module.End.mul_apply, map_sum, map_sum, map_sum,
      sum_eq_zero fun i _ => ?_]
    · simp
    · rw [map_smul, map_smul, map_smul, tupleDer_gen, map_sub, map_sub,
        cyclicClass_tupleDer_pow_mul_comm, sub_self, smul_zero]
  · simp

omit [CharZero K] in
/-- The `k`-th conjugator of `exp u` has the coefficient of `uₖ` at the letter `xₖ`. -/
theorem coeff_single_conjExp {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (k : Fin n) : Ass.coeff [k] (conjExp u k 1) = Ass.coeff [k] (u k) := by
  have h := Ass.mem_degreeGE_iff_coeff.1
    (conjExp_sub_sum_mem_degreeGE u (coeff_nil_of_mem_lie (hu k)) 1 2) [k] (by simp)
  rw [map_sub, sub_eq_zero] at h
  rw [h]
  simp [Finset.sum_range_succ, conjOp, tupleDer_one, Ass.coeff_one]

/-- **The cocycle law on the group of tuples**: when the conjugators `Fₖ` of `exp w` are the
products `Fₖ · F(Gₖ)` of those of `F = exp u` and `G = exp v`, the group law of the source,
`exp w` is `F G` on series and `j(F G) = j(F) + F · j(G)`. -/
theorem jacobian_mul {u v w : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (hv : ∀ i, v i ∈ lie K (Fin n)) (hw : ∀ i, w i ∈ lie K (Fin n))
    (h : ∀ k, conjExp w k 1 = conjExp u k 1 * tanExp u (conjExp v k 1)) :
    tanExp w = tanExp u * tanExp v ∧
      jacobian w = jacobian u + Ass.cyclicClass (tanExp u (jacRep v)) := by
  have h0 : ∀ {a : Fin n → Ass K (Fin n)}, (∀ i, a i ∈ lie K (Fin n)) → ∀ k,
      conjExp a k 1 * tanExp a (Ass.gen k) = Ass.gen k * conjExp a k 1 := fun {a} ha k => by
    have h1 := conjExp_mul a (coeff_nil_of_mem_lie (ha k)) 1 (Ass.gen k)
    have h2 := conjExp_gen_mul a (coeff_nil_of_mem_lie (ha k)) 1
    rw [one_mul] at h1
    rw [mul_one] at h2
    rw [← h1, h2]
  have hT := isFilteredAlgHom_tanExp u
  have hmul : tanExp w = tanExp u * tanExp v := by
    refine Ass.IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tanExp w)
      (hT.comp (isFilteredAlgHom_tanExp v)) fun k => ?_
    obtain ⟨g, hg, hgk⟩ := exists_conjExp_one_eq_exp hw k
    have e : conjExp w k 1 * tanExp u (tanExp v (Ass.gen k)) =
        conjExp w k 1 * tanExp w (Ass.gen k) := by
      rw [h0 hw k, h k, mul_assoc, ← hT.2.1, h0 hv k, hT.2.1, ← mul_assoc, h0 hu k, mul_assoc]
    rw [hgk] at e
    have := congrArg (exp (-g) * ·) e
    simp only [← mul_assoc, Ass.exp_neg_mul_exp (coeff_nil_of_mem_lie hg), one_mul] at this
    exact this.symm
  refine ⟨hmul, ?_⟩
  let d : (Fin n → Ass K (Fin n)) → Fin n → K := fun a i => Ass.coeff [i] (a i)
  let n₀ : (Fin n → Ass K (Fin n)) → Fin n → Ass K (Fin n) := fun a i =>
    a i + (-d a i) • Ass.gen i
  have hn : ∀ {a : Fin n → Ass K (Fin n)}, (∀ i, a i ∈ lie K (Fin n)) → n₀ a ∈ tder K n :=
    fun {a} ha => mem_tder_iff.2 fun k =>
      ⟨add_mem (ha k) ((lie K (Fin n)).smul_mem _ (gen_mem_lie k)),
        by simp [n₀, d, Ass.coeff_gen]⟩
  have htan : ∀ a, tanExp (n₀ a) = tanExp a := fun a => by
    simp only [tanExp, n₀, tupleDer_add_smul_gen]
  have hj := jac_of_tanExp_eq_mul (hn hu) (hn hv) (hn hw) (by rw [htan, htan, htan, hmul])
  have hj' : jacobian (n₀ w) = jacobian (n₀ u) + Ass.cyclicClass (tanExp u (jacRep (n₀ v))) := by
    rw [jacobian_eq_cyclicClass_jacRep, jacobian_eq_cyclicClass_jacRep, ← map_add]
    refine cyclicClass_eq_of_mk_eq ?_ (by simp [coeff_nil_jacRep, coeff_tanExp])
    rw [map_add, ← jac_eq_mk_jacRep, ← jac_eq_mk_jacRep, hj, htan,
      ← tr.map_mk_of_isFilteredAlgHom hT, ← jac_eq_mk_jacRep]
  have hv' : Ass.cyclicClass (jacRep (n₀ v)) = Ass.cyclicClass (jacRep v +
      ∑ i, (-d v i) • Ass.gen i) := by
    rw [← jacobian_eq_cyclicClass_jacRep, jacobian_add_smul_gen v fun i => -d v i, map_add,
      jacobian_eq_cyclicClass_jacRep]
  have hlin : Ass.cyclicClass (tanExp u (∑ i, (-d v i) • Ass.gen i)) =
      Ass.cyclicClass (∑ i, (-d v i) • Ass.gen i : Ass K (Fin n)) := by
    rw [map_sum, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi := cyclicClass_tanExp_evalSeries_gen (hn hu) PowerSeries.X i
    rw [Ass.evalSeries_X (by simp [Ass.coeff_gen]), htan] at hi
    rw [map_smul, map_smul, map_smul, hi]
  have hd : ∀ i, d w i = d u i + d v i := fun i => by
    simp only [d, ← coeff_single_conjExp hw, h, ← coeff_single_conjExp hu,
      ← coeff_single_conjExp hv]
    rw [Ass.coeff_mul]
    simp [Finset.sum_range_succ, coeff_tanExp, coeff_nil_conjExp_one _ (coeff_nil_of_mem_lie (hu i)),
      coeff_nil_conjExp_one _ (coeff_nil_of_mem_lie (hv i))]
    have h1 : conjExp v i 1 - 1 ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) 1 :=
      Ass.mem_degreeGE_one_iff.2 (by
        simp [coeff_nil_conjExp_one _ (coeff_nil_of_mem_lie (hv i)), Ass.coeff_one])
    have h2 := Ass.mem_degreeGE_iff_coeff.1 (tupleDer_mem_degreeGE_succ u h1) [i] (by simp)
    rw [map_sub, tupleDer_one, sub_zero] at h2
    rw [h2, add_zero, add_comm]
  rw [cyclicClass_tanExp_congr u hv', map_add, map_add, hlin] at hj'
  rw [show jacobian (n₀ w) = _ from jacobian_add_smul_gen w fun i => -d w i,
    show jacobian (n₀ u) = _ from jacobian_add_smul_gen u fun i => -d u i] at hj'
  simp only [hd, neg_add, add_smul, sum_add_distrib, map_add] at hj'
  linear_combination (norm := abel) hj'

/-- The source's products of tuples exist. -/
theorem exists_mul (u v : Fin n → Ass K (Fin n)) (hu : ∀ i, u i ∈ lie K (Fin n))
    (hv : ∀ i, v i ∈ lie K (Fin n)) :
    ∃ w, (∀ i, w i ∈ lie K (Fin n)) ∧
      ∀ k, conjExp w k 1 = conjExp u k 1 * tanExp u (conjExp v k 1) := by
  choose g hg hge using fun k => exists_conjExp_one_eq_exp hu k
  choose g' hg' hge' using fun k => exists_conjExp_one_eq_exp hv k
  obtain ⟨w, hw, hwe⟩ := exists_forall_conjExp_one_eq_exp
    (fun k => ch (g k) (tanExp u (g' k))) fun k => ch_mem_lie (hg k) (tanExp_mem_lie hu (hg' k))
  refine ⟨w, hw, fun k => ?_⟩
  rw [hwe, hge, hge', (isFilteredAlgHom_tanExp u).map_exp (coeff_nil_of_mem_lie (hg' k)), exp_ch]

omit [CharZero K] in
/-- The tuples `c xₖ` act trivially and are not the unit: their conjugators are `e^{c xₖ}`. -/
theorem tanExp_smul_gen (c : Fin n → K) :
    tanExp (fun i => c i • Ass.gen i : Fin n → Ass K (Fin n)) = 1 ∧
      ∀ k, Ass.coeff [k] (conjExp (fun i => c i • Ass.gen i : Fin n → Ass K (Fin n)) k 1) = c k := by
  refine ⟨?_, fun k => ?_⟩
  · rw [← tanExp_zero (K := K) (n := n), tanExp, tanExp,
      show tupleDer (fun i => c i • (Ass.gen i : Ass K (Fin n))) = tupleDer 0 by
        rw [← tupleDer_add_smul_gen (0 : Fin n → Ass K (Fin n)) c]; simp]
  · rw [coeff_single_conjExp fun i => (lie K (Fin n)).smul_mem _ (gen_mem_lie i)]
    simp [Ass.coeff_gen]

/-- The terms of `j(exp (t u))`: the linear one is the divergence. -/
theorem jacobian_smul (t : K) (u : Fin n → Ass K (Fin n)) :
    jacobian (t • u) = Ass.cyclicClass (Ass.sum fun m => (t ^ (m + 1) * ((m + 1).factorial : K)⁻¹) •
      (tupleDer u ^ m) (∑ k, Ass.gen k * Ass.partialDeriv k (u k))) := by
  rw [jacobian]
  congr 2
  funext m
  have hD : tupleDer (t • u) = t • tupleDer u := tupleDer_smul t u
  rw [hD, smul_pow, LinearMap.smul_apply]
  simp only [Pi.smul_apply, map_smul, mul_smul_comm, ← Finset.smul_sum, smul_smul]
  congr 1
  ring

/-- Naturality of `j`. -/
theorem jacobian_ins {m : ℕ} (s : Fin n → Option (Fin m)) (u : Fin m → Ass K (Fin m)) :
    jacobian (ins s u) = Ass.cyclicClass (Ass.subst (strandSum K s) (jacRep u)) := by
  rw [jacobian_eq_cyclicClass_jacRep]
  refine cyclicClass_eq_of_mk_eq ?_ ?_
  · rw [← jac_eq_mk_jacRep, jac_ins, jac_eq_mk_jacRep,
      tr.map_mk_of_isFilteredAlgHom (Ass.isFilteredAlgHom_subst _)]
  · rw [coeff_nil_jacRep, (Ass.isFilteredAlgHom_subst _).coeff_nil (coeff_nil_jacRep u)]

/-- Of the tuples of one automorphism one at most solves the problem. -/
theorem isKVSolution_unique {u : Fin n → Ass K (Fin n)} (h : IsKVSolution u) {c : Fin n → K}
    (h' : IsKVSolution fun i => u i + c i • Ass.gen i) : c = 0 := by
  funext k
  have e := (mem_tder_iff.1 (mem_tder_of_hasDufloFunction (mem_tangentialDerivations_iff.1 h'.1) h'.2.2) k).2
  simp only [map_add, map_smul, (mem_tder_iff.1 (mem_tder_of_hasDufloFunction (mem_tangentialDerivations_iff.1 h.1) h.2.2) k).2,
    Ass.coeff_gen, if_pos, zero_add, smul_eq_mul, mul_one] at e
  exact e

/-- A solution changed by multiples of the letters, which act trivially, is none. -/
theorem not_isKVSolution_add_smul_gen {u : Fin n → Ass K (Fin n)} (h : IsKVSolution u)
    {c : Fin n → K} (hc : c ≠ 0) : ¬IsKVSolution fun i => u i + c i • Ass.gen i :=
  fun h' => hc (isKVSolution_unique h h')

/-- With the first equation, an `h` of `j(F⁻¹)` gives the `-h` of `j(F)` at `log (e^{x₁} ⋯ e^{xₙ})`. -/
theorem jacobian_eq_dufloSeries_neg {u : Fin n → Ass K (Fin n)} (hu : u ∈ tder K n)
    {h : PowerSeries K} (hsum : tanExp u (∑ i, Ass.gen i) = bchList n)
    (hd : jacobian (-u) = dufloSeries h (∑ i, Ass.gen i)) :
    jacobian u = dufloSeries (-h) (bchList n) := by
  have hneg : ∀ f : Ass K (Fin n), Ass.evalSeries (-h) f = -Ass.evalSeries h f :=
    fun f => evalSeries_neg h f
  rw [jacobian_neg hu, dufloSeries, neg_eq_iff_eq_neg, ← map_neg] at hd
  have hback : tanExp u (tanExp (-u) (jacRep u)) = jacRep u := by
    have e := LinearMap.congr_fun (tanExp_neg_mul_tanExp (-u)) (jacRep u)
    rwa [neg_neg] at e
  rw [jacobian_eq_cyclicClass_jacRep, ← hback, cyclicClass_tanExp_congr u hd, map_neg (tanExp u),
    map_neg, cyclicClass_tanExp_sum_evalSeries_sub hu _ h (by simp [Ass.coeff_gen]) hsum, ← map_neg,
    dufloSeries]
  simp only [hneg, Finset.sum_neg_distrib]
  congr 1
  abel

/-- The reading in two letters: the solutions are those of Alekseev and Torossian, and for any
`h` of `j(F⁻¹)` the series `-h`, without its terms of degree at most one, is their Duflo function. -/
theorem isDufloFunction_of_isKVSolution {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    {h : PowerSeries K} (hsum : tanExp u (∑ i, Ass.gen i) = bchList 2)
    (hd : jacobian (-u) = dufloSeries h (∑ i, Ass.gen i)) :
    tanExp u (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 0) (Ass.gen 1) ∧
      KV.IsDufloFunction (⟨u, hu⟩ : tder K 2) (-h - PowerSeries.C (PowerSeries.coeff 0 (-h)) -
        PowerSeries.coeff 1 (-h) • PowerSeries.X) := by
  have hb : bchList 2 = (ch (Ass.gen 0) (Ass.gen 1) : Ass K (Fin 2)) := by
    simp [bchList, ch, List.ofFn_succ]
  have hj := jacobian_eq_dufloSeries_neg hu hsum hd
  rw [hb, Fin.sum_univ_two] at hsum
  refine ⟨hsum, X_sq_dvd_sub_terms _, ?_⟩
  rw [tr.mk_duflo_sub_terms]
  show jac u = _
  rw [jac_eq_mk_jacRep]
  refine tr.mk_eq_of_cyclicClass_eq ?_
  rw [← jacobian_eq_cyclicClass_jacRep, hj, dufloSeries, Fin.sum_univ_two, hb]

/-- A solution of the problem of type `(0, 3)` is one in the sense of Alekseev and Torossian. -/
theorem exists_isSolution_of_isKVSolution {u : Fin 2 → Ass K (Fin 2)} (h : IsKVSolution u) :
    ∃ v : tder K 2, KV.IsSolution v ∧ (v : Fin 2 → Ass K (Fin 2)) = u := by
  obtain ⟨hmem, hsum, a, ha⟩ := h
  have hlie := mem_tangentialDerivations_iff.1 hmem
  have hu := mem_tder_of_hasDufloFunction hlie ⟨a, ha⟩
  obtain ⟨h1, h2⟩ := isDufloFunction_of_isKVSolution hu hsum ha
  exact ⟨⟨u, hu⟩, ⟨h1, _, h2⟩, rfl⟩

/-- **The Duflo function of type `(0, 3)`** starts `-z²/48 + z⁴/5760` in even degrees, the source's
`-½ ∑ B₂ₖ z²ᵏ / (2k (2k)!)`. -/
theorem coeff_duflo_two_four {u : Fin 2 → Ass K (Fin 2)} (hu : IsKVSolution u) {h : PowerSeries K}
    (hd : jacobian (-u) = dufloSeries h (∑ i, Ass.gen i)) :
    PowerSeries.coeff 2 h = -1 / 48 ∧ PowerSeries.coeff 4 h = 1 / 5760 := by
  have hmem : u ∈ tder K 2 := mem_tder_of_hasDufloFunction (mem_tangentialDerivations_iff.1 hu.1) ⟨h, hd⟩
  obtain ⟨h1, ha⟩ := isDufloFunction_of_isKVSolution hmem hu.2.1 hd
  have key : ∀ (v : tder K 2) (A : PowerSeries K),
      tanExp (v : Fin 2 → Ass K (Fin 2)) (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 0) (Ass.gen 1) →
      KV.IsDufloFunction v A →
      PowerSeries.coeff 2 A = 1 / 48 ∧ PowerSeries.coeff 4 A = -1 / 5760 := fun v A hv hA => by
    have h2 := coeff_two_of_isDufloFunction hv hA
    have e := coeff_sub_coeff_of_isDufloFunction hA
    have h4 := sq_coeff_sub_coeff_of_jac_eq v.2 hA.2
    rw [e, h2] at h4
    exact ⟨h2, by linear_combination (-1 / 10 : K) * h4⟩
  obtain ⟨h2, h4⟩ := key ⟨u, hmem⟩ _ h1 ha
  simp [PowerSeries.coeff_X] at h2 h4
  exact ⟨by linear_combination -h2, by linear_combination -h4⟩

/-- Some tuple of Lie series in two letters with a Duflo function acts as no identity. -/
theorem exists_hasDufloFunction_lie :
    ∃ u : Fin 2 → Ass K (Fin 2), (∀ i, u i ∈ lie K (Fin 2)) ∧ HasDufloFunction u ∧
      tanExp u ≠ 1 := by
  obtain ⟨u, hu⟩ := exists_isKVSolution (K := K) 2
  refine ⟨u, mem_tangentialDerivations_iff.1 hu.1, hu.2.2,
    fun h => not_isKVSolution_zero (K := K) ⟨Submodule.zero_mem _, ?_, hasDufloFunction_zero⟩⟩
  · rw [tanExp_zero, ← h]
    exact hu.2.1

/-- Some tuple of Lie series has the first equation and is no solution, whatever multiples of the
letters are added: the second equation is a condition on the action as well. -/
theorem exists_tanExp_sum_not_isKVSolution :
    ∃ u : Fin 2 → Ass K (Fin 2), (∀ i, u i ∈ lie K (Fin 2)) ∧
      tanExp u (∑ i, Ass.gen i) = bchList 2 ∧
      ∀ c : Fin 2 → K, ¬IsKVSolution fun i => u i + c i • Ass.gen i := by
  obtain ⟨u, hu, hsum, h⟩ := exists_tanExp_sum_not_hasDufloFunction K
  exact ⟨u, hu, hsum, fun c hc => h c hc.2.2⟩

/-- In two letters the solutions are those of Alekseev and Torossian. -/
theorem isKVSolution_iff_isSolution {u : Fin 2 → Ass K (Fin 2)} :
    IsKVSolution u ↔ ∃ v : tder K 2, KV.IsSolution v ∧ (v : Fin 2 → Ass K (Fin 2)) = u :=
  ⟨exists_isSolution_of_isKVSolution, by
    rintro ⟨v, hv, rfl⟩
    exact isKVSolution_of_isSolution hv⟩

end GoldmanTuraev.KashiwaraVergneSanity

end
