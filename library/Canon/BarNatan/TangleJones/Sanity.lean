/-
Tests for the Jones polynomial of a tangle diagram.
-/
import Canon.BarNatan.TangleJones
import Canon.BarNatan.LinkCode.Sanity
import Canon.BarNatan.OrientedTangle
import Canon.BarNatan.OrientedTangleDiagram.Sanity
import Canon.BarNatan.SkeinModule.Sanity
import Canon.Lemmas.BarNatan.JonesTriangle
import Canon.LinkPoly.UnnormalizedJones.Sanity

/-!
# Tests for the Jones polynomial of a tangle diagram

* A diagram without crossings is its own class in the skein module.
* The skein relations: a diagram with a single crossing is `q` times its `0`-smoothing minus
  `q²` times its `1`-smoothing if the crossing is positive, and `-q⁻²` times its `0`-smoothing
  plus `q⁻¹` times its `1`-smoothing if it is negative; this is spelled out for two strands that
  cross once.
* The value does not change under the three Reidemeister moves, in the pictures of these
  moves with all directions, both curls and the three strands of the third move at any heights.
* The Hopf link with two positive crossings has the value `1 + q² + q⁴ + q⁶` times the empty
  smoothing.
* The coefficient of a state with `h` crossings in the `1`-smoothing, in a diagram with `n₊`
  positive and `n₋` negative crossings, is `(-1) ^ (h + n₋) * q ^ (h + n₊ - 2 * n₋)`.
* A crossing and the crossing with the other strand on top have different values.
* Links: for a tangle diagram without ends the value is the unnormalized Jones polynomial
  `LinkPoly.unnormalizedJones` of its link diagram times the empty smoothing, whenever the
  states of the link diagram have as many circles as the smoothings have loops; this holds for
  the Hopf link and for the two trefoils.
-/

namespace BarNatan

namespace TangleJonesSanity

open LaurentPolynomial SkeinModuleSanity OrientedTangleDiagram

variable {s : List Bool}

/-! ### Sums over the states -/

theorem sum_state_two {M : Type*} [AddCommMonoid M] (F : (Fin 2 → Bool) → M) :
    ∑ u, F u = F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
  rw [show (Finset.univ : Finset (Fin 2 → Bool)) =
    {![false, false], ![false, true], ![true, false], ![true, true]} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc, add_assoc]

/-- The state of a diagram with `n` crossings, numbered from `0` to `n - 1`, that gives the
crossing number `i` the smoothing `u i`. -/
def stateOf (D : OrientedTangleDiagram s) {n : ℕ} (h : n = D.numCrossings) (u : Fin n → Bool) :
    D.State :=
  fun c => u ((finCongr h).symm c)

/-- The sign of the crossing number `i` of a diagram with `n` crossings. -/
def signOf (D : OrientedTangleDiagram s) {n : ℕ} (h : n = D.numCrossings) (i : Fin n) : ℤ :=
  D.sign (finCongr h i)

/-- The Jones polynomial as a sum over the states of a diagram whose crossings are numbered
from `0` to `n - 1`. -/
theorem jones_eq_sum_fin (D : OrientedTangleDiagram s) {n : ℕ} (h : n = D.numCrossings) :
    D.jones = ∑ u : Fin n → Bool, (∏ i, jonesWeight (signOf D h i) (u i)) •
      SkeinModule.mk (D.smoothing (stateOf D h u)) := by
  subst h
  rfl

/-- The image of the Jones polynomial under the evaluation of the skein module. -/
theorem skeinEval_jones (D : OrientedTangleDiagram s) {n : ℕ} (h : n = D.numCrossings) :
    skeinEval s.length D.jones = ∑ u : Fin n → Bool,
      Finsupp.single (D.smoothing (stateOf D h u)).pair
        ((∏ i, jonesWeight (signOf D h i) (u i)) *
          (T 1 + T (-1)) ^ Fintype.card (D.smoothing (stateOf D h u)).Loop) := by
  rw [jones_eq_sum_fin D h, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, skeinEval_mk, Finsupp.smul_single, smul_eq_mul]

/-! ### The coefficients of the skein relations -/

/-- A positive crossing: `q` times the `0`-smoothing. -/
theorem jonesWeight_one_false : jonesWeight 1 false = T 1 :=
  rfl

/-- A positive crossing: `-q²` times the `1`-smoothing. -/
theorem jonesWeight_one_true : jonesWeight 1 true = -T 2 :=
  rfl

/-- A negative crossing: `-q⁻²` times the `0`-smoothing. -/
theorem jonesWeight_neg_one_false : jonesWeight (-1) false = -T (-2) :=
  rfl

/-- A negative crossing: `q⁻¹` times the `1`-smoothing. -/
theorem jonesWeight_neg_one_true : jonesWeight (-1) true = T (-1) :=
  rfl

/-! ### Diagrams without crossings and with one crossing -/

/-- **A crossingless diagram is its own class**: the Jones polynomial of a diagram without
crossings is the class of the diagram, which is its only smoothing. -/
theorem jones_eq_mk_of_isEmpty (D : OrientedTangleDiagram s) [IsEmpty D.Crossing] (t : D.State) :
    D.jones = SkeinModule.mk (D.smoothing t) := by
  rw [OrientedTangleDiagram.jones, Fintype.sum_unique, Finset.prod_of_isEmpty, one_smul]
  exact congrArg (fun u => SkeinModule.mk (D.smoothing u)) (Subsingleton.elim _ _)

/-- **The skein relations at a single crossing**: the Jones polynomial of a diagram with one
crossing is the combination of its two smoothings with the coefficients of the sign of the
crossing. -/
theorem jones_eq_add_of_unique (D : OrientedTangleDiagram s) [Unique D.Crossing] :
    D.jones = jonesWeight (D.sign default) false • SkeinModule.mk (D.smoothing fun _ => false) +
      jonesWeight (D.sign default) true • SkeinModule.mk (D.smoothing fun _ => true) := by
  rw [OrientedTangleDiagram.jones, Fintype.sum_equiv (Equiv.funUnique D.Crossing Bool) _
    (fun b => (∏ c, jonesWeight (D.sign c) b) • SkeinModule.mk (D.smoothing fun _ => b))
    (fun t => by
      have ht : t = fun _ => t default := funext fun c => by rw [Subsingleton.elim c default]
      rw [Equiv.funUnique_apply]
      conv_lhs => rw [ht]),
    Fintype.sum_bool, Fintype.prod_unique, Fintype.prod_unique, add_comm]

/-- At a positive crossing: `q` times the `0`-smoothing minus `q²` times the `1`-smoothing. -/
theorem jones_of_sign_eq_one (D : OrientedTangleDiagram s) [Unique D.Crossing]
    (h : D.sign default = 1) :
    D.jones = (T 1 : ℤ[T;T⁻¹]) • SkeinModule.mk (D.smoothing fun _ => false) -
      (T 2 : ℤ[T;T⁻¹]) • SkeinModule.mk (D.smoothing fun _ => true) := by
  rw [jones_eq_add_of_unique, h, sub_eq_add_neg, ← neg_smul]
  rfl

/-- At a negative crossing: `-q⁻²` times the `0`-smoothing plus `q⁻¹` times the
`1`-smoothing. -/
theorem jones_of_sign_eq_neg_one (D : OrientedTangleDiagram s) [Unique D.Crossing]
    (h : D.sign default = -1) :
    D.jones = -((T (-2) : ℤ[T;T⁻¹]) • SkeinModule.mk (D.smoothing fun _ => false)) +
      (T (-1) : ℤ[T;T⁻¹]) • SkeinModule.mk (D.smoothing fun _ => true) := by
  rw [jones_eq_add_of_unique, h, ← neg_smul]
  rfl

/-! ### The first Reidemeister move -/

/-- The two smoothings of a strand with a curl have the arcs of the strand; one of them has a
loop, the `0`-smoothing if the curl is positive and the `1`-smoothing if it is negative. -/
theorem kink_data : ∀ b a b' : Bool,
    ((kink b a).smoothing fun _ => b').pair = ((strand a).smoothing default).pair ∧
      Fintype.card ((kink b a).smoothing fun _ => b').Loop =
        Fintype.card ((strand a).smoothing default).Loop + (if b = b' then 1 else 0) ∧
      (kink b a).sign (0 : Fin 1) = if b then -1 else 1 := by
  decide

/-- **Invariance under the first Reidemeister move**: a strand with a curl, positive or
negative, has the Jones polynomial of the strand. -/
theorem jones_kink (b a : Bool) : (kink b a).jones = (strand a).jones := by
  let _ : Unique (kink b a).Crossing := inferInstanceAs (Unique (Fin 1))
  have : IsEmpty (strand a).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨hp0, hc0, hs⟩ := kink_data b a false
  obtain ⟨hp1, hc1, -⟩ := kink_data b a true
  have hε : (kink b a).sign default = if b then -1 else 1 := hs
  rw [jones_eq_add_of_unique, jones_eq_mk_of_isEmpty (strand a) default,
    mk_eq_pow_smul hp0 _ hc0, mk_eq_pow_smul hp1 _ hc1, smul_smul, smul_smul, ← add_smul, hε]
  cases b
  · rw [if_neg Bool.false_ne_true, if_pos rfl, if_neg Bool.false_ne_true, jonesWeight_one_false,
      jonesWeight_one_true, pow_one, pow_zero, mul_one, mul_add, ← T_add, ← T_add]
    norm_num
  · rw [if_pos rfl, if_neg (by decide : ¬ true = false), if_pos rfl, jonesWeight_neg_one_false,
      jonesWeight_neg_one_true, pow_one, pow_zero, mul_one, mul_add, ← T_add, ← T_add]
    norm_num

/-! ### The second Reidemeister move -/

/-- The four smoothings of the picture of the second move: the state `(0, 1)` gives the two
parallel strands, the three others the two arcs that join neighbouring ends, with a loop for
the state `(1, 0)`; the two crossings have opposite signs. -/
theorem bigon_data : ∀ a c : Bool, ∀ u : Fin 2 → Bool,
    ((bigon a c).smoothing (stateOf (bigon a c) (n := 2) rfl u)).pair =
      (if u 0 = false ∧ u 1 = true then ((parallel a c).smoothing default).pair
        else ![1, 0, 3, 2]) ∧
    Fintype.card ((bigon a c).smoothing (stateOf (bigon a c) (n := 2) rfl u)).Loop =
      (if u 0 = true ∧ u 1 = false then 1 else 0) ∧
    signOf (bigon a c) (n := 2) rfl 0 = (if a = c then 1 else -1) ∧
    signOf (bigon a c) (n := 2) rfl 1 = (if a = c then -1 else 1) := by
  decide

/-- The two parallel strands have no loop. -/
theorem parallel_data : ∀ a c : Bool,
    Fintype.card ((parallel a c).smoothing default).Loop = 0 := by
  decide

/-- **Invariance under the second Reidemeister move**: two strands of which one passes over the
other and back have the Jones polynomial of two parallel strands, whatever their directions. -/
theorem jones_bigon (a c : Bool) : (bigon a c).jones = (parallel a c).jones := by
  have : IsEmpty (parallel a c).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  apply skeinEval_injective
  rw [skeinEval_jones (bigon a c) (n := 2) rfl, sum_state_two,
    jones_eq_mk_of_isEmpty (parallel a c) default, skeinEval_mk, parallel_data]
  obtain ⟨hp00, hc00, hs0, hs1⟩ := bigon_data a c ![false, false]
  obtain ⟨hp01, hc01, -, -⟩ := bigon_data a c ![false, true]
  obtain ⟨hp10, hc10, -, -⟩ := bigon_data a c ![true, false]
  obtain ⟨hp11, hc11, -, -⟩ := bigon_data a c ![true, true]
  rw [hp00, hp01, hp10, hp11, hc00, hc01, hc10, hc11, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two, Fin.prod_univ_two, hs0, hs1]
  have h1 : ∀ (M : Type) [AddCommGroup M] (A B C D : M), A + B + C + D = B + (A + C + D) := by
    intro M _ A B C D
    abel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, Bool.true_eq_false,
    and_false, and_true, and_self, if_false, if_true]
  rw [h1, ← Finsupp.single_add, ← Finsupp.single_add]
  by_cases hac : a = c
  · simp only [if_pos hac, jonesWeight_one_false, jonesWeight_one_true,
      jonesWeight_neg_one_false, jonesWeight_neg_one_true, pow_zero, pow_one, mul_one, mul_neg,
      neg_mul, neg_neg, mul_add, ← T_add]
    norm_num
  · simp only [if_neg hac, jonesWeight_one_false, jonesWeight_one_true,
      jonesWeight_neg_one_false, jonesWeight_neg_one_true, pow_zero, pow_one, mul_one, mul_neg,
      neg_mul, neg_neg, mul_add, ← T_add]
    norm_num

/-! ### The third Reidemeister move -/

/-- **Invariance under the third Reidemeister move**: the two triangles of the move, three
strands that cross pairwise with the third strand on one side of the crossing of the two others
and on the other side, have the same Jones polynomial in the skein module of the crossingless
tangles with six ends, for all heights `h` of the three strands and all their directions. -/
theorem jones_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (triangle h a b c).jones = (triangle' h a b c).jones :=
  OrientedTangleDiagram.jones_triangle h a b c

/-! ### Two strands that cross once -/

/-- The two smoothings of two strands that cross once are the two smoothings of the crossing,
and the crossing is positive exactly when the directions of the strands and the over strand
are as stated. -/
theorem crossing_data : ∀ o a c b' : Bool,
    ((OrientedTangleDiagramSanity.crossing o a c).smoothing fun _ => b').pair =
        (crossingSmoothing o b').pair ∧
      Fintype.card ((OrientedTangleDiagramSanity.crossing o a c).smoothing fun _ => b').Loop =
        Fintype.card (crossingSmoothing o b').Loop ∧
      (OrientedTangleDiagramSanity.crossing o a c).sign (0 : Fin 1) =
        if ((a == c) != o) = true then 1 else -1 := by
  decide

/-- **The skein relation at a positive crossing**: two strands that cross once at a positive
crossing have the value `q` times the `0`-smoothing of the crossing minus `q²` times its
`1`-smoothing. -/
theorem jones_crossing_of_pos (o a c : Bool) (h : ((a == c) != o) = true) :
    (OrientedTangleDiagramSanity.crossing o a c).jones =
      (T 1 : ℤ[T;T⁻¹]) • SkeinModule.mk (crossingSmoothing o false) -
        (T 2 : ℤ[T;T⁻¹]) • SkeinModule.mk (crossingSmoothing o true) := by
  let _ : Unique (OrientedTangleDiagramSanity.crossing o a c).Crossing :=
    inferInstanceAs (Unique (Fin 1))
  obtain ⟨hp0, hc0, hs⟩ := crossing_data o a c false
  obtain ⟨hp1, hc1, -⟩ := crossing_data o a c true
  rw [jones_of_sign_eq_one _ (hs.trans (if_pos h)), mk_eq_of_pair_eq hp0 hc0,
    mk_eq_of_pair_eq hp1 hc1]

/-- **The skein relation at a negative crossing**: two strands that cross once at a negative
crossing have the value `-q⁻²` times the `0`-smoothing of the crossing plus `q⁻¹` times its
`1`-smoothing. -/
theorem jones_crossing_of_neg (o a c : Bool) (h : ¬ ((a == c) != o) = true) :
    (OrientedTangleDiagramSanity.crossing o a c).jones =
      -((T (-2) : ℤ[T;T⁻¹]) • SkeinModule.mk (crossingSmoothing o false)) +
        (T (-1) : ℤ[T;T⁻¹]) • SkeinModule.mk (crossingSmoothing o true) := by
  let _ : Unique (OrientedTangleDiagramSanity.crossing o a c).Crossing :=
    inferInstanceAs (Unique (Fin 1))
  obtain ⟨hp0, hc0, hs⟩ := crossing_data o a c false
  obtain ⟨hp1, hc1, -⟩ := crossing_data o a c true
  rw [jones_of_sign_eq_neg_one _ (hs.trans (if_neg h)), mk_eq_of_pair_eq hp0 hc0,
    mk_eq_of_pair_eq hp1 hc1]

/-! ### The Hopf link -/

/-- The smoothings of the Hopf link with two positive crossings: two loops when both crossings
are smoothed alike, one loop otherwise. -/
theorem hopf_data : ∀ u : Fin 2 → Bool,
    Fintype.card (OrientedTangleDiagramSanity.hopf.smoothing
        (stateOf OrientedTangleDiagramSanity.hopf (n := 2) rfl u)).Loop =
      Fintype.card (loops 0).Loop + (if u 0 = u 1 then 2 else 1) ∧
    signOf OrientedTangleDiagramSanity.hopf (n := 2) rfl 0 = 1 ∧
    signOf OrientedTangleDiagramSanity.hopf (n := 2) rfl 1 = 1 := by
  decide

/-- **The Hopf link**: with two positive crossings its Jones polynomial is
`1 + q² + q⁴ + q⁶` times the empty smoothing. -/
theorem jones_hopf : OrientedTangleDiagramSanity.hopf.jones =
    (1 + T 2 + T 4 + T 6 : ℤ[T;T⁻¹]) • SkeinModule.mk (loops 0) := by
  have hp : ∀ O : Smoothing 0, O.pair = (loops 0).pair := fun O => funext fun i => i.elim0
  obtain ⟨hc00, hs0, hs1⟩ := hopf_data ![false, false]
  obtain ⟨hc01, -, -⟩ := hopf_data ![false, true]
  obtain ⟨hc10, -, -⟩ := hopf_data ![true, false]
  obtain ⟨hc11, -, -⟩ := hopf_data ![true, true]
  rw [jones_eq_sum_fin OrientedTangleDiagramSanity.hopf (n := 2) rfl, sum_state_two,
    mk_eq_pow_smul (hp _) _ hc00, mk_eq_pow_smul (hp _) _ hc01, mk_eq_pow_smul (hp _) _ hc10,
    mk_eq_pow_smul (hp _) _ hc11, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two, hs0, hs1, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul,
    ← add_smul, ← add_smul]
  refine congrArg (fun x : ℤ[T;T⁻¹] => x • SkeinModule.mk (loops 0)) ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, Bool.true_eq_false,
    if_false, if_true, jonesWeight_one_false, jonesWeight_one_true, pow_one, pow_two, mul_neg,
    neg_mul, neg_neg, mul_add, add_mul, ← T_add]
  norm_num
  abel

/-- The Jones polynomial tells the Hopf link from two loops without crossings, whose value is
`(q + q⁻¹) ^ 2` times the empty smoothing. -/
theorem jones_hopf_ne : OrientedTangleDiagramSanity.hopf.jones ≠
    ((T 1 + T (-1) : ℤ[T;T⁻¹]) ^ 2) • SkeinModule.mk (loops 0) := by
  rw [jones_hopf]
  intro h
  have h2 : ((1 + T 2 + T 4 + T 6 : ℤ[T;T⁻¹]) - (T 1 + T (-1)) ^ 2) • SkeinModule.mk (loops 0) =
      0 := by
    rw [sub_smul, h, sub_self]
  have h3 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 6) ((smul_mk_eq_zero_iff _ _).1 h2)
  have h4 : (1 : ℤ[T;T⁻¹]).coeff 6 = 0 := by
    rw [← T_zero, T_apply]
    norm_num
  simp only [pow_two, mul_add, add_mul, ← T_add] at h3
  norm_num [T_apply, h4] at h3

/-! ### The closed form -/

/-- The sign of a crossing is `1` or `-1`. -/
theorem sign_eq_or (D : OrientedTangleDiagram s) (c : D.Crossing) :
    D.sign c = 1 ∨ D.sign c = -1 := by
  unfold OrientedTangleDiagram.sign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A product of powers of `q` is the power of `q` with the sum of the exponents. -/
theorem prod_T {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ S, (T (f i) : ℤ[T;T⁻¹]) = T (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, T_zero]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, T_add]

/-- The coefficient of the skein relations as a sign times a power of `q`. -/
theorem jonesWeight_eq (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (b : Bool) :
    jonesWeight ε b = (-1) ^ ((if b = true then 1 else 0) + (if ε = -1 then 1 else 0)) *
      T ((if b = true then 1 else 0) + (if ε = 1 then 1 else -2)) := by
  rcases hε with rfl | rfl <;> cases b <;> simp [jonesWeight]

/-- **The closed form**: in a diagram with `n₊` positive and `n₋` negative crossings, the state
that gives the `1`-smoothing to `h` crossings contributes its smoothing with the coefficient
`(-1) ^ (h + n₋) * q ^ (h + n₊ - 2 * n₋)`: the sign of the homological degree `h - n₋` of this
smoothing in Khovanov's complex, and `q` to its shift `(h - n₋) + n₊ - n₋` there. -/
theorem jones_eq_sum_card (D : OrientedTangleDiagram s) :
    D.jones = ∑ t : D.State,
      ((-1) ^ ((Finset.univ.filter fun c => t c = true).card + D.numNegative) *
        T (((Finset.univ.filter fun c => t c = true).card : ℤ) + D.numPositive -
          2 * D.numNegative) : ℤ[T;T⁻¹]) • SkeinModule.mk (D.smoothing t) := by
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [Finset.prod_congr rfl fun c _ => jonesWeight_eq (D.sign c) (sign_eq_or D c) (t c),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, prod_T, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have h1 : (Finset.univ.filter fun c => D.sign c = -1).card = D.numNegative := rfl
  have h2 : ∑ c : D.Crossing, (if D.sign c = 1 then (1 : ℤ) else -2) =
      (D.numPositive : ℤ) - 2 * D.numNegative := by
    have h3 : ∀ c : D.Crossing, (if D.sign c = 1 then (1 : ℤ) else -2) =
        (if D.sign c = 1 then 1 else 0) - 2 * (if D.sign c = -1 then 1 else 0) := by
      intro c
      rcases sign_eq_or D c with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole]
    rfl
  rw [h2, Finset.sum_boole, h1, Nat.cast_id, Nat.cast_id, add_sub_assoc]

/-! ### Links: the unnormalized Jones polynomial of the link diagram -/

section Links

open LinkPoly.UnnormalizedJonesSanity

/-- The pairs (number of `1`-smoothings, number of loops of the smoothing) of all the states of
a tangle diagram without ends. -/
def stateProfile (D : OrientedTangleDiagram []) : Multiset (ℕ × ℕ) :=
  Finset.univ.val.map fun t : D.State =>
    ((Finset.univ.filter fun c => t c = true).card, Fintype.card (D.smoothing t).Loop)

/-- The Jones polynomial of a tangle diagram without ends from the list of its states: a state
with `h` crossings in the `1`-smoothing and `l` loops contributes
`(-1) ^ (h + n₋) * q ^ (h + n₊ - 2 * n₋) * (q + q⁻¹) ^ l` times the empty smoothing. -/
theorem jones_eq_stateProfile (D : OrientedTangleDiagram []) :
    D.jones = ((stateProfile D).map fun p : ℕ × ℕ =>
      ((-1) ^ (p.1 + D.numNegative) * T ((p.1 : ℤ) + D.numPositive - 2 * D.numNegative) :
        ℤ[T;T⁻¹]) * (T 1 + T (-1)) ^ p.2).sum • SkeinModule.mk (loops 0) := by
  have hp : ∀ O : Smoothing 0, O.pair = (loops 0).pair := fun O => funext fun i => i.elim0
  have hc : ∀ O : Smoothing 0,
      Fintype.card O.Loop = Fintype.card (loops 0).Loop + Fintype.card O.Loop := fun O => by
    change _ = Fintype.card (Fin 0) + _
    rw [Fintype.card_fin, zero_add]
  rw [jones_eq_sum_card, stateProfile, Multiset.map_map]
  change _ = (∑ t : D.State, _) • _
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mk_eq_pow_smul (hp _) _ (hc (D.smoothing t)), smul_smul]
  rfl

/-- **For links the Jones polynomial is the unnormalized Jones polynomial of the link
diagram**, whenever the two ways of counting agree: if the link diagram of a tangle diagram
without ends has as many positive and as many negative crossings, and its states have as many
circles as the smoothings of the tangle diagram have loops, then the Jones polynomial of the
tangle diagram is the unnormalized Jones polynomial `LinkPoly.unnormalizedJones` of the link
diagram times the empty smoothing. -/
theorem jones_eq_unnormalizedJones_of_profile (D : OrientedTangleDiagram [])
    (hp : (Finset.univ.filter fun c => (toCode D).1.sign (toCode D).2 c = 1).card =
      D.numPositive)
    (hm : (Finset.univ.filter fun c => (toCode D).1.sign (toCode D).2 c = -1).card =
      D.numNegative)
    (h : profile (toCode D).1 = stateProfile D) :
    D.jones = LinkPoly.unnormalizedJones (toCode D).1 (toCode D).2 • SkeinModule.mk (loops 0) := by
  rw [jones_eq_stateProfile, unnormalizedJones_eq _ _ _ _ hp hm, qBracket_eq_profile, h,
    ← Multiset.sum_map_mul_left]
  congr 2
  refine Multiset.map_congr rfl fun p _ => ?_
  rw [neg_pow (T 1 : ℤ[T;T⁻¹]) p.1, T_pow, mul_one, pow_add, add_sub_assoc, T_add]
  ring

/-- **The Hopf link**: its Jones polynomial is the unnormalized Jones polynomial of its link
diagram times the empty smoothing. -/
theorem jones_hopf_eq_unnormalizedJones :
    OrientedTangleDiagramSanity.hopf.jones =
      LinkPoly.unnormalizedJones (toCode OrientedTangleDiagramSanity.hopf).1
        (toCode OrientedTangleDiagramSanity.hopf).2 • SkeinModule.mk (loops 0) :=
  jones_eq_unnormalizedJones_of_profile _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **The trefoils**: the Jones polynomial of the left-handed and of the right-handed trefoil is
the unnormalized Jones polynomial of its link diagram times the empty smoothing. -/
theorem jones_trefoil_eq_unnormalizedJones (b : Bool) :
    (LinkCodeSanity.trefoil b).jones =
      LinkPoly.unnormalizedJones (toCode (LinkCodeSanity.trefoil b)).1
        (toCode (LinkCodeSanity.trefoil b)).2 • SkeinModule.mk (loops 0) := by
  cases b
  · exact jones_eq_unnormalizedJones_of_profile _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact jones_eq_unnormalizedJones_of_profile _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end Links

end TangleJonesSanity

end BarNatan
