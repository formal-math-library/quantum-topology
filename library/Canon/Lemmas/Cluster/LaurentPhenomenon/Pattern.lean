import Canon.Lemmas.Cluster.LaurentPhenomenon.Graded
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Exchange patterns with coefficients in an abelian group

The exchangeable labels form a finite type `n`, the frozen ones a finite type `m`. The data of a
seed are a coefficient in an abelian group `P` and an integer column for every exchangeable
label. The only properties of the coefficient rule that the Laurent phenomenon uses are recorded
in `Cluster.LaurentPhenomenon.CoeffRule`: a function `h` with `h p⁻¹ = h p * p⁻¹`, in a
semifield `p ↦ p ⊕ 1`, and a map to the units of the ring of scalars.

* `Cluster.LaurentPhenomenon.Data.mut`: mutation of coefficients and columns.
* `Cluster.LaurentPhenomenon.newVar`: the new variable as a Laurent polynomial.
* `Cluster.LaurentPhenomenon.Seed.ev`: evaluation of Laurent polynomials at a seed in a field.
* `Cluster.LaurentPhenomenon.Seed.IsStep.injective`: mutation keeps that evaluation injective.
-/

namespace Cluster

namespace LaurentPhenomenon

open AddMonoidAlgebra

/-- What the proof uses of a coefficient semifield `P` and of its map to the scalars `A`. -/
structure CoeffRule (P A : Type*) [CommGroup P] [CommRing A] where
  /-- In a semifield, the map `p ↦ p ⊕ 1`. -/
  h : P → P
  /-- The compatibility of `h` with inversion. -/
  h_inv : ∀ p, h p⁻¹ = h p * p⁻¹
  /-- The coefficients as units of the scalars. -/
  ψ : P →* Aˣ
  /-- No sum of two coefficients vanishes. -/
  add_ne_zero : ∀ p q, (ψ p : A) + ψ q ≠ 0

/-- The coefficients and the columns of a seed. -/
@[ext]
structure Data (n m P : Type*) where
  /-- The coefficient of each exchangeable label. -/
  y : n → P
  /-- The column of each exchangeable label. -/
  col : n → n ⊕ m → ℤ

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {P : Type*} [CommGroup P] {A : Type*} [CommRing A]

/-- The column `j` after mutation at `k`. -/
def mutCol (col : n → n ⊕ m → ℤ) (k j : n) (l : n ⊕ m) : ℤ :=
  if j = k then -col k l
  else if l = Sum.inl k then -col j l
  else col j l + (max (col k l) 0 * max (col j (Sum.inl k)) 0 -
    max (-col k l) 0 * max (-col j (Sum.inl k)) 0)

/-- The mutation of coefficients and columns at `k`. -/
def Data.mut (R : CoeffRule P A) (D : Data n m P) (k : n) : Data n m P where
  y j := if j = k then (D.y k)⁻¹
    else D.y j * D.y k ^ max (D.col j (Sum.inl k)) 0 * R.h (D.y k) ^ (-D.col j (Sum.inl k))
  col := mutCol D.col k

/-- The opposite data: inverse coefficients and negated columns. -/
def Data.op (D : Data n m P) : Data n m P where
  y j := (D.y j)⁻¹
  col j l := -D.col j l

/-- The principal part has zero diagonal, and opposite entries have opposite signs. -/
structure SignRule (col : n → n ⊕ m → ℤ) : Prop where
  /-- The diagonal entries vanish. -/
  diag : ∀ j, col j (Sum.inl j) = 0
  /-- The entries `(i, j)` and `(j, i)` have opposite signs. -/
  sign : ∀ i j, col j (Sum.inl i) < 0 ↔ 0 < col i (Sum.inl j)

/-- The sign rule holds after every sequence of mutations. -/
def Data.Valid (D : Data n m P) : Prop :=
  ∀ w : List n, SignRule (w.foldl mutCol D.col)

/-- The columns are linearly independent over the integers. -/
def Data.Indep (D : Data n m P) : Prop :=
  ∀ c : n → ℤ, (∀ l, ∑ j, c j * D.col j l = 0) → c = 0

omit [Fintype n] [Fintype m] in
/-- Mutation commutes with passing to the opposite data. -/
theorem Data.mut_op (R : CoeffRule P A) (D : Data n m P) (k : n) :
    D.op.mut R k = (D.mut R k).op := by
  ext j l
  · simp only [Data.mut, Data.op]
    split_ifs with h
    · rfl
    · have hp : ∀ b : ℤ, max (-b) 0 = max b 0 - b := fun b => by omega
      rw [R.h_inv, hp, neg_neg, mul_zpow, inv_zpow, zpow_sub, zpow_neg]
      simp only [inv_zpow]
      have e : ∀ u v w z : P, u⁻¹ * (v * w⁻¹)⁻¹ * (z * w⁻¹) = (u * v * z⁻¹)⁻¹ := fun u v w z =>
        Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
      exact e _ _ _ _
  · simp only [Data.mut, Data.op, mutCol]
    split_ifs
    · rfl
    · rfl
    · simp only [neg_neg]
      ring

omit [Fintype n] [Fintype m] in
/-- Mutation at one label twice gives the data back. -/
theorem Data.mut_mut (R : CoeffRule P A) (D : Data n m P) (k : n) :
    (D.mut R k).mut R k = D := by
  ext j l
  · simp only [Data.mut]
    by_cases h : j = k
    · simp [h]
    · have hb : mutCol D.col k j (Sum.inl k) = -D.col j (Sum.inl k) := by simp [mutCol, h]
      have hp : max (-D.col j (Sum.inl k)) 0 =
          max (D.col j (Sum.inl k)) 0 - D.col j (Sum.inl k) := by omega
      simp only [if_neg h, if_true, hb, hp, neg_neg, R.h_inv]
      rw [mul_zpow, inv_zpow, inv_zpow, zpow_sub, zpow_neg]
      simp only [mul_inv_rev, inv_inv, mul_comm, mul_left_comm, mul_assoc]
      simp
  · simp only [Data.mut]
    by_cases h : j = k
    · subst h
      simp [mutCol]
    · by_cases hl : l = Sum.inl k
      · subst hl
        simp [mutCol, h]
      · simp only [mutCol, if_neg h, if_neg hl, if_true, neg_neg]
        ring

omit [Fintype n] [Fintype m] [CommGroup P] in
/-- The sign rule holds for the data themselves. -/
theorem Data.Valid.signRule {D : Data n m P} (hD : D.Valid) : SignRule D.col := hD []

omit [Fintype n] [Fintype m] [CommGroup P] in
/-- The diagonal entries vanish. -/
theorem Data.Valid.diag {D : Data n m P} (hD : D.Valid) (j : n) : D.col j (Sum.inl j) = 0 :=
  hD.signRule.diag j

omit [Fintype n] [Fintype m] in
/-- The sign rule is kept by mutation. -/
theorem Data.Valid.mut (R : CoeffRule P A) {D : Data n m P} (hD : D.Valid) (k : n) :
    (D.mut R k).Valid := fun w => hD (k :: w)

omit [Fintype n] [Fintype m] [CommGroup P] in
/-- If some positive diagonal matrix makes the principal part skew-symmetric, then the sign rule
holds after every sequence of mutations. -/
theorem Data.valid_of_skewSymmetrizable {D : Data n m P} {d : n → ℤ} (hd : ∀ i, 0 < d i)
    (h0 : ∀ j, D.col j (Sum.inl j) = 0)
    (hs : ∀ i j, d i * D.col j (Sum.inl i) = -(d j * D.col i (Sum.inl j))) : D.Valid := by
  intro w
  generalize D.col = col at h0 hs
  induction w generalizing col with
  | nil =>
    refine ⟨h0, fun i j => ?_⟩
    rw [List.foldl_nil]
    constructor <;> intro h <;> nlinarith [hs i j, hd i, hd j]
  | cons k w ih =>
    have smul_max : ∀ (i : n) (x : ℤ), d i * max x 0 = max (d i * x) 0 := fun i x => by
      rw [mul_max_of_nonneg _ _ (hd i).le, mul_zero]
    refine ih _ (fun j => ?_) fun i j => ?_
    · simp only [mutCol]
      split_ifs with h h2
      · simp [h, h0]
      · simp only [Sum.inl.injEq] at h2
        exact absurd h2 h
      · have h1 := hs j k
        rcases lt_trichotomy (col j (Sum.inl k)) 0 with hb | hb | hb
        · have : 0 < col k (Sum.inl j) := by nlinarith [hd j, hd k]
          rw [h0, max_eq_right hb.le, max_eq_right (show -col k (Sum.inl j) ≤ 0 by omega)]
          ring
        · rw [h0, hb]
          simp
        · have : col k (Sum.inl j) < 0 := by nlinarith [hd j, hd k]
          rw [h0, max_eq_right (show -col j (Sum.inl k) ≤ 0 by omega), max_eq_right this.le]
          ring
    · simp only [mutCol, Sum.inl.injEq]
      by_cases hi : i = k <;> by_cases hj : j = k
      · simp [hi, hj, h0]
      · subst hi
        simp only [if_neg hj, if_true]
        linarith [hs i j]
      · subst hj
        simp only [if_neg hi, if_true]
        linarith [hs i j]
      · simp only [if_neg hi, if_neg hj]
        -- compare the two corrections through the sign rule at the label `k`
        have e1 : d i * max (col k (Sum.inl i)) 0 = d k * max (-col i (Sum.inl k)) 0 := by
          rw [smul_max, smul_max, hs i k, mul_neg]
        have e2 : d i * max (-col k (Sum.inl i)) 0 = d k * max (col i (Sum.inl k)) 0 := by
          rw [smul_max, smul_max, mul_neg, hs i k, neg_neg]
        have e3 : d j * max (col k (Sum.inl j)) 0 = d k * max (-col j (Sum.inl k)) 0 := by
          rw [smul_max, smul_max, hs j k, mul_neg]
        have e4 : d j * max (-col k (Sum.inl j)) 0 = d k * max (col j (Sum.inl k)) 0 := by
          rw [smul_max, smul_max, mul_neg, hs j k, neg_neg]
        linear_combination hs i j + max (col j (Sum.inl k)) 0 * e1 -
          max (-col j (Sum.inl k)) 0 * e2 + max (col i (Sum.inl k)) 0 * e3 -
          max (-col i (Sum.inl k)) 0 * e4

omit [Fintype m] in
/-- The columns stay independent. -/
theorem Data.Indep.mut (R : CoeffRule P A) {D : Data n m P} (hD : D.Valid) (hi : D.Indep)
    (k : n) : (D.mut R k).Indep := by
  intro c hc
  -- the new columns are the image of a triangular change of the old ones
  set c' : n → ℤ := fun j => if j = k then
      ∑ i, (if i = k then -c k else c i * max (D.col i (Sum.inl k)) 0) else c j with hc'
  have hsum : ∀ f : n → ℤ, ∑ j, c' j * f j =
      ∑ i, (if i = k then -(c k * f k) else c i * f i + c i * max (D.col i (Sum.inl k)) 0 * f k) := by
    intro f
    have h1 : ∀ j, c' j * f j = (if j = k then c' k * f k else 0) +
        (if j = k then 0 else c j * f j) := fun j => by
      by_cases hj : j = k
      · simp [hj]
      · simp [hc', hj]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ k)]
    simp only [hc', if_true]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hk : ∑ j, c' j * D.col j (Sum.inl k) = 0 := by
    rw [hsum, ← neg_eq_zero, ← hc (Sum.inl k), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Data.mut, mutCol]
    split_ifs with h
    · subst h
      simp [hD.diag]
    · rw [hD.diag]
      ring
  have hz : c' = 0 := by
    refine hi c' fun l => ?_
    by_cases hl : l = Sum.inl k
    · rw [hl]
      exact hk
    · have h2 := hc l
      have h3 : ∑ j, c j * (D.mut R k).col j l =
          ∑ j, c' j * D.col j l +
            max (-D.col k l) 0 * ∑ j, c' j * D.col j (Sum.inl k) := by
        rw [hsum, hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Data.mut, mutCol, if_neg hl]
        split_ifs with h
        · subst h
          simp [hD.diag]
        · have hb : max (D.col k l) 0 - max (-D.col k l) 0 = D.col k l := by omega
          have hb' : max (D.col i (Sum.inl k)) 0 - max (-D.col i (Sum.inl k)) 0 =
              D.col i (Sum.inl k) := by omega
          rw [hD.diag]
          linear_combination c i * max (D.col i (Sum.inl k)) 0 * hb +
            c i * max (-D.col k l) 0 * hb'
      rw [hk, mul_zero, add_zero, h2] at h3
      exact h3.symm
  funext j
  by_cases hj : j = k
  · subst hj
    have h4 := congrFun hz j
    simp only [hc', if_true, Pi.zero_apply] at h4
    have h5 : ∀ i, i ≠ j → c i = 0 := fun i hi' => by
      simpa [hc', hi'] using congrFun hz i
    rw [Finset.sum_eq_single j (fun i _ hi' => by simp [hi', h5 i hi'])
      (fun h => absurd (Finset.mem_univ j) h), if_pos rfl, neg_eq_zero] at h4
    exact h4
  · simpa [hc', hj] using congrFun hz j

/-- The exponent vector of the positive part of a column. -/
def posPart' (v : n ⊕ m → ℤ) : n ⊕ m → ℤ := fun l => max (v l) 0

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- A column is the difference of its positive and negative parts. -/
theorem posPart'_sub (v : n ⊕ m → ℤ) : posPart' v - posPart' (-v) = v := by
  funext l
  simp only [posPart', Pi.sub_apply, Pi.neg_apply]
  omega

/-- The exchange binomial of a coefficient and a column. -/
noncomputable def binom (R : CoeffRule P A) (p : P) (v : n ⊕ m → ℤ) :
    AddMonoidAlgebra A (n ⊕ m → ℤ) :=
  single (posPart' v) (R.ψ (p * (R.h p)⁻¹) : A) + single (posPart' (-v)) (R.ψ (R.h p)⁻¹ : A)

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The exchange binomial is the same for the opposite data. -/
theorem binom_op (R : CoeffRule P A) (p : P) (v : n ⊕ m → ℤ) :
    binom R p⁻¹ (-v) = binom R p v := by
  rw [binom, binom, neg_neg, add_comm, R.h_inv]
  simp [mul_inv_rev, mul_comm]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The exchange binomial is a monomial times `1 + p X^v`. -/
theorem binom_eq (R : CoeffRule P A) (p : P) (v : n ⊕ m → ℤ) :
    binom R p v =
      single (posPart' (-v)) (R.ψ (R.h p)⁻¹ : A) * (1 + single v (R.ψ p : A)) := by
  rw [binom, mul_add, mul_one, single_mul_single, ← Units.val_mul, ← map_mul,
    mul_comm (R.h p)⁻¹ p, add_comm]
  congr 3
  conv_rhs => arg 2; rw [← posPart'_sub v]
  abel

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The exchange binomial is not zero. -/
theorem binom_ne_zero (R : CoeffRule P A) (p : P) (v : n ⊕ m → ℤ) : binom R p v ≠ 0 := by
  classical
  intro h
  have hnz : ∀ q, (R.ψ q : A) ≠ 0 := fun q h0 => by
    have h1 := R.add_ne_zero q q
    rw [h0, add_zero] at h1
    exact h1 rfl
  have h1 := congrArg (fun q : AddMonoidAlgebra A (n ⊕ m → ℤ) => q.coeff (posPart' v)) h
  simp only [binom, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply,
    coeff_zero, Finsupp.zero_apply, if_true] at h1
  split_ifs at h1 with he
  · exact R.add_ne_zero _ _ h1
  · exact hnz _ (by simpa using h1)

/-- The new variable of the mutation at `k` as a Laurent polynomial in the old ones. -/
noncomputable def newVar (R : CoeffRule P A) (D : Data n m P) (k : n) :
    AddMonoidAlgebra A (n ⊕ m → ℤ) :=
  binom R (D.y k) (D.col k) * single (-Pi.single (Sum.inl k) 1) 1

omit [Fintype n] [Fintype m] in
/-- The new variable is the same for the opposite data. -/
theorem newVar_op (R : CoeffRule P A) (D : Data n m P) (k : n) :
    newVar R D.op k = newVar R D k := by
  rw [newVar, newVar, show D.op.col k = -D.col k from rfl, show D.op.y k = (D.y k)⁻¹ from rfl,
    binom_op]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The coordinate functional of a label. -/
def coord (l : n ⊕ m) : (n ⊕ m → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) l

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The binomial of a column vanishing at a label has degree zero in it. -/
theorem homog_binom (R : CoeffRule P A) (p : P) {v : n ⊕ m → ℤ} {l : n ⊕ m} (hv : v l = 0) :
    Homog (coord l) 0 (binom R p v) := by
  refine Homog.add ?_ ?_ <;>
    [have h := homog_single (coord l) (posPart' v) (R.ψ (p * (R.h p)⁻¹) : A);
     have h := homog_single (coord l) (posPart' (-v)) (R.ψ (R.h p)⁻¹ : A)] <;>
    simpa [coord, posPart', hv] using h

omit [Fintype n] [Fintype m] in
/-- The new variable has degree `-1` in the old one. -/
theorem homog_newVar (R : CoeffRule P A) {D : Data n m P} (hD : D.Valid) (k : n) :
    Homog (coord (Sum.inl k)) (-1) (newVar R D k) := by
  have h := (homog_binom R (D.y k) (hD.diag k)).mul
    (homog_single (coord (Sum.inl k)) (-Pi.single (Sum.inl k) 1 : n ⊕ m → ℤ) (1 : A))
  simpa [coord, newVar] using h

/-- A seed of the pattern in a field: the data and a non-zero element for every label. -/
structure Seed (n m P K : Type*) [Monoid K] where
  /-- The coefficients and the columns. -/
  D : Data n m P
  /-- The cluster and frozen variables. -/
  X : n ⊕ m → Kˣ

variable {K : Type*} [Field K]

/-- The monomials in the variables of a seed. -/
def Seed.mono (S : Seed n m P K) : Multiplicative (n ⊕ m → ℤ) →* K where
  toFun g := ((∏ l, S.X l ^ g.toAdd l : Kˣ) : K)
  map_one' := by simp
  map_mul' g g' := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

/-- The evaluation of Laurent polynomials at the variables of a seed. -/
noncomputable def Seed.ev (f : A →+* K) (S : Seed n m P K) :
    AddMonoidAlgebra A (n ⊕ m → ℤ) →+* K :=
  liftNCRingHom f S.mono fun _ _ => Commute.all _ _

omit [DecidableEq n] [DecidableEq m] [CommGroup P] in
/-- The evaluation of a monomial. -/
theorem Seed.ev_single (f : A →+* K) (S : Seed n m P K) (g : n ⊕ m → ℤ) (a : A) :
    S.ev f (single g a) = f a * ((∏ l, S.X l ^ g l : Kˣ) : K) := by
  simp [Seed.ev, Seed.mono, liftNCRingHom_single]

omit [CommGroup P] in
/-- The evaluation of a variable. -/
theorem Seed.ev_single_single (f : A →+* K) (S : Seed n m P K) (l : n ⊕ m) :
    S.ev f (single (Pi.single l 1) 1) = S.X l := by
  rw [S.ev_single, Finset.prod_eq_single l] <;> simp +contextual

omit [CommGroup P] in
/-- The evaluation of an inverse variable. -/
theorem Seed.ev_single_neg_single (f : A →+* K) (S : Seed n m P K) (l : n ⊕ m) :
    S.ev f (single (-Pi.single l 1) 1) = ((S.X l)⁻¹ : Kˣ) := by
  rw [S.ev_single, Finset.prod_eq_single l] <;> simp +contextual

omit [CommGroup P] in
/-- Two seeds that agree where a Laurent polynomial has terms evaluate it alike. -/
theorem Seed.ev_congr (f : A →+* K) {S S' : Seed n m P K} {l₀ : n ⊕ m}
    (hX : ∀ l, l ≠ l₀ → S'.X l = S.X l) {r : AddMonoidAlgebra A (n ⊕ m → ℤ)}
    (hr : Homog (coord l₀) 0 r) : S'.ev f r = S.ev f r := by
  classical
  rw [← sum_coeff_single r]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [S'.ev_single, S.ev_single]
  congr 2
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l = l₀
  · have h0 : g l₀ = 0 := hr g hg
    rw [hl, h0, zpow_zero, zpow_zero]
  · rw [hX l hl]

/-- The seed `S'` is the mutation of `S` at `k`. -/
structure Seed.IsStep (R : CoeffRule P A) (f : A →+* K) (k : n) (S S' : Seed n m P K) :
    Prop where
  /-- The data are mutated. -/
  data : S'.D = S.D.mut R k
  /-- The other variables are unchanged. -/
  others : ∀ l, l ≠ Sum.inl k → S'.X l = S.X l
  /-- The new variable is given by the exchange relation. -/
  new : (S'.X (Sum.inl k) : K) = S.ev f (newVar R S.D k)

/-- The seed with opposite data. -/
def Seed.op (S : Seed n m P K) : Seed n m P K := ⟨S.D.op, S.X⟩

/-- Mutation commutes with passing to the opposite seed. -/
theorem Seed.IsStep.op {R : CoeffRule P A} {f : A →+* K} {k : n} {S S' : Seed n m P K}
    (h : S.IsStep R f k S') : S.op.IsStep R f k S'.op :=
  ⟨by
    change S'.D.op = S.D.op.mut R k
    rw [Data.mut_op, h.data],
   h.others, by
    change (S'.X (Sum.inl k) : K) = S.ev f (newVar R S.D.op k)
    rw [newVar_op]
    exact h.new⟩

/-- The product of the two variables of a mutation is the exchange binomial. -/
theorem Seed.IsStep.mul_eq {R : CoeffRule P A} {f : A →+* K} {k : n} {S S' : Seed n m P K}
    (h : S.IsStep R f k S') :
    (S.X (Sum.inl k) : K) * S'.X (Sum.inl k) = S.ev f (binom R (S.D.y k) (S.D.col k)) := by
  rw [h.new, newVar, map_mul, S.ev_single_neg_single, mul_left_comm, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, mul_one]

/-- Mutation is an involution. -/
theorem Seed.IsStep.symm {R : CoeffRule P A} {f : A →+* K} {k : n} {S S' : Seed n m P K}
    (hD : S.D.Valid) (h : S.IsStep R f k S') : S'.IsStep R f k S where
  data := by rw [h.data, Data.mut_mut R]
  others l hl := (h.others l hl).symm
  new := by
    have hy : S'.D.y k = (S.D.y k)⁻¹ := by simp [h.data, Data.mut]
    have hc : S'.D.col k = -S.D.col k := by
      funext l
      simp [h.data, Data.mut, mutCol]
    rw [newVar, hy, hc, binom_op, map_mul, S'.ev_single_neg_single,
      Seed.ev_congr f h.others (homog_binom R _ (hD.diag k)), ← h.mul_eq, mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- Mutations exist at seeds with injective evaluation. -/
theorem Seed.exists_isStep [IsDomain A] (R : CoeffRule P A) {f : A →+* K} (S : Seed n m P K)
    (hS : Function.Injective (S.ev f)) (k : n) : ∃ S', S.IsStep R f k S' := by
  have hne : S.ev f (newVar R S.D k) ≠ 0 := fun h => by
    rw [← map_zero (S.ev f)] at h
    exact mul_ne_zero (binom_ne_zero R _ _) (by simp) (hS h)
  exact ⟨⟨S.D.mut R k, Function.update S.X (Sum.inl k) (Units.mk0 _ hne)⟩,
    rfl, fun l hl => Function.update_of_ne hl _ _, by simp⟩

/-- Mutation keeps the evaluation of Laurent polynomials injective. -/
theorem Seed.IsStep.injective [IsDomain A] {R : CoeffRule P A} {f : A →+* K} {k : n}
    {S S' : Seed n m P K} (hD : S.D.Valid) (h : S.IsStep R f k S')
    (hS : Function.Injective (S.ev f)) : Function.Injective (S'.ev f) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hne
  obtain ⟨g₀, hg₀⟩ := Finsupp.support_nonempty_iff.2 fun h0 => hne (coeff_eq_zero.1 h0)
  -- multiply by a power of the new variable to make its exponents natural numbers
  set N : ℕ := r.coeff.support.sup fun g => (g (Sum.inl k)).natAbs with hN
  set g' : (n ⊕ m → ℤ) → (n ⊕ m → ℤ) := fun g => Function.update g (Sum.inl k) 0 with hg'
  set T : (n ⊕ m → ℤ) → AddMonoidAlgebra A (n ⊕ m → ℤ) := fun g =>
    single (g' g) (r.coeff g) * newVar R S.D k ^ (g (Sum.inl k) + N).toNat with hT
  have hbd : ∀ g ∈ r.coeff.support, 0 ≤ g (Sum.inl k) + N := fun g hg => by
    have := Finset.le_sup (f := fun g : n ⊕ m → ℤ => (g (Sum.inl k)).natAbs) hg
    omega
  have hzero : S.ev f (∑ g ∈ r.coeff.support, T g) = 0 := by
    have h1 : ∀ g ∈ r.coeff.support, S.ev f (T g) =
        S'.ev f (single g (r.coeff g)) * (S'.X (Sum.inl k) : K) ^ N := by
      intro g hg
      have e : g = g' g + Pi.single (Sum.inl k) (g (Sum.inl k)) := by
        funext l
        by_cases hl : l = Sum.inl k <;> simp [hg', hl]
      have e2 : S.ev f (single (g' g) (r.coeff g)) = S'.ev f (single (g' g) (r.coeff g)) :=
        (Seed.ev_congr f h.others fun a ha => by
          have := homog_single (coord (Sum.inl k)) (g' g) (r.coeff g) a ha
          simpa [coord, hg'] using this).symm
      rw [hT, map_mul, map_pow, ← h.new, e2]
      conv_rhs => arg 1; rw [show single g (r.coeff g) =
        single (g' g) (r.coeff g) * single (Pi.single (Sum.inl k) (g (Sum.inl k))) (1 : A) by
          rw [single_mul_single, mul_one, ← e]]
      rw [map_mul, mul_assoc]
      congr 1
      rw [S'.ev_single, Finset.prod_eq_single (Sum.inl k)
        (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp), map_one, one_mul,
        Pi.single_eq_same, Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_natCast,
        ← zpow_add₀ (Units.ne_zero _), Int.toNat_of_nonneg (hbd g hg)]
    rw [map_sum, Finset.sum_congr rfl h1, ← Finset.sum_mul, ← map_sum,
      show ∑ g ∈ r.coeff.support, single g (r.coeff g) = r from sum_coeff_single r, hr, zero_mul]
  rw [← map_zero (S.ev f)] at hzero
  -- look at the component of the exponent of `g₀`
  set e₀ := g₀ (Sum.inl k)
  have hdeg : ∀ g ∈ r.coeff.support, Homog (coord (Sum.inl k)) (-(g (Sum.inl k) + N)) (T g) := by
    intro g hg
    have h2 := (homog_single (coord (Sum.inl k)) (g' g) (r.coeff g)).mul
      ((homog_newVar R hD k).pow (g (Sum.inl k) + N).toNat)
    simpa [coord, hg', Int.toNat_of_nonneg (hbd g hg)] using h2
  have hpart : ∀ s : Finset (n ⊕ m → ℤ), s ⊆ r.coeff.support →
      degreePart (coord (Sum.inl k)) (-(e₀ + N)) (∑ g ∈ s, T g) =
        (∑ g ∈ s.filter (fun g => g (Sum.inl k) = e₀), single (g' g) (r.coeff g)) *
          newVar R S.D k ^ (e₀ + N).toNat := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, degreePart_eq_zero (by simp)]
      simp
    | insert g s hgs ih =>
      rw [Finset.sum_insert hgs, degreePart_add,
        ih fun b hb => hs (Finset.mem_insert_of_mem hb), Finset.filter_insert]
      have hgm := hdeg g (hs (Finset.mem_insert_self g s))
      by_cases hge : g (Sum.inl k) = e₀
      · rw [if_pos hge, Finset.sum_insert (by simp [hgs]), add_mul]
        rw [hge] at hgm
        rw [hgm.degreePart_eq]
        simp only [hT, hge]
      · rw [if_neg hge, degreePart_eq_zero fun b hb => ?_, zero_add]
        rw [hgm b hb]
        omega
  have h3 := hpart r.coeff.support subset_rfl
  rw [hS hzero, degreePart_eq_zero (by simp)] at h3
  have hq : newVar R S.D k ≠ 0 := mul_ne_zero (binom_ne_zero R _ _) (by simp)
  have h4 := (mul_eq_zero.1 h3.symm).resolve_right (pow_ne_zero _ hq)
  have h5 := congrArg (fun q : AddMonoidAlgebra A (n ⊕ m → ℤ) => q.coeff (g' g₀)) h4
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_single, coeff_zero,
    Finsupp.zero_apply] at h5
  rw [Finset.sum_eq_single g₀] at h5
  · rw [Finsupp.single_eq_same] at h5
    exact Finsupp.mem_support_iff.1 hg₀ h5
  · intro b hb hne'
    rw [Finsupp.single_apply, if_neg]
    intro e
    apply hne'
    funext l
    by_cases hl : l = Sum.inl k
    · rw [hl]
      exact (Finset.mem_filter.1 hb).2
    · simpa [hg', hl] using congrFun e l
  · intro hb
    exact absurd ((Finset.mem_filter (p := fun g : n ⊕ m → ℤ => g (Sum.inl k) = e₀)).2
      ⟨hg₀, rfl⟩) hb

end LaurentPhenomenon

end Cluster
