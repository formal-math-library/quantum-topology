/-
Series of ranks of products of minors of several Hankel matrices.
-/
import Canon.Lemmas.Cluster.ResidueRank.Move.Reduction
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Series of ranks of products of minors

Several Hankel matrices give a series in as many variables: at `ν` the rank of the form of the
products of their minors of sizes `ν`. Replacing one matrix by that of the inverse polynomial
changes the series by powers of one factor `1 + X j`.

## Main results

* `Cluster.ResidueRank.tupleSeries_update`: one replacement.
* `Cluster.ResidueRank.tupleRank_le`: pullbacks in every entry.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace Cluster.ResidueRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (l : A →ₗ[K] K)

/-- The Hankel matrices of the data: polynomial, first index and size. -/
def hankelFamily {κ : Type*} (t : κ → Polynomial A × ℤ × ℕ) (i : κ) :
    Matrix (Fin (t i).2.2) (Fin (t i).2.2) A :=
  hankel (t i).1 (t i).2.1 (t i).2.2 (t i).2.2

/-- The rank of the products of the minors of sizes `ν`. -/
def tupleRank (t : ι → Polynomial A × ℤ × ℕ) (ν : ι → ℕ) : ℕ :=
  formRank l (tupleMinor (hankelFamily t) ν)

/-- The series of these ranks. -/
def tupleSeries (t : ι → Polynomial A × ℤ × ℕ) : MvPowerSeries ι ℕ :=
  fun d => tupleRank l t d

variable [FiniteDimensional K A]

omit [FiniteDimensional K A] in
/-- Minors larger than a matrix vanish. -/
theorem tupleRank_eq_zero (t : ι → Polynomial A × ℤ × ℕ) {ν : ι → ℕ} {j : ι}
    (h : (t j).2.2 < ν j) : tupleRank l t ν = 0 := by
  have h0 : tupleMinor (hankelFamily t) ν = 0 := by
    refine Matrix.ext fun f g => Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨a, b, hab, hf⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (f j) (by simpa using h)
    exact Matrix.det_zero_of_row_eq hab (funext fun c => by simp [hf])
  have h1 : formMap l (0 : Matrix (∀ i, Fin (ν i) → Fin (t i).2.2)
      (∀ i, Fin (ν i) → Fin (t i).2.2) A) = 0 :=
    LinearMap.ext fun u => LinearMap.ext fun v => by simp [formMap_apply]
  rw [tupleRank, h0, formRank, h1, LinearMap.range_zero, finrank_bot]

omit [FiniteDimensional K A] in
/-- The rank with one matrix split off. -/
theorem tupleMinor_eq_submatrix (t : ι → Polynomial A × ℤ × ℕ) (ν : ι → ℕ) (j : ι) :
    tupleMinor (hankelFamily t) ν =
      (tupleMinor (hankelFamily fun i : {i // i ≠ j} => t i) (fun i => ν i) ⊗ₖ
        minorMatrix (ν j) (hankelFamily t j)).submatrix
          ((Equiv.piSplitAt j _).trans (Equiv.prodComm _ _))
          ((Equiv.piSplitAt j _).trans (Equiv.prodComm _ _)) := by
  refine Matrix.ext fun f g => ?_
  simp only [tupleMinor, Matrix.submatrix_apply, Matrix.of_apply, minorMatrix]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, mul_comm]
  rfl

/-- The rank as that of a Kronecker product. -/
theorem tupleRank_eq_formRank (t : ι → Polynomial A × ℤ × ℕ) (ν : ι → ℕ) (j : ι) :
    tupleRank l t ν = formRank l
      (tupleMinor (hankelFamily fun i : {i // i ≠ j} => t i) (fun i => ν i) ⊗ₖ
        minorMatrix (ν j) (hankelFamily t j)) := by
  classical
  rw [tupleRank, tupleMinor_eq_submatrix t ν j]
  refine le_antisymm (formRank_le l (isPullback_submatrix _ _ _)) (formRank_le l ?_)
  set e := (Equiv.piSplitAt j fun i => Fin (ν i) → Fin (t i).2.2).trans (Equiv.prodComm _ _)
  set M := tupleMinor (hankelFamily fun i : {i // i ≠ j} => t i) (fun i => ν i) ⊗ₖ
    minorMatrix (ν j) (hankelFamily t j)
  have h : IsPullback ((M.submatrix e e).submatrix e.symm e.symm) (M.submatrix e e) :=
    isPullback_submatrix _ _ _
  simpa using h

omit [Fintype ι] in
/-- Multiplication by powers of `1 + X j` acts on the lines of the variable `j`. -/
theorem coeff_one_add_X_pow_mul (j : ι) (m : ℕ) (S : MvPowerSeries ι ℕ) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d ((1 + MvPowerSeries.X j) ^ m * S) =
      PowerSeries.coeff (d j) ((1 + PowerSeries.X) ^ m *
        PowerSeries.mk fun k => MvPowerSeries.coeff (d.update j k) S) := by
  induction m generalizing S d with
  | zero => simp
  | succ m ih =>
    have hstep : ∀ k, MvPowerSeries.coeff (d.update j k) ((1 + MvPowerSeries.X j) * S) =
        PowerSeries.coeff k ((1 + PowerSeries.X) *
          PowerSeries.mk fun k => MvPowerSeries.coeff (d.update j k) S) := by
      intro k
      rw [add_mul, add_mul, one_mul, one_mul, map_add, map_add, PowerSeries.coeff_mk,
        MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
      cases k with
      | zero =>
        rw [if_neg fun h => by simpa using h j, PowerSeries.coeff_zero_X_mul]
      | succ k =>
        rw [if_pos (Finsupp.single_le_iff.2 (by simp)), one_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk]
        congr 3
        ext i
        rcases eq_or_ne i j with rfl | hi
        · simp
        · simp [hi]
    rw [pow_succ, mul_assoc, ih, pow_succ, mul_assoc]
    refine congrArg (fun P => PowerSeries.coeff (d j) ((1 + PowerSeries.X) ^ m * P)) ?_
    ext k
    rw [PowerSeries.coeff_mk, hstep]

/-- **One replacement**: the matrix of `e` by that of its inverse `h`. -/
theorem tupleSeries_update (t : ι → Polynomial A × ℤ × ℕ) (j : ι) {e h : Polynomial A}
    (he : e * h = 1) (he0 : e.coeff 0 = 1) {m m' n n' : ℕ} (hem : e.natDegree ≤ m)
    (hhm : h.natDegree ≤ m') (hn : m + m' = n + n') (ht : t j = (e, (m : ℤ) - n + 1, n)) :
    (1 + MvPowerSeries.X j) ^ m * tupleSeries l t = (1 + MvPowerSeries.X j) ^ n *
      tupleSeries l (Function.update t j (h, (m' : ℤ) - n' + 1, n')) := by
  classical
  set x : Polynomial A × ℤ × ℕ := (h, (m' : ℤ) - n' + 1, n')
  ext d
  rw [coeff_one_add_X_pow_mul, coeff_one_add_X_pow_mul]
  set F := tupleMinor (hankelFamily fun i : {i // i ≠ j} => t i) (fun i => d i)
  have key : ∀ (s : ι → Polynomial A × ℤ × ℕ), (∀ i, i ≠ j → s i = t i) →
      (PowerSeries.mk fun k => MvPowerSeries.coeff (d.update j k) (tupleSeries l s)) =
        minorSeries l F (hankel (s j).1 (s j).2.1 (s j).2.2 (s j).2.2) := by
    intro s hs
    ext k
    rw [PowerSeries.coeff_mk, minorSeries, PowerSeries.coeff_mk, MvPowerSeries.coeff_apply,
      tupleSeries, tupleRank_eq_formRank l s _ j]
    have hk : (d.update j k) j = k := by simp
    have h1 : (fun i : {i // i ≠ j} => (d.update j k) i) = fun i : {i // i ≠ j} => d i :=
      funext fun i => by simp [i.2]
    have h2 : (fun i : {i // i ≠ j} => s i) = fun i : {i // i ≠ j} => t i :=
      funext fun i => hs i i.2
    exact congr (congr (congrArg (fun (u : {i // i ≠ j} → Polynomial A × ℤ × ℕ)
      (ν : {i // i ≠ j} → ℕ) (q : ℕ) => formRank l
        (tupleMinor (hankelFamily u) ν ⊗ₖ minorMatrix q (hankelFamily s j))) h2) h1) hk
  rw [key t fun i _ => rfl, key _ fun i hi => Function.update_of_ne hi _ _, Function.update_self,
    ht, minorSeries_hankel l F he he0 hem hhm hn]

/-- Pullbacks in every entry give a smaller rank. -/
theorem tupleRank_le {t t' : ι → Polynomial A × ℤ × ℕ}
    (h : ∀ i, IsPullback (hankelFamily t i) (hankelFamily t' i)) (ν : ι → ℕ) :
    tupleRank l t ν ≤ tupleRank l t' ν := by
  classical
  refine formRank_le l ?_
  choose C D hCD using fun i => (h i).minorMatrix (ν i)
  refine ⟨Matrix.of fun f g => ∏ i, C i (f i) (g i), Matrix.of fun f g => ∏ i, D i (f i) (g i),
    Matrix.ext fun f g => ?_⟩
  calc ∏ i, minorMatrix (ν i) (hankelFamily t i) (f i) (g i)
      = ∏ i, (C i * minorMatrix (ν i) (hankelFamily t' i) * D i) (f i) (g i) :=
        Finset.prod_congr rfl fun i _ => by rw [← hCD i]
    _ = _ := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.prod_sum, Matrix.of_apply,
          tupleMinor, minorMatrix, Finset.prod_mul_distrib]

/-- Only the matrices of positive size matter. -/
theorem tupleRank_congr {t t' : ι → Polynomial A × ℤ × ℕ}
    (h : ∀ i, t i = t' i ∨ (t i).2.2 = 0 ∧ (t' i).2.2 = 0) (ν : ι → ℕ) :
    tupleRank l t ν = tupleRank l t' ν := by
  classical
  have key : ∀ (u u' : Polynomial A × ℤ × ℕ), u = u' ∨ u.2.2 = 0 ∧ u'.2.2 = 0 →
      IsPullback (hankel u.1 u.2.1 u.2.2 u.2.2) (hankel u'.1 u'.2.1 u'.2.2 u'.2.2) := by
    rintro u u' (rfl | ⟨h0, -⟩)
    · exact ⟨1, 1, by simp⟩
    · exact ⟨0, 0, Matrix.ext fun i _ => absurd i.isLt (by simp [h0])⟩
  exact le_antisymm (tupleRank_le l (fun i => key _ _ (h i)) ν)
    (tupleRank_le l (fun i => key _ _ ((h i).imp Eq.symm And.symm)) ν)

end Cluster.ResidueRank

end
