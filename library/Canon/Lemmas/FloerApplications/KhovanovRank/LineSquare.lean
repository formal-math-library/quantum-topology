/-
Rectangle counts with transport on every vertical line square to a scalar.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.LineFactor
import Canon.Lemmas.FloerApplications.KhovanovRank.SiteMatrix
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Composition

/-!
# Rectangle counts with transport on the lines

Let every vertical line `c` of a grid carry slots `S c`, a transport by matrices on the slots and
a family `conn c` carried along by it, with `conn c p` squared plus the two full turns from `p`
plus one equal to a scalar, and one side of every column trivial.  The count of empty rectangles
with the product over the lines of their factors, plus `∑ c, conn c (x c)` at every state `x`,
then squares to a scalar in characteristic two (`Grid.LineSystem.stateMatrix_mul_self`).  With one
slot on every line it is a weighted grid complex; slots put a cube of such complexes, its maps and
its homotopies into one count.

## Main declarations

* `Grid.LineSystem`, `Grid.LineSystem.stateMatrix`, `Grid.LineSystem.totalMatrix`.
* `Grid.LineSystem.stateMatrix_mul_self`, `Grid.LineSystem.totalMatrix_mul_self`.
-/

open Finset Function Matrix

namespace Grid

/-- In characteristic two a sum of commuting elements squares to the sum of the squares. -/
theorem sum_mul_sum_self_of_commute {ι A : Type*} [Ring A] (h2 : ∀ a : A, a + a = 0)
    (s : Finset ι) (f : ι → A) (hf : ∀ i j, f i * f j = f j * f i) :
    (∑ i ∈ s, f i) * ∑ i ∈ s, f i = ∑ i ∈ s, f i * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hc : (∑ i ∈ s, f i) * f a = f a * ∑ i ∈ s, f i := by
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun i _ => hf i a
    rw [sum_insert ha, sum_insert ha, add_mul, mul_add, mul_add, ih, hc, ← add_assoc,
      add_assoc (f a * f a), h2, add_zero]

/-- Slots, transport and a carried family on every vertical line of a grid. -/
structure LineSystem (n : ℕ) (R : Type*) [CommRing R] (S : Fin n → Type*)
    [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)] where
  /-- The transport of a line. -/
  line : ∀ c, LineTransport n R (Matrix (S c) (S c) R)
  /-- The carried family of a line. -/
  conn : ∀ c, Fin n → Matrix (S c) (S c) R
  /-- The scalar of a line. -/
  scalar : Fin n → R
  conn_up : ∀ c j, conn c j * (line c).up j = (line c).up j * conn c (shift 1 j)
  conn_down : ∀ c j, conn c (shift 1 j) * (line c).down j = (line c).down j * conn c j
  one_side : ∀ c, (∀ j, (line c).up j = 1) ∨ ∀ j, (line (finRotate n c)).down j = 1
  conn_sq : ∀ c p, conn c p * conn c p + (line c).path p 0 n + (line c).path p n 0 + 1 =
    scalar c • 1

namespace LineSystem

variable {n : ℕ} {R : Type*} [CommRing R] {S : Fin n → Type*} [∀ c, Fintype (S c)]
  [∀ c, DecidableEq (S c)] (Q : LineSystem n R S)

/-- The matrix on slot tuples of a 2-chain starting at a state. -/
def chainMatrix (C : Fin n × Fin n → ℤ) (x : Equiv.Perm (Fin n)) :
    Matrix (∀ c, S c) (∀ c, S c) R :=
  piProd fun c => (Q.line c).factor C (x c) c

/-- The sum of the carried families at a state. -/
def diagonalMatrix (x : Equiv.Perm (Fin n)) : Matrix (∀ c, S c) (∀ c, S c) R :=
  ∑ c, site c (Q.conn c (x c))

/-- The count of rectangles, as a matrix on the states. -/
noncomputable def rectBlock : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n))
    (Matrix (∀ c, S c) (∀ c, S c) R) :=
  of fun x y => ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
    if r.tgt = y then Q.chainMatrix r.rect.chain x else 0

/-- The count of rectangles with the carried families on the diagonal, as a matrix on the
states. -/
noncomputable def stateMatrix : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n))
    (Matrix (∀ c, S c) (∀ c, S c) R) :=
  Q.rectBlock + diagonal Q.diagonalMatrix

/-- The count as a matrix on the pairs of a state and a tuple of slots. -/
noncomputable def totalMatrix :
    Matrix (Equiv.Perm (Fin n) × ∀ c, S c) (Equiv.Perm (Fin n) × ∀ c, S c) R :=
  compRingEquiv _ _ R Q.stateMatrix

/-- The potential: the scalars of the lines plus the products of the weights of the rows. -/
def totalScalar : R :=
  ∑ c, Q.scalar c + ∑ j, ∏ c, (Q.line c).weight j

variable [CharP R 2]

omit [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)] in
/-- The matrices on the slot tuples have characteristic two. -/
theorem add_self_eq_zero (M : Matrix (∀ c, S c) (∀ c, S c) R) : M + M = 0 :=
  Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _

/-- The two thin annuli of a column. -/
theorem chainMatrix_vAnnulus (hn : 2 ≤ n) (i : Fin n) (x : Equiv.Perm (Fin n)) :
    Q.chainMatrix (vAnnulus i (finRotate n i)) x =
      site i ((Q.line i).path (x i) 0 n) +
        site (finRotate n i) ((Q.line (finRotate n i)).path (x (finRotate n i)) n 0) + 1 := by
  have hne := finRotate_ne_self hn (a := i)
  have e : Q.chainMatrix (vAnnulus i (finRotate n i)) x =
      site i ((Q.line i).path (x i) 0 n) *
        site (finRotate n i) ((Q.line (finRotate n i)).path (x (finRotate n i)) n 0) := by
    rw [show site i ((Q.line i).path (x i) 0 n) * site (finRotate n i) _ =
      piProd _ * site (finRotate n i) _ from rfl, piProd_mul_site, chainMatrix]
    congr 1
    funext c
    rcases eq_or_ne c (finRotate n i) with rfl | h'
    · rw [update_self, update_of_ne hne, one_mul, (Q.line _).factor_vAnnulus_next hn]
    rw [update_of_ne h']
    rcases eq_or_ne c i with rfl | h
    · rw [update_self, (Q.line c).factor_vAnnulus_self hn]
    · rw [update_of_ne h, (Q.line c).factor_vAnnulus_of_ne hn h h']
  rw [e]
  rcases Q.one_side i with h | h
  · rw [(Q.line i).path_eq_one_of_up _ h (by omega), site_one, one_mul, add_comm (1 : Matrix _ _ R),
      add_assoc, add_self_eq_zero, add_zero]
  · rw [(Q.line (finRotate n i)).path_eq_one_of_down _ h (by omega), site_one, mul_one,
      add_assoc, add_self_eq_zero, add_zero]

/-- The square of the count of rectangles. -/
theorem rectBlock_mul_self (hn : 2 ≤ n) : Q.rectBlock * Q.rectBlock = diagonal fun x =>
    (∑ j, ∏ c, (Q.line c).weight j) • 1 +
      ∑ c, (site c ((Q.line c).path (x c) 0 n) + site c ((Q.line c).path (x c) n 0) + 1) := by
  ext x z : 1
  have key := sum_juxt_of_add_self (M := Matrix (∀ c, S c) (∀ c, S c) R) add_self_eq_zero
    (fun C w => if w = z then Q.chainMatrix C x else 0) x
  have hL : (Q.rectBlock * Q.rectBlock) x z =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          if r₂.tgt = z then Q.chainMatrix (juxt r₁ r₂) x else 0 := by
    simp only [Matrix.mul_apply, rectBlock, of_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun r₁ hr₁ => ?_
    simp only [ite_mul, zero_mul, mul_sum, mul_ite, mul_zero]
    rw [Fintype.sum_eq_single r₁.tgt fun y hy => sum_eq_zero fun r₂ _ => by simp [Ne.symm hy]]
    refine sum_congr rfl fun r₂ hr₂ => ?_
    rw [if_pos rfl]
    have h₂ := (mem_filter.1 hr₂).2
    have h₁ := (mem_filter.1 hr₁).2
    split_ifs
    · rw [chainMatrix, chainMatrix, piProd_mul, chainMatrix, ← h₁, ← h₂]
      congr 1
      funext c
      exact (Q.line c).factor_juxt h₂ c
    · rfl
  rw [hL, key, diagonal_apply]
  by_cases hxz : x = z
  · simp only [hxz, if_true]
    rw [sum_add_distrib]
    congr 1
    · rw [Finset.sum_smul]
      refine sum_congr rfl fun j _ => ?_
      simp only [chainMatrix, LineTransport.factor_hAnnulus _ hn, piProd_smul_one]
    · simp only [Q.chainMatrix_vAnnulus hn, sum_add_distrib]
      congr 2
      exact Equiv.sum_comp (finRotate n) fun c => site c ((Q.line c).path (z c) n 0)
  · simp [hxz]

omit [CharP R 2] in
/-- A rectangle carries the sum of the carried families along. -/
theorem chainMatrix_mul_diagonalMatrix (r : EmptyRectB n) :
    Q.chainMatrix r.rect.chain r.src * Q.diagonalMatrix r.tgt =
      Q.diagonalMatrix r.src * Q.chainMatrix r.rect.chain r.src := by
  rw [diagonalMatrix, diagonalMatrix, mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [chainMatrix, piProd_mul_site, site_mul_piProd]
  congr 1
  congr 1
  exact ((Q.line c).intertwine_factor (Q.conn_up c) (Q.conn_down c) r c).symm

/-- **The square of the count** is a scalar. -/
theorem stateMatrix_mul_self (hn : 2 ≤ n) :
    Q.stateMatrix * Q.stateMatrix = diagonal fun _ => Q.totalScalar • 1 := by
  have hcross : Q.rectBlock * diagonal Q.diagonalMatrix + diagonal Q.diagonalMatrix * Q.rectBlock =
      0 := by
    ext x y : 1
    rw [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.zero_apply, rectBlock, of_apply,
      sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun r hr => ?_
    by_cases hy : r.tgt = y
    · subst hy
      rw [if_pos rfl, ← (mem_filter.1 hr).2, chainMatrix_mul_diagonalMatrix, add_self_eq_zero]
    · simp [hy]
  have hdiag : ∀ x, Q.diagonalMatrix x * Q.diagonalMatrix x =
      ∑ c, site c (Q.conn c (x c) * Q.conn c (x c)) := fun x => by
    rw [diagonalMatrix, sum_mul_sum_self_of_commute add_self_eq_zero _ _ fun i j => ?_]
    · simp only [site_mul]
    · rcases eq_or_ne i j with rfl | h
      · rfl
      · exact site_mul_comm h _ _
  rw [stateMatrix, add_mul, mul_add, mul_add, diagonal_mul_diagonal, Q.rectBlock_mul_self hn,
    add_assoc, ← add_assoc (Q.rectBlock * diagonal Q.diagonalMatrix), hcross, zero_add,
    diagonal_add]
  congr 1
  funext x
  rw [hdiag, add_assoc, ← sum_add_distrib, totalScalar, add_smul, add_comm (_ • (1 : Matrix _ _ R))]
  congr 1
  rw [Finset.sum_smul]
  refine sum_congr rfl fun c _ => ?_
  rw [← site_smul_one c, ← Q.conn_sq c (x c), site_add, site_add, site_add, site_one]
  abel

/-- The square of the count on pairs of a state and a tuple of slots. -/
theorem totalMatrix_mul_self (hn : 2 ≤ n) :
    Q.totalMatrix * Q.totalMatrix = Q.totalScalar • 1 := by
  rw [totalMatrix, ← map_mul, Q.stateMatrix_mul_self hn]
  ext ⟨x, s⟩ ⟨y, t⟩
  rcases eq_or_ne x y with rfl | h <;> simp [compRingEquiv, Matrix.one_apply, *]

end LineSystem

end Grid
