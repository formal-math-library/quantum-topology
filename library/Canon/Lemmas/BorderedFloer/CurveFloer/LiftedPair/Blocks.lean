/-
The bigon matrix of two decorated curves, class by class of crossings.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Cosets
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Blocks of the bigon matrix

The bigon matrix of two decorated curves has no entries between different classes of crossings.
Inside the class of a label `g` it is the matrix of bigons between two lifts, conjugated by the
transports of the local systems along the chosen shifts.  If no shift fixes `g` this is the
`0, 1` matrix tensor the identity; if the multiples of `a` fix it, a bigon that winds `k` times
contributes the `k`-th power of the transport along `a`.

## Main definitions

* `BorderedFloer.CurveFloer.transport`: the transport of the local systems along a shift.
* `BorderedFloer.CurveFloer.LiftedPair.liftMatrix`: the matrix of bigons between two lifts.

## Main results

* `BorderedFloer.CurveFloer.LiftedPair.bigonMatrix_eq_zero_of_coset_ne`
* `BorderedFloer.CurveFloer.LiftedPair.bigonMatrix_submatrix_of_fixer_eq_bot`
* `BorderedFloer.CurveFloer.LiftedPair.bigonMatrix_apply_of_fixer_eq_zmultiples`
-/

open Set Matrix
open scoped Kronecker

noncomputable section

namespace BorderedFloer.CurveFloer

variable {c c' : DecoratedCurve}

/-- The transport along a shift by whole periods of the tensor product of the two local systems, as
a matrix on the pairs of their basis vectors. -/
def transport (c c' : DecoratedCurve) (n : ℤ × ℤ) :
    Matrix (Fin c'.rank × Fin c.rank) (Fin c'.rank × Fin c.rank) (ZMod 2) :=
  ((c'.monodromy ^ n.2 : GL (Fin c'.rank) (ZMod 2)) :
      Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2))ᵀ ⊗ₖ
    ((c.monodromy ^ n.1 : GL (Fin c.rank) (ZMod 2)) :
      Matrix (Fin c.rank) (Fin c.rank) (ZMod 2))ᵀ

/-- No shift, no transport. -/
@[simp] theorem transport_zero : transport c c' 0 = 1 := by
  simp [transport]

/-- Transports compose. -/
theorem transport_add (m n : ℤ × ℤ) :
    transport c c' (m + n) = transport c c' m * transport c c' n := by
  rw [transport, transport, transport, ← mul_kronecker_mul, ← transpose_mul, ← transpose_mul,
    ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, Prod.fst_add, Prod.snd_add,
    add_comm n.2, add_comm n.1]

/-- The transport along a shift as an invertible matrix. -/
def transportUnit (c c' : DecoratedCurve) (n : ℤ × ℤ) :
    (Matrix (Fin c'.rank × Fin c.rank) (Fin c'.rank × Fin c.rank) (ZMod 2))ˣ where
  val := transport c c' n
  inv := transport c c' (-n)
  val_inv := by rw [← transport_add, add_neg_cancel, transport_zero]
  inv_val := by rw [← transport_add, neg_add_cancel, transport_zero]

/-- The transport along a multiple of a shift is a power. -/
theorem transport_zsmul (n : ℤ × ℤ) (k : ℤ) :
    transport c c' (k • n) = ((transportUnit c c' n ^ k :
      (Matrix (Fin c'.rank × Fin c.rank) (Fin c'.rank × Fin c.rank) (ZMod 2))ˣ) :
        Matrix (Fin c'.rank × Fin c.rank) (Fin c'.rank × Fin c.rank) (ZMod 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_zsmul, one_zsmul, transport_add, ih, zpow_add_one, Units.val_mul]
    rfl
  | pred k ih =>
    rw [sub_zsmul, one_zsmul, transport_add, ih, zpow_sub_one, Units.val_mul]
    rfl

open Classical in
/-- The entry of the bigon matrix as a sum of transports. -/
theorem bigonMatrix_apply (x y : intersectionParameters c.curve c'.curve)
    (i j : Fin c'.rank × Fin c.rank) :
    bigonMatrix c c' (x, i) (y, j) = ∑ᶠ n : ℤ × ℤ,
      if IsBigon c.curve c'.curve (x : ℝ × ℝ).1 ((y : ℝ × ℝ).1 + n.1) (x : ℝ × ℝ).2
          ((y : ℝ × ℝ).2 + n.2) then transport c c' n i j else 0 :=
  rfl

namespace LiftedPair

variable (L : LiftedPair c.curve c'.curve)

open Classical in
/-- The matrix of bigons between two lifts. -/
def liftMatrix (g : FreeGroup (Fin 2)) :
    Matrix (L.liftCrossings g) (L.liftCrossings g) (ZMod 2) := fun z z' =>
  if IsBigon c.curve c'.curve (z : ℝ × ℝ).1 (z' : ℝ × ℝ).1 (z : ℝ × ℝ).2 (z' : ℝ × ℝ).2 then 1
  else 0

open Classical in
/-- The block diagonal matrix of transports along shifts chosen for each crossing. -/
def shiftTransport {X : Type*} (f : X → ℤ × ℤ) :
    Matrix (X × (Fin c'.rank × Fin c.rank)) (X × (Fin c'.rank × Fin c.rank)) (ZMod 2) := fun p q =>
  if p.1 = q.1 then transport c c' (f p.1) p.2 q.2 else 0

variable {L}

/-- The bigon matrix has no entries between different classes. -/
theorem bigonMatrix_eq_zero_of_coset_ne {x y : intersectionParameters c.curve c'.curve}
    (h : L.coset x ≠ L.coset y) (i j : Fin c'.rank × Fin c.rank) :
    bigonMatrix c c' (x, i) (y, j) = 0 := by
  classical
  rw [bigonMatrix_apply, finsum_eq_zero_of_forall_eq_zero]
  exact fun n => if_neg (not_isBigon_of_coset_ne h)

/-- A bigon within a class, moved to the chosen lifts. -/
theorem isBigon_iff_isBigon_lift {g : FreeGroup (Fin 2)} (x y : L.cosetCrossings g) (n : ℤ × ℤ) :
    IsBigon c.curve c'.curve (x : ℝ × ℝ).1 ((y : ℝ × ℝ).1 + n.1) (x : ℝ × ℝ).2
        ((y : ℝ × ℝ).2 + n.2) ↔
      IsBigon c.curve c'.curve (lift x : ℝ × ℝ).1
        ((lift y : ℝ × ℝ) + latticePoint (n + shift x - shift y)).1 (lift x : ℝ × ℝ).2
        ((lift y : ℝ × ℝ) + latticePoint (n + shift x - shift y)).2 := by
  rw [← isBigon_add_int_iff L.closed₁ L.closed₂ (shift x).1 (shift x).2]
  refine iff_of_eq ?_
  congr 1 <;> simp [lift, latticePoint] <;> ring

/-- A bigon within a class ends at a shift of the chosen lift that fixes the label. -/
theorem mem_fixer_of_isBigon {g : FreeGroup (Fin 2)} (x y : L.cosetCrossings g) {n : ℤ × ℤ}
    (h : IsBigon c.curve c'.curve (x : ℝ × ℝ).1 ((y : ℝ × ℝ).1 + n.1) (x : ℝ × ℝ).2
      ((y : ℝ × ℝ).2 + n.2)) : n + shift x - shift y ∈ L.fixer g := by
  have e : L.label (lift x : ℝ × ℝ) =
      L.label ((lift y : ℝ × ℝ) + latticePoint (n + shift x - shift y)) :=
    L.label_eq_of_isBigon ((isBigon_iff_isBigon_lift x y n).1 h)
  rw [L.label_add, (lift x).2.2, (lift y).2.2] at e
  exact mem_fixer_iff.2 e.symm

open Classical in
/-- Without fixing shifts an entry within a class is the bigon between the lifts, transported
from one chosen shift to the other. -/
theorem bigonMatrix_apply_of_fixer_eq_bot {g : FreeGroup (Fin 2)} (hg : L.fixer g = ⊥)
    (x y : L.cosetCrossings g) (i j : Fin c'.rank × Fin c.rank) :
    bigonMatrix c c' ((x : intersectionParameters c.curve c'.curve), i) ((y : intersectionParameters c.curve c'.curve), j) =
      L.liftMatrix g (lift x) (lift y) * transport c c' (-shift x + shift y) i j := by
  rw [bigonMatrix_apply, finsum_eq_single _ (-shift x + shift y)]
  · rw [isBigon_iff_isBigon_lift x y, liftMatrix,
      show -shift x + shift y + shift x - shift y = 0 by abel,
      show latticePoint 0 = 0 from PuncturedTorus.latticePoint_zero, add_zero]
    split_ifs <;> simp
  · intro n hn
    refine if_neg fun h => hn ?_
    have := mem_fixer_of_isBigon x y h
    rw [hg, AddSubgroup.mem_bot] at this
    linear_combination (norm := abel) this

/-- Without fixing shifts a class gives the matrix of bigons between two lifts, tensor the
identity, conjugated by transports. -/
theorem bigonMatrix_submatrix_of_fixer_eq_bot {g : FreeGroup (Fin 2)} (hg : L.fixer g = ⊥)
    [Fintype (L.cosetCrossings g)] :
    (bigonMatrix c c').submatrix (Prod.map Subtype.val id) (Prod.map Subtype.val id) =
      shiftTransport (fun x : L.cosetCrossings g => -shift x) *
        ((L.liftMatrix g).submatrix lift lift ⊗ₖ
          (1 : Matrix (Fin c'.rank × Fin c.rank) (Fin c'.rank × Fin c.rank) (ZMod 2))) *
        shiftTransport (fun x : L.cosetCrossings g => shift x) := by
  classical
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [Matrix.submatrix_apply, Prod.map_apply, Prod.map_apply, id, id,
    bigonMatrix_apply_of_fixer_eq_bot hg, transport_add]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, shiftTransport, kroneckerMap_apply,
    Matrix.submatrix_apply, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

open Classical in
/-- If the multiples of `a` fix the label, an entry within a class is the sum over windings of
the bigons between the lifts, each with that power of the transport along `a`. -/
theorem bigonMatrix_apply_of_fixer_eq_zmultiples {g : FreeGroup (Fin 2)} {a : ℤ × ℤ} (ha : a ≠ 0)
    (hg : L.fixer g = AddSubgroup.zmultiples a) (x y : L.cosetCrossings g)
    (i j : Fin c'.rank × Fin c.rank) :
    bigonMatrix c c' ((x : intersectionParameters c.curve c'.curve), i) ((y : intersectionParameters c.curve c'.curve), j) = ∑ᶠ k : ℤ,
      if IsBigon c.curve c'.curve (lift x : ℝ × ℝ).1
          ((lift y : ℝ × ℝ) + latticePoint (k • a)).1 (lift x : ℝ × ℝ).2
          ((lift y : ℝ × ℝ) + latticePoint (k • a)).2 then
        (transport c c' (-shift x) * transport c c' (k • a) * transport c c' (shift y)) i j
      else 0 := by
  have hinj : Function.Injective fun k : ℤ => -shift x + k • a + shift y := fun k l h =>
    smul_left_injective ℤ ha (add_left_cancel (add_right_cancel h))
  rw [bigonMatrix_apply, ← finsum_mem_univ,
    finsum_mem_inter_support_eq _ univ (range fun k : ℤ => -shift x + k • a + shift y) ?_,
    finsum_mem_range hinj]
  · refine finsum_congr fun k => ?_
    rw [isBigon_iff_isBigon_lift x y, show -shift x + k • a + shift y + shift x - shift y = k • a by
      abel, transport_add, transport_add]
  · rw [univ_inter, eq_comm, inter_eq_right]
    intro n hn
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ▸ mem_fixer_of_isBigon x y hn.1)
    exact ⟨k, show -shift x + k • a + shift y = n by rw [hk]; abel⟩

end LiftedPair

end BorderedFloer.CurveFloer
