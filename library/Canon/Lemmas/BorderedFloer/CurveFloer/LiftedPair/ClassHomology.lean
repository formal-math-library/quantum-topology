/-
The Floer homology of two collections, class by class of crossings.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Blocks
import Canon.Lemmas.BorderedFloer.CurveFloer.MatrixHomology

/-!
# Floer homology class by class

The dimension of the Floer homology of two collections is the sum over pairs of components, and
for one pair over the classes of crossings, of the dimensions of the homologies of the blocks of
the bigon matrix.  The block of a class that no shift fixes has the homology of the matrix of
bigons between two lifts, as many times as the tensor product of the local systems has
dimensions.

## Main definitions

* `BorderedFloer.CurveFloer.LiftedPair.classMatrix`: the block of a class.

## Main results

* `BorderedFloer.CurveFloer.finrank_floerHomology`: the sum over pairs of components.
* `BorderedFloer.CurveFloer.LiftedPair.finrank_homology_bigonMatrix`: the sum over classes.
* `BorderedFloer.CurveFloer.LiftedPair.finrank_homology_classMatrix_of_fixer_eq_bot`: a class
  that no shift fixes.
-/

open Matrix Module Set
open BorderedFloer.CurvePairing
open scoped Kronecker

noncomputable section

namespace BorderedFloer.CurveFloer

open Classical in
/-- The Floer homology adds up over pairs of components. -/
theorem finrank_floerHomology {r r' : ℕ} (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve)
    (h : IsAdmissiblePair C C')
    [∀ i : Fin r × Fin r', Fintype (intersectionParameters (C i.1).curve (C' i.2).curve)] :
    finrank (ZMod 2) (bigonHomology C C' h) = ∑ i : Fin r × Fin r',
      finrank (ZMod 2) (homology (bigonMatrix (C i.1) (C' i.2)).vecMulLinear) := by
  have hd : floerDifferential C C' h =
      (Matrix.blockDiagonal' fun i : Fin r × Fin r' =>
        bigonMatrix (C i.1) (C' i.2)).vecMulLinear := by
    unfold floerDifferential
    congr! 1
  show finrank (ZMod 2) (homology (floerDifferential C C' h)) = _
  rw [hd]
  refine finrank_homology_pi (LinearEquiv.piCurry (ZMod 2) fun _ _ => ZMod 2) _
    fun v i => funext fun y => ?_
  change (v ᵥ* Matrix.blockDiagonal' fun i : Fin r × Fin r' => bigonMatrix (C i.1) (C' i.2)) ⟨i, y⟩ =
    ((fun z => v ⟨i, z⟩) ᵥ* bigonMatrix (C i.1) (C' i.2)) y
  simp only [vecMul, dotProduct, Fintype.sum_sigma, blockDiagonal'_apply, mul_dite, mul_zero]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

namespace LiftedPair

variable {c c' : DecoratedCurve} (L : LiftedPair c.curve c'.curve)

/-- The block of the bigon matrix on the class of the label `g`. -/
def classMatrix (g : FreeGroup (Fin 2)) :
    Matrix (L.cosetCrossings g × (Fin c'.rank × Fin c.rank))
      (L.cosetCrossings g × (Fin c'.rank × Fin c.rank)) (ZMod 2) :=
  (bigonMatrix c c').submatrix (Prod.map Subtype.val id) (Prod.map Subtype.val id)

variable [Fintype (intersectionParameters c.curve c'.curve)]

open Classical in
/-- The homology of two components adds up over the classes of their crossings, each named by
the label of a representative. -/
theorem finrank_homology_bigonMatrix :
    finrank (ZMod 2) (homology (bigonMatrix c c').vecMulLinear) =
      ∑ q ∈ Finset.univ.image fun x : intersectionParameters c.curve c'.curve => L.coset x,
        finrank (ZMod 2) (homology (L.classMatrix (Quotient.out q)).vecMulLinear) := by
  set p : intersectionParameters c.curve c'.curve × (Fin c'.rank × Fin c.rank) →
      (Finset.univ.image fun x : intersectionParameters c.curve c'.curve => L.coset x) :=
    fun x => ⟨L.coset x.1, Finset.mem_image_of_mem _ (Finset.mem_univ x.1)⟩
  rw [finrank_homology_fibers p _ fun x y hxy =>
    bigonMatrix_eq_zero_of_coset_ne (L := L) (fun e => hxy (Subtype.ext e)) x.2 y.2,
    ← Finset.sum_attach (Finset.univ.image _), Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq : ∀ x, p x = q ↔ x.1 ∈ L.cosetCrossings (Quotient.out q.1) :=
    fun x => by
      show _ ↔ L.coset x.1 = DoubleCoset.mk _ _ _
      rw [DoubleCoset.out_eq']
      exact Subtype.ext_iff
  let e : L.cosetCrossings (Quotient.out q.1) ×
      (Fin c'.rank × Fin c.rank) ≃ {x // p x = q} :=
    { toFun := fun x => ⟨(x.1.1, x.2), (hq (x.1.1, x.2)).2 x.1.2⟩
      invFun := fun x => (⟨x.1.1, (hq x.1).1 x.2⟩, x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← finrank_homology_submatrix e]
  rfl

variable {L}

open Classical in
/-- **The class of a label that no shift fixes** has the homology of the matrix of bigons between
two lifts, once for each pair of basis vectors of the local systems. -/
theorem finrank_homology_classMatrix_of_fixer_eq_bot {g : FreeGroup (Fin 2)}
    (hg : L.fixer g = ⊥) [Fintype (L.liftCrossings g)] :
    finrank (ZMod 2) (homology (L.classMatrix g).vecMulLinear) =
      c'.rank * c.rank * finrank (ZMod 2) (homology (L.liftMatrix g).vecMulLinear) := by
  let e : L.cosetCrossings g ≃ L.liftCrossings g := Equiv.ofBijective _ (bijective_lift hg)
  rw [show L.classMatrix g = _ from bigonMatrix_submatrix_of_fixer_eq_bot hg,
    finrank_homology_conj (S := shiftTransport fun x : L.cosetCrossings g => shift x)
      (T := shiftTransport fun x : L.cosetCrossings g => -shift x) ?_,
    finrank_homology_kronecker_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · congr 1
    exact finrank_homology_submatrix e _
  · ext ⟨x, i⟩ ⟨y, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, shiftTransport, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    split_ifs with hxy
    · subst hxy
      have h1 : (transport c c' (shift x) * transport c c' (-shift x)) i j =
          (1 : Matrix (Fin c'.rank × Fin c.rank) (Fin c'.rank × Fin c.rank) (ZMod 2)) i j := by
        rw [← transport_add, add_neg_cancel, transport_zero]
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
      rw [h1]
      simp [Matrix.one_apply]
    · exact (Matrix.one_apply_ne (by simp [hxy])).symm

end LiftedPair

end BorderedFloer.CurveFloer
