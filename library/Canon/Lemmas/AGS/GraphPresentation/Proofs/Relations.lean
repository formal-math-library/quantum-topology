import Canon.Lemmas.AGS.GraphPresentation.Monodromies
import Canon.Lemmas.AGS.GraphPresentation.Symmetry
import Canon.Lemmas.FurtherTheory.AGS.MarkedPattern
import Canon.Models.FurtherTheory.AGS.FactorExchange

/-!
# The relations of the source hold in the graph algebra

## Main results

* `AGS.GraphPresentation.IsSymmetry.eq_of_relation`: the matrices of the loops of the graph algebra
  satisfy the relations of Alekseev and Schomerus.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory MonoidalCategory MonObj BraidedCategory
open scoped Kronecker Matrix

noncomputable section

namespace AGS.GraphPresentation

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] {D : GaugeData (fun _ : Unit => H) n}

section Position

variable {g m : ℕ}

/-- The earlier of two unlinked loops has the later place. -/
theorem Loop.Before.position_lt {p q : Loop g m} (h : p.Before q) :
    q.position < p.position ∧
      ¬((q.position : ℕ) / 2 = (p.position : ℕ) / 2 ∧ (p.position : ℕ) < 2 * g) := by
  cases p <;> cases q <;> simp only [Loop.Before, Fin.lt_def] at h <;>
    simp only [Loop.position, Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd, Fin.val_rev] <;> omega

end Position

variable [BraidedCategory (FDRep ℂ H)] [∀ X : FDRep ℂ H, (tensorLeft X).IsLeftAdjoint]
  {F : CoendAlgebra (FDRep ℂ H)} {g m : ℕ}

/-- The products of two factors, the second before the first, are exchanged by their crossing. -/
theorem loopIncl_exchange {p q : Loop g m} (h : q.position < p.position) :
    (loopIncl F g m p ⊗ₘ loopIncl F g m q) ≫ μ =
      (if (q.position : ℕ) / 2 = (p.position : ℕ) / 2 ∧ (p.position : ℕ) < 2 * g then
        F.linkedCrossing.hom else (β_ F.X F.X).hom) ≫
          (loopIncl F g m q ⊗ₘ loopIncl F g m p) ≫ μ := by
  have e := GluingPatternAlgebraSanity.algebra_incl_cross F (graphPattern g m) _ _ h
  simp only [← FurtherTheory.AGS.factorIncl_eq] at e
  rw [FurtherTheory.AGS.crossing_graphPattern F.linkedCrossing F.nestedCrossing h p.position.2] at e
  exact e

variable {v κ : H} (h : IsSymmetry D v κ) (hβ : ∀ V W : FDRep ℂ H, (β_ V W).hom.1 =
  (TensorProduct.comm ℂ V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W (D.rMatrix ())) {c : ι → ℂ}
  (hp : ∀ I J, ∀ K ∈ (D.mult I J).support, (D.phase I J K : ℂ) = c I * c J / c K)

include h hβ hp in
/-- **The relations of Alekseev and Schomerus hold in the graph algebra** for the matrices of its
loops, divided by `κ`. -/
theorem IsSymmetry.eq_of_relation {I J : ι}
    {S T : Matrix (n I × n J) (n I × n J) (Carrier (graphAlgebra F g m).X)}
    (hr : Relation D (fun (p : Loop g m) I => (c I)⁻¹ • entries (loopIncl F g m p) (object D I)
      (basis D I)) I J S T) : S = T := by
  have hR := (D.isUniversal ()).isUnit
  let A := Carrier (graphAlgebra F g m).X
  have hinv : pair D A I J (Ring.inverse (D.rMatrix ())) * pair D A I J (D.rMatrix ()) = 1 := by
    rw [pair, pair, ← Matrix.map_mul, ← map_mul, Ring.inverse_mul_cancel _ hR, map_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have exch : ∀ {X : Matrix (n I) (n I) A} {Y : Matrix (n J) (n J) A} {s : Matrix _ _ A},
      (X ⊗ₖ 1) * pair D A I J (D.rMatrix ()) * (1 ⊗ₖ Y) =
        pair D A I J (D.rMatrix ()) * (1 ⊗ₖ Y) * s * (X ⊗ₖ 1) * pair D A I J (D.rMatrix ()) →
      pair D A I J (Ring.inverse (D.rMatrix ())) * (((c I)⁻¹ • X) ⊗ₖ 1) *
          pair D A I J (D.rMatrix ()) * (1 ⊗ₖ ((c J)⁻¹ • Y)) =
        (1 ⊗ₖ ((c J)⁻¹ • Y)) * s * (((c I)⁻¹ • X) ⊗ₖ 1) * pair D A I J (D.rMatrix ()) := by
    intro X Y s hXY
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    rw [mul_comm (c J)⁻¹, Matrix.mul_assoc _ (X ⊗ₖ 1), Matrix.mul_assoc _ (_ * _), hXY]
    simp only [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  cases hr with
  | fusion p =>
    have key := h.fusion_entries hβ (FurtherTheory.AGS.factor_algebra (graphPattern g m) F
      (f := factorIncl F.one) (fun _ => rfl) p.position).1 I J
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    refine (congrArg (((c J)⁻¹ * (c I)⁻¹) • ·) key).trans ?_
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun a _ => ?_
    have hs := hp I J K hK ▸ Circle.coe_ne_zero (D.phase I J K)
    have hI : c I ≠ 0 := fun h0 => hs (by rw [h0, zero_mul, zero_div])
    have hJ : c J ≠ 0 := fun h0 => hs (by rw [h0, mul_zero, zero_div])
    congr 1
    rw [hp I J K hK]
    field_simp
  | handle i =>
    have hi : (Loop.B i : Loop g m).position < (Loop.A i).position ∧
        (((Loop.B i : Loop g m).position : ℕ) / 2 = ((Loop.A i : Loop g m).position : ℕ) / 2 ∧
          ((Loop.A i : Loop g m).position : ℕ) < 2 * g) := by
      simp only [Loop.position, Fin.lt_def, Fin.val_castAdd, Fin.val_rev]
      omega
    have key := exchange_linked hβ (object D I) (object D J) (basis D I) (basis D J)
      ((loopIncl_exchange (F := F) hi.1).trans (congrArg (· ≫ _) (if_pos hi.2)))
    simp only [tensorEntries_eq_pair] at key
    exact exch key
  | exchange hpq =>
    have key := exchange_braiding hR hβ (object D I) (object D J) (basis D I) (basis D J)
      ((loopIncl_exchange (F := F) hpq.position_lt.1).trans
        (congrArg (· ≫ _) (if_neg hpq.position_lt.2)))
    simp only [tensorEntries_eq_pair] at key
    exact exch key

end AGS.GraphPresentation

end
