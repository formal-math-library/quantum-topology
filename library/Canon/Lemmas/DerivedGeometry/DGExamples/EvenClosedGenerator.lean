import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.Cells.Semifree

/-!
# A semifree algebra with homology in all even degrees

Polynomials over `ℚ` in one generator of degree two with no differential: the homology is the
algebra itself, so it does not vanish in any even degree from zero on.

## Main definitions and results

* `DerivedGeometry.DGExamples.evenAlgebra`: the algebra.
* `DerivedGeometry.DGExamples.exists_cycle_evenAlgebra`: a cycle of degree `2 m` that bounds
  nothing.
-/

noncomputable section

namespace DerivedGeometry.DGExamples

open CategoryTheory

/-- One cell of degree two attached along zero. -/
abbrev evenCell : CellExtension (groundAlgebra ℚ) :=
  CellExtension.ofCycles (groundAlgebra ℚ) (fun _ : PUnit.{1} => 2) (fun _ => 0)
    (fun _ => zero_mem _) (fun _ => map_zero _)

/-- Polynomials in one closed generator of degree two. -/
def evenAlgebra : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  ⟨evenCell.total, CellExtension.isSemifree_total _ (isSemifree_groundAlgebra ℚ)⟩

/-- Cells attached along zero to an algebra without differential leave it so. -/
theorem deriv_eq_zero {k : Type} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{0} k}
    {ι : Type} [LinearOrder ι] {n : ι → ℕ} {v : ι → FreeExtension B n}
    (hv : ∀ i, v i ∈ FreeExtension.deg B n ((n i : ℤ) - 1)) (hv0 : ∀ i, v i = 0)
    (hB : ∀ a, B.obj.d a = 0) (p : FreeExtension B n) : FreeExtension.deriv hv p = 0 := by
  have hcoeff : ∀ a, FreeExtension.deriv hv (FreeExtension.monomial B n 0 a) = 0 := fun a => by
    rw [FreeExtension.deriv_coeff, hB, map_zero]
  induction p using FreeExtension.induction_on with
  | one => exact hcoeff 1
  | add p q hp hq => rw [map_add, hp, hq, add_zero]
  | coeff_mul a p hp =>
    induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_zero]
    | @homogeneous i a =>
      rw [FreeExtension.deriv_mul hv p (FreeExtension.monomial_mem_deg a.2 rfl), hp, hcoeff]
      simp
  | gen_mul i p hp =>
    rw [FreeExtension.deriv_mul hv p (FreeExtension.gen_mem i), hp, FreeExtension.deriv_gen, hv0]
    simp

/-- Every element is a cycle. -/
theorem evenAlgebra_d (p : evenAlgebra.1.obj.carrier) : evenAlgebra.1.obj.d p = 0 :=
  @deriv_eq_zero ℚ _ _ (groundAlgebra ℚ) evenCell.Index evenCell.order evenCell.degree
    evenCell.val evenCell.val_mem (fun _ => map_zero _) (fun _ => rfl) p

/-- In each even degree from zero on there is a cycle that is no boundary. -/
theorem exists_cycle_evenAlgebra (m : ℕ) :
    ∃ a ∈ evenAlgebra.1.obj.deg (2 * m : ℤ), evenAlgebra.1.obj.d a = 0 ∧
      ∀ b, evenAlgebra.1.obj.d b ≠ a := by
  let e : FreeExtension.Exponent (fun _ : PUnit.{1} => 2) :=
    ⟨Finsupp.single PUnit.unit m, fun _ hi => absurd hi (show ¬Odd 2 by decide)⟩
  refine ⟨FreeExtension.monomial _ _ e.1 (1 : ℚ), FreeExtension.monomial_mem_deg
    (show (1 : ℚ) ∈ groundDeg ℚ 0 from by simp [groundDeg])
      (by simp [e, FreeExtension.weight, mul_comm]), evenAlgebra_d _, fun b h => ?_⟩
  have h0 := congrArg (FreeExtension.coeff e) ((evenAlgebra_d b).symm.trans h)
  exact one_ne_zero (α := ℚ) (((map_zero (FreeExtension.coeff e)).symm.trans h0).trans
    (FreeExtension.coeff_monomial_self (B := groundAlgebra ℚ) e 1)).symm

end DerivedGeometry.DGExamples

end
