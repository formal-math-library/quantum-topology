/-
The moment product under homomorphisms of algebras.
-/
import Canon.QuantumGroup.QuantumQuiver.MomentMap
import Canon.Lemmas.ChainFactorization.QuiverLocalization

/-!
# The quantum moment map and homomorphisms

A homomorphism carries the ordered product of moment matrices to that of the images.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup

open QuiverFrobenius

variable {k : Type*} [CommRing k] {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C]
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ}

/-- A homomorphism carries the ordered product to the ordered product of the images. -/
theorem map_momentProduct (f : B →ₐ[k] C) (c : k) (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) (v : Q.I₀) :
    (momentProduct c G Gs Gt v).map f = momentProduct c (fun x => (G x).map f)
      (fun e => (Gs e).map f) (fun e => (Gt e).map f) v := by
  have ha : ∀ {x : Q.I₀} (h : x = v) (M : Matrix (Fin (d x)) (Fin (d x)) B),
      (atVertexMatrix h M).map f = atVertexMatrix h (M.map f) := fun h M =>
    (Matrix.submatrix_map _ _ _ _).symm
  rw [momentProduct, momentProduct, ← AlgHom.mapMatrix_apply, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, AlgHom.mapMatrix_apply]
  unfold arrowMoment
  split_ifs <;> simp only [Matrix.map_mul, ha, map_sourceFactor, map_targetFactor, map_one_matrix]

/-- The quantum moment map, with the inverses of `Ring.inverse`. -/
theorem DetLocalizedQuantumQuiverAlgebra.momentMap_eq (q : kˣ) (v : Q.I₀) :
    DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v =
      momentProduct ((q : k) - ↑q⁻¹) (DetLocalizedQuantumQuiverAlgebra.gen q Q d)
        (fun e => Ring.inverse
          (sourceFactor ((q : k) - ↑q⁻¹) (DetLocalizedQuantumQuiverAlgebra.gen q Q d) e))
        (fun e => Ring.inverse
          (targetFactor ((q : k) - ↑q⁻¹) (DetLocalizedQuantumQuiverAlgebra.gen q Q d) e)) v :=
  congrArg₂ (fun a b => momentProduct _ _ a b v)
    (funext fun e => (Ring.inverse_unit
      (DetLocalizedQuantumQuiverAlgebra.isUnit_factors (q := q) (d := d) e).1.unit).symm)
    (funext fun e => (Ring.inverse_unit
      (DetLocalizedQuantumQuiverAlgebra.isUnit_factors (q := q) (d := d) e).2.unit).symm)

/-- A homomorphism carries the quantum moment map to the ordered product of the images. -/
theorem DetLocalizedQuantumQuiverAlgebra.map_momentMap {q : kˣ}
    (f : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B) (v : Q.I₀) :
    (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map f =
      momentProduct ((q : k) - ↑q⁻¹)
        (fun x => (DetLocalizedQuantumQuiverAlgebra.gen q Q d x).map f)
        (fun e => (Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹)
          (DetLocalizedQuantumQuiverAlgebra.gen q Q d) e)).map f)
        (fun e => (Ring.inverse (targetFactor ((q : k) - ↑q⁻¹)
          (DetLocalizedQuantumQuiverAlgebra.gen q Q d) e)).map f) v := by
  rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, map_momentProduct]

end QuantumGroup

end
