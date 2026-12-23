import Canon.Lemmas.TensorCat.VecG.Rigid

/-!
# Duals in `Vec_G^ω`

For a group `G`, a 3-cocycle `ω` and a commutative ring `k` the category `Vec_G^ω` of graded
vector spaces is rigid: the dual of the line of degree `g` is, on either side, the line of degree
`g⁻¹`, with the identity as coevaluation.

## Main definitions

* `FurtherTheory.VecG.rigidCategory`: the duals on both sides in `Vec_G^ω`.
-/

noncomputable section

universe u v

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat

/-- `Vec_G^ω` is rigid, for every group `G` and every 3-cocycle `ω`: a graded space has, on
either side, the dual space with inverse degrees as its dual, so the dual of the line `δ_g` is
`δ_{g⁻¹}`. Each coevaluation is the sum of the pairs of dual basis vectors, the identity on
lines, and each evaluation pairs dual basis vectors by the only scalar for which the zigzag
identities then hold.

See more: egno-tensor-categories p.60, egno-tensor-categories p.59
Convention: Mathlib's right dual, `𝟙 ⟶ X ⊗ Xᘁ`, is EGNO's left dual, and conversely. EGNO's evaluation `ω(g, g⁻¹, g)` on `δ_{g⁻¹} ⊗ δ_g` fails its zigzag: it is inverted, that on `δ_g ⊗ δ_{g⁻¹}` is not (`ω` normalised, which is not needed). `k`: any commutative ring; matrix model of `TensorCat.VecG`. -/
@[instance_reducible] def VecG.rigidCategory {k : Type u} [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : RigidCategory (TensorCat.VecG k ω) :=
  { rightDual := fun X =>
      { rightDual := TensorCat.VecG.Obj.of k ω X.ι fun i => (X.deg i)⁻¹
        exact :=
          { coevaluation' := TensorCat.VecG.ofMat (Y := X ⊗ TensorCat.VecG.dual X)
              (Matrix.of fun _ p => if p.1 = p.2 then 1 else 0)
              fun _ _ h => TensorCat.VecG.mat_eq_zero (TensorCat.VecG.coev X) h
            evaluation' := TensorCat.VecG.ofMat (X := TensorCat.VecG.dual X ⊗ X)
              (Matrix.of fun p _ =>
                if p.1 = p.2 then (TensorCat.VecG.evScalar ω (X.deg p.1) : k) else 0)
              fun _ _ h => TensorCat.VecG.mat_eq_zero (TensorCat.VecG.ev X) h
            coevaluation_evaluation' := TensorCat.VecG.coev_ev X
            evaluation_coevaluation' := TensorCat.VecG.ev_coev X } }
    leftDual := fun X =>
      { leftDual := TensorCat.VecG.Obj.of k ω X.ι fun i => (X.deg i)⁻¹
        exact :=
          { coevaluation' := TensorCat.VecG.ofMat (Y := TensorCat.VecG.dual X ⊗ X)
              (Matrix.of fun _ p => if p.1 = p.2 then 1 else 0)
              fun _ _ h => TensorCat.VecG.mat_eq_zero (TensorCat.VecG.coevL X) h
            evaluation' := TensorCat.VecG.ofMat (X := X ⊗ TensorCat.VecG.dual X)
              (Matrix.of fun p _ =>
                if p.1 = p.2 then (TensorCat.VecG.evLScalar ω (X.deg p.1) : k) else 0)
              fun _ _ h => TensorCat.VecG.mat_eq_zero (TensorCat.VecG.evL X) h
            coevaluation_evaluation' := TensorCat.VecG.coevL_evL X
            evaluation_coevaluation' := TensorCat.VecG.evL_coevL X } } }

end FurtherTheory

end
