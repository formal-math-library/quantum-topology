import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.Setup
import Canon.CobordismProgram.Realization.Proofs.Unit

/-!
# The map from the realisation of the extended singular complex to the space

The map is the adjoint of restriction to standard simplices. On the characteristic map of an
extended simplex it is that simplex, and it is a weak equivalence.

## Main results

* `CobordismLurie.TopEq.realisationMap_simplex`: its values on characteristic maps.
* `CobordismLurie.TopEq.isWeakEquivalence_sing_realisationMap`: it is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismLurie.TopEq

variable (X : Type) [TopologicalSpace X]

/-- The unit followed by the singular complex of the map is restriction to standard simplices. -/
theorem unit_comp_sing_realisationMap :
    sSetTopAdj.unit.app (ext X) ≫ TopCat.toSSet.map (TopCat.ofHom (realisationMap X)) =
      extSing.toSing X :=
  (sSetTopAdj.homEquiv_unit ..).symm.trans ((sSetTopAdj.homEquiv _ _).apply_symm_apply _)

/-- On the characteristic map of an extended simplex the map is that simplex. -/
theorem realisationMap_simplex {c : SimplexCategoryᵒᵖ} (σ : C(ExtSimplex c.unop.len, X))
    (z : Simplex c.unop.len) :
    realisationMap X (SSet.toTopSimplexMap (X := ext X) (n := c.unop) σ z) =
      σ (ExtSimplex.ofStdSimplex z) := by
  have h := congrArg (fun f => (TopCat.of X).toSSetObjEquiv c (f.app c σ) z)
    (unit_comp_sing_realisationMap X)
  exact h.trans (extSing.toSing_app_apply c σ z)

/-- The map is a weak equivalence of singular complexes. -/
theorem isWeakEquivalence_sing_realisationMap :
    IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (realisationMap X))) := by
  refine (CobordismProgram.Realization.isWeakEquivalence_unit (ext X)).of_comp_left ?_
  rw [unit_comp_sing_realisationMap]
  exact CobordismLow.isWeakEquivalence_toSing X

end CobordismLurie.TopEq
