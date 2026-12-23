import Canon.CobordismLow.Structured.Proofs.Frames.Pairing
import Canon.CobordismLow.Structured.Proofs.One.Colour.Copies
import Canon.CobordismLow.Structured.Proofs.One.Colour.Singular
import Canon.CobordismLow.Structured.Proofs.One.ConstantAction

/-!
# Singular colours and framed bordisms on the line

A singular simplex of colours and a framed bordism over the same simplex give a bordism with a
tangential structure, at a point the class of the colour at its parameter and of the framing.
This pairing is natural and unchanged when both are reversed.

## Main definitions

* `CobordismLow.DimensionOne.colourPairing P d`: the pairing.

## Main results

* `CobordismLow.DimensionOne.colourPairing_natural`, `colourPairing_invariant`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow.DimensionOne

variable (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]

/-- The pairing of framed bordisms and singular colours into bordisms with structures. -/
noncomputable def colourPairing (d : Index) :
    contBord.obj d ⊗ singColourSSet P ⟶ (fieldBord (structureClassType 1 P)).obj d where
  app L := ↾fun z ↦
    frameFamily (a := L.unop) (show C(Canon.TopologicalSimplex L.unop.len, P) from z.2) z.1
  naturality _ _ _ := rfl

/-- The pairing is natural in the indices. -/
theorem colourPairing_natural (d d' : Index) (f : d ⟶ d') :
    contBord.map f ▷ _ ≫ colourPairing P d' =
      colourPairing P d ≫ (fieldBord (structureClassType 1 P)).map f := by
  ext L z
  let w : C(Canon.TopologicalSimplex L.unop.len, P) := z.2
  exact (congrArg (frameFamily w) (Opens.gammaSpace_map_apply f z.1)).trans
    ((frameFamily_reindex_id w z.1 _ _).symm.trans (Opens.fieldBord_map_apply f _).symm)

/-- Reversing the framings and the colours together changes nothing. -/
theorem colourPairing_invariant (d : Index) (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)).obj c)
    (x : (contBord.obj d).obj c) (u : (singColourSSet P).obj c) :
    letI := contModObj d
    letI := constModObj (singColourAction P)
    (colourPairing P d).app c
        (smulApp
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)) _ g x,
          smulApp
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)) _ g u) =
      (colourPairing P d).app c (x, u) :=
  frameFamily_changeBy (a := c.unop) (ContinuousMap.const _ (signOf g))
    (show C(Canon.TopologicalSimplex c.unop.len, P) from u) x

end CobordismLow.DimensionOne
