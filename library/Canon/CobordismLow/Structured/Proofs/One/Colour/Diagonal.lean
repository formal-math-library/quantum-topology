import Canon.CobordismLow.Structured.Proofs.Local.Orbit
import Canon.CobordismLow.Structured.Proofs.One.Colour.Copies
import Canon.CobordismLow.Structured.Proofs.One.Colour.Singular
import Canon.CobordismLow.Structured.Proofs.One.Colour.Supports
import Canon.CobordismLow.Structured.Proofs.One.Reversal

/-!
# The orbits of singular colours and open framed bordisms

An open framed bordism with a singular colour is one coloured by singular simplices, and reversing
both changes nothing. So the orbits of the pairs map to the bordisms coloured by singular
simplices; the diagonal of this map is local when the copies at representatives are jointly local.

## Main definitions

* `CobordismLow.DimensionOne.colours P`: the map from the orbits.

## Main results

* `CobordismLow.DimensionOne.orbitι_colours`: its values on the copies.
* `CobordismLow.DimensionOne.isLocal_diagonal_colours`: the diagonal is local for a free action.
-/

open CategoryTheory Simplicial Opposite Canon.Bordism

namespace CobordismLow.DimensionOne

open Local

section

variable {S : Type} [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) S] [TopologicalSpace S]
    [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) S]

/-- Reversing the framing and the colour changes no coloured bordism. -/
theorem openReverseBy_colourι (g : (Matrix.orthogonalGroup (Fin 1) ℝ)) (s : S) :
    openReverseBy g ≫ colourι (g • s) = colourι s := by
  ext d L z
  exact Subtype.ext (colourField_changeBy g s z.1)

end

variable (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]
    [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]

/-- The copy at a singular colour, in the bordisms coloured by singular simplices. -/
noncomputable def colourFamily (q : SimplexCategoryᵒᵖ) (u : (singColourSSet P).obj q) :
    openBord ⟶ (singColours P).obj q :=
  colourι (show SingColour P q.unop from u)

/-- Reversing the framing and the singular colour changes no copy. -/
theorem openReversal_colourFamily (q : SimplexCategoryᵒᵖ) (g : (Matrix.orthogonalGroup (Fin 1) ℝ))
    (u : (singColourSSet P).obj q) :
    (openReversal g).hom ≫ colourFamily P q ((singColourAction P g).hom.app q u) =
      colourFamily P q u :=
  openReverseBy_colourι g (show SingColour P q.unop from u)

/-- The copy at a face of a singular colour is the face of the copy. -/
theorem colourFamily_map {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q')
    (u : (singColourSSet P).obj q) :
    colourFamily P q' ((singColourSSet P).map θ u) = colourFamily P q u ≫ (singColours P).map θ :=
  (colourι_mapOpenColour (show SingColour P q.unop from u) (SingColour.restrict θ.unop)
    continuous_of_discreteTopology).symm

/-- The orbits of singular colours and open framed bordisms, mapped to the bordisms coloured by
singular simplices. -/
noncomputable def colours :
    Local.orbitDiagram (singColourAction P) openReversal ⟶ singColours P :=
  Local.orbitDesc (colourFamily P) (openReversal_colourFamily P) (colourFamily_map P)

/-- On the copy at a singular simplex the map is that colour. -/
@[reassoc]
theorem orbitι_colours {q : SimplexCategoryᵒᵖ} (u : (singColourSSet P).obj q) :
    Local.orbitι (singColourAction P) openReversal u ≫ (colours P).app q = colourFamily P q u :=
  Local.orbitι_desc (colourFamily P) (openReversal_colourFamily P) (colourFamily_map P) u

/-- If the copies at the representatives of the orbits are jointly local in every degree, so is
the diagonal of the map from the orbits. -/
theorem isLocal_diagonal_colours_of
    (hfree : ∀ (g : (Matrix.orthogonalGroup (Fin 1) ℝ)) (p : P), g • p = p → g = 1)
    (h : ∀ q : SimplexCategoryᵒᵖ, Local.IsLocal (Local.sigmaDesc
      fun j : SingColour.Orbit P q.unop ↦ colourι (SingColour.rep P j))) :
    IsLocal (diagonal.map (colours P)) :=
  Local.isLocal_diagonal_orbitDesc (colourFamily P) (openReversal_colourFamily P)
    (colourFamily_map P) (fun _ ↦ SingColour.rep P) (bijective_smul_rep P hfree) h

/-- **The diagonal of the map from the orbits of colours is local** for a free action. -/
theorem isLocal_diagonal_colours
    (hfree : ∀ (g : (Matrix.orthogonalGroup (Fin 1) ℝ)) (p : P), g • p = p → g = 1) :
    IsLocal (diagonal.map (colours P)) :=
  isLocal_diagonal_colours_of P hfree fun q ↦
    isLocal_sigmaDesc_colourι (bijective_smul_rep P hfree q)

end CobordismLow.DimensionOne
