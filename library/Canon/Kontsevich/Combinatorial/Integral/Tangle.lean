/-
The normalised combinatorial Kontsevich integral of parenthesised tangles.
-/
import Canon.Lemmas.FurtherTheory.TangleBead
import Canon.Lemmas.Kontsevich.Combinatorial.CloseStrand
import Canon.StandardForms.AssociatorIndependence

/-!
# The normalised combinatorial integral of parenthesised tangles

The combinatorial integral of a decomposed parenthesised tangle changes with its number of maxima:
each of them is made up for by the inverse of the value at the hump, joined to the component by
connected sum.  Links are the tangles without end points.

## Main definitions

* `StandardForms.AssociatorIndependence.TangleSeries.connectedSum`: the connected sum of a circle
  with a component of a tangle.
* `StandardForms.AssociatorIndependence.TangleDiagram.normalizedIntegral`: the normalised integral
  of a parenthesised tangle.
-/

open ChordDiagram FurtherTheory StrandChord
open StrandChord.CompletedChordAlgebra (pull)

noncomputable section

namespace StandardForms.AssociatorIndependence

variable {R : Type*} [CommRing R] {u v : NonAssocWord Bool} {a c : ℕ}

/-- The **connected sum** of a series `y` of chord diagrams on a circle with series of chord
diagrams on the skeleton of a tangle, along the component `l`: the circle is cut open and put into
`l`, along its direction.

See more: le-murakami-universal-vk p.4
See more: cdm-vassiliev-book p.159
Convention: the circle is put at the upper end of the line of `l`; its place does not matter, by the four-term relations. -/
def TangleSeries.connectedSum (l : Fin a ⊕ Fin c) (y : Space.Completed R 1) :
    TangleSeries R a c →ₗ[R] TangleSeries R a c :=
  Submodule.mapQ _ _ (LinearMap.mulLeft R (pull R (beadOn l) ((closeStrand R).symm y)))
    fun z hz => by
      simp only [seriesRotationRel, Submodule.mem_comap, Submodule.mem_iInf] at hz ⊢
      exact component_pull_beadOn_mul_mem_rotationRel l _ hz

namespace TangleDiagram

variable (T : TangleDiagram u v a c)

/-- The number of maxima of the component `l`: the levels with a maximum whose feet lie on `l`. -/
def numMaxima (l : Fin a ⊕ Fin c) : ℕ :=
  (List.finRange T.slices.length).countP fun j =>
    match T.slices[j].shape with
    | .cap _ i => decide (((j : ℕ) + 1, i) ∈ T.walk l)
    | _ => false

/-- The **normalised combinatorial integral** of a decomposed parenthesised tangle: the integral
`Z_Φ(T)` with the power `Z_Φ(H) ^ (-m)` of the value at the hump joined to every component by
connected sum, `m` the number of maxima of the component.

See more: cdm-vassiliev-book p.304
See more: le-murakami-universal-vk p.10
See more: le-murakami-universal-vk p.11
Convention: `Φ` is any element on three strands; `Z_Φ(H)⁻¹` is `Ring.inverse`: the inverse whenever `Φ` has constant term `1`, `0` if there is none; framed: 4T relations only. -/
def normalizedIntegral [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) : TangleSeries R a c :=
  ((List.finRange a).map Sum.inl ++ (List.finRange c).map Sum.inr).foldr
    (fun l => TangleSeries.connectedSum l
      (Ring.inverse (Kontsevich.ParenthesizedDiagram.humpValue Φ) ^ T.numMaxima l))
    (T.integral Φ)

end TangleDiagram

end StandardForms.AssociatorIndependence

end
