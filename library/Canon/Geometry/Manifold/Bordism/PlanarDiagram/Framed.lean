import Canon.Geometry.Manifold.Bordism.PlanarDiagram

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace GenericMap

/-- The singular points `Ψ₀` of a plane graphic `Ψ`: the points near which `Ψ` is not a smooth graph
`y₀ = g(y₁)` over the height axis (cusps, fold crossings and Morse points of the height).
See more: Pstrągowski, Dualizable objects in bicategories, p. 52, prose.
Catalogue: qt-def-arcs-of-the-graphic. -/
def graphicSingularSet (Ψ : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  {p ∈ Ψ | ¬ ∃ U ∈ 𝓝 p, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Ψ ∩ U = {y ∈ U | y 0 = g (y 1)}}

/-- The arcs of a graphic `Ψ`: the connected components of `Ψ \ Ψ₀`, on each of which the height
projection `ℝ² → ℝ` is a diffeomorphism onto its image.
See more: Pstrągowski, Dualizable objects in bicategories, p. 52, prose.
Catalogue: qt-def-arcs-of-the-graphic. -/
def graphicArcs (Ψ : Set (Fin 2 → ℝ)) : Set (Set (Fin 2 → ℝ)) :=
  connectedComponentIn (Ψ \ graphicSingularSet Ψ) '' (Ψ \ graphicSingularSet Ψ)

/-- An oriented planar diagram: a planar diagram with a sign `±1` on every sheet (its orientation
relative to the square), kept by the gluing bijections and by the wall inclusions, the two sheets
folded together at a wall carrying opposite signs. This is more general than the source: a
boundary-free carrier over any `X`; the source's case is `X = I²` with
`PlanarDiagram.IsBoundaryAdapted`, which users must assume. The cited page states only the
sign. Schommer-Pries, arXiv:1112.1000v2, p. 222 (see also pp. 221–222), states the condition
encoded by `sign_glue`, and states the condition encoded by `sign_fold` as a quadruple of sign
conditions. `sign_incl` is not stated there as a named law; it is read off that quadruple and
the cusp maps of pairs. `sign_fold` at cusp walls is not stated there.
See more: Pstrągowski, Dualizable objects in bicategories, p. 55, prose.
Catalogue: qt-def-oriented-planar-diagram. -/
structure OrientedPlanarDiagram (X : Set (Fin 2 → ℝ)) extends PlanarDiagram X where
  /-- The orientation sign of each sheet of each local model. -/
  sign : ∀ i r, (sheetData.loc i).Sheets r → ℤˣ
  /-- The gluing bijections between overlapping charts keep the sign of a sheet. -/
  sign_glue : ∀ i j c s, sign j _ (sheetData.glue i j c s) = sign i _ s
  /-- A sheet below a wall and its image above the wall carry the same sign. -/
  sign_incl : ∀ i w s, sign i _ ((sheetData.loc i).incl w s) = sign i _ s
  /-- Two distinct sheets folded together at a wall (outside the image of its inclusion) carry
  opposite signs. -/
  sign_fold : ∀ i w (t t' : (sheetData.loc i).Sheets ((sheetData.loc i).upper w)),
    t ∉ range ((sheetData.loc i).incl w) → t' ∉ range ((sheetData.loc i).incl w) → t ≠ t' →
      sign i _ t ≠ sign i _ t'

end GenericMap

end
