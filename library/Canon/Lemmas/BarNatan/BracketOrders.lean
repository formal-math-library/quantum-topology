import Canon.Lemmas.BarNatan.BracketInvariance

/-!
# The Khovanov bracket and its auxiliary orders

The Khovanov bracket of a tangle diagram is formed with an order of the crossings, which fixes the
signs of the edges of the cube, and with an order of the states, in which the smoothings of one
height are listed.  Neither choice matters: two choices of both orders give isomorphic formal
complexes (`BarNatan.nonempty_khovanovBracket_iso`).
-/

open CategoryTheory

namespace BarNatan

/-- **The Khovanov bracket does not depend on the auxiliary orders**: for two choices of the
order of the crossings and of the order of the states, the brackets of an oriented tangle diagram
are isomorphic formal complexes. -/
theorem nonempty_khovanovBracket_iso {s : List Bool} (T : OrientedTangleDiagram s)
    (lo lo' : LinearOrder T.Crossing) (so so' : LinearOrder T.State) :
    Nonempty (khovanovBracket T lo so ≅ khovanovBracket T lo' so') :=
  (nonempty_cubeComplex_iso T.cubeFreeMap T.isCommCube_cubeFreeMap_of_isDrawable lo lo' so so'
    T.numNegative).map fun φ => ObjectProperty.isoMk _ φ

end BarNatan
