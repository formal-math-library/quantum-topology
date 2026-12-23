import Canon.Knot.SeifertMatrix

/-!
# Seifert matrices of a given surface

`Knot.IsSeifertMatrix L S` says that `S` comes from some Seifert surface of the link `L`.  To
compare the matrices of one surface, this file names the relation with the surface fixed.

## Main definition

* `Export.IsSurfaceSeifertMatrix L F ν S`: the matrix `S` is a Seifert matrix of the Seifert
  surface `F` of `L`, oriented by the unit normal field `ν`.
-/

open scoped Manifold

namespace Export

/-- The integer matrix `S` is a **Seifert matrix of the surface** `F`: `F` is a compact connected
oriented surface in `ℝ³` whose oriented boundary is the link `L`, its orientation being given by
the unit normal field `ν`, and `S` is the matrix of the Seifert pairing of `F` in some `ℤ`-basis
of `H₁(F; ℤ)`.  Thus `S i j` is the linking number of the `i`th basis curve with the push-off of
the `j`th one along `ν`.  The relation `Knot.IsSeifertMatrix L S` says that this holds for some
surface and normal field.

See more: livingston-survey-knot-concordance p.4
See more: ohtsuki-problems-invariants p.68
Convention: the surface lies in `ℝ³`, the 3-sphere minus a point off the surface; its boundary may have any number of circles; its orientation is given by the normal field. -/
def IsSurfaceSeifertMatrix {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  Knot.IsSeifertMatrix.IsOrientedSurface L F ν ∧ Knot.IsSeifertMatrix.OnSurface F ν S

end Export
