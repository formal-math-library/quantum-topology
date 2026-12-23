/-
The filtered hat complex of a knot, read on its grid diagrams.
-/
import Canon.Grid.HatTau
import Canon.Grid.Link
import Canon.GridConcordance.FilteredComplex

/-!
# The knot filtration of the hat complex through grid diagrams

For a grid diagram `G` and a column `i` the complex `Ĉ(G) = C⁻(G) / U_i C⁻(G)` is a graded
complex of vector spaces over the field with two elements, filtered by the Alexander grading.
By the theorem of Manolescu, Ozsváth and Sarkar it has, for a grid diagram of a knot `K`, the
filtered chain homotopy type of the knot filtration on `ĈF(S³)`.

## Main definitions

* `GridConcordance.IsHatKnotComplex K C`: the finitely generated filtered complex `C` has the
  filtered chain homotopy type of `Ĉ(G)` for the grid diagrams `G` of `K`.
-/

open scoped Manifold

namespace GridConcordance

open Grid Diagram

variable {n : ℕ}

/-- The part of Maslov grading `e` of `Ĉ(G)`: the image of that of the grid complex. -/
noncomputable def hatGrading (G : Diagram n) (i : Fin n) (e : ℤ) :
    Submodule (ZMod 2)
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) :=
  (G.maslovPiece (ZMod 2) e).map ((IsHatTau.varMultiples n i).mkQ.restrictScalars (ZMod 2))

/-- The level `F̂(G, m)` of `Ĉ(G)`, as a vector space over the field with two elements. -/
noncomputable def hatFiltration (G : Diagram n) (i : Fin n) (m : ℤ) :
    Submodule (ZMod 2)
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) :=
  (IsHatTau.level G i m).restrictScalars (ZMod 2)

/-- The differential of `Ĉ(G)`, as a linear map over the field with two elements. -/
noncomputable def hatDifferential (G : Diagram n) (i : Fin n) :
    ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ IsHatTau.varMultiples n i) :=
  (IsHatTau.differential G i).restrictScalars (ZMod 2)

/-- The finitely generated filtered complex `C` has the *filtered chain homotopy type of the
knot filtration of `ĈF(S³)`* of the oriented knot `K`, read on grid diagrams: `K` has a grid
presentation, and for every grid diagram `G` presenting it and every column `i`, the complex
`Ĉ(G) = C⁻(G) / U_i C⁻(G)`, graded by the Maslov grading and filtered by the Alexander grading,
is filtered chain homotopy equivalent to `C`.

See more: manolescu-ozsvath-sarkar-combinatorial p.18
Convention: the knot filtration is read on grid diagrams, as Theorem 3.3 of the source allows; every presenting diagram and every choice of the variable must give it, and that some finitely generated complex does is proved, not built in. -/
def IsHatKnotComplex (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (C : FilteredComplex) : Prop :=
  (∃ (n : ℕ) (G : Diagram n), G.Presents K) ∧
    ∀ (n : ℕ) (G : Diagram n), G.Presents K → ∀ i : Fin n,
      FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
        C.grading C.filtration C.d

end GridConcordance
