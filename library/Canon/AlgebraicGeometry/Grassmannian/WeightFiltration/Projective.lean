/-
Projective varieties as complex algebraic varieties.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.RegularFunctions
import Canon.Lemmas.FurtherNotions.WeightFiltration.Charts.Pair
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.PairFunctions

/-!
# Projective varieties

A complex projective variety is given in this library as a Zariski closed set of pairs of subspaces.
With its regular functions it is a complex algebraic variety.

## Main definitions

* `FurtherNotions.ComplexVariety.ofPair hZ`: such a set as a complex algebraic variety.
-/

open Module Module.Grassmannian

noncomputable section

namespace FurtherNotions

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ} [FiniteDimensional ℂ V]
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- A **projective variety** `Z` as a complex algebraic variety: a function is regular when near
every point it is a quotient of two polynomials in the Plücker coordinates. It is isomorphic to the
set of zeros of finitely many homogeneous polynomials in a projective space, where the regular
functions are locally the quotients of two homogeneous polynomials of the same degree
(`Supplements.exists_equiv_hypersurface`). For subspaces of `ℂ^n` it is the variety of the complex
points of a reduced closed subscheme of the product of the two Grassmannian schemes
(`FurtherNotions.exists_homeomorph_reducedSubscheme`). A map of it is regular exactly when regular
functions pull back to regular functions (`FurtherNotions.WeightFiltration.isRegularMap_ofPair_iff`).

See more: decataldo-migliorini-decomposition p.80
Convention: the variety is a Zariski closed subset of a product of two Grassmannians, which contains every projective space and is closed in one by the Plücker and Segre embeddings. -/
def ComplexVariety.ofPair (hZ : Grassmannian.IsZariskiClosedPair Z) : ComplexVariety Z where
  regular := pairFunctions Z
  exists_cover := by
    obtain ⟨C, hC, hCZ, h⟩ := WeightFiltration.exists_affineCover hZ
    refine ⟨C, hC, hCZ, fun U hU => ?_⟩
    obtain ⟨n, f, hf⟩ := h U hU
    exact ⟨n, f, hf.isAffineChart (isGerms_pairFunctions hZ)⟩
  isSeparated h h' :=
    have := t2Space_pairs Z
    h.isRegularChart.isAlgebraicSet_diagonal h'.isRegularChart

/-- The proof that a set of pairs of subspaces is Zariski closed stands for the variety. -/
instance : Coe (Grassmannian.IsZariskiClosedPair Z) (ComplexVariety Z) :=
  ⟨ComplexVariety.ofPair⟩

end FurtherNotions
