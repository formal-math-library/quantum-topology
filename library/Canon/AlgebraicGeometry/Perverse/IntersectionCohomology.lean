import Canon.AlgebraicGeometry.Perverse.IntermediateExtension
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

universe w

open CategoryTheory Limits

namespace CategoryTheory

namespace Triangulated

namespace Recollement

variable {DF D DU : Type*} [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU] [IsTriangulated D]
  (R : Recollement DF D DU) {tU : TStructure DU} {tF : TStructure DF}

/-- The intersection cohomology complex `IC_X(L) = ᵖj_{!*}(L[d])` in the perverse normalisation:
for `j : U ↪ X` smooth dense open of dimension `d` (the recollement `R`) and a local system `L`
on `U` with `L[d]` perverse (`hL`), the intermediate extension of `L[d]`, a perverse sheaf on `X`
(an object of the heart of the glued perverse t-structure `g`) restricting to `L[d]` on `U`.
See more: Deligne, *La conjecture de Weil. II*, Ajouté sur épreuves, unnumbered (p. 251).
Catalogue: rt-def-intersection-cohomology-complex-4. -/
noncomputable def perverseIntersectionComplex (g : R.GluedTStructure tU tF)
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (L : DU) (d : ℤ) (hL : tU.heart (L⟦d⟧)) : g.t.heart.FullSubcategory :=
  (R.pIntermediateExtension g).obj ⟨L⟦d⟧, hL⟩

/-- Deligne's intersection complex `I_X = ᵖj_{!*}(L[d])[-d]` of an irreducible `X` of dimension
`d` with smooth dense open `j : U ↪ X` (the recollement `R`) and local system `L` on `U` (for
`I_X`, the constant sheaf): normalised so that `I_X|_U = L` in degree `0`, its hypercohomology
being the intersection cohomology of Goresky–MacPherson (and its étale analogue over any field).
See more: Deligne, *La conjecture de Weil. II*, Ajouté sur épreuves, unnumbered (p. 251).
Catalogue: rt-def-intersection-cohomology-complex-4. -/
noncomputable def intersectionComplex (g : R.GluedTStructure tU tF)
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (L : DU) (d : ℤ) (hL : tU.heart (L⟦d⟧)) : D :=
  (g.t.heart.ι.obj (R.perverseIntersectionComplex g L d hL))⟦-d⟧

end Recollement

variable {DF DU : Type*} [Category* DF] [Category* DU] [Preadditive DF] [Preadditive DU]
  [HasZeroObject DF] [HasZeroObject DU] [HasShift DF ℤ] [HasShift DU ℤ]
  [∀ n : ℤ, (shiftFunctor DF n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated DU] {A : Type*} [Category* A] [Abelian A]
  [HasDerivedCategory.{w} A] (R : Recollement DF (DerivedCategory A) DU)
  {tU : TStructure DU} {tF : TStructure DF}

/-- The intersection cohomology sheaf `ℋ^i(X)`: the `i`-th cohomology sheaf of Deligne's
intersection complex `I_X = ᵖj_{!*}(L[d])[-d]` (Deligne–Goresky–MacPherson), for `D_X` the
derived category `D(A)` of an abelian category `A` of sheaves on `X`; so `ℋ^i(X)|_U = L` for
`i = 0` and `0` otherwise.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§2, unnumbered, prose (p. 208).
Catalogue: rt-not-intersection-cohomology-sheaf. -/
noncomputable def Recollement.intersectionCohomologySheaf (g : R.GluedTStructure tU tF)
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (L : DU) (d : ℤ) (hL : tU.heart (L⟦d⟧)) (i : ℤ) : A :=
  (DerivedCategory.homologyFunctor A i).obj (R.intersectionComplex g L d hL)

end Triangulated

end CategoryTheory
