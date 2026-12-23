import Canon.Lemmas.ComplementaryLemmas.SetSheaves.Values
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.PointFunctions

/-!
# Sheaves on the components of spaces

The zero algebra is the last one, so the points of a space over it are its components, the colimit of
its functor of points. Families of vector spaces on the components form a sheaf formalism in which the
affine line, a space with one component, has the cohomology of a point.

* `ComplementaryLemmas.ShriekSheaf.componentSheaves`: the formalism.
* `ComplementaryLemmas.ShriekSheaf.pushLineIso`: the cohomology of the affine line.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.ShriekSheaf

variable (κ : Type) [Field κ]

/-- The zero algebra. The points of a space over it are the components of the space. -/
abbrev zeroAlgebra : FGAlgCat κ := ⟨.of κ PUnit, inferInstance⟩

/-- Families of vector spaces over `ℚ` on the components of spaces. -/
abbrev componentSheaves : ShriekSheafFormalism.{1} (Space κ) :=
  SetSheaves.valueFormalism ℚ (zeroAlgebra κ)

/-- The affine line has one component. -/
@[instance_reducible]
def lineComponentUnique : Unique ((lineSpace κ).obj (zeroAlgebra κ)) where
  default := ⟨CommAlgCat.ofHom (Polynomial.aeval PUnit.unit)⟩
  uniq _ := ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

/-- The affine line has the cohomology with compact supports of a point. -/
def pushLineIso : ((componentSheaves κ).pushShriek (toUnit (lineSpace κ))).obj (𝟙_ _) ≅ 𝟙_ _ :=
  Pi.isoMk fun (y : PUnit) =>
    letI := lineComponentUnique κ
    letI : Unique {x // (toUnit (lineSpace κ)).app (zeroAlgebra κ) x = y} :=
      ⟨⟨⟨default, rfl⟩⟩, fun x => Subtype.ext (Unique.eq_default x.1)⟩
    coproductUniqueIso _

end ComplementaryLemmas.ShriekSheaf
