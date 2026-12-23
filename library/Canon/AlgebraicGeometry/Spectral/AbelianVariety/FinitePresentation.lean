import Canon.AlgebraicGeometry.Spectral.MappingSpace
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.InfinityCat.FilteredExtension
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.ComplementaryLemmas.Spectral.GroupOfPoints

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

noncomputable section

/-- The lattice `ℤ` (as `ULift ℤ`), an object of `Lat`; a strict abelian variety
`A : Lat^op → Var(R)` has underlying variety `A(ℤ)`.
See more: Lurie, Elliptic Cohomology I, §2.3, proof of Proposition 2.3.1 (p. 29).
Catalogue: ht-def-good-module-comparison-of-mapping-spaces-between-strict-abel. -/
def AbLattice.int : AbLattice.{u} :=
  ⟨AddCommGrpCat.of (ULift.{u} ℤ), 1, ⟨AddEquiv.ulift.trans (AddEquiv.funUnique (Fin 1) ℤ).symm⟩⟩

namespace ComplementaryLemmas.Spectral

/-- The ∞-category `Mod^cn_ℤ` of connective `ℤ`-modules, as the abelian group objects of
the ∞-category of spaces.
See more: Lurie, Elliptic Cohomology I, Remark 1.2.10.
Catalogue: ht-def-good-module-comparison-of-mapping-spaces-between-strict-abel. -/
abbrev intModules : SSet.{u + 1} :=
  (SSet.abelianGroupObjects SSet.infinityCategoryOfSpaces.{u} : SSet.{u + 1})

end ComplementaryLemmas.Spectral
