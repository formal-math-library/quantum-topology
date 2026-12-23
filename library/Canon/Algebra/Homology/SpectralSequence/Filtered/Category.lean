import Canon.Algebra.Homology.SpectralSequence.Filtered.Functoriality
import Mathlib.CategoryTheory.Category.Basic

open CategoryTheory

universe u

namespace ChainComplex

variable {R : Type u} [Ring R]

/-- A filtered chain complex: a `ℤ`-graded chain complex of `R`-modules with a filtration; these
are the objects of the category of filtered complexes defined below.
See more: May, A primer on spectral sequences, §3; Miller, Lectures on Algebraic Topology, 61.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after (3.1); Miller, Lectures on Algebraic
Topology, 61.
Catalogue: ht-con-spectral-sequence-of-a-filtered-complex. -/
structure FilteredChainComplex (R : Type u) [Ring R] where
  /-- The underlying chain complex. -/
  X : ChainComplex (ModuleCat.{u} R) ℤ
  /-- Its filtration. -/
  F : X.Filtration

/-- The category of filtered complexes, with maps of filtered chain complexes as morphisms.
The morphisms are the standard
ones, `Filtration.Hom`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after (3.1).
Catalogue: ht-con-spectral-sequence-of-a-filtered-complex. -/
instance FilteredChainComplex.instCategory : Category (FilteredChainComplex.{u} R) where
  Hom X Y := Filtration.Hom X.F Y.F
  id X := Filtration.Hom.id X.F
  comp φ ψ := φ.comp ψ
  id_comp _ := Filtration.Hom.ext (Category.id_comp _)
  comp_id _ := Filtration.Hom.ext (Category.comp_id _)
  assoc _ _ _ := Filtration.Hom.ext (Category.assoc _ _ _)

end ChainComplex
