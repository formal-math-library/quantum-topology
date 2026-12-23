import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

universe u v

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}

/-- The submodule `Z_i(X) ⊆ X_i` of cycles of a homological complex of `R`-modules: the kernel
of the differential `d_i` leaving degree `i` (for a `ℤ`-graded chain complex,
`d_i : X_i → X_{i-1}`).
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-cycles-and-boundaries. -/
noncomputable def cycleSubmodule (X : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    Submodule R (X.X i) :=
  LinearMap.ker (X.d i (c.next i)).hom

/-- The submodule `B_i(X) ⊆ X_i` of boundaries of a homological complex of `R`-modules: the
image of the differential `d_{i+1}` arriving in degree `i` (for a `ℤ`-graded chain complex,
`d_{i+1} : X_{i+1} → X_i`).
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-cycles-and-boundaries. -/
noncomputable def boundarySubmodule (X : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    Submodule R (X.X i) :=
  LinearMap.range (X.d (c.prev i) i).hom

/-- Two cycles `x, y ∈ Z_i(X)` of a homological complex of `R`-modules are homologous if their
difference `x - y` is a boundary, i.e. lies in `B_i(X)`.
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-homologous. -/
def Homologous {X : HomologicalComplex (ModuleCat.{v} R) c} {i : ι}
    (x y : X.cycleSubmodule i) : Prop :=
  (x : X.X i) - y ∈ X.boundarySubmodule i

end HomologicalComplex
