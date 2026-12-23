import Canon.CategoryTheory.Monoidal.Fusion.Symmetric

universe u

namespace Rep

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

/-- For a field `k` and a finite group `G`, the carrier `G → k` of the regular algebra
`Fun(G) = (Rep.regularAlgebra k G`).X is a finite-dimensional `k`-module: a finite product of copies
of `k`.
See more: DGNO, On braided fusion categories I, §4.1.4, unnumbered.
Catalogue: qt-def-regular-representation-as-an-algebra-object. -/
theorem funAlgebra_moduleFinite : Module.Finite k ((Rep.regularAlgebra k G).X).V :=
  inferInstanceAs (Module.Finite k (G → k))

end Rep
