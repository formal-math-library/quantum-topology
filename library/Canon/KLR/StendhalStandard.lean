/-
The standard modules of the algebra of Stendhal diagrams modulo local relations, after Webster,
Knot invariants and higher representation theory, §5.
-/
import Canon.KLR.StendhalDominance
import Canon.KLR.StendhalProjective
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The standard modules `S^i_κ` of the algebra of Stendhal diagrams

For a Stendhal triple `s = (i, κ)`, the module `P̃^i_κ = e(i, κ) T̃^λ` receives homomorphisms
from the modules of the other triples. The standard module `S^i_κ` is the quotient of `P̃^i_κ`
by everything that arrives from the modules of the triples strictly above `(i, κ)` in the
dominance preorder.

## Main definitions

* `KLR.StendhalAlgebra.standardKernel Q lam α s`: the submodule `U^i_κ` of `P̃^i_κ` generated
  by the images of the homomorphisms from the modules of the triples strictly above `s`.
* `KLR.StendhalAlgebra.standardModule Q lam α s`: the standard module `S^i_κ = P̃^i_κ / U^i_κ`,
  a right module over `T̃^λ`, with its quotient map `KLR.StendhalAlgebra.standardModule.mk`.
-/

universe u v w

namespace KLR

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {X : Type w} [AddCommGroup X] (α : I → X) {ν : Multiset I}

/-- The submodule `U^i_κ` of `P̃^i_κ`, for a Stendhal triple `s = (i, κ)`: the supremum of the
images of all homomorphisms of right modules `P̃^{i'}_{κ'} → P̃^i_κ`, over the triples
`t = (i', κ')` of the block with `s < t` in the dominance preorder, that is, `s ≤ t` and not
`t ≤ s`. -/
def standardKernel (s : StendhalTriple lam ν) :
    Submodule (StendhalAlgebra Q lam ν)ᵐᵒᵖ (projTilde Q lam s) :=
  ⨆ (t : StendhalTriple lam ν)
    (_ : (StendhalTriple.dominancePreorder α lam).lt ⟨ν, s⟩ ⟨ν, t⟩)
    (f : projTilde Q lam t →ₗ[(StendhalAlgebra Q lam ν)ᵐᵒᵖ] projTilde Q lam s),
    LinearMap.range f

/-- The standard module `S^i_κ = P̃^i_κ / U^i_κ` of a Stendhal triple `s = (i, κ)`, over the
algebra `T̃^λ` of Stendhal diagrams modulo local relations: the quotient of the right module
`P̃^i_κ = e(i, κ) T̃^λ` by the least submodule `U^i_κ` in which every homomorphism
`P̃^{i'}_{κ'} → P̃^i_κ` takes its values, for all triples `(i', κ')` strictly above `(i, κ)` in
the dominance preorder: `(i, κ) ≤ (i', κ')` holds and `(i', κ') ≤ (i, κ)` does not.

See more: webster-knot-invariants-higher-rep p.49
See more: webster-knot-invariants-higher-rep p.49
Convention: the triples (i', κ') are strictly above (i, κ), where the source prints ≥: with ≥ the identity of P̃^i_κ would make every standard module zero; right modules are modules over the opposite ring, as for `KLR.StendhalAlgebra.projTilde`; the multiset ν of the labels of the black strands is fixed, as for `KLR.StendhalAlgebra`, and (i', κ') runs over the triples with the same ν, the modules of the triples with other black labels being modules over other blocks of T̃^λ; the order of the weight lattice X is given by the family α of simple roots, as for `KLR.StendhalTriple.dominancePreorder`. -/
def standardModule (s : StendhalTriple lam ν) : Type (max u v) :=
  letI : AddCommGroup (projTilde Q lam s) := Submodule.addCommGroup _
  letI : Module (StendhalAlgebra Q lam ν)ᵐᵒᵖ (projTilde Q lam s) := Submodule.module _
  projTilde Q lam s ⧸ standardKernel Q lam α s

namespace standardModule

variable (s : StendhalTriple lam ν)

/-- The addition of the standard module `S^i_κ`, that of the quotient. -/
instance : AddCommGroup (standardModule Q lam α s) :=
  letI : AddCommGroup (projTilde Q lam s) := Submodule.addCommGroup _
  letI : Module (StendhalAlgebra Q lam ν)ᵐᵒᵖ (projTilde Q lam s) := Submodule.module _
  Submodule.Quotient.addCommGroup (standardKernel Q lam α s)

/-- The right action of `T̃^λ` on the standard module `S^i_κ`, that of the quotient. -/
instance : Module (StendhalAlgebra Q lam ν)ᵐᵒᵖ (standardModule Q lam α s) :=
  letI : AddCommGroup (projTilde Q lam s) := Submodule.addCommGroup _
  letI : Module (StendhalAlgebra Q lam ν)ᵐᵒᵖ (projTilde Q lam s) := Submodule.module _
  Submodule.Quotient.module (standardKernel Q lam α s)

/-- The quotient map `P̃^i_κ → S^i_κ`, a homomorphism of right modules over `T̃^λ`. -/
def mk : projTilde Q lam s →ₗ[(StendhalAlgebra Q lam ν)ᵐᵒᵖ] standardModule Q lam α s :=
  letI : AddCommGroup (projTilde Q lam s) := Submodule.addCommGroup _
  letI : Module (StendhalAlgebra Q lam ν)ᵐᵒᵖ (projTilde Q lam s) := Submodule.module _
  (standardKernel Q lam α s).mkQ

end standardModule

end StendhalAlgebra

end KLR
