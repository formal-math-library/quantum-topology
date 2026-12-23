import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace SSet

variable {C : SSet.{u}}

/-- `Mod^Comm(C)_⟨1⟩`: inert-preserving functors from the semi-inert arrows `⟨1⟩ → Y` to `C^⊗` over
`N(Fin∗)` via the target (`operadPremodules` at `Comm^⊗ = N(Fin∗)`, colour `⟨1⟩`).
See more: Lurie, Higher Algebra, p. 450, prose (Chapter 4 introduction).
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
abbrev commModuleFunctors (q : C ⟶ finPointedNerve.{u}) :=
  operadPremodules (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1) q

/-- `Mod_A(C) = Mod^Comm_A(C)`: the fibre over `A` of restriction to the null arrows `⟨1⟩ → Y`
(`operadModules` at `Comm^⊗ = N(Fin∗)`, colour `⟨1⟩`).
See more: Lurie, Higher Algebra, p. 450, prose (Chapter 4 introduction).
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
abbrev commModules (q : C ⟶ finPointedNerve.{u}) (A : finPointedNerve.{u} ⟶ C) : SSet.{u} :=
  operadModules (𝟙 finPointedNerve.{u}) (finStarVertex.{u} 1) q A

end SSet
