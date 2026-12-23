/-
The renormalised invariant `F'` of Costantino, Geer and Patureau-Mirand on ribbon graphs of the
cube coloured by weight modules, and its values on links coloured by Kirby colours.
-/
import Canon.CGP.KirbyColor
import Canon.CGP.ModifiedDim
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledTwist
import Canon.RibbonDiagram.Figure
import Canon.RibbonDiagram.Renormalized
import Canon.RibbonGraph.Deformation
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The renormalised invariant of ribbon graphs of the cube

Let `r ≥ 2` and `q = e^{iπ/r}`, and let `C` be the category of weight modules of the unrolled
quantum group of `sl(2)`.  The renormalised invariant `F'` of Costantino, Geer and
Patureau-Mirand is defined on the closed `C`-coloured ribbon graphs in `ℝ³` that have an edge
coloured by a projective module.  It is defined in `Canon.RibbonDiagram.Renormalized` on the
diagrams of `RibbonDiagramB`, which are expressions in elementary graphs.  This file evaluates a
ribbon graph embedded in the cube through an expression that presents it: one whose drawing
`RibbonDiagramB.figure` is the figure of a ribbon diagram that can be deformed into the graph
(`RibbonGraphB.Diagram.IsDeformableTo`).  It then extends `F'` linearly to the formal linear
combinations of graphs that arise when components of a link are coloured by Kirby colours.

## Main definitions

* `RibbonGraphB.Diagram.IsRecolouring Λ κ V Λ'`: `Λ'` is `Λ` with the ribbons `κ i` recoloured by
  the objects `V i`.
* `RibbonGraphB.Diagram.IsPresentedBy Λ E`: the expression `E` presents the diagram `Λ` up to
  isotopy.
* `CGP.IsModifiedTrace r t`: `t` is the modified trace on the projective weight modules.
* `CGP.IsRenormalizedValue r Λ x`: `x` is the value `F'(Λ)` on the ribbon graph `Λ` of the cube.
* `CGP.IsKirbyColouredValue r Λ κ α x`: `x` is the value of `F'` on the combination of graphs
  obtained by colouring the components `κ i` of `Λ` with the Kirby colours `Ω_{α i}`.
* `CGP.IsColouredValue r Λ κ c x`: the same for any formal linear combinations of modules.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- The diagram `Λ'` is the diagram `Λ` with its ribbons `κ i` recoloured by the objects `V i`:
the two diagrams have the same coupons, with the same colours, and the same points on their
ribbons, with the same tangent and framing directions; a point of the ribbon `κ i` has the
colour `V i` in `Λ'`, and every other point keeps its colour. -/
def IsRecolouring {n : ℕ} (Λ : Diagram A B) (κ : Fin n → Fin Λ.graph.ribbons) (V : Fin n → C)
    (Λ' : Diagram A B) : Prop :=
  Λ'.figure.2 = Λ.figure.2 ∧
    Λ'.figure.1 = {z | ∃ X : C, (z.1, z.2.1, z.2.2.1, X) ∈ Λ.figure.1 ∧
      ((∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ Λ.strand (κ i) s) ∧ z.2.2.2 = X ∨
        ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = Λ.strand (κ i) s ∧ z.2.2.2 = V i)}

/-- The expression `E` in elementary graphs presents the closed ribbon diagram `Λ` up to isotopy:
its drawing `RibbonDiagramB.figure` is the figure of a ribbon diagram that can be deformed into
`Λ` (`RibbonGraphB.Diagram.IsDeformableTo`). -/
def IsPresentedBy (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) : Prop :=
  ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
    D.figure = E.figure ∧ D.IsDeformableTo Λ

end RibbonGraphB.Diagram

namespace CGP

open QuantumGroup UnrolledSl2

/-- The family `t` of linear forms on the endomorphism algebras of the projective weight modules
of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` is the modified trace: it is a right
trace on the ideal of projective modules, for the twist of the category, and its value on the
identity of each module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, is the modified dimension `d(α)`. -/
def IsModifiedTrace (r : ℕ) [NeZero r]
    (t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ) : Prop :=
  ModifiedTrace.IsRightTrace (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t ∧
    ∀ (α : ℂ) (hP : isProjective (WeightModuleB r) (typicalModule r α)),
      ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
        t ⟨typicalModule r α, hP⟩ (𝟙 (typicalModule r α)) = modifiedDim r α

/-- The number `x` is the value `F'(Λ)` of the renormalised invariant of the closed ribbon graph
`Λ` of the cube, coloured by weight modules of the unrolled quantum group of `sl(2)` at
`q = e^{iπ/r}`, `r ≥ 2`: some diagram in elementary graphs presents `Λ`, and cutting it at an edge
coloured by a projective module `P` gives a graph with one incoming and one outgoing end, on whose
image under the Reshetikhin–Turaev functor the modified trace `t_P` takes the value `x`.  If
`P = V_α` this number is `d(α) ⟨T_{V_α}⟩`.

See more: bcgp-non-semisimple-tqft p.7
See more: bcgp-non-semisimple-tqft p.58
Convention: a relation, with no value for `r < 2` or without an edge of projective colour; any expression in elementary graphs presenting `Λ` up to isotopy, a deformation through ribbon diagrams, may be cut; an upward ribbon stands for its colour, a downward one for the dual; `t(id) = d(α)` on `V_α`. -/
def IsRenormalizedValue (r : ℕ) [NeZero r]
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty) (x : ℂ) : Prop :=
  2 ≤ r ∧ ∃ t, IsModifiedTrace r t ∧
    ∃ E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      Λ.IsPresentedBy E ∧
        RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
          (isProjective (WeightModuleB r)) t E x

/-- The number `x` is the value of the linear extension of `F'` on the formal combination of
graphs got from `Λ` by colouring each ribbon `κ i` with the formal combination `c i` of modules:
`x = ∑_V (∏_i c_i(V_i)) F'(Λ_V)`, the sum over the families `V` of modules `V i` in the support
of `c i`, where `Λ_V` is `Λ` with the ribbon `κ i` recoloured by `V i`. -/
def IsColouredValue (r : ℕ) [NeZero r] {n : ℕ}
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin Λ.graph.ribbons) (c : Fin n → WeightModuleB r →₀ ℂ) (x : ℂ) : Prop :=
  2 ≤ r ∧ ∃ v : (Fin n → WeightModuleB r) → ℂ,
    (∀ V ∈ Fintype.piFinset fun i => (c i).support,
      ∃ Λ' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty :
          RibbonGraphB.Boundary (WeightModuleB r)) RibbonGraphB.Boundary.empty,
        Λ.IsRecolouring κ V Λ' ∧ IsRenormalizedValue r Λ' (v V)) ∧
      x = ∑ V ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (V i)) * v V

/-- The number `x` is the value `F'(Λ)` of a ribbon graph `Λ` of the cube whose ribbons `κ i`,
the components of a link in it, are coloured by the Kirby colours
`Ω_{α i} = ∑_{k ∈ H_r} d(α i + k) V_{α i + k}`.  The invariant `F'` is extended multilinearly to
graphs coloured by formal linear combinations of modules, so `x` is
`∑_k (∏_i d(α i + k i)) F'(Λ_k)`, where `Λ_k` is `Λ` with each `κ i` coloured by `V_{α i + k i}`.
This is the number `F'(L ∪ T)` of the surgery formula.

See more: bcgp-non-semisimple-tqft p.8
See more: standard textbooks
Convention: the category is that of weight modules of unrolled `sl(2)` and the Kirby colour that of eq. (3); `F'` is multilinear, so with no ribbon recoloured it is `F'(Λ)`; the sources' `α` is not an integer, the sum is written for all; no value if a graph to be summed has none, as when a ribbon is listed twice. -/
def IsKirbyColouredValue (r : ℕ) [NeZero r] {n : ℕ}
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin Λ.graph.ribbons) (α : Fin n → ℂ) (x : ℂ) : Prop :=
  IsColouredValue r Λ κ (fun i => kirbyColor r (α i)) x

end CGP
