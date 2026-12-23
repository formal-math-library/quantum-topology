import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DefectTQFT.VectorTheory.SurgeryValue

/-!
# The Reshetikhin–Turaev theory of vector spaces on closed manifolds

The Reshetikhin–Turaev theory of the category of finite-dimensional vector spaces takes a connected
closed 3-manifold with a ribbon graph to the contraction of the coupons of the graph: the manifold,
the knotting of the graph and its framings play no role.

## Main results

* `DefectTQFT.RTTheory.closedValue_eq_contraction`.
* `DefectTQFT.RTTheory.closedValue_eq_value`: the same for a graph presented by elementary graphs.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB

universe u

noncomputable section

namespace DefectTQFT.RTTheory

variable {k : Type u} [Field k] (Z : RTTheory k (Iso.refl (𝟭 (FGModuleCat.{u} k))) 1)
  {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (FGModuleCat.{u} k))
    DecoratedSurface.empty} [hX : ConnectedSpace X.toBordismB.carrier]
  {P : InManifold.Drawing (FGModuleCat.{u} k) X.toBordismB.orientation}

include hX

/-- **The Reshetikhin–Turaev theory of vector spaces on connected closed manifolds**: the number of
such a manifold with a ribbon graph is the contraction of the coupons of the graph. -/
theorem closedValue_eq_contraction (hP : X.HasClosedGraph P.graph) :
    closedValue Z.map Z.unit X = P.diagram.contraction := by
  obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := Z.isGraphTQFT.2.2 X hX
  obtain rfl : T = P.graph := InManifold.ext_figure (Eq.trans hT hP.symm)
  refine (congrArg (fun f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => f.hom (1 : k))
    (hval z hz)).trans ((mul_one z).trans ?_)
  exact eq_contraction_of_isGraphInvariant P hz

/-- The number of a connected closed manifold with a ribbon graph is the value of an expression in
elementary graphs that presents it, under the Reshetikhin–Turaev functor of vector spaces. -/
theorem closedValue_eq_value (hP : X.HasClosedGraph P.graph)
    {E : RibbonDiagramB (FGModuleCat.{u} k) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : P.diagram.IsPresentedBy E) :
    closedValue Z.map Z.unit X = RibbonDiagramB.VectorSpaces.value E () () :=
  (Z.closedValue_eq_contraction hP).trans hE.value_eq_contraction.symm

end DefectTQFT.RTTheory

end
