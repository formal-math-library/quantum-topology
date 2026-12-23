import Canon.Lemmas.BordismPresentation.StringNet.Ground.Comparison

/-!
# The string net of a dual graph

The map from the state space of a cell decomposition to the string nets takes a coloured vector to
the class of the dual graph with these colours. The class does not depend on how the dual graph is
drawn.

## Main results

* `BordismPresentation.StringNets.netClass_eq_of_isDualGraph`
-/

universe w v u t s

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat BordismPresentation.StringNet Set
open scoped Manifold

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **Dual graphs with the same colours are the same string net** on the surface without the
vertices of the cell decomposition. -/
theorem netClass_eq_of_isDualGraph {Δ : CellDecomposition σ M base}
    {o : _root_.StringNet.Orientation M} {X : E → C}
    {ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f}
    {G G' : ColouredGraph C σ (range Δ.point)ᶜ} (h : IsDualGraph Δ o X ψ G)
    (h' : IsDualGraph Δ o X ψ G') :
    netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single G' 1) :=
  let ⟨_, hΦ⟩ := exists_realisationEquiv (k := k) Δ o
  (hΦ X ψ G h).trans (hΦ X ψ G' h').symm

end BordismPresentation.StringNets
