import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopAddition
import Canon.Lemmas.BordismPresentation.StringNet.Closed.SmallLoop

/-!
# The value of a small loop round a puncture

In a disc round a puncture and off the graph a small loop can be added; its value in the disc is the
dimension of its colour.

## Main results

* `BordismPresentation.StringNets.exists_loop_value`: the loop round a puncture.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] {S : Type s} [TopologicalSpace S] [T2Space S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **The loop round a puncture and its value**: in a disc round the puncture off the graph a
loop can be added in general position to the two halves, with value the dimension. -/
theorem exists_loop_value (hC : IsFusion k C) {P : Set S} (hP : P.Finite) {g : ℂ → S}
    (hg : IsEmbeddedDisc σ univ g) (hgP : g '' unitSquare ∩ P = {g squareCentre})
    (X : C) (G : ColouredGraph C σ Pᶜ) (hdis : Disjoint G.support (g '' unitSquare)) :
    ∃ L : ColouredGraph C σ Pᶜ,
      L.toGraphData = loopData G.toGraphData ((g ∘ diamond) ∘ rim) X ∧
      IsLoopAround (g squareCentre) X G L ∧
      G.AgreeOutside L.toGraphData (g '' unitSquare) ∧
      (∃ v, L.vertex v ∈ g '' unitSquare) ∧
      HasValue L.toGraphData g unitSquare [] (PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C)) ∧
      IsTransverse L.toGraphData g (unitSquare ∩ lowerSide Complex.I (1 / 2)) ∧
      IsTransverse L.toGraphData g (unitSquare ∩ upperSide Complex.I (1 / 2)) ∧
      g ⟨0, 1 / 2⟩ ∉ L.support ∧ g ⟨1, 1 / 2⟩ ∉ L.support := by
  have hsub : (g ∘ diamond) '' unitSquare ⊆ g '' unitSquare := by
    rw [image_comp]
    exact image_mono mapsTo_diamond.image_subset
  have hc : (g ∘ diamond) squareCentre = g squareCentre := congrArg g diamond_squareCentre
  obtain ⟨L, hL, hLA⟩ := exists_graph_loop hP X G
    (isEmbeddedDisc_comp_affine hg diamond det_diamond_pos mapsTo_diamond)
    (subset_antisymm (fun y hy => by
        rw [show (g ∘ diamond) RimLoop.centre = _ from hc]; exact hgP.subset ⟨hsub hy.1, hy.2⟩)
      (by
        rintro _ rfl
        exact ⟨mem_image_of_mem _ (interior_subset squareCentre_mem_interior),
          (hgP.superset hc).2⟩))
    fun z hz hzG => disjoint_left.1 hdis hzG (hsub (mem_image_of_mem _ hz))
  exact ⟨L, hL, hc ▸ hLA, hasValue_loop hC hg X hdis hL⟩

end BordismPresentation.StringNets
