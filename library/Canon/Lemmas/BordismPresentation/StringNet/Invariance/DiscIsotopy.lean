import Canon.Lemmas.BordismPresentation.StringNet.Invariance.SmallMove
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reparam
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr

/-!
# Isotopies supported in a disc

An injective map of the surface that fixes the points outside a disc and is inside, in the
coordinates of the square, a piecewise-linear positive change of the square fixing the sides keeps
the value and the class of every graph with a value in the disc, whether the graph lies in the
disc or leaves it.

## Main results

* `BordismPresentation.StringNets.hasValue_mapData_of_squareChange`: the value is kept.
* `BordismPresentation.StringNets.netClass_mapData_of_squareChange`: the class is kept.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {κ : ℂ → ℂ} {φ : S → S}

/-- **A value is kept by a change of the square that fixes its sides.** -/
theorem hasValue_mapData_of_squareChange [Preadditive C] [T2Space S] (hC : IsUnitCentral C)
    (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hκ : IsSquareChange κ)
    (hside : ∀ z ∈ frontier unitSquare, κ z = z) (hφi : Function.Injective φ)
    (hφ : ∀ z ∈ unitSquare, φ (h z) = h (κ z)) (G' : ColouredGraph C σ U')
    (hG' : G'.toGraphData = mapData φ G.toGraphData) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) :
    HasValue G'.toGraphData h unitSquare L c := by
  have hm : HasValue G'.toGraphData (h ∘ κ) unitSquare L c := by
    rw [hG']
    exact hasValue_congr_map (HasValue.mapData hφi hv) isPiece_unitSquare fun z hz => hφ z hz
  have hL : L.map (moveLeg κ) = L := by
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id L)
    simp [moveLeg, hside _ ((hasLegs_of_hasValue G hd hv isPiece_unitSquare).mem_frontier x hx)]
  have key : ∀ (L' : List (Leg C)) (e : L'.map Leg.colour = L.map Leg.colour), L' = L →
      HasValue G'.toGraphData h unitSquare L' (c ≫ castLine e.symm) →
      HasValue G'.toGraphData h unitSquare L c := by
    rintro L' e rfl h'
    simpa using h'
  exact key _ (map_colour_moveLeg κ L) hL (hasValue_comp_reparam hC G' hd hκ hm)

/-- **Isotopy invariance in a disc**: a graph moved by such a map, whether it lies in the disc or
only crosses its sides, has the same class. -/
theorem netClass_mapData_of_squareChange {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [T2Space S] (hC : IsUnitCentral C) (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U h)
    (hκ : IsSquareChange κ) (hside : ∀ z ∈ frontier unitSquare, κ z = z)
    (hφi : Function.Injective φ) (hφ : ∀ z ∈ unitSquare, φ (h z) = h (κ z))
    (hout : ∀ x ∉ h '' unitSquare, φ x = x) (G' : ColouredGraph C σ U)
    (hG' : G'.toGraphData = mapData φ G.toGraphData) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) :
    netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single G' 1) := by
  refine netClass_eq_of_hasValue hd hv
    (hasValue_mapData_of_squareChange hC G hd hκ hside hφi hφ G' hG' hv) ?_
  rw [hG']
  refine agreeOutside_mapData G
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed hout fun x => ?_
  refine ⟨fun hx => by_contra fun hn => hn (hout x hn ▸ hx), ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact ⟨κ z, hκ.image_square ▸ mem_image_of_mem κ hz, (hφ z hz).symm⟩

end BordismPresentation.StringNets
