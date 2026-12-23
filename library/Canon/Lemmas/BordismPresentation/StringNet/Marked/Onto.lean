import Canon.Lemmas.BordismPresentation.StringNet.Marked.DualGraph
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Local
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Unique

/-!
# The dual graphs span the string nets with marked points

## Main results

* `BordismPresentation.StringNets.IsMarkedGraph.exists_dualGraph`: every graph with marked points
  has the value of a dual graph under every function that is local off the corners.
* `BordismPresentation.StringNets.exists_markedMk_eq`: it has the class of a dual graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w w' s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S}
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M) {Φ : Set F}
  (hΦ : Function.Injective fun f : Φ => M.vert (base.1 f)) {Y : Φ → C}

/-- **Every graph with marked points has the value of a dual graph** under every function that is
local off the corners. -/
theorem IsMarkedGraph.exists_dualGraph {X : Type w'} [AddCommGroup X] [Module k X]
    {g : ColouredGraph C σ univ → X} (hg : IsLocalIn k (range Δ.point)ᶜ g)
    {G : ColouredGraph C σ univ}
    (hG : IsMarkedGraph (range Δ.point) (markedArc Δ) Y G.toGraphData) :
    ∃ (A : E → C) (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f)),
      g G = g ((markedDualGraph Δ o A Y ψ hΦ).ofSubset (subset_univ _)) := by
  obtain ⟨η, hη, G', A, ψ, h, H⟩ := exists_isMarkedCentred Δ o hg hG
  exact ⟨A, ψ, h.trans (hg.congr (IsMarkedCentred.agreeOutside hη H
    (isMarkedCentred_markedDualData Δ o A Y ψ hη)))⟩

variable (k) in
/-- The class of the dual graph with marked points. -/
noncomputable abbrev markedDualMk (A : E → C) (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f)) :
    MarkedSpace k σ (range Δ.point) (markedArc Δ) Y :=
  markedMk k ⟨(markedDualGraph Δ o A Y ψ hΦ).ofSubset (subset_univ _),
    isMarkedGraph_markedDualData Δ o A Y ψ⟩

/-- **The classes of the dual graphs are all classes.** -/
theorem exists_markedMk_eq (G : MarkedGraph σ (range Δ.point) (markedArc Δ) Y) :
    ∃ (A : E → C) (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f)),
      markedMk k G = markedDualMk k Δ o hΦ A ψ := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  obtain ⟨A, ψ, h⟩ := G.2.exists_dualGraph Δ o hΦ (isLocalIn_markedClass (k := k)
    (finite_range Δ.point) fun f : Φ => ⟨_, (markedArc_zero Δ f).symm⟩)
  exact ⟨A, ψ, (markedClass_of_isMarkedGraph (k := k) G).symm.trans
    (h.trans (markedClass_of_isMarkedGraph (k := k) ⟨_, isMarkedGraph_markedDualData Δ o A Y ψ⟩))⟩

end BordismPresentation.StringNets
