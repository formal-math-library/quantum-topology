import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopSquare
import Canon.Lemmas.StringNet.ExtendedReorient

/-!
# Graphs in normal form with given colours

When every object is isomorphic to one of the objects `P`, the graphs in normal form whose edges are
coloured by objects in `P` span the string nets off the marked points.

## Main results

* `BordismPresentation.StringNets.span_markedMk_dual_of_iso`: they span.
* `BordismPresentation.StringNets.exists_loopSquare`: the squares in which loops round the marked
  points count, with such graphs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set Topology
open _root_.BordismPresentation.StringNet
open _root_.StringNet (discSource boundaryWord)
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  (Δ : CellDecomposition σ M base)
  (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
  (o : _root_.StringNet.Orientation M) {P : Set C} (hP : ∀ X : C, ∃ X' ∈ P, Nonempty (X ≅ X'))

include hΦ hP in
/-- **The graphs in normal form with colours in `P` span** the string nets off the marked points. -/
theorem span_markedMk_dual_of_iso :
    Submodule.span k (markedMk k '' {G : MarkedGraph σ
      (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y) |
        ∃ (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f), (∀ e, X e ∈ P) ∧
          G.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ)}) = ⊤ := by
  rw [eq_top_iff, ← span_markedMk_dual Δ hΦ o]
  refine Submodule.span_mono ?_
  rintro _ ⟨G, ⟨X, ψ, hG⟩, rfl⟩
  choose X' hX' g using fun e => hP (X e)
  obtain ⟨G', hG', h⟩ := exists_markedFill_mk (k := k) Δ hΦ X' fun f => CategoryStruct.comp (ψ f)
    (Autonomous.listMap (fun d => _root_.StringNet.signedHom (o.1 d) (g (M.edge d)).some)
      (_root_.StringNet.walk M (base.1 f)))
  refine ⟨G', ⟨X', _, hX', hG'⟩, ?_⟩
  rw [← h, ← markedFill_mk Δ hΦ X ψ G hG,
    _root_.StringNet.extendedMk_comp_signedHom k o base.1 Y (fun e => (g e).some) ψ]

variable [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]

include hΦ o hP in
/-- **A square round a marked point in which loops of all sizes count**: some graphs with colours in
`P` span the string nets off the marked points, and in every disc round a marked point there is a
square in which these graphs are the edge from the point only. A linear map that takes each of them
to itself with a loop along the rim of some smaller copy of the square adds small loops to all
graphs. -/
theorem exists_loopSquare (hC : IsUnitCentral C) (hY : ∀ f, discColour Y f ∈ P) :
    ∃ W : Set (MarkedGraph σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
      (discColour Y)), Submodule.span k (markedMk k '' W) = ⊤ ∧
      (∀ G ∈ W, ∀ e, G.1.colour e ∈ P) ∧
      ∀ (f : {f | (Y f).isSome}) (g : ℂ → S), IsEmbeddedDisc σ univ g →
        g squareCentre = Δ.point (M.vert (base.1 f)) →
        ∃ (h : ℂ → S) (time place : D → ℝ) (q : ℝ), IsLegSquare Δ f h time place (5 / 8) q ∧
          MapsTo h unitSquare (g '' unitSquare) ∧
          (∃ R : ℂ ≃ₜ ℂ, IsPlaneAut R ∧ ∀ z ∈ collarBox, h z = g (R z)) ∧
          (∀ G ∈ W, IsLegIn h (markedArc Δ f) (discColour Y f) G.1.toGraphData ∧
            ∀ A, ∀ r ∈ Ioc (0 : ℝ) 1, ∃ L : MarkedGraph σ
              (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y),
                IsCrossLoop h (5 / 8) r ((Y f).get f.2) A G.1.toGraphData L.1.toGraphData) ∧
          ∀ (A : C) T, (∀ G ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, ∃ L,
            IsCrossLoop h (5 / 8) r ((Y f).get f.2) A G.1.toGraphData L.1.toGraphData ∧
              markedMk k L = T (markedMk k G)) → AddsCrossLoop k Δ f A T := by
  have hspan := span_markedMk_dual_of_iso (k := k) Δ hΦ o hP
  refine ⟨_, hspan, ?_, fun f g hg hgp => exists_loopSquare_of_span Δ hΦ hC hspan
    (fun G ⟨X, ψ, _, hG⟩ => ⟨X, ψ, hG⟩) f hg hgp⟩
  rintro G ⟨X, ψ, hX, hG⟩ e
  have h : ∀ e, (markedDualData Δ o X (discColour Y) (centreColour ψ)).colour e ∈ P := fun e => by
    change Sum.elim X (discColour Y) _ ∈ P
    rcases (markedEdgeNumber M {f | (Y f).isSome}).symm e with e | f
    exacts [hX e, hY f]
  rw [← hG] at h
  exact h e

end BordismPresentation.StringNets
