/-
Drawn cut regions over developed triangulations.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossedRegion
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CutStep
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.OrientedBase
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.OrientedPushed
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionCellular
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionCornerSign
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCells
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimNeighbours
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SurfaceOrientation
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.TouchedCusps
import Canon.Lemmas.Combinatorics.FinePattern.LiftedOrientation

/-!
# Drawn cut regions over developed triangulations

The triangulation that a cut has of its surface comes with an orientation that reads the left
sides from the minus ends of the lifted surfaces, and a stage and the cut have a developed
triangulation, placed above a band along the rim and oriented in step with it.  Lifted, that
orientation makes a cut region, with an ideal vertex in each finest triangle off the boundary and
the traces, and this region is cellular, shows the crossed cusps and has the corner sign tied to
that of the stage.  So the step along one cut follows as soon as these regions are drawn with the
left sides that these signs give.

## Main results

* `Manifold3.Pattern.cutStep_of_developed`: the step from developed cut regions.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

/-- **The step along one cut**, if the cut regions of developed triangulations placed above
bands along the rim, oriented in step with a triangulation of the surface whose orientation reads
the left sides from the minus ends, are drawn with the left sides of their tied corner signs, for
each choice of ideal vertices off the boundary and the traces. -/
theorem cutStep_of_developed
    (h : ∀ (X X' W : Type) [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
      [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space X'] [CompactSpace X'] [T2Space W]
      [PathConnectedSpace X] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W]
      [LocallyCompactSpace W] (m : Marking X) (m' : Marking X') (hX : IsTopologicalManifold 3 X),
      Canon.IsOrientableManifold 3 X → IsIrreducible X →
      ∀ (c : Cut m m') (p : W → X) (hp : Canon.IsUniversalCover p) (w₀ : W) (G : Type) [Group G]
        [DecidableEq G] (F : Type) [MulAction G F] (D : SimpleGraph F) (st : Stage m p G D)
        (ι : Type) [Fintype ι] [DecidableEq ι] (L : AbstractSimplicialComplex ι)
        (e₀ : L.stdRealization ≃ₜ c.C.surface) (R T : Set (Finset ι)),
        (∀ s ∈ R ∪ T, s ∈ L.faces ∧ s.card = 2) → Disjoint R T →
        Subtype.val '' (e₀ '' complexPart R) = c.C.surface ∩ boundary 3 X →
        m'.traces = closure (c.q ⁻¹' (m.traces \ c.C.surface)) ∪
          c.q ⁻¹' (Subtype.val '' (e₀ '' complexPart T)) →
        c.q '' (m'.vertices ∩ (c.A ∪ c.B)) ⊆ range (fun i => (e₀ (L.vertex i) : X)) →
        (∀ s ∈ R, ∀ i ∈ s, (e₀ (L.vertex i) : X) ∈ m.vertices) →
        ∀ O : ι → ι → ι → Prop, FinePattern.IsOrientation L.faces O →
        (∀ a b d d', O a b d → O a b d' → d = d') →
        (∀ i j k, O i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
          (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
          Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
          StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
          (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
          (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
            if side then c.C.minus d else c.C.plus d) →
          g 0 = a midTime → ({i, j} : Finset ι) ∈ T →
          (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
            (g t).1.2 ∈ hp.pieceSet w₀ d ∧ ∃ z : L.stdRealization, p (g t).1.2 = (e₀ z : X) ∧
              (z : ι → ℝ) ∈ closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) →
          ((fun t => (a t).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side) ∧
            ((fun t => (a (unitInterval.symm t)).1.1, fun t => (g t).1.1) ∈ m'.left ↔
              side = false)) →
        (∀ i j k, O i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
          (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
          Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
          StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
          (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
          (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
            if side then c.C.minus d else c.C.plus d) →
          g 0 = a midTime → ({i, j} : Finset ι) ∈ R → (∀ t, (g t).1.1 ∈ boundary 3 X') →
          (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → p (g t).1.2 ∉ c.C.surface) →
          ((fun t => p (a t).1.2, fun t => p (g t).1.2) ∈ m.left ↔ side = false)) →
        ∀ (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) (Pos : Type)
          [Fintype Pos] (b : Pos → τ.Vertex) (next : Equiv.Perm Pos)
          (hb : IsBoundary (smallFaces τ.K) b next)
          (hrim : {x : τ.K.stdRealization |
            ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} = complexPart τ.R)
          (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
          (hbd : IsClosed (boundary 3 X)) (A : τ.Pushed S hb hp) (or : A.Orientation e₀ R T O)
          (ideal : Set (Sym2 (τ.liftedRegion S hb).Face))
          (hsparse : IsSparse ideal)
          (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((τ.liftedRegion S hb).faceHom g) ∈ ideal),
          (∀ t ∈ (τ.liftedRegion S hb).fineRegion.faces, t.card = 3 →
            ∃ (q q' : (τ.liftedRegion S hb).Face) (a a' : (τ.liftedRegion S hb).fineRegion.Vert),
              s(q, q') ∈ ideal ∧ q.1 = .inner t a ∧ q'.1 = .inner t a' ∧ a ≠ a' ∧
                ¬ (τ.liftedRegion S hb).IsMarkedEdge {a, a'}) →
          letI := vertexAction c.C hp w₀ st.deck
          letI := lineAction c st.deck
          let positive := liftPositive (smallFaces τ.K) S.shift or.positive
          ∀ (hpos : FinePattern.IsOrientation (τ.liftedRegion S hb).faces positive)
            (hpos_act : ∀ g {u v w}, positive u v w → positive ((τ.liftedRegion S hb).act g u)
              ((τ.liftedRegion S hb).act g v) ((τ.liftedRegion S hb).act g w)),
            let R' := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
              hideal
            R'.IsCellular → ∀ τ', IsCornerSign D st.sign τ' →
              IsLeftSign m p D st.place st.link τ' → R'.IsTied τ' st.sign →
              ∃ P : c.Placing hp w₀ st R', ∀ v,
                IsLeftSign m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R'.graphAt v)
                  (fun a => {y | y.1.1.2 ∈ st.childPlace P.place a.1})
                  (fun a a' => {y | y.1.1.2 ∈ st.childLink P.link a.1 a'.1})
                  fun a a' d => R'.cornerSign τ' st.sign a.1 a'.1 d.1) :
    CutStep := by
  refine cutStep_of_drawings fun X X' W _ _ _ _ _ _ _ _ _ _ _ _ m m' hX hor hi c p hp w₀ G _ F _ D
    st => ?_
  classical
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  have hbd : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  obtain ⟨ι, _, _, L, e₀, R, T, O, hRT, hd, hR, hT, hV, hRv, hO, hco, hleftT, hleftR⟩ :=
    c.exists_oriented_base hp hX w₀
  obtain ⟨τ, S, Pos, _, b, next, hb, hrim, hrv, A, ⟨or⟩⟩ :=
    st.exists_oriented_pushed c hp hX e₀ hRT hd hR hT hV hO hco
  obtain ⟨ideal, hsparse, hideal, hfree⟩ := τ.exists_ideal S hb
  let positive := liftPositive (smallFaces τ.K) S.shift or.positive
  have hpos : FinePattern.IsOrientation (τ.liftedRegion S hb).faces positive :=
    isOrientation_liftPositive or.isOrientation
  have hpos_act : ∀ g {u v w}, positive u v w → positive ((τ.liftedRegion S hb).act g u)
      ((τ.liftedRegion S hb).act g v) ((τ.liftedRegion S hb).act g w) :=
    fun g _ _ _ h => liftPositive_smul g h
  have hcrossed := τ.crossed S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
  have hcell := τ.isCellular_cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal
    hsparse hideal hcrossed
    (τ.kept_cells S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hcrossed)
    (τ.kept_link S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
  obtain ⟨τ', hτ', hleft, htied, -, hsign⟩ :=
    or.exists_isTied hrim hrv hbd w₀ hX ideal hsparse hideal (fun s hs => (hRT s (.inl hs)).2) hR
      hRv hleftR hcell
  obtain ⟨P, hP⟩ := h X X' W m m' hX hor hi c p hp w₀ G F D st ι L e₀ R T hRT hd hR hT hV hRv O
    hO hco hleftT hleftR τ S Pos b next hb hrim hrv hbd A or ideal hsparse hideal hfree hpos
    hpos_act hcell τ' hτ' hleft htied
  exact ⟨_, inferInstance, _, hcell, P, fun v => ⟨_, hsign v, hP v⟩,
    τ.exists_cusp_of_childAdj S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
      hideal,
    τ.exists_newFace_of_cusp S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
      hideal,
    τ.crossed_pair S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal⟩

end Manifold3.Pattern

end
