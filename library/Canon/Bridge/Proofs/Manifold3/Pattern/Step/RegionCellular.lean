/-
The cells of the cut region of a stage.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionOfSurface
import Canon.Lemmas.Manifold3.Pattern.CutRegionCells

/-!
# The cut region of a stage is cellular

The parent pattern of a stage is a surface pattern, the lifted triangulation a surface, and a line
of the lifted rim is a whole line of its boundary.  So the cut region of a stage is cellular as
soon as it has the cells between kept faces and at crossed cusps.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.isCellular_cutRegion`: the cut region is cellular.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern.Cut.Triangulation

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  [Fintype Pos] {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
  (hb : IsBoundary (smallFaces τ.K) b next)
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hp : Canon.IsUniversalCover p) (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W]
  [LocallyPathConnectedSpace W] [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X]
  (w₀ : W) (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

/-- **The cut region of a stage is cellular**, with two cells at each edge of kept faces, connected
cells about each, and one more common neighbour where the rim crosses a cusp. -/
theorem isCellular_cutRegion :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    (∀ (n : R.New) (k k' : (st.skeleton c hp w₀ hX).Kept), k ≠ k' →
      R.newFaces.childAdj.Adj (.inl k) (.inr n) → R.newFaces.childAdj.Adj (.inl k') (.inr n) →
      ¬ D.Adj k.1.2 k'.1.2 →
      {d | R.newFaces.childAdj.Adj (.inl k) d ∧ R.newFaces.childAdj.Adj (.inl k') d}.encard = 2) →
    (∀ k k' : (st.skeleton c hp w₀ hX).Kept, R.newFaces.childAdj.Adj (.inl k) (.inl k') →
      {d | R.newFaces.childAdj.Adj (.inl k) d ∧ R.newFaces.childAdj.Adj (.inl k') d}.encard +
        {e : ((st.skeleton c hp w₀ hX).Kept ⊕ R.New) × ((st.skeleton c hp w₀ hX).Kept ⊕ R.New) |
          IsSquare R.newFaces.childAdj (.inl k) (.inl k') e.1 e.2}.encard = 2) →
    (∀ (k : (st.skeleton c hp w₀ hX).Kept) a a', R.newFaces.childAdj.Adj (.inl k) a →
      R.newFaces.childAdj.Adj (.inl k) a' →
      Relation.ReflTransGen (IsCorner R.newFaces.childAdj (.inl k)) a a') →
    R.IsCellular := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R hcrossed hcells hlink
  exact
    { cliqueFree := st.isSurfacePattern.cliqueFree
      eq_or_eq := st.isSurfacePattern.eq_or_eq_of_adj
      surface := τ.isSurfaceComplex_liftedRegion S hb hrim hX
      line_iff := τ.cutRegion_line_iff S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal
        hsparse hideal
      crossed := hcrossed
      kept_cells := hcells
      kept_link := hlink }

end Manifold3.Pattern.Cut.Triangulation

end
