/-
Kept faces at one new face of a cut stage, at a crossed cusp.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionOfSurface
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCrossing
import Canon.Lemmas.Manifold3.Pattern.Step.TouchLabels

/-!
# Crossed cusps in the cut region of a stage

In the cut region of a stage two kept faces at one new face that are not adjacent are sides of one
lifted cusp component, and two such sides crossing one surface are at one new face on either side
of it: these are the two facts about crossed cusps that `Manifold3.Pattern.Cut.noAccidental` uses.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.exists_cusp_of_childAdj`: faces at one new face.
* `Manifold3.Pattern.Cut.Triangulation.exists_newFace_of_cusp`: sides crossing one surface.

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

/-- **Two kept faces at one new face that are not adjacent** are sides of one lifted cusp
component. -/
theorem exists_cusp_of_childAdj :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ (n : R.New) (k k' : (st.skeleton c hp w₀ hX).Kept),
      R.newFaces.childAdj.Adj (.inl k) (.inr n) → R.newFaces.childAdj.Adj (.inl k') (.inr n) →
      k.1.2 ≠ k'.1.2 → ¬ D.Adj k.1.2 k'.1.2 →
      ∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R n k k' hk hk' hne hnadj
  let Q := τ.liftedRim S hb hrim hrv hp hbd
  obtain ⟨y, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := R.exists_next_of_touch (R.newFaces.childAdj_inl_inr.1 hk).2
    (R.newFaces.childAdj_inl_inr.1 hk').2 hne
  · exact Q.exists_cusp_of_label_next hp hX hbd h h' hne hnadj
  · rw [Set.union_comm]
    exact Q.exists_cusp_of_label_next hp hX hbd h h' hne.symm fun h => hnadj h.symm

/-- **Two sides of one lifted cusp component crossing one surface** are at one new face of its
edge. -/
theorem exists_newFace_of_cusp :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ (k k' : (st.skeleton c hp w₀ hX).Kept), k.1.1 = k'.1.1 → k.1.2 ≠ k'.1.2 →
      ∀ y, (st.skeleton c hp w₀ hX).T.Adj k.1.1 y →
      k.1.2 ∈ (st.skeleton c hp w₀ hX).S y → k'.1.2 ∈ (st.skeleton c hp w₀ hX).S y →
      (∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) →
      ∃ n : R.New, R.newFaces.edge n = (k.1.1, y) ∧ R.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
        R.newFaces.childAdj.Adj (.inl k') (.inr n) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R k k' hkk hne y hadj hky hky' ⟨w, hw⟩
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  let Q := τ.liftedRim S hb hrim hrv hp hbd
  obtain ⟨d, hd⟩ : ∃ d, (c.C.minus d, c.C.plus d) = (k.1.1, y) ∨
      (c.C.minus d, c.C.plus d) = (y, k.1.1) :=
    ((c.C.graph_adj_iff (IsSplitting.exists_nhds_loops_null hX)).1 hadj).elim
      (fun ⟨d, h₁, h₂⟩ => ⟨d, .inl (Prod.ext h₁ h₂)⟩)
      fun ⟨d, h₁, h₂⟩ => ⟨d, .inr (Prod.ext h₁ h₂)⟩
  have hcross : ∀ u, u ∈ (st.skeleton c hp w₀ hX).S k.1.1 → u ∈ (st.skeleton c hp w₀ hX).S y →
      (st.place u ∩ hp.pieceSet w₀ d).Nonempty := fun u h₁ h₂ => by
    refine (st.mem_skeleton_ends_iff c hp w₀ hX u d).1 ?_
    rcases hd with hd | hd <;> obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hd <;>
      rw [show c.C.minus d = _ from e₁, show c.C.plus d = _ from e₂]
    exacts [⟨h₁, h₂⟩, ⟨h₂, h₁⟩]
  obtain ⟨z, hz, hlab⟩ := Q.exists_label_next_of_cusp hp hX hbd w₀ hne hw
    (hcross _ k.2 hky) (hcross _ (hkk ▸ k'.2) hky')
  have hplane : R.plane (R.region.bd z) = (c.C.minus d, c.C.plus d) := hz ▸ rfl
  obtain ⟨n, hn, ht, ht'⟩ : ∃ n, R.newEdge n = (k.1.1, y) ∧ R.Touch k.1.2 n ∧
      R.Touch k'.1.2 n := by
    rcases hlab with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact R.exists_touch_of_next h h' (hd.imp hplane.trans hplane.trans)
    · obtain ⟨n, hn, ht, ht'⟩ := R.exists_touch_of_next h h' (hd.imp hplane.trans hplane.trans)
      exact ⟨n, hn, ht', ht⟩
  exact ⟨n, hn, R.newFaces.childAdj_inl_inr.2 ⟨(congrArg Prod.fst hn).symm, ht⟩,
    R.newFaces.childAdj_inl_inr.2 ⟨(hkk.symm.trans (congrArg Prod.fst hn).symm), ht'⟩⟩

end Manifold3.Pattern.Cut.Triangulation

end
