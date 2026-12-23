/-
The corner sign of the children of an oriented cut region.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossedSides
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimRule
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SurfaceOrientation
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.TouchedCusps
import Canon.Lemmas.Combinatorics.FinePattern.LiftedOrientation

/-!
# The corner sign at an oriented cut region

An orientation of the pushed triangulation that follows the orientation of the cut read from the
minus end lifts to an orientation of the cut region along which the boundary runs.  The corner
sign of the stage that gives its left sides is then tied to the region, so it gives corner signs
on the children.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation.isOriented`: the region is oriented.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation.exists_isTied`: the corner signs.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation

attribute [local instance] Region.decEq Region.decEqColour Region.finite Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  [Fintype Pos] {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
  {hb : IsBoundary (smallFaces τ.K) b next} {hp : Canon.IsUniversalCover p}
  {A : τ.Pushed S hb hp} {ι : Type} [Fintype ι] [DecidableEq ι] {L : AbstractSimplicialComplex ι}
  {e₀ : L.stdRealization ≃ₜ c.C.surface} {R T : Set (Finset ι)} {O : ι → ι → ι → Prop}
  (or : A.Orientation e₀ R T O)
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

/-- **The region is oriented** by the lift of the orientation. -/
theorem isOriented :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    (τ.cutRegion S hb hrim hrv hp hbd w₀ hX (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal).IsOriented :=
  letI := vertexAction c.C hp w₀ st.deck
  letI := lineAction c st.deck
  { coherent := fun _ _ _ _ h h' => eq_of_liftPositive or.isOrientation or.coherent h h'
    next_positive := fun y => exists_liftPositive_next (isClosedComplex_smallFaces τ.K)
      or.isOrientation S.isCocycle hb or.positive_next y }

variable [CompactSpace X']
  (hR2 : ∀ s ∈ R, s.card = 2)
  (hRrim : Subtype.val '' (e₀ '' complexPart R) = c.C.surface ∩ boundary 3 X)
  (hRv : ∀ s ∈ R, ∀ i ∈ s, (e₀ (L.vertex i) : X) ∈ m.vertices)
  (hrule : ∀ i j k, O i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
    (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
    Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
    StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
    (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
    (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
      if side then c.C.minus d else c.C.plus d) →
    g 0 = a midTime → ({i, j} : Finset ι) ∈ R → (∀ t, (g t).1.1 ∈ boundary 3 X') →
    (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → p (g t).1.2 ∉ c.C.surface) →
    ((fun t => p (a t).1.2, fun t => p (g t).1.2) ∈ m.left ↔ side = false))

include hR2 hRrim hRv hrule in
/-- **The left sign of the stage is tied to the region** and gives corner signs on the children,
once the region is cellular. -/
theorem exists_isTied :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let Rg := τ.cutRegion S hb hrim hrv hp hbd w₀ hX
      (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    Rg.IsCellular → ∃ τ', IsCornerSign D st.sign τ' ∧ IsLeftSign m p D st.place st.link τ' ∧
      Rg.IsTied τ' st.sign ∧
      IsCornerSign Rg.newFaces.childAdj (Rg.childSign st.sign) (Rg.cornerSign τ' st.sign) ∧
      ∀ v, IsCornerSign (Rg.graphAt v) (fun a a' d => Rg.childSign st.sign a.1 a'.1 d.1)
        fun a a' d => Rg.cornerSign τ' st.sign a.1 a'.1 d.1 := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro Rg hS
  obtain ⟨τ', hτ, hleft⟩ := st.sign_oriented
  have hedge : ∀ y, ({b y, b (next y)} : Finset τ.Vertex) ∈ τ.R := fun y => by
    have hne : b y ≠ b (next y) := fun e => hb.apply_ne y (hb.injective e).symm
    obtain ⟨s, hs, hms⟩ := hrim.subset (show middle τ.K (hb.edge_mem y).1 ∈
        {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} from
      ⟨y, τ.K.realization_subset_stdSimplex (middle τ.K (hb.edge_mem y).1).2,
        fun i hi => if_neg hi⟩)
    rwa [Finset.eq_of_subset_of_card_le (fun i hi =>
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hms
        (by simp only [middle, if_pos hi]; simp [Finset.card_pair hne]))
      ((τ.mem_faces s (.inl hs)).2.trans_le (Finset.card_pair hne).ge)]
  refine ⟨τ', hτ, hleft, c.isCornerSign_childAdj_of_rim hp hX w₀ st (fun _ _ => Iff.rfl) rfl
    (τ.exists_cusp_of_childAdj S hb hrim hrv hp hbd w₀ hX _ _ _ ideal hsparse hideal) hS
    (or.isOriented hrim hrv hbd w₀ hX ideal hsparse hideal) hτ
    (τ.exists_opposite_at_rim S hb hrim hrv hp hbd w₀ hX _ _ _ ideal hsparse hideal hτ hleft e₀
      hR2 hRrim hRv hrule fun y => ?_)⟩
  exact τ.rim_follows S hb hrim hrv hp hbd (fun x => e₀.symm (τ.e x))
    (fun x => by simp) (fun y => by
      obtain ⟨i, j, k, hO, -, hf⟩ := or.rim y
      exact ⟨i, j, k, hO, hf⟩) hedge y

end Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation

end
