/-
The left sides of a child at the links of two new faces.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLeftKept
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewInner
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceTraces
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionCornerSign
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SurfaceOrientation
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.TracedTriangle
import Canon.Lemmas.Combinatorics.FinePattern.LiftedOrientation
import Canon.Lemmas.Manifold3.Pattern.CutRegionSign

/-!
# Left sides at new links

Above the band the traced links of new faces are pushed edges of the fine pattern on trace edges
of the cut surface.  The orientation above the band follows the normalised orientation of the
surface there, so beside such a link a positive fine triangle is on the left at the minus end and
on the right at the plus end, which is what the sign of the children says.

## Main results

* `Manifold3.Pattern.CutRegion.IsTied.cornerSign_of_new`: the sign at a corner of two new faces.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation.mem_left_iff_of_triangle`: the side of a
  positive triangle.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation.exists_child_left_of_new`: the left
  clause at the corners of two new faces.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace FinePattern

/-- The weight at a time of an edge. -/
def edgeWeight {V : Type*} [DecidableEq V] (a c : V) (t : unitInterval) : V → ℝ :=
  (1 - (t : ℝ)) • Pi.single a 1 + (t : ℝ) • Pi.single c 1

theorem edgeWeight_mem {V : Type*} [DecidableEq V] (a c : V) (t : unitInterval) :
    edgeWeight a c t ∈ weights ({a, c} : Finset V) :=
  convex_weights _ (single_mem_weights (by simp)) (single_mem_weights (by simp))
    (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)

end FinePattern

namespace Manifold3.Pattern

/-- A cell of the faces at one vertex is one of all child faces. -/
theorem IsCell.image_val {F' : Type} {D' : SimpleGraph F'} {Q : F' → Prop} {s : Set {a // Q a}}
    (hs : IsCell (D'.comap Subtype.val) s) : IsCell D' (Subtype.val '' s) := by
  rcases hs with ⟨a, b, d, hab, hbd, hda, rfl⟩ | ⟨a, b, d, e, hsq, rfl⟩
  · exact .inl ⟨a.1, b.1, d.1, hab, hbd, hda, by simp [image_insert_eq]⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hsq
    exact .inr ⟨a.1, b.1, d.1, e.1, ⟨h₁, h₂, h₃, h₄, fun h => h₅ (Subtype.ext h),
      fun h => h₆ (Subtype.ext h), h₇, h₈⟩, by simp [image_insert_eq]⟩

end Manifold3.Pattern

namespace Manifold3.Pattern.CutRegion

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {G F V Y : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G Y] {σ : Skeleton G D V} {S : CutRegion σ Y}

/-- **The sign at a corner of two new faces is that of a fine triangle in its cell.** -/
theorem IsTied.cornerSign_of_new {τ s : F → F → F → SignType} (hT : S.IsTied τ s)
    (hor : S.IsOriented) (hS : S.IsCellular) {p q r : S.region.Face} {side : Bool}
    {b : σ.Kept ⊕ S.New} {t : Set (σ.Kept ⊕ S.New)} (ht : IsCell S.newFaces.childAdj t)
    (hc : IsCorner S.newFaces.childAdj (.inr (.inr p, side)) (.inr (.inr q, side)) b)
    (hp : .inr (.inr p, side) ∈ t) (hq : .inr (.inr q, side) ∈ t) (hb : b ∈ t)
    (hr : .inr (.inr r, side) ∈ t) (hpr : S.region.fineRegion.graph.Adj p r)
    (hqr : S.region.fineRegion.graph.Adj q r) :
    S.cornerSign τ s (.inr (.inr p, side)) (.inr (.inr q, side)) b =
      S.sideSign (.inr p, side) * S.surfaceSign (.inr p) (.inr q) (.inr r) := by
  set n : σ.Kept ⊕ S.New := .inr (.inr p, side)
  set a : σ.Kept ⊕ S.New := .inr (.inr q, side)
  set x : σ.Kept ⊕ S.New := .inr (.inr r, side)
  have hxn : x ≠ n := fun e =>
    hpr.ne (Sum.inr_injective (congrArg Prod.fst (Sum.inr_injective e))).symm
  have hxa : x ≠ a := fun e =>
    hqr.ne (Sum.inr_injective (congrArg Prod.fst (Sum.inr_injective e))).symm
  have ideal : ∀ {i j : S.region.Face}, S.region.fineRegion.graph.Adj i j →
      ¬ S.newFaces.childAdj.Adj (.inr (.inr i, side)) (.inr (.inr j, side)) →
      s(i, j) ∈ S.ideal := fun {i j} h hn => by_contra fun hi =>
    hn (S.childAdj_face side (SimpleGraph.deleteEdges_adj.2 ⟨h, hi⟩))
  have hab : a ≠ b := by
    rintro rfl
    rcases hc.2.2 with h | ⟨_, h⟩
    exacts [h.ne rfl, h.2.2.2.2.1 rfl]
  rcases ht.adj_or_isSquare hp hq hb hc.1 hc.2.1 hab with hadj | ⟨e, he, hsq⟩
  · have := IsCell.eq_of_subset (.inl ⟨n, a, b, hc.1, hadj, hc.2.1.symm, rfl⟩) ht
      (insert_subset hp (insert_subset hq (singleton_subset_iff.2 hb)))
    obtain rfl : x = b := ((this.symm.subset hr).resolve_left hxn).resolve_left hxa
    rw [S.cornerSign_of_adj τ s hadj]
    rfl
  · have := IsCell.eq_of_subset (.inr ⟨a, n, b, e, hsq, rfl⟩) ht
      (insert_subset hq (insert_subset hp (insert_subset hb (singleton_subset_iff.2 he))))
    have hsq' : IsSquare S.newFaces.childAdj n a e b := hsq.reverse
    rw [hS.cornerSign_of_square τ s hsq']
    rcases ((this.symm.subset hr).resolve_left hxa).resolve_left hxn with rfl | rfl
    · have hh : S.IsHinge a x := .inr ⟨q, r, rfl, rfl, ideal hqr hsq.2.2.2.2.2.2.1⟩
      rcases hS.kept_or_hinged hsq' with ⟨_, _, _, _, h, -⟩ | h | h
      · exact absurd h Sum.inr_ne_inl
      · rw [(hT.squareSign_hinged hor hS hsq' h).2.1 _ rfl]
        rfl
      · exact absurd hh h.2.1
    · have hh : S.IsHinge n x := .inr ⟨p, r, rfl, rfl, ideal hpr hsq.2.2.2.2.2.2.2⟩
      rcases hS.kept_or_hinged hsq' with ⟨_, _, _, _, h, -⟩ | h | h
      · exact absurd h Sum.inr_ne_inl
      · exact absurd hh h.2.1
      · rw [← hT.squareSign_rotate hor hS hsq',
          (hT.squareSign_hinged hor hS hsq'.rotate h).2.1 _ rfl]
        show S.sideSign (.inr q, side) * S.surfaceSign (.inr q) (.inr r) (.inr p) = _
        rw [S.surfaceSign_rotate]
        rfl

end Manifold3.Pattern.CutRegion

namespace Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation

attribute [local instance] Region.decEq Region.decEqColour Region.finite Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} {A : τ.Pushed S hb hp} {ι : Type} [Fintype ι] [DecidableEq ι]
  {L : AbstractSimplicialComplex ι} {e₀ : L.stdRealization ≃ₜ c.C.surface}
  {R T : Set (Finset ι)} {O : ι → ι → ι → Prop} (or : A.Orientation e₀ R T O)
  [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] (w₀ : W)
  (hrule : ∀ i j k, O i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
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
      ((fun t => (a (unitInterval.symm t)).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side = false))

include hrule in
omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **A positive pushed triangle beside a traced edge is left of it at the minus end.** -/
theorem mem_left_iff_of_triangle {q q' r : (liftedRegion τ S hb).Face}
    (h : finePositive (finePositive (finePositive
      (liftPositive (smallFaces τ.K) S.shift or.positive))) q q' r)
    (hq : q ∈ (liftedRegion τ S hb).fineRegion.traceSet ())
    (hq' : q' ∈ (liftedRegion τ S hb).fineRegion.traceSet ())
    {d : Canon.Piece (p w₀) c.C.surface} (hd : A.drawing.point q ∈ hp.pieceSet w₀ d) (side : Bool)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (hv : v = if side then c.C.minus d else c.C.plus d)
    {g γ : unitInterval → c.LiftedPiece hp w₀ v} (hgc : Continuous g) (hγc : Continuous γ)
    (hg : ∀ t, (g t).1.1.2 = A.drawing.map (edgeWeight q q' t)) (hγ0 : γ 0 = g midTime)
    (hγ : ∀ t, 0 < t → ∃ f ∈ weights ({q, q', r} : Finset (liftedRegion τ S hb).Face),
      0 < f r ∧ (γ t).1.1.2 = A.drawing.map f) :
    ((fun t => (g t).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left ↔ side) ∧
      ((fun t => (g (unitInterval.symm t)).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left ↔
        side = false) := by
  have hP : FinePattern.IsOrientation (liftedRegion τ S hb).faces
      (liftPositive (smallFaces τ.K) S.shift or.positive) :=
    isOrientation_liftPositive or.isOrientation
  obtain ⟨u, u', u'', hu, huv, he, ht⟩ : ∃ u u' u'' : G × τ.Vertex,
      liftPositive (smallFaces τ.K) S.shift or.positive u u' u'' ∧
      ({u, u'} : Finset (G × τ.Vertex)) ∈ liftFaces τ.T S.shift ∧
      (∀ f ∈ weights ({q, q'} : Finset (liftedRegion τ S hb).Face),
        fineWeights (fineWeights (fineWeights f)) ∈ weights ({u, u'} : Finset (G × τ.Vertex)) ∧
        ∀ f' ∈ weights ({q, q'} : Finset (liftedRegion τ S hb).Face), f q' < f' q' →
          fineWeights (fineWeights (fineWeights f)) u' <
            fineWeights (fineWeights (fineWeights f')) u') ∧
      ∀ f ∈ weights ({q, q', r} : Finset (liftedRegion τ S hb).Face),
        fineWeights (fineWeights (fineWeights f)) ∈ weights ({u, u', u''} : Finset (G × τ.Vertex)) ∧
        (0 < f r → 0 < fineWeights (fineWeights (fineWeights f)) u'') :=
    (liftedRegion τ S hb).exists_traced_triangle hP h hq hq'
  obtain ⟨i, j, k, hO, hin, -, hfol⟩ := or.refines _ _ _ hu.2
  have hT : ({u.2, u'.2} : Finset τ.Vertex) ∈ τ.T := by
    have := huv.1
    rwa [Finset.image_insert, Finset.image_singleton] at this
  obtain ⟨hij, hmono⟩ := hfol hT
  obtain ⟨σ, hσ⟩ := LiftedSurface.exists_isLift (S := S) (t := {u, u', u''}) (.inl hu.1)
  -- the point of a weight below in the surface of the cut
  let shadowPoint : ∀ f ∈ weights ({q, q', r} : Finset (liftedRegion τ S hb).Face),
      τ.K.stdRealization := fun f hf =>
    ⟨LiftedSurface.shadow (fineWeights (fineWeights (fineWeights f))),
      AbstractSimplicialComplex.closedFace_subset_realization _ hσ.mem
        (hσ.shadow_mem hp (ht f hf).1)⟩
  have hproj : ∀ f hf, p (A.drawing.map f) = (e₀ (or.pushed (shadowPoint f hf)) : X) :=
    fun f hf => or.pushed_eq _ _ (hσ.proj_develop hp (ht f hf).1)
  have hface : ∀ f hf, (or.pushed (shadowPoint f hf) : ι → ℝ) ∈ closedFace {i, j, k} ∧
      (0 < f r → (or.pushed (shadowPoint f hf) : ι → ℝ) k ≠ 0) := fun f hf => by
    have hmem : (shadowPoint f hf : τ.Vertex → ℝ) ∈ closedFace {u.2, u'.2, u''.2} := by
      have := hσ.shadow_mem hp (ht f hf).1
      rwa [Finset.image_insert, Finset.image_insert, Finset.image_singleton] at this
    refine ⟨(hin _ hmem).1, fun hr h0 => ?_⟩
    have h0' := (hin _ hmem).2 (.inr hT) h0
    rw [show (shadowPoint f hf : τ.Vertex → ℝ) u''.2 =
      fineWeights (fineWeights (fineWeights f)) u'' from
        hσ.shadow_snd hp (ht f hf).1 (by simp)] at h0'
    exact ((ht f hf).2 hr).ne' h0'
  -- along the edge it goes forward
  have hsub : ({q, q'} : Finset (liftedRegion τ S hb).Face) ⊆ {q, q', r} :=
    Finset.insert_subset_insert q (by simp)
  let α : unitInterval → L.stdRealization := fun t =>
    or.pushed (shadowPoint _ (weights_mono hsub (edgeWeight_mem q q' t)))
  have hqq : q ≠ q' := ((isOrientation_finePositive (isOrientation_finePositive
    (isOrientation_finePositive hP))).mem h).1
  have hedge : ∀ t, (shadowPoint _ (weights_mono hsub (edgeWeight_mem q q' t)) :
      τ.Vertex → ℝ) ∈ closedFace {u.2, u'.2} := fun t => by
    have := (hσ.restrict (Finset.insert_subset_insert u (by simp) : ({u, u'} : Finset _) ⊆
      {u, u', u''}) ⟨u, by simp⟩).shadow_mem hp (he _ (edgeWeight_mem q q' t)).1
    rwa [Finset.image_insert, Finset.image_singleton] at this
  have hαm : StrictMono fun t => (α t : ι → ℝ) j := by
    intro s t hst
    refine (hmono _ (hedge s)).2 _ (hedge t) ?_
    show LiftedSurface.shadow _ u'.2 < LiftedSurface.shadow _ u'.2
    refine ((hσ.shadow_snd hp (ht _ (weights_mono hsub (edgeWeight_mem q q' s))).1 (v := u')
      (by simp)).trans_lt ?_).trans_eq
      (hσ.shadow_snd hp (ht _ (weights_mono hsub (edgeWeight_mem q q' t))).1 (v := u')
        (by simp)).symm
    refine (he _ (edgeWeight_mem q q' s)).2 _ (edgeWeight_mem q q' t) ?_
    simpa [edgeWeight, hqq.symm] using hst
  -- all of the triangle is on one lifted surface
  have hsimp : ({q, q', r} : Finset (liftedRegion τ S hb).Face) ∈
      simplices (cliques (liftedRegion τ S hb).fineRegion.graph) :=
    .inl ((isOrientation_finePositive (isOrientation_finePositive
      (isOrientation_finePositive hP))).mem h).2.2.2
  have hpiece : A.drawing.cell {q, q', r} ⊆ hp.pieceSet w₀ d := by
    refine c.C.subset_pieceSet_of_isPreconnected hp w₀
      ((convex_weights _).isPreconnected.image _ (A.drawing.continuousOn _ hsimp)) ?_
      ⟨A.drawing.point q, mem_image_of_mem _ (single_mem_weights (by simp)), hd⟩
    rintro _ ⟨f, hf, rfl⟩
    show p _ ∈ c.C.surface
    rw [hproj f hf]
    exact Subtype.prop _
  obtain ⟨h₁, h₂⟩ := hrule i j k hO d side α (fun t => (g t).1) (fun t => (γ t).1)
    (continuous_subtype_val.comp hgc) (continuous_subtype_val.comp hγc)
    (fun t => (hmono _ (hedge t)).1) hαm
    (fun t => (congrArg p (hg t)).trans (hproj _ (weights_mono hsub (edgeWeight_mem q q' t))))
    (fun t => (hg t).symm ▸ hpiece (mem_image_of_mem _ (weights_mono hsub (edgeWeight_mem q q' t))))
    (fun t => (g t).2.trans hv) (congrArg Subtype.val hγ0) hij
    ⟨1, zero_lt_one, fun t ht₀ _ => by
      obtain ⟨f, hf, hfr, hft⟩ := hγ t ht₀
      exact ⟨hft.symm ▸ hpiece (mem_image_of_mem _ hf), _, (congrArg p hft).trans (hproj f hf),
        (hface f hf).1, (hface f hf).2 hfr⟩⟩
  exact ⟨h₁, h₂⟩


variable [Fintype Pos] [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) (hX : IsTopologicalManifold 3 X)
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

include hrule in
/-- **The left clause at the corners of two new faces**: at a traced link of two faces of the
pattern the sign of the children says whether the region is left, if the region holds one of the
pushed triangles on the link. -/
theorem exists_child_left_of_new :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let Rg := τ.cutRegion S hb hrim hrv hp hbd w₀ hX
      (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    let place := A.newPlace hrim hrv hbd w₀ hX (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    let link := A.newLink hrim hrv hbd w₀ hX (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    ∀ v (τ' : F → F → F → SignType), Rg.IsCellular → Rg.IsTied τ' st.sign →
      let pl := fun a : Rg.FaceAt v =>
        {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1}
      let ln := fun a a' : Rg.FaceAt v =>
        {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 a'.1}
      (∀ a s y, y ∈ pl a → y ∈ web (Rg.graphAt v) pl ln s → a ∈ s) →
      ∀ (a a' d : Rg.FaceAt v) (s : Set (Rg.FaceAt v)) (C : Set (c.LiftedPiece hp w₀ v))
        (q q' : (liftedRegion τ S hb).Face),
        Rg.base a.1 = .inr q → Rg.base a'.1 = .inr q' → IsCorner (Rg.graphAt v) a a' d →
        IsCell (Rg.graphAt v) s → a ∈ s → a' ∈ s → d ∈ s →
        C ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (Rg.graphAt v) pl ln →
        IsCellRegion (Rg.graphAt v) pl ln s C →
        ln a a' ⊆ (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.traces →
        (∃ r, (liftedRegion τ S hb).fineRegion.graph.Adj q r ∧
          (liftedRegion τ S hb).fineRegion.graph.Adj q' r ∧
          {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ A.drawing.openCell {q, q', r}} ⊆ C) →
        ∃ g γ : unitInterval → c.LiftedPiece hp w₀ v, Continuous g ∧ Function.Injective g ∧
          range g = ln a a' ∧ g ⁻¹' pl a = {0} ∧ g ⁻¹' pl a' = {1} ∧ Continuous γ ∧
          γ 0 = g midTime ∧
          (∀ t, 0 < t → γ t ∈ C \ (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.traces) ∧
          (Rg.cornerSign τ' st.sign a.1 a'.1 d.1 = 1 ↔
            (fun t => (g t).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro Rg place link v τ' hS hT pl ln hmem a a' d s C q q' ha ha' hcor hs has ha's hds hC hcell
    htr ⟨r, hqr, hq'r, hsub⟩
  have hor : Rg.IsOriented := or.isOriented hrim hrv hbd w₀ hX ideal hsparse hideal
  have hqq : (liftedRegion τ S hb).fineRegion.graph.Adj q q' := by
    have h := surfaceAdj_base hrim hrv hbd w₀ hX _ _ _ ideal hsparse hideal a.1 a'.1 hcor.1
      (.inl ?_)
    · rw [ha, ha'] at h
      exact h
    · rcases a with ⟨k | n, _⟩
      exacts [absurd ha Sum.inl_ne_inr, rfl]
  -- the two faces and the third on one side
  obtain ⟨side, ea, ea'⟩ : ∃ side, a.1 = .inr (.inr q, side) ∧ a'.1 = .inr (.inr q', side) := by
    rcases a with ⟨k | ⟨l | i, side⟩, _⟩ <;> rcases a' with ⟨k' | ⟨l' | i', side'⟩, _⟩
    case inr.inr.inr.inr =>
      obtain rfl := Sum.inr_injective ha
      obtain rfl := Sum.inr_injective ha'
      obtain rfl : side = side' := (Rg.newFaces.childAdj_inr_inr.1 hcor.1).1
      exact ⟨side, rfl, rfl⟩
    all_goals first | exact absurd ha Sum.inl_ne_inr | exact absurd ha' Sum.inl_ne_inr
  obtain ⟨e, hqe, hlev⟩ := A.point_drawing_mem w₀ q
  have hav : (sideEdge (c.C.minus e, c.C.plus e) side).1 = v := by
    rw [← hlev]
    have h := a.2
    rw [ea] at h
    exact h
  have hv : v = if (!side) then c.C.minus e else c.C.plus e := by
    cases side <;> exact hav.symm
  let ρ : Rg.FaceAt v := ⟨.inr (.inr r, side), by
    show (sideEdge (Rg.region.faceLevel Rg.plane r) side).1 = v
    rw [← Rg.region.faceLevel_eq_of_adj Rg.isLevel hqr]
    exact (congrArg (fun x => (sideEdge x side).1) hlev).trans hav⟩
  -- the triangle is over the region of the vertex
  have h3 : ({q, q', r} : Finset (liftedRegion τ S hb).Face) ∈
      simplices (cliques (liftedRegion τ S hb).fineRegion.graph) := by
    refine .inl ⟨Finset.card_le_three, ?_⟩
    simp [SimpleGraph.isClique_insert, hqq, hqr, hq'r]
  have hsurf : ∀ z ∈ A.drawing.cell {q, q', r}, p z ∈ c.C.surface ∧ p z ∉ boundary 3 X :=
    fun z hz =>
      have h := A.drawing_support_subset hrim hrv hbd (A.drawing.cell_subset_support h3 hz)
      ⟨h.1, h.2.1⟩
  have hcellv : A.drawing.cell {q, q', r} ⊆ c.C.region hp w₀ v :=
    (c.C.subset_pieceSet_of_isPreconnected hp w₀
      ((convex_weights _).isPreconnected.image _ (A.drawing.continuousOn _ h3))
      (fun z hz => (hsurf z hz).1) ⟨_, A.point_mem_cell q (by simp), hqe⟩).trans
      (c.C.pieceSet_subset_region hp w₀ (by cases side <;> simp [hav.symm]))
  set φ := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  have hφ : ∀ z (hz : z ∈ c.C.region hp w₀ v), (φ.symm ⟨z, hz⟩).1.1.2 = z :=
    fun z hz => congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)
  have hφ' : ∀ (y : c.LiftedPiece hp w₀ v) (hy : y.1.1.2 ∈ c.C.region hp w₀ v),
      φ.symm ⟨y.1.1.2, hy⟩ = y := fun y hy => φ.symm_apply_apply y
  have hsub2 : ({q, q'} : Finset (liftedRegion τ S hb).Face) ⊆ {q, q', r} :=
    Finset.insert_subset_insert q (by simp)
  have hEmem : ∀ t, edgeWeight q q' t ∈ weights ({q, q', r} : Finset _) := fun t =>
    weights_mono hsub2 (edgeWeight_mem q q' t)
  -- the path into the triangle
  let f : unitInterval → (liftedRegion τ S hb).Face → ℝ := fun t =>
    (1 - (t : ℝ) / 2) • edgeWeight q q' midTime + ((t : ℝ) / 2) • Pi.single r 1
  have hf : ∀ t, f t ∈ weights ({q, q', r} : Finset _) := fun t =>
    convex_weights _ (hEmem _) (single_mem_weights (by simp)) (by linarith [t.2.2])
      (by linarith [t.2.1]) (sub_add_cancel _ _)
  have hfpos : ∀ t : unitInterval, 0 < t → f t ∈ openWeights ({q, q', r} : Finset _) := by
    refine fun t ht => ⟨hf t, fun x hx => ?_⟩
    have h0 : (0 : ℝ) < t := ht
    have h1 := t.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e' | e' | e' <;> subst e' <;>
      simp [f, edgeWeight, midTime, hqq.ne, hqq.ne', hqr.ne, hqr.ne', hq'r.ne, hq'r.ne'] <;>
      first | exact ht | (norm_num; nlinarith)
  let g : unitInterval → c.LiftedPiece hp w₀ v := fun t =>
    φ.symm ⟨A.drawing.map (edgeWeight q q' t), hcellv (mem_image_of_mem _ (hEmem t))⟩
  let γ : unitInterval → c.LiftedPiece hp w₀ v := fun t =>
    φ.symm ⟨A.drawing.map (f t), hcellv (mem_image_of_mem _ (hf t))⟩
  have hgc : Continuous g := φ.symm.continuous.comp
    (((A.drawing.continuousOn _ h3).comp_continuous (by unfold edgeWeight; fun_prop)
      hEmem).subtype_mk _)
  have hγc : Continuous γ := φ.symm.continuous.comp
    (((A.drawing.continuousOn _ h3).comp_continuous (by fun_prop) hf).subtype_mk _)
  have hg : ∀ t, (g t).1.1.2 = A.drawing.map (edgeWeight q q' t) := fun t => hφ _ _
  have hγv : ∀ t, (γ t).1.1.2 = A.drawing.map (f t) := fun t => hφ _ _
  have hγ0 : γ 0 = g midTime := congrArg φ.symm (Subtype.ext (congrArg A.drawing.map
    (by simp [f])))
  have hcoord : ∀ t, edgeWeight q q' t q' = (t : ℝ) := fun t => by
    simp [edgeWeight, hqq.ne']
  have hinj : ∀ t t', A.drawing.map (edgeWeight q q' t) = A.drawing.map (edgeWeight q q' t') →
      t = t' := fun t t' h => by
    have := congrFun (A.drawing.injOn (weights_subset_body h3 (hEmem t))
      (weights_subset_body h3 (hEmem t')) h) q'
    rw [hcoord, hcoord] at this
    exact Subtype.ext this
  have hzero : edgeWeight q q' 0 = Pi.single q 1 := by simp [edgeWeight]
  have hone : edgeWeight q q' 1 = Pi.single q' 1 := by simp [edgeWeight]
  have hpl : ∀ (x : Rg.FaceAt v) {i}, Rg.base x.1 = .inr i →
      pl x = {y | y.1.1.2 = A.drawing.point i} := fun x i hx => by
    have e : st.childPlace place x.1 = A.basePlace (Rg.base x.1) :=
      A.childPlace_newPlace hrim hrv hbd w₀ hX _ _ _ ideal hsparse hideal x.1
    rw [hx] at e
    exact congrArg (fun U => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ U}) e
  have hln : ln a a' = {y | y.1.1.2 ∈ A.drawing.cell {q, q'}} := by
    have e : st.childLink link a.1 a'.1 = A.drawing.cell {q, q'} := by
      refine (A.childLink_newLink hrim hrv hbd w₀ hX _ _ _ ideal hsparse hideal a.1 a'.1
        (.inl (by rw [ea]; rfl))).trans ?_
      rw [ha, ha']
      exact iSup_pos hqq
    exact congrArg (fun U => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ U}) e
  have hgr : range g = ln a a' := by
    rw [hln]
    refine Subset.antisymm (range_subset_iff.2 fun t => ?_) ?_
    · exact mem_of_eq_of_mem (s := A.drawing.cell {q, q'}) (hg t)
        (mem_image_of_mem _ (edgeWeight_mem q q' t))
    rintro y ⟨x, hx, hxy⟩
    have hsum := hx.2.2
    rw [Finset.sum_pair hqq.ne] at hsum
    refine ⟨⟨x q', hx.1 q', by linarith [hx.1 q]⟩,
      (congrArg φ.symm (Subtype.ext ?_)).trans (hφ' y (c.mem_region hp w₀ hX y))⟩
    refine (congrArg A.drawing.map ?_).trans hxy
    funext i
    by_cases hi : i = q
    · subst hi
      simp [edgeWeight, hqq.ne]
      linarith
    by_cases hi' : i = q'
    · subst hi'
      simp [edgeWeight, hi]
    simp [edgeWeight, hi, hi', hx.2.1 i (by simp [hi, hi'])]
  -- both ends are trace vertices
  have htrace : ∀ t, (g t).1.1.1 ∈ m'.traces := fun t =>
    htr (hgr ▸ mem_range_self t)
  have hend : ∀ t i, edgeWeight q q' t = Pi.single i 1 → i ∈ ({q, q', r} : Finset _) →
      i ∈ (liftedRegion τ S hb).fineRegion.traceSet () := fun t i hi hmem' => by
    have hz : (g t).1.1.2 = A.drawing.point i := (hg t).trans (congrArg A.drawing.map hi)
    refine (A.point_mem_traceLifts_iff i).1 (hz ▸ ?_)
    by_contra hne
    exact A.notMem_traces (hz ▸ (hsurf _ (A.point_mem_cell i hmem')).2) hne (htrace t)
  have hq : q ∈ (liftedRegion τ S hb).fineRegion.traceSet () := hend 0 q hzero (by simp)
  have hq' : q' ∈ (liftedRegion τ S hb).fineRegion.traceSet () := hend 1 q' hone (by simp)
  -- the third face is in the cell
  have hρ : ρ ∈ s := by
    let y := φ.symm ⟨A.drawing.point r, hcellv (A.point_mem_cell r (by simp))⟩
    have hy : y.1.1.2 = A.drawing.point r := hφ _ _
    have hyρ : y ∈ pl ρ := by
      rw [hpl ρ (i := r) rfl]
      exact hy
    refine hmem ρ s y hyρ (hcell.frontier_subset ⟨closure_mono hsub ?_, fun hyC => ?_⟩)
    · rw [c.closure_preimage_region hp w₀ hX ((A.drawing.openCell_subset _).trans hcellv),
        mem_ofPred_eq, hy]
      exact A.drawing.cell_subset_closure_openCell h3 (A.point_mem_cell r (by simp))
    · obtain ⟨z, -, rfl⟩ := hC
      exact (connectedComponentIn_subset _ _ hyC).2 (.inl (mem_iUnion₂.2 ⟨ρ, mem_univ _, hyρ⟩))
  refine ⟨g, γ, hgc, fun t t' h => hinj t t' ((hg t).symm.trans ((congrArg
    (fun y : c.LiftedPiece hp w₀ v => y.1.1.2) h).trans (hg t'))), hgr, ?_, ?_, hγc, hγ0,
    fun t ht => ⟨hsub ?_, ?_⟩, ?_⟩
  · ext t
    rw [hpl a ha, mem_preimage, mem_ofPred_eq, hg, mem_singleton_iff]
    exact ⟨fun h => hinj t 0 (h.trans (congrArg A.drawing.map hzero.symm)),
      fun h => h ▸ congrArg A.drawing.map hzero⟩
  · ext t
    rw [hpl a' ha', mem_preimage, mem_ofPred_eq, hg, mem_singleton_iff]
    exact ⟨fun h => hinj t 1 (h.trans (congrArg A.drawing.map hone.symm)),
      fun h => h ▸ congrArg A.drawing.map hone⟩
  · exact ⟨f t, hfpos t ht, (hγv t).symm⟩
  · refine A.notMem_traces ((hγv t).symm ▸ (hsurf _ (mem_image_of_mem _ (hf t))).2) fun h => ?_
    have hall := (A.mem_traceLifts_iff_of_openCell h3
      ⟨f t, hfpos t ht, (hγv t).symm⟩).1 h
    exact traceVertices_triangleFree (hall (by simp)) (hall (by simp)) (hall (by simp)) hqq hq'r hqr
  -- the sign
  have hcell₁ := hs.image_val
  have hsign : Rg.cornerSign τ' st.sign a.1 a'.1 d.1 =
      Rg.sideSign (.inr q, side) * Rg.surfaceSign (.inr q) (.inr q') (.inr r) := by
    rw [ea, ea']
    refine hT.cornerSign_of_new hor hS hcell₁ ?_ (ea ▸ mem_image_of_mem _ has)
      (ea' ▸ mem_image_of_mem _ ha's) (mem_image_of_mem _ hds) (mem_image_of_mem _ hρ) hqr hq'r
    rw [← ea, ← ea']
    exact ⟨hcor.1, hcor.2.1, hcor.2.2.imp_right fun ⟨x, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ =>
      ⟨x.1, h₁, h₂, h₃, h₄, fun h => h₅ (Subtype.ext h), fun h => h₆ (Subtype.ext h), h₇, h₈⟩⟩
  have hγw : ∀ t, 0 < t → ∃ x ∈ weights ({q, q', r} : Finset _),
      0 < x r ∧ (γ t).1.1.2 = A.drawing.map x := fun t ht =>
    ⟨f t, hf t, (hfpos t ht).2 r (by simp), hγv t⟩
  have hP : FinePattern.IsOrientation (liftedRegion τ S hb).faces
      (liftPositive (smallFaces τ.K) S.shift or.positive) :=
    isOrientation_liftPositive or.isOrientation
  rcases (isOrientation_finePositive (isOrientation_finePositive (isOrientation_finePositive
      hP))).total hqq.ne hqr.ne hq'r.ne (h3.resolve_right fun h => by
        rw [Finset.card_eq_three.2 ⟨q, q', r, hqq.ne, hqr.ne, hq'r.ne, rfl⟩] at h
        omega) with h | h
  · obtain ⟨h₁, -⟩ := or.mem_left_iff_of_triangle w₀ hrule h hq hq' hqe (!side) hv hgc hγc hg hγ0
      hγw
    rw [hsign, Rg.surfaceSign_of_positive (show Rg.PositiveAt (.inr q) (.inr q') (.inr r) from h),
      h₁]
    cases side <;> simp [CutRegion.sideSign]
  · have hrev : ∀ t, edgeWeight q' q t = edgeWeight q q' (unitInterval.symm t) := fun t => by
      simp [edgeWeight, add_comm]
    have hmid : unitInterval.symm midTime = midTime := Subtype.ext (by norm_num [midTime])
    have he : A.drawing.point q' ∈ hp.pieceSet w₀ e :=
      (c.C.subset_pieceSet_of_isPreconnected hp w₀
        ((convex_weights _).isPreconnected.image _ (A.drawing.continuousOn _ h3))
        (fun z hz => (hsurf z hz).1) ⟨_, A.point_mem_cell q (by simp), hqe⟩)
        (A.point_mem_cell q' (by simp))
    obtain ⟨-, h₂⟩ := or.mem_left_iff_of_triangle w₀ hrule (g := fun t => g (unitInterval.symm t))
      h hq' hq he (!side) hv (hgc.comp unitInterval.continuous_symm) hγc
      (fun t => (hg _).trans (congrArg A.drawing.map (hrev t).symm)) (hγ0.trans (by rw [hmid]))
      fun t ht => by rw [Finset.insert_comm]; exact hγw t ht
    simp only [unitInterval.symm_symm] at h₂
    have hneg : Rg.surfaceSign (.inr q) (.inr q') (.inr r) = -1 :=
      Rg.surfaceSign_of_positive_swap (fun e => hq'r.ne (Sum.inr_injective e).symm)
        (show Rg.PositiveAt (.inr q) (.inr r) (.inr q') from
          (isOrientation_finePositive (isOrientation_finePositive (isOrientation_finePositive
            hP))).rotate h)
    rw [hsign, hneg, h₂]
    cases side <;> simp [CutRegion.sideSign]

end Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation

end
