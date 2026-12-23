/-
The graph of a decorated cobordism read in the other part of the library.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Bridge.Proofs.CGP.PresentationReading
import Canon.Bridge.Proofs.CGP.SlicedValue
import Canon.Bridge.Proofs.CGP.State.Cobordism.GraphEnds
import Canon.Bridge.Proofs.CGP.State.EndedReading
import Canon.Bridge.Proofs.CGP.State.Realises
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.CGP.EndFlow
import Canon.Lemmas.CGP.GraphMeridian
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.SeamGraph

/-!
# The graph of a decorated cobordism in the other part of the library

The ribbon graph in a bordism of decorated surfaces gives an embedded ribbon graph in the bordism
read in the other part of the library: ribbons run in their directions, their bands are side vectors turned
into the drawn normals near the marked points, and near a marked point they follow the lines of
the collar.

## Main definitions

* `CGP.CobordismGraph.IsOtherGraph`: what such an embedded graph is.
* `CGP.CobordismGraph.toOther`: one of them.

## Main results

* `CGP.CobordismGraph.isOtherGraph_toOther`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram RibbonGraphB.Diagram.Realisation Manifold
  QuantumGroup.UnrolledSl2 Set Filter

noncomputable section

namespace CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {W : BordismB S.surface S'.surface}

namespace CobordismGraph

variable (T : CobordismGraph (S := S) (S' := S') W)

/-- The embedding of a graph, into the bordism read in the other part of the library. -/
abbrev otherChart (h : T.nhd.Nonempty) : ℝ × ℝ × ℝ → W.toOther.carrier :=
  W.toOtherDiffeomorph ∘ T.chart h

/-- **An embedded ribbon graph of the other part of the library reads the graph `T`.** -/
structure IsOtherGraph
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
      W.toOther.carrier) : Prop where
  image_eq : G.image = W.toOtherDiffeomorph '' T.support
  exists_ribbon : ∀ e : G.Strand, ∃ (h : T.nhd.Nonempty) (ρ : Fin T.diagram.graph.ribbons)
    (σ : ℝ → ℝ), G.strandColour e = Bridge.toOtherObj (T.diagram.colouring.ribbon ρ) ∧
      Continuous σ ∧ StrictMono (fun t => outward (T.diagram.graph.dir ρ) * σ t) ∧
      ∀ t ∈ G.domain e,
        (∃ i, ∃ b : Fin 2, ∃ k, e = Sum.inr i ∧ t = ((b : ℕ) : ℝ) ∧
          G.endpoint (i, b) = Sum.inr k) ∨
        (t ∈ interior (G.domain e) → T.diagram.graph.annular ρ = true ∨ σ t ∈ Ioo (0 : ℝ) 1) ∧
        (T.diagram.graph.annular ρ = true ∨ σ t ∈ Icc (0 : ℝ) 1) ∧
        T.diagram.strand ρ (σ t) ∈ openCube ∧ T.diagram.strand ρ (σ t) ∈ T.nhd ∧
        G.curve e t = T.otherChart h (T.diagram.strand ρ (σ t)) ∧
        (∃ k > (0 : ℝ), (G.velocity e t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          k • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2) (T.otherChart h)
            (T.diagram.strand ρ (σ t)) (T.diagram.dirVel ρ (σ t))) ∧
        ∃ w, InCone (T.diagram.dirVel ρ (σ t)) w (T.diagram.framing ρ (σ t)) ∧
          ((G.band e t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2) (T.otherChart h)
              (T.diagram.strand ρ (σ t)) w
  exists_strand : ∀ (h : T.nhd.Nonempty) (ρ : Fin T.diagram.graph.ribbons), ∀ s ∈ Icc (0 : ℝ) 1,
    T.diagram.strand ρ s ∈ openCube →
      ∃ e, G.strandColour e = Bridge.toOtherObj (T.diagram.colouring.ribbon ρ) ∧
        ∃ t ∈ G.domain e, G.curve e t = T.otherChart h (T.diagram.strand ρ s)
  exists_coupon : ∃ eC : Fin G.numCoupons ≃ Fin T.diagram.graph.coupons,
    (∀ c, G.label c = (weightLabelling T.diagram.colouring).lab (eC c)) ∧
      ∀ c, ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ v, g (0, v) = 0 ∧ g (1, v) = 1) ∧
        (∀ q ∈ unitSquare, 0 < fderiv ℝ g q (1, 0)) ∧ ∀ h, ∀ q ∈ unitSquare,
          G.coupon c q = T.otherChart h (T.diagram.plaque (eC c) (shear g q))
  exists_endEquiv : ∃ ε : Fin G.numEnds ≃ Fin S.toOther.numPoints ⊕ Fin S'.toOther.numPoints,
    ∀ i b e, G.endpoint (i, b) = Sum.inr e →
      Sum.elim
        (fun p ↦ Canon.IsMarkedEnd G W.toOther.inFace (S.toOther.point p) (S.toOther.sign p)
          (S.toOther.colour p) i b ∧ decide (b = 1) = S.toOther.sign p)
        (fun p ↦ Canon.IsMarkedEnd G W.toOther.outFace (S'.toOther.point p) (S'.toOther.sign p)
          (S'.toOther.colour p) i b ∧ decide (b = 0) = S'.toOther.sign p)
        (ε e)
  inter_boundary : G.image ∩ (Canon.collarModel 2).boundary W.toOther.carrier =
    W.toOther.inFace '' S.toOther.points ∪ W.toOther.outFace '' S'.toOther.points
  endsAlongLines_in : S.toOther.EndsAlongLines G W.toOther.inCollar
  endsAlongLines_out : S'.toOther.EndsAlongLines G W.toOther.outCollar

omit [r.AtLeastTwo] in
/-- Without an embedding there is nothing to read. -/
theorem eq_empty_of_not_nonempty (h : ¬ T.nhd.Nonempty) :
    IsEmpty (Fin T.diagram.graph.ribbons) ∧ IsEmpty (Fin T.diagram.graph.coupons) ∧
      IsEmpty S.marks ∧ IsEmpty S'.marks := by
  have hs : ∀ z ∈ T.diagram.support, z ∉ openCube := fun z hz hz' =>
    h ⟨z, T.support_subset_nhd ⟨hz, hz'⟩⟩
  refine ⟨⟨fun ρ => ?_⟩, ⟨fun c => ?_⟩, ⟨fun p => ?_⟩, ⟨fun p => ?_⟩⟩
  · refine hs _ (T.diagram.strand_mem_support_or ρ (s := 1 / 2) (Or.inr ⟨by norm_num, by norm_num⟩))
      (T.diagram.strand_mem_openCube ρ _ ⟨by norm_num, by norm_num⟩ fun e _ => ?_)
    cases e <;> norm_num [level]
  · exact hs _ (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _
      (show ((0 : ℝ), (0 : ℝ)) ∈ unitSquare from
        ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩)⟩))
      (T.diagram.plaque_mem_openCube c _ ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩)
  · obtain ⟨a, -, hn, -⟩ := T.marks_bottom p.1 p.2
    exact h hn
  · obtain ⟨a, -, hn, -⟩ := T.marks_top p.1 p.2
    exact h hn

/-- An empty graph is read by the empty graph. -/
theorem isOtherGraph_empty (h : ¬ T.nhd.Nonempty) :
    T.IsOtherGraph (Canon.ClosedEmbeddedRibbonGraph.empty (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
      W.toOther.carrier).1 := by
  obtain ⟨hρ, hc, hS, hS'⟩ := T.eq_empty_of_not_nonempty h
  have hn : Nat.card S.marks = 0 ∧ Nat.card S'.marks = 0 :=
    ⟨Nat.card_of_isEmpty, Nat.card_of_isEmpty⟩
  have : IsEmpty (Fin S.toOther.numPoints) := ⟨fun i => (Fin.cast hn.1 i).elim0⟩
  have : IsEmpty (Fin S'.toOther.numPoints) := ⟨fun i => (Fin.cast hn.2 i).elim0⟩
  have himg : (Canon.ClosedEmbeddedRibbonGraph.empty (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
      W.toOther.carrier).1.image = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x (hx | hx)
    · obtain ⟨e | e, -⟩ := mem_iUnion.1 hx <;> exact e.elim0
    · obtain ⟨c, -⟩ := mem_iUnion.1 hx
      exact c.elim0
  have hpt : ∀ {R : DecoratedSurface r}, IsEmpty R.marks → MarkedPoint.pt '' R.marks = ∅ :=
    fun {R} hR => by rw [isEmpty_coe_sort.1 hR, image_empty]
  have hsupp : T.support = ∅ := by
    simp only [support, hpt hS, hpt hS', image_empty, union_empty, iUnion_eq_empty]
    exact fun hn => absurd hn h
  exact {
    image_eq := by rw [himg, hsupp, image_empty]
    exists_ribbon := fun e => by rcases e with e | e <;> exact e.elim0
    exists_strand := fun hn => absurd hn h
    exists_coupon := ⟨@Equiv.equivOfIsEmpty _ _ (Fin.isEmpty) hc, fun c => c.elim0,
      fun c => c.elim0⟩
    exists_endEquiv := ⟨@Equiv.equivOfIsEmpty _ _ (Fin.isEmpty) _, fun i => i.elim0⟩
    inter_boundary := by
      rw [himg, S.points_toOther, S'.points_toOther, hpt hS, hpt hS']
      simp
    endsAlongLines_in := fun i => i.elim0
    endsAlongLines_out := fun i => i.elim0 }

omit [r.AtLeastTwo] in
/-- The vector of a band is on the side of the framing. -/
theorem inCone_endSide (R : T.diagram.Realisation) {ρ : Fin T.diagram.graph.ribbons} {s : ℝ}
    (hs : T.diagram.graph.annular ρ = true ∨ s ∈ Icc (0 : ℝ) 1) :
    InCone (T.diagram.dirVel ρ s) (R.endSide ρ s) (T.diagram.framing ρ s) := by
  have key : ∀ u ∈ Icc (0 : ℝ) 1,
      InCone (T.diagram.dirVel ρ u) (R.endSide ρ u) (T.diagram.framing ρ u) := fun u hu =>
    (R.endSide_cone ρ hu).imp id fun e => ⟨1, one_pos, 0, by simp [e]⟩
  rcases hs with hr | hs
  · have hf : ∀ {β : Type} (f : ℝ → β), Function.Periodic f 1 → f (Int.fract s) = f s :=
      fun f hf => by rw [Int.fract]; simpa using (hf.int_mul ⌊s⌋).sub_eq (x := s)
    have := key (Int.fract s) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rwa [hf _ (T.diagram.periodic_dirVel hr), hf _ (T.diagram.annular_periodic ρ hr).2,
      R.endSide_annular ρ hr, hf _ (R.side_periodic ρ hr), ← R.endSide_annular ρ hr] at this
  · exact key s hs

/-- The numbering of the free bases. -/
def endIndex : {b // T.diagram.graph.IsFree b} ≃
    Fin (S.toOther.numPoints + S'.toOther.numPoints) :=
  T.endEquiv.trans ((Equiv.sumCongr S.markEquiv.symm S'.markEquiv.symm).trans finSumFinEquiv)

omit [r.AtLeastTwo] in
/-- The lines start at different points of the boundary, off the image of the embedding. -/
theorem markFlow_proj_zero (h : T.nhd.Nonempty) (m : S.marks ⊕ S'.marks) :
    (markFlow W m 0).proj ∉ T.otherChart h '' T.nhd ∧
      ∀ m', (markFlow W m 0).proj = (markFlow W m' 0).proj → m = m' := by
  refine ⟨?_, fun m' e => ?_⟩
  · rintro ⟨q, hq, e⟩
    have hb : (𝓡∂ (2 + 1)).IsBoundaryPoint (T.chart h q) := by
      refine isBoundaryPoint_end _ ?_
      rcases m with p | p
      · exact Or.inl ⟨p.1.pt, (W.toOtherDiffeomorph.injective e).symm⟩
      · exact Or.inr ⟨p.1.pt, (W.toOtherDiffeomorph.injective e).symm⟩
    exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (T.isInteriorPoint_chart h hq) hb
  · rcases m with p | p <;> rcases m' with p' | p' <;>
      simp only [markFlow, Sum.elim_inl, Sum.elim_inr, otherFlow_proj] at e <;>
      have e' := W.toOtherDiffeomorph.injective e
    · exact congrArg Sum.inl (Subtype.ext (S.injOn_pt p.2 p'.2
        (congrArg Prod.snd (W.isOpenEmbedding_inCollar.injective e') :)))
    · exact absurd ⟨_, e'.symm⟩ (disjoint_left.1 W.disjoint_range ⟨_, rfl⟩)
    · exact absurd ⟨_, e'⟩ (disjoint_left.1 W.disjoint_range ⟨_, rfl⟩)
    · exact congrArg Sum.inr (Subtype.ext (S'.injOn_pt p.2 p'.2
        (congrArg Prod.snd (W.isOpenEmbedding_outCollar.injective e') :)))

/-- At the start of a line the velocity is not along the face. -/
theorem smul_velocity_notMem_range {M N F : ClosedOrientedManifold 2} (W : BordismB M N)
    {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (x : F.carrier) {w : TangentSpace (𝓡 2) x} (hw : w ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    k • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
      mfderivWithin 𝓘(ℝ) (Canon.collarModel 2) (fun u => (W.otherFlow c x w u).proj) (Ici 0) 0
        (1 : ℝ)) ∉
      range (Canon.differential (𝓡 2) (Canon.collarModel 2)
        (fun y => W.toOtherDiffeomorph (c (halfLineMk 0, y))) x) := by
  rintro ⟨v, hv⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · exact hk ((smul_eq_zero.1 (hv.symm.trans (map_zero _))).resolve_right
      ((W.linearIndependent_otherFlow_zero hc x hw).ne_zero 0))
  · have hi := LinearIndependent.pair_iff.1 (W.linearIndependent_otherFlow_zero hc x hv0)
    rw [← W.otherFlow_snd_zero hc x v] at hv
    refine hk (hi k (-1) ?_).1
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
    exact hv.symm

/-- A graph with an embedding is read by its normal form ended on the lines. -/
theorem isOtherGraph_ended (h : T.nhd.Nonempty) (R : T.diagram.Realisation)
    (F : ∀ b, T.diagram.graph.IsFree b →
      T.diagram.EndFlow (Canon.collarModel 2) (T.otherChart h) T.nhd b)
    (hF : ∀ b hb, (F b hb).flow = markFlow W (T.endEquiv ⟨b, hb⟩))
    (hout : ∀ b hb, ((F b hb).flow 0).proj ∉ T.otherChart h '' T.nhd)
    (hinj : ∀ b hb b' hb', ((F b hb).flow 0).proj = ((F b' hb').flow 0).proj → b = b') :
    T.IsOtherGraph (R.ended (weightLabelling T.diagram.colouring) T.endIndex F
      (T.isEmbeddingOn_comp h) T.support_subset_nhd hout hinj) := by
  set G := R.ended (weightLabelling T.diagram.colouring) T.endIndex F
    (T.isEmbeddingOn_comp h) T.support_subset_nhd hout hinj with hG
  -- an arc at a free end
  have hend : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      ∃ hf : T.diagram.graph.IsFree ((edgeIndex T.diagram i).1,
          finTwoEquiv b == T.diagram.graph.dir (edgeIndex T.diagram i).1),
        T.endEquiv ⟨_, hf⟩ = Sum.map S.markEquiv S'.markEquiv (finSumFinEquiv.symm k) ∧
        G.edge i ((b : ℕ) : ℝ) = markFlow W (T.endEquiv ⟨_, hf⟩) 0 ∧
        (∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ), ∃ v ∈ Ici (0 : ℝ),
          G.edge i u = markFlow W (T.endEquiv ⟨_, hf⟩) v) ∧
        ∃ c ≠ (0 : ℝ), (G.velocity (Sum.inr i) ((b : ℕ) : ℝ) :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          c • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
            mfderivWithin 𝓘(ℝ) (Canon.collarModel 2)
              (fun u => (markFlow W (T.endEquiv ⟨_, hf⟩) u).proj) (Ici 0) 0 (1 : ℝ)) := by
    intro i b k hk
    have hbase := base_endedEndpoint (weightLabelling T.diagram.colouring) T.endIndex i b
    rw [show endedEndpoint (weightLabelling T.diagram.colouring) T.endIndex (i, b) = Sum.inr k
      from hk] at hbase
    have hf : T.diagram.graph.IsFree ((edgeIndex T.diagram i).1,
        finTwoEquiv b == T.diagram.graph.dir (edgeIndex T.diagram i).1) :=
      hbase ▸ (T.endIndex.symm k).2
    have hm : T.endEquiv ⟨_, hf⟩ = Sum.map S.markEquiv S'.markEquiv (finSumFinEquiv.symm k) := by
      rw [show (⟨_, hf⟩ : {b // T.diagram.graph.IsFree b}) = T.endIndex.symm k from
        Subtype.ext hbase.symm]
      exact (T.endEquiv.apply_symm_apply _).trans rfl
    obtain ⟨h1, h2, c, hc, h3⟩ :=
      (R.isEndedPath_endedEdge F (T.isEmbeddingOn_comp h) T.support_subset_nhd i).free b hf
    rw [hF _ hf] at h1 h2 h3
    exact ⟨hf, hm, h1, h2, c, hc, h3⟩
  have hflow : ∀ m : S.marks ⊕ S'.marks, (markFlow W m 0).proj =
      Sum.elim (fun p : S.marks => W.toOtherDiffeomorph (W.inEnd p.1.pt))
        (fun p : S'.marks => W.toOtherDiffeomorph (W.outEnd p.1.pt)) m := by
    rintro (p | p) <;> rfl
  have himage : G.image = W.toOtherDiffeomorph '' T.support := by
    refine (R.image_ended _ _ F (T.isEmbeddingOn_comp h) T.support_subset_nhd hout hinj).trans ?_
    rw [support, image_union, image_union, image_iUnion]
    have e1 : T.otherChart h '' (T.diagram.support ∩ openCube) =
        ⋃ hn, W.toOtherDiffeomorph '' (T.chart hn '' (T.diagram.support ∩ openCube)) := by
      ext x
      simp only [mem_iUnion, ← image_comp]
      exact ⟨fun hx => ⟨h, hx⟩, fun ⟨_, hx⟩ => hx⟩
    rw [← e1, union_assoc]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨b, hb⟩, rfl⟩
      simp only [hF b hb, hflow]
      rcases T.endEquiv ⟨b, hb⟩ with p | p
      · exact Or.inl ⟨_, ⟨_, ⟨_, p.2, rfl⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨_, ⟨_, p.2, rfl⟩, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩)
      · refine ⟨T.endEquiv.symm (Sum.inl ⟨p, hp⟩), ?_⟩
        simp [hF, hflow]
      · refine ⟨T.endEquiv.symm (Sum.inr ⟨p, hp⟩), ?_⟩
        simp [hF, hflow]
  have hin : ∀ x, W.toOther.inFace x = W.toOtherDiffeomorph (W.inEnd x) := fun x =>
    congrArg (fun t => W.toOtherDiffeomorph (W.inCollar (t, x))) BordismB.halfLineMk_zero.symm
  have hout' : ∀ x, W.toOther.outFace x = W.toOtherDiffeomorph (W.outEnd x) := fun x =>
    congrArg (fun t => W.toOtherDiffeomorph (W.outCollar (t, x))) BordismB.halfLineMk_zero.symm
  refine ⟨himage, fun e => ?_, fun hn ρ s hs hcube => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨σ, hσc, hσm, hσ⟩ := R.exists_ribbon_ended_of_not_free
      (weightLabelling T.diagram.colouring) T.endIndex F (T.isEmbeddingOn_comp h)
      T.support_subset_nhd hout hinj e
    refine ⟨h, _, σ, R.strandColour_ended _ _ F _ _ hout hinj e, hσc, hσm, fun t ht => ?_⟩
    obtain hfree | ⟨hi, hs, hcube, hband, hk⟩ := hσ t ht
    · exact Or.inl hfree
    refine Or.inr ⟨hi, hs, hcube, T.support_subset_nhd ⟨T.diagram.strand_mem_support_or _ hs,
      hcube⟩, congrArg Bundle.TotalSpace.proj hband, hk, _, T.inCone_endSide R hs, ?_⟩
    rw [hband]
    rfl
  · obtain ⟨e, he, t, ht, hc⟩ := R.exists_strand_ended (weightLabelling T.diagram.colouring)
      T.endIndex F (T.isEmbeddingOn_comp h) T.support_subset_nhd hout hinj ρ hs hcube
    exact ⟨e, he ▸ R.strandColour_ended _ _ F _ _ hout hinj e, t, ht, hc⟩
  · refine ⟨Equiv.refl _, fun c => rfl, fun c => ⟨R.g c, R.isSquareShear.contDiff c,
      R.isSquareShear.side c, R.isSquareShear.pos c, fun hn q hq => ?_⟩⟩
    exact R.endedCoupon_eq (T.isEmbeddingOn_comp h) T.support_subset_nhd c hq
  · refine ⟨finSumFinEquiv.symm, fun i b k hk => ?_⟩
    obtain ⟨hf, hm, h1, -, c, hc, h3⟩ := hend i b k hk
    have hmark := colour_endMark hf (T.isEndMark_endEquiv ⟨_, hf⟩)
    rw [hm] at hmark h1 h3
    have hdir : ∀ top, T.diagram.graph.upward ((edgeIndex T.diagram i).1,
        finTwoEquiv b == T.diagram.graph.dir (edgeIndex T.diagram i).1) top =
          (finTwoEquiv b == top) := fun top => by
      simp only [RibbonGraphB.upward]
      cases finTwoEquiv b <;> cases T.diagram.graph.dir (edgeIndex T.diagram i).1 <;> rfl
    have hb2 : b = 0 ∨ b = 1 := by omega
    rcases hj : finSumFinEquiv.symm k with j | j <;>
      rw [hj] at hmark h1 h3 <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, hdir] at hmark ⊢
    · obtain ⟨hcol, hpos⟩ := hmark
      change (S.mark j).positive = _ at hpos
      refine ⟨⟨congrArg Bridge.toOtherObj hcol, ?_, ?_, 1, one_pos, ?_⟩, ?_⟩
      · rw [h1]
        exact (hin _).symm
      · rw [h3, show W.toOther.inFace = fun y => W.toOtherDiffeomorph (W.inEnd y) from funext hin]
        exact smul_velocity_notMem_range W W.isLocalDiffeomorph_inCollar _
          (neg_ne_zero.2 (S.mark j).vec_ne_zero) hc
      · rw [one_smul, h1, show W.toOther.inFace = fun y => W.toOtherDiffeomorph (W.inEnd y) from
          funext hin]
        refine (W.otherFlow_snd_zero W.isLocalDiffeomorph_inCollar _ _).trans ?_
        congr 1
        show -(S.mark j).vec = (if (!(S.mark j).positive) = true then (1 : ℝ) else -1) •
          (if (S.mark j).positive then (S.mark j).vec else -(S.mark j).vec)
        cases (S.mark j).positive <;> simp
      · show decide (b = 1) = !(S.mark j).positive
        rcases hb2 with rfl | rfl <;> simp [hpos, finTwoEquiv]
    · obtain ⟨hcol, hpos⟩ := hmark
      change (S'.mark j).positive = _ at hpos
      refine ⟨⟨congrArg Bridge.toOtherObj hcol, ?_, ?_, 1, one_pos, ?_⟩, ?_⟩
      · rw [h1]
        exact (hout' _).symm
      · rw [h3, show W.toOther.outFace = fun y => W.toOtherDiffeomorph (W.outEnd y) from
          funext hout']
        exact smul_velocity_notMem_range W W.isLocalDiffeomorph_outCollar _
          (neg_ne_zero.2 (S'.mark j).vec_ne_zero) hc
      · rw [one_smul, h1, show W.toOther.outFace = fun y => W.toOtherDiffeomorph (W.outEnd y) from
          funext hout']
        refine (W.otherFlow_snd_zero W.isLocalDiffeomorph_outCollar _ _).trans ?_
        congr 1
        show -(S'.mark j).vec = (if (!(S'.mark j).positive) = true then (1 : ℝ) else -1) •
          (if (S'.mark j).positive then (S'.mark j).vec else -(S'.mark j).vec)
        cases (S'.mark j).positive <;> simp
      · show decide (b = 0) = !(S'.mark j).positive
        rcases hb2 with rfl | rfl <;> simp [hpos, finTwoEquiv]
  · rw [himage, S.points_toOther, S'.points_toOther,
      show W.toOther.inFace = fun y => W.toOtherDiffeomorph (W.inEnd y) from funext hin,
      show W.toOther.outFace = fun y => W.toOtherDiffeomorph (W.outEnd y) from funext hout']
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hb⟩
      rcases hz with (hz | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
      · exfalso
        obtain ⟨hn, q, hq, rfl⟩ := mem_iUnion.1 hz
        rw [W.toOther.boundary_eq] at hb
        have key : (𝓡∂ (2 + 1)).IsBoundaryPoint (T.chart hn q) := by
          refine isBoundaryPoint_end _ ?_
          rcases hb with ⟨⟨y, t⟩, ht, he⟩ | ⟨⟨y, t⟩, ht, he⟩ <;> obtain rfl := (show t = 0 from ht)
          · exact Or.inl ⟨y, W.toOtherDiffeomorph.injective ((hin y).symm.trans he)⟩
          · exact Or.inr ⟨y, W.toOtherDiffeomorph.injective ((hout' y).symm.trans he)⟩
        exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (T.isInteriorPoint_chart hn (T.support_subset_nhd hq)) key
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
    · rw [W.toOther.boundary_eq]
      rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨mem_image_of_mem _ (Or.inl (Or.inr ⟨y, hy, rfl⟩)),
          Or.inl ⟨(y, 0), rfl, hin y⟩⟩
      · exact ⟨mem_image_of_mem _ (Or.inr ⟨y, hy, rfl⟩), Or.inr ⟨(y, 0), rfl, hout' y⟩⟩
  · intro i b k hk j hj
    obtain ⟨hf, -, h1, h2, -⟩ := hend i b k hk
    rw [h1] at hj
    change _ = W.toOtherDiffeomorph (W.inCollar (0, (S.mark j).pt)) at hj
    rw [← BordismB.halfLineMk_zero] at hj
    have hm := (T.markFlow_proj_zero h _).2 (Sum.inl (S.markEquiv j)) hj
    rw [hm] at h2
    filter_upwards [h2] with u hu'
    obtain ⟨v, -, hu⟩ := hu'
    refine ⟨halfLineMk v, hu.trans ?_⟩
    refine (W.otherFlow_eq W.isLocalDiffeomorph_inCollar _ _ v).trans ?_
    congr 3
    show -(S.mark j).vec = (if (!(S.mark j).positive) = true then (1 : ℝ) else -1) •
      (if (S.mark j).positive then (S.mark j).vec else -(S.mark j).vec)
    cases (S.mark j).positive <;> simp
  · intro i b k hk j hj
    obtain ⟨hf, -, h1, h2, -⟩ := hend i b k hk
    rw [h1] at hj
    change _ = W.toOtherDiffeomorph (W.outCollar (0, (S'.mark j).pt)) at hj
    rw [← BordismB.halfLineMk_zero] at hj
    have hm := (T.markFlow_proj_zero h _).2 (Sum.inr (S'.markEquiv j)) hj
    rw [hm] at h2
    filter_upwards [h2] with u hu'
    obtain ⟨v, -, hu⟩ := hu'
    refine ⟨halfLineMk v, hu.trans ?_⟩
    refine (W.otherFlow_eq W.isLocalDiffeomorph_outCollar _ _ v).trans ?_
    congr 3
    show -(S'.mark j).vec = (if (!(S'.mark j).positive) = true then (1 : ℝ) else -1) •
      (if (S'.mark j).positive then (S'.mark j).vec else -(S'.mark j).vec)
    cases (S'.mark j).positive <;> simp

/-- **Every graph is read by an embedded ribbon graph of the other part of the library.** -/
theorem exists_isOtherGraph : ∃ G, T.IsOtherGraph G := by
  by_cases h : T.nhd.Nonempty
  · obtain ⟨R⟩ := T.diagram.exists_realisation
    choose F hF using T.exists_endFlow h
    exact ⟨_, T.isOtherGraph_ended h R F hF
      (fun b hb => by rw [hF b hb]; exact (T.markFlow_proj_zero h _).1)
      fun b hb b' hb' e => by
        rw [hF b hb, hF b' hb'] at e
        exact congrArg Subtype.val (T.endEquiv.injective ((T.markFlow_proj_zero h _).2 _ e))⟩
  · exact ⟨_, T.isOtherGraph_empty h⟩

/-- An embedded ribbon graph of the other part of the library that reads the graph. -/
def toOther : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    W.toOther.carrier :=
  T.exists_isOtherGraph.choose

/-- The embedded graph reads the graph. -/
theorem isOtherGraph_toOther : T.IsOtherGraph T.toOther :=
  T.exists_isOtherGraph.choose_spec

/-- The points of the graph. -/
theorem image_toOther : T.toOther.image = W.toOtherDiffeomorph '' T.support :=
  T.isOtherGraph_toOther.image_eq

end CobordismGraph

end CGP

end
