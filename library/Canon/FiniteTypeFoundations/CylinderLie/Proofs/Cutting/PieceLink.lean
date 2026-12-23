/-
The pieces of a clasper cut at all edges between nodes, with the map unchanged outside a compact
set.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.EqOff
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Split
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitModel.Gluing

/-!
# All edges between nodes cut, with the map unchanged outside a compact set

All edges between two nodes are cut at once: the surgeries in these edges have supports which are
disjoint and compact.  So a gluing of surgery on a clasper gives one on the links of the pieces at
its nodes which agrees with it outside a compact set.

## Main definitions and results

* `FiniteTypeFoundations.Cutting.IsEdgeSplit`: maps that cut an edge so that surgery on the two new
  components gives the edge back.
* `FiniteTypeFoundations.Cutting.exists_isEdgeSplit`
* `FiniteTypeFoundations.Cutting.exists_pieceLink_gluing`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Canon Canon.Clasper Canon.GraphClasper
open Canon.UnknotTube (V)

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N} {ψ : M → N}

/-- The maps `K` cut an edge into two short edges with new ends so that surgery on the two new
components, with tubes `τ`, gives the edge back by a map `φ`: it is the identity off the compact
set `B` in the middle of the edge, and it carries the two moved halves to the old ones and keeps
their planes. -/
structure IsEdgeSplit (K : Bool → V → V) (τ σ : Bool → Circle × ℂ → V) (φ : V → V) (B : Set V) :
    Prop where
  isEdgeCut : IsEdgeCut K
  gluing : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ
  isCompact : IsCompact B
  subset_edgeRegion : B ⊆ edgeRegion
  disjoint_joint : ∀ b, Disjoint B (edgeTurn b '' joint)
  eq_self : ∀ p ∉ B, φ p = p
  range_subset : ∀ b, range (τ b) ⊆ B
  core_plane : ∀ b,
    coreCircle (τ b) = K b '' (leafPlace b '' hairpin ∪ edgeTurn (!b) '' hairpin) ∧
      ∀ z (t : ℝ), τ b (z, (t : ℂ)) ∈
        K b '' (leafPlace b '' framingPlane ∪ edgeTurn (!b) '' framingPlane)
  moved : ∀ b, φ '' (K b '' (edgeTurn b '' hairpin)) = edgeTurn b '' hairpin ∧
    ∃ W, IsOpen W ∧ hairpin ⊆ W ∧
      ∀ p ∈ W ∩ framingPlane, φ (K b (edgeTurn b p)) ∈ edgeTurn b '' framingPlane

/-- An edge can be cut so that surgery on the two new components gives it back. -/
theorem exists_isEdgeSplit : ∃ K τ σ φ B, IsEdgeSplit K τ σ φ B := by
  obtain ⟨K, τ, σ, φ, B, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := exists_edgeSplit
  exact ⟨K, τ, σ, φ, B, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

/-- **A gluing of surgery on an allowable clasper gives one on the links of the pieces at its
nodes**, with the same map outside a compact set. -/
theorem exists_pieceLink_gluing {K : Bool → V → V} {τm σm : Bool → Circle × ℂ → V} {φ : V → V}
    {B : Set V} (hsplit : IsEdgeSplit K τm σm φ B) {G : Canon.GraphClasper o} (ha : G.IsAllowable)
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M} {σ : Fin G.numEdges × Bool → Circle × ℂ → N}
    (hτ : G.IsSurgeryLink τ) (g₀ : IsFramedSurgeryGluing o o' τ σ ψ) :
    ∃ (R : ({v // G.kind v = .node} × Fin 3) × Bool → Circle × ℂ → M)
      (σ' : ({v // G.kind v = .node} × Fin 3) × Bool → Circle × ℂ → N) (ψ' : M → N),
      (∀ v, (G.splitPiece hsplit.isEdgeCut v.2 _ (ha.isPieceKind_leaf v.2)).IsSurgeryLink
        fun x => R ((v, x.1), x.2)) ∧
      IsFramedSurgeryGluing o o' R σ' ψ' ∧ ψ' =ᶠ[cocompact M] ψ := by
  classical
  obtain ⟨hK, hφ, hB, hBE, hBJ, hout, hτB, hτm, hlong⟩ := hsplit
  set P : {v // G.kind v = .node} → Canon.GraphClasper o :=
    fun v => G.splitPiece hK v.2 _ (ha.isPieceKind_leaf v.2)
  choose ρ hρ using fun v => (P v).exists_isSurgeryLink
  let ρ' : ({v // G.kind v = .node} × Fin 3) × Bool → Circle × ℂ → M :=
    fun x => ρ x.1.1 (x.1.2, x.2)
  have hρd : Pairwise fun x y => Disjoint (range (ρ' x)) (range (ρ' y)) := by
    rintro ⟨⟨v, j⟩, c⟩ ⟨⟨w, l⟩, d⟩ hne
    rcases eq_or_ne v w with rfl | hvw
    · exact (hρ v).1.disjoint fun e => hne (by cases e; rfl)
    · exact (disjoint_splitPiece hK v.2 _ w.2 (Subtype.coe_ne_coe.2 hvw) _
        fun _ _ _ => ⟨rfl, rfl⟩).mono (((hρ v).2 _).1.trans interior_subset)
          (((hρ w).2 _).1.trans interior_subset)
  -- the surgeries in the edges between nodes, on thin tubes
  let CutEdges := {e : Fin G.numEdges // ∀ b, G.kind (G.attach (e, b)).1 = .node}
  let Short := {p : {v // G.kind v = .node} × Fin 3 // G.IsCutEnd (G.nodeEnd p.1.2 p.2)}
  let E : Short → CutEdges × Bool := fun s =>
    (⟨(G.nodeEnd s.1.1.2 s.1.2).1, fun _ => s.2.node_of_fst_eq rfl⟩, (G.nodeEnd s.1.1.2 s.1.2).2)
  have hE : Bijective E := by
    refine ⟨fun s s' e => ?_, fun ⟨⟨e, he⟩, b⟩ => ?_⟩
    · have h1 : (G.nodeEnd s.1.1.2 s.1.2).1 = (G.nodeEnd s'.1.1.2 s'.1.2).1 :=
        congrArg (fun x : CutEdges × Bool => x.1.1) e
      exact Subtype.ext (Prod.ext_iff.2 (nodeEnd_injective₂
        (Prod.ext h1 (congrArg (fun x : CutEdges × Bool => x.2) e))))
    · obtain ⟨j, hj⟩ := exists_nodeEnd (he b)
      exact ⟨⟨(⟨_, he b⟩, j), show G.IsCutEnd (G.nodeEnd (he b) j) by rw [hj]; exact he _⟩,
        Prod.ext (Subtype.ext (congrArg Prod.fst hj :)) (congrArg Prod.snd hj :)⟩
  obtain ⟨σ₀, χ, hχ, hχg, hχout⟩ := IsPositiveEmbeddingOn.exists_gluing_family (o := o)
    (g := fun e : CutEdges => G.edgeChart e.1) (fun e => G.edgeChart_isPositiveEmbeddingOn e.1)
    (fun e f hef => (G.edges_disjoint (Subtype.coe_ne_coe.2 hef)).mono (image_mono hBE)
      (image_mono hBE)) hφ hB hτB hout
  have hχid : χ =ᶠ[cocompact M] id :=
    eventuallyEq_of_mem (isCompact_iUnion fun e : CutEdges => hB.image (continuousOn_univ.1
      (G.edgeChart_isPositiveEmbeddingOn e.1).2.1.continuousOn)).compl_mem_cocompact
      fun x hx => hχout x fun e hm => hx (mem_iUnion.2 ⟨e, hm⟩)
  have hfixC : ∀ u, EqOn χ id (G.constituentChart u '' (G.kind u).region) := fun u y hy =>
    hχout y fun e ⟨r, hr, hry⟩ => by
      subst hry
      obtain ⟨-, b, -, hb, -⟩ := exists_joint_of_mem hy (hBE hr)
      exact disjoint_left.1 (hBJ b) hr hb
  have hfixE : ∀ f, (∃ b, G.kind (G.attach (f, b)).1 ≠ .node) →
      EqOn χ id (G.edgeChart f '' edgeRegion) := fun f ⟨b, hb⟩ y hy => hχout y fun e hm =>
    disjoint_left.1 (G.edges_disjoint (i := f) fun h => hb (h ▸ e.2 b)) hy (image_mono hBE hm)
  let short : Short → ({v // G.kind v = .node} × Fin 3) × Bool :=
    fun s => (s.1, !(G.nodeEnd s.1.1.2 s.1.2).2)
  have himage : ∀ (s : Short) (S : Set V), (P s.1.1).halfEdgeImage (s.1.2, (short s).2) S =
      G.edgeChart (E s).1.1 '' (K (E s).2 ''
        (leafPlace (E s).2 '' S ∪ edgeTurn (!(E s).2) '' S)) := fun s S => by
    refine (halfEdgeImage_splitPiece hK s.1.1.2 (ha.isPieceKind_leaf _) s.1.2 S).2.trans ?_
    simp only [pieceLeaf, pieceEdge, s.2, if_true, image_union, image_image, comp_apply]
    rfl
  have hcoreS : ∀ s, coreCircle (G.edgeChart (E s).1.1 ∘ τm (E s).2) = coreCircle (ρ' (short s)) :=
    fun s => by
      rw [show coreCircle (G.edgeChart (E s).1.1 ∘ τm (E s).2) = G.edgeChart (E s).1.1 ''
          coreCircle (τm (E s).2) from range_comp _ fun z : Circle => τm (E s).2 (z, 0),
        (hτm _).1, ((hρ s.1.1).2 (s.1.2, (short s).2)).2.1, himage]
  obtain ⟨τs, σs, h₁, hτs, hτsc, hline⟩ := (hχ.reindex (Equiv.ofBijective E hE)).exists_thin
    (W := fun s => range (ρ' (short s)))
    (fun s => ((hρ s.1.1).1.tube (s.1.2, (short s).2)).isOpenEmbedding.isOpen_range)
    fun s => (hcoreS s).subset.trans (coreCircle_subset_range _)
  obtain ⟨pos, hne, hF, hpos, hlongpos⟩ := ha.exists_numbering
  let F : Short ⊕ (Fin G.numEdges × Bool) ≃ ({v // G.kind v = .node} × Fin 3) × Bool :=
    Equiv.ofBijective (Sum.elim short pos) hF
  let R := Sum.elim τs (fun i => ρ' (pos i)) ∘ F.symm
  -- tubes of the links of the pieces
  have hR : ∀ y, range (Sum.elim τs (fun i => ρ' (pos i)) y) ⊆ range (ρ' (F y)) ∧
      coreCircle (Sum.elim τs (fun i => ρ' (pos i)) y) = coreCircle (ρ' (F y)) := by
    rintro (s | i)
    exacts [⟨(hτs s).trans inter_subset_left, (hτsc s).trans (hcoreS s)⟩, ⟨subset_rfl, rfl⟩]
  have hl : IsFramedLinkTubes o (Sum.elim τs fun i => ρ' (pos i)) :=
    ⟨Sum.rec h₁.link.tube fun i => (hρ _).1.tube _,
      fun y y' hy => (hρd (F.injective.ne hy)).mono (hR y).1 (hR y').1,
      have := h₁.link.finite; inferInstance⟩
  have hlinkR : IsFramedLinkTubes o R :=
    ⟨fun x => hl.tube _, fun x y hxy => hl.disjoint (F.symm.injective.ne hxy), inferInstance⟩
  have hlinks : ∀ v, (P v).IsSurgeryLink fun x => R ((v, x.1), x.2) := fun v => by
    refine ⟨⟨fun x => hlinkR.tube _, fun x y hxy => hlinkR.disjoint fun e =>
      hxy (Prod.ext (congrArg (fun z => z.1.2) e :) (congrArg Prod.snd e :)),
      inferInstanceAs (Finite (Fin 3 × Bool))⟩, fun x => ?_⟩
    suffices h : ∀ y, range (Sum.elim τs (fun i => ρ' (pos i)) y) ⊆
          interior (P (F y).1.1).region ∧
        coreCircle (Sum.elim τs (fun i => ρ' (pos i)) y) =
          (P (F y).1.1).halfEdgeImage ((F y).1.2, (F y).2) hairpin ∧
        ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim τs (fun i => ρ' (pos i)) y (z, (t : ℂ)) ∈
          (P (F y).1.1).halfEdgeImage ((F y).1.2, (F y).2) framingPlane by
      obtain ⟨y, hy⟩ := F.surjective ((v, x.1), x.2)
      have hy' := h y
      rw [hy] at hy'
      simp only [R, comp_apply, ← hy, F.symm_apply_apply]
      exact hy'
    intro y
    refine ⟨(hR y).1.trans ((hρ _).2 _).1, (hR y).2.trans ((hρ _).2 _).2.1, ?_⟩
    rcases y with s | i
    · intro z t _
      obtain ⟨t', ht'⟩ := hline s z t
      show τs s (z, (t : ℂ)) ∈ (P s.1.1).halfEdgeImage (s.1.2, (short s).2) framingPlane
      rw [ht', himage]
      exact mem_image_of_mem _ ((hτm _).2 z t')
    · exact ((hρ _).2 _).2.2
  -- the long components are carried onto those of the clasper
  have hoff : ∀ i, range (ρ' (pos i)) ⊆ (⋃ s, coreCircle (τs s))ᶜ := fun i y hy hm => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hρd (hne s i)) ((hτs s) (coreCircle_subset_range _ hs)).1 hy
  have hmodel : ∀ i (e : CutEdges), ∀ q ∈ edgeRegion, G.edgeChart e.1 q ∈ range (ρ' (pos i)) →
      χ (G.edgeChart e.1 q) = G.edgeChart e.1 (φ q) := fun i e q hq hy => by
    refine hχg e q (fun b ⟨z, hz⟩ => hoff i hy (mem_iUnion.2 ?_)) fun f hf hm =>
      disjoint_left.1 (G.edges_disjoint (Subtype.coe_ne_coe.2 hf)) (image_mono hBE hm)
        (mem_image_of_mem _ hq)
    obtain ⟨s, hs⟩ := hE.2 (e, b)
    refine ⟨s, hτsc s ▸ ?_⟩
    show _ ∈ coreCircle (G.edgeChart (E s).1.1 ∘ τm (E s).2)
    rw [hs, ← hz]
    exact ⟨z, rfl⟩
  have hcarried : ∀ i, coreCircle (χ ∘ ρ' (pos i)) = G.halfEdgeImage i hairpin ∧
      ∀ z, ∀ᶠ t : ℝ in 𝓝 0, χ (ρ' (pos i) (z, (t : ℂ))) ∈ G.halfEdgeImage i framingPlane := by
    intro i
    have h1 := hpos i
    have h2 := hlongpos i
    have h3 := hmodel i
    revert h1 h2 h3
    generalize pos i = x
    obtain ⟨⟨v, j⟩, c⟩ := x
    intro h1 h2 h3
    obtain rfl := h1
    by_cases hcut : G.IsCutEnd (G.nodeEnd v.2 j)
    · obtain rfl : c = (G.nodeEnd v.2 j).2 := h2.resolve_right (not_not_intro hcut)
      exact piece_component_of_cut hK j hcut hfixC (fun b => (hlong b).1) (fun b => (hlong b).2)
        ((hρ v).1.tube _).isOpenEmbedding.continuous ((hρ v).2 _).2.1 ((hρ v).2 _).2.2
        (h3 ⟨_, fun _ => hcut.node_of_fst_eq rfl⟩)
    have hkeep := fun {S} hS => piece_component_of_not_cut hK ha (hk := ha.isPieceKind_leaf v.2)
      j c hcut hfixC hfixE (S := S) hS
    refine ⟨?_, fun z => ?_⟩
    · rw [show coreCircle (χ ∘ ρ' ((v, j), c)) = χ '' coreCircle (ρ' ((v, j), c)) from
        range_comp χ fun z : Circle => ρ' ((v, j), c) (z, 0)]
      refine (congrArg (χ '' ·)
        (((hρ v).2 (j, c)).2.1.trans (hkeep hairpin_subset_leafRegion).1)).trans ?_
      rw [(hkeep hairpin_subset_leafRegion).2.image_eq, image_id]
    · filter_upwards [eventually_plane (hρ v) (j, c) z] with t ht
      obtain ⟨hp, hpfix⟩ := hkeep framingPlane_subset_leafRegion
      exact (hpfix (hp.subset ht)).symm ▸ hp.subset ht
  obtain ⟨σ', ψ', g', hψ'⟩ := exists_combine_eventuallyEq hτ g₀ h₁ hχid hl
    (fun i => (hcarried i).1) fun i => (hcarried i).2
  exact ⟨R, _, ψ', hlinks, g'.reindex F.symm, hψ'⟩

end FiniteTypeFoundations.Cutting

end
