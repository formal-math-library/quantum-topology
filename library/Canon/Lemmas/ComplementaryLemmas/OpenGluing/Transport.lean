/-
Isomorphic surfaces have matching first stages.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.CappedDisc
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Matching

/-!
# Gluing isomorphic surfaces

If `S` is isomorphic to `S'` and `T` to `T'`, then the first stages in the gluing of `S` and `T` and
of `S'` and `T'` match.

## Main results

* `exists_pieceMap_of_iso`: an isomorphism of surfaces in terms of boundary circles and pieces.
* `nonempty_matching_nodal`: isomorphic surfaces have matching first stages.
-/

open Filter Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)

section Pieces

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {m n : ℕ} {c : BoundaryCoordinates X m} {c' : BoundaryCoordinates Y n}
  {Φ : X → Y}

/-- A boundary circle belongs to the piece of another one if both holes are in one component. -/
theorem boundaryParam_mem_piece_iff {i k : Fin m} {ζ : Circle} :
    c.boundaryParam k ζ ∈ piece c i ↔ c.point k ∈ connectedComponent (c.point i) := by
  have h : connectedComponent (c.point k) = connectedComponent (c.boundaryParam k ζ) :=
    connectedComponent_eq (disc_subset_connectedComponent c k (boundaryParam_mem_disc c k ζ))
  constructor
  · intro h1
    rw [connectedComponent_eq h1.1, ← h]
    exact mem_connectedComponent
  · intro h1
    refine ⟨?_, boundaryParam_mem_surface c k ζ⟩
    rw [connectedComponent_eq h1, h]
    exact mem_connectedComponent

/-- Holes in one component go to holes in one component. -/
theorem mem_component {Ψ : Y → X} {h : Prop} {i : Fin m} {σ : Fin m → Fin n}
    {ψ : Fin m → Circle ≃ₜ Circle}
    (f : PieceMap h (piece c i) (piece c' (σ i)) Φ Ψ)
    (hb : ∀ i ζ, Φ (c.boundaryParam i ζ) = c'.boundaryParam (σ i) (ψ i ζ)) {j : Fin m}
    (hj : c.point j ∈ connectedComponent (c.point i)) :
    c'.point (σ j) ∈ connectedComponent (c'.point (σ i)) := by
  rw [← boundaryParam_mem_piece_iff (ζ := ψ j 1), ← hb j 1]
  exact f.bijOn.mapsTo (boundaryParam_mem_piece_iff.2 hj)

variable [T2Space X]

/-- A map of surfaces with holes maps the piece of a boundary circle to that of its image. -/
theorem mapsTo_piece (hm : MapsTo Φ c.surface c'.surface) (hc : ContinuousOn Φ c.surface)
    {i : Fin m} {j : Fin n} {ζ η : Circle} (h : Φ (c.boundaryParam i ζ) = c'.boundaryParam j η) :
    MapsTo Φ (piece c i) (piece c' j) := by
  have hζ : c.boundaryParam i ζ ∈ piece c i := boundaryParam_mem_piece_iff.2 mem_connectedComponent
  have h1 := ((isPreconnected_inter_surface c (c.point i)).image Φ
    (hc.mono inter_subset_right)).subset_connectedComponent (mem_image_of_mem Φ hζ)
  have h2 : connectedComponent (c'.boundaryParam j η) = connectedComponent (c'.point j) :=
    (connectedComponent_eq (disc_subset_connectedComponent c' j
      (boundaryParam_mem_disc c' j η))).symm
  rw [h, h2] at h1
  exact fun x hx => ⟨h1 (mem_image_of_mem Φ hx), hm hx.2⟩

variable [T2Space Y] {Ψ : Y → X} {h : Prop}

/-- An isomorphism of surfaces with holes is one of their pieces. -/
theorem PieceMap.piece (f : PieceMap h c.surface c'.surface Φ Ψ) {i : Fin m} {j : Fin n}
    {ζ η : Circle} (hb : Φ (c.boundaryParam i ζ) = c'.boundaryParam j η) :
    PieceMap h (piece c i) (piece c' j) Φ Ψ := by
  have h1 := mapsTo_piece f.bijOn.mapsTo f.continuousOn hb
  have h2 := mapsTo_piece f.bijOn_symm.mapsTo f.continuousOn_symm (i := j) (j := i) (ζ := η)
    (η := ζ) (hb ▸ f.invOn.1 (boundaryParam_mem_surface c i ζ))
  have hinv : InvOn Ψ Φ (GluingStage.piece c i) (GluingStage.piece c' j) :=
    f.invOn.mono inter_subset_right inter_subset_right
  exact ⟨hinv.bijOn h1 h2, hinv, f.continuousOn.mono inter_subset_right,
    f.continuousOn_symm.mono inter_subset_right,
    fun hh => (f.mdifferentiableOn hh).mono (interior_mono inter_subset_right)⟩

end Pieces

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ}

/-- An exceptional annulus is recognised from its component. -/
theorem isExceptionalAnnulus_of_mem {S : BorderedNodalSurface α β} {i j : Fin S.holes}
    (h : S.IsExceptionalAnnulus i)
    (hj : connectedComponent (S.coords.point j) = connectedComponent (S.coords.point i)) :
    S.IsExceptionalAnnulus j := by
  rw [BorderedNodalSurface.IsExceptionalAnnulus, hj]
  exact h

attribute [local instance] BorderedNodalSurface.compactSpace in
/-- An isomorphism of surfaces is one of their pieces, which matches everything on the boundary. -/
theorem exists_pieceMap_of_iso {S S' : BorderedNodalSurface α β} (h : S.Iso S') :
    ∃ (Φ : S.carrier → S'.carrier) (Ψ : S'.carrier → S.carrier) (σ : Fin S.holes ≃ Fin S'.holes)
      (ψ : Fin S.holes → Circle ≃ₜ Circle),
      (∀ i, PieceMap (¬ S.IsExceptionalAnnulus i) (piece S.coords i) (piece S'.coords (σ i)) Φ Ψ) ∧
      (∀ i ζ, Φ (S.coords.boundaryParam i ζ) = S'.coords.boundaryParam (σ i) (ψ i ζ)) ∧
      (∀ i, BoundsDisc S'.coords (σ i) ↔ BoundsDisc S.coords i) ∧
      range (fun k => s((S'.node k).1, (S'.node k).2)) =
        Sym2.map (fun p => (σ p.1, ψ p.1 p.2)) '' range (fun k => s((S.node k).1, (S.node k).2)) ∧
      (∀ c, S'.closedOut c = σ (S.closedOut c) ∧
        S'.closedMark c = ψ (S.closedOut c) (S.closedMark c)) ∧
      (∀ o, S'.openIn o = (σ (S.openIn o).1, ψ (S.openIn o).1 (S.openIn o).2)) ∧
      (∀ o, S'.openOut o = (σ (S.openOut o).1, ψ (S.openOut o).1 (S.openOut o).2)) ∧
      ∀ i ∉ range S.closedOut, {ζ | S'.label (σ i, ψ i ζ) ≠ S.label (i, ζ)}.Finite := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, hb, hi, hc, hc', hd, hbd, hnode, hclosed, hin, hout, hl⟩ := h
  have hm : PieceMap False S.coords.surface S'.coords.surface Φ Ψ := ⟨hb, hi, hc, hc', False.elim⟩
  have hp := fun i => hm.piece (hbd i 1)
  refine ⟨Φ, Ψ, σ, ψ, fun i => { hp i with mdifferentiableOn := fun hn => hd.mono ?_ }, hbd,
    fun i => ?_, ?_, hclosed, hin, hout, fun i hi => ?_⟩
  · refine fun x hx => ⟨interior_mono inter_subset_right hx, fun h1 => hn ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h1
    exact isExceptionalAnnulus_of_mem hj
      ((connectedComponent_eq (interior_subset hx).1).trans (connectedComponent_eq hxj).symm)
  · have hiff : ∀ j, S'.coords.point (σ j) ∈ connectedComponent (S'.coords.point (σ i)) ↔
        S.coords.point j ∈ connectedComponent (S.coords.point i) := fun j => by
      rw [← boundaryParam_mem_piece_iff (ζ := ψ j 1), ← boundaryParam_mem_piece_iff (ζ := 1),
        ← hbd j 1]
      refine ⟨fun h1 => ?_, fun h1 => (hp i).bijOn.mapsTo h1⟩
      have := (hp i).bijOn_symm.mapsTo h1
      rwa [hi.1 (boundaryParam_mem_surface _ _ _)] at this
    constructor
    · refine fun h1 => boundsDisc_of_homeo h1 (fun j hj => σ.injective (h1.2 _ ((hiff j).2 hj)))
        (hp i).bijOn_symm (hp i).invOn.symm (hp i).continuousOn_symm (hp i).continuousOn
        (ψ := (ψ i).symm) fun ζ => ?_
      have := hbd i ((ψ i).symm ζ)
      rw [Homeomorph.apply_symm_apply] at this
      rw [← this, hi.1 (boundaryParam_mem_surface _ _ _)]
    · refine fun h1 => boundsDisc_of_homeo h1 (fun j hj => ?_) (hp i).bijOn (hp i).invOn
        (hp i).continuousOn (hp i).continuousOn_symm (hbd i)
      obtain ⟨j, rfl⟩ := σ.surjective j
      exact congrArg σ (h1.2 j ((hiff j).1 hj))
  · ext z
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨k, rfl⟩ := τ.surjective k
      refine ⟨_, ⟨k, rfl⟩, ?_⟩
      rcases hnode k with h1 | h1
      · beta_reduce
        rw [h1]
        rfl
      · beta_reduce
        rw [h1, Sym2.eq_swap]
        rfl
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨τ k, ?_⟩
      rcases hnode k with h1 | h1
      · beta_reduce
        rw [h1]
        rfl
      · beta_reduce
        rw [h1, Sym2.eq_swap]
        rfl
  · have hfin : {ζ | (i, ζ) ∈ range (specialPoints S.openIn S.openOut S.node)}.Finite :=
      (finite_range _).preimage (Prod.mk_right_injective i).injOn
    exact hfin.subset fun ζ hζ => by_contra fun h1 => hζ (hl (i, ζ) hi h1)

variable {S S' : BorderedNodalSurface α β} {T T' : BorderedNodalSurface β γ}

theorem part_inl (i : Fin S.holes) : part S T (.inl i) = .inl '' piece S.coords i := by
  rw [part, piece, image_inter Sum.inl_injective,
    StableMappingClass.Moduli.image_connectedComponent_eq .inl isClosed_range_inl]
  ext x
  refine and_congr_right fun hx => or_iff_left ?_
  rintro ⟨y, -, rfl⟩
  exact inr_notMem_connectedComponent_inl _ _ hx

theorem part_inr (i : Fin T.holes) : part S T (.inr i) = .inr '' piece T.coords i := by
  rw [part, piece, image_inter Sum.inr_injective,
    StableMappingClass.Moduli.image_connectedComponent_eq .inr isClosed_range_inr]
  ext x
  refine and_congr_right fun hx => or_iff_right ?_
  rintro ⟨y, -, rfl⟩
  exact inl_notMem_connectedComponent_inr _ _ hx

theorem mdifferentiable_inl {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 X] :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : X → X ⊕ Y) :=
  (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero

theorem mdifferentiable_inr {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : Y → X ⊕ Y) :=
  (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero

theorem node_nodal : (nodal S T).node =
    Sym2.map (Prod.map .inl id) '' range (fun k => s((S.node k).1, (S.node k).2)) ∪
      Sym2.map (Prod.map .inr id) '' range (fun k => s((T.node k).1, (T.node k).2)) ∪
      range fun o => s(Prod.map .inl id (S.openOut o), Prod.map .inr id (T.openIn o)) := by
  rw [← range_comp, ← range_comp]
  rfl

/-- **Isomorphic surfaces have matching first stages.** -/
theorem nonempty_matching_nodal (hS : S.Iso S') (hT : T.Iso T') :
    Nonempty (Matching (nodal S T) (nodal S' T')) := by
  obtain ⟨Φ₁, Ψ₁, σ₁, ψ₁, hm₁, hb₁, hd₁, hn₁, -, hin₁, hout₁, hl₁⟩ := exists_pieceMap_of_iso hS
  obtain ⟨Φ₂, Ψ₂, σ₂, ψ₂, hm₂, hb₂, hd₂, hn₂, hc₂, hin₂, hout₂, hl₂⟩ := exists_pieceMap_of_iso hT
  refine ⟨{
    σ := Sum.map σ₁ σ₂
    ψ := Sum.elim ψ₁ ψ₂
    bijOn := ?_
    isDisc_iff := ?_
    exists_map := ?_
    openIn := ?_
    openOut := ?_
    node := ?_
    closed := ?_
    label := ?_ }⟩
  · rw [show (nodal S T).contractedᶜ = univ from compl_empty,
      show (nodal S' T').contractedᶜ = univ from compl_empty, bijOn_univ]
    exact (Equiv.sumCongr σ₁ σ₂).bijective
  · rintro (i | i) -
    · exact (isDisc_inl_iff _).trans ((hd₁ i).trans (isDisc_inl_iff i).symm)
    · exact (isDisc_inr_iff _).trans ((hd₂ i).trans (isDisc_inr_iff i).symm)
  · rintro (i | i) -
    · obtain ⟨Φ, Ψ, hm, hΦ⟩ := (hm₁ i).exists_image (X' := S.carrier ⊕ T.carrier)
        (Y' := S'.carrier ⊕ T'.carrier) mdifferentiable_inl .inl mdifferentiable_inl .inl
        (S.coords.point i)
      refine ⟨Φ, Ψ, part_inl (S := S) (T := T) i ▸ part_inl (S := S') (T := T') (σ₁ i) ▸ hm, ?_⟩
      rintro (j | j) hj
      · have hj' := (apply_mem_connectedComponent .inl isClosed_range_inl _ _).1 hj
        exact ⟨(apply_mem_connectedComponent .inl isClosed_range_inl _ _).2
          (mem_component (hm₁ i) hb₁ hj'),
          fun ζ => (hΦ _).trans (congrArg Sum.inl (hb₁ j ζ))⟩
      · exact absurd hj (inr_notMem_connectedComponent_inl _ _)
    · obtain ⟨Φ, Ψ, hm, hΦ⟩ := (hm₂ i).exists_image (X' := S.carrier ⊕ T.carrier)
        (Y' := S'.carrier ⊕ T'.carrier) mdifferentiable_inr .inr mdifferentiable_inr .inr
        (T.coords.point i)
      refine ⟨Φ, Ψ, part_inr (S := S) (T := T) i ▸ part_inr (S := S') (T := T') (σ₂ i) ▸ hm, ?_⟩
      rintro (j | j) hj
      · exact absurd hj (inl_notMem_connectedComponent_inr _ _)
      · have hj' := (apply_mem_connectedComponent .inr isClosed_range_inr _ _).1 hj
        exact ⟨(apply_mem_connectedComponent .inr isClosed_range_inr _ _).2
          (mem_component (hm₂ i) hb₂ hj'),
          fun ζ => (hΦ _).trans (congrArg Sum.inr (hb₂ j ζ))⟩
  · exact fun o => congrArg (Prod.map (Sum.inl : _ → _ ⊕ Fin T'.holes) id) (hin₁ o)
  · exact fun o => congrArg (Prod.map (Sum.inr : _ → Fin S'.holes ⊕ _) id) (hout₂ o)
  · rw [node_nodal, node_nodal, image_union, image_union, hn₁, hn₂]
    simp only [image_image, Sym2.map_map]
    refine congrArg₂ _ rfl (Eq.trans (congrArg range (funext fun o => ?_)) (range_comp _ _))
    rw [hout₁, hin₂]
    rfl
  · exact fun c => ⟨congrArg Sum.inr (hc₂ c).1.symm, (hc₂ c).2⟩
  · rintro (i | i) - hi
    · exact hl₁ i fun ⟨c, _⟩ => (Fin.cast T.numClosed_in_eq_zero c).elim0
    · exact hl₂ i fun ⟨c, hc⟩ => hi c (congrArg _ hc.symm)

end ComplementaryLemmas.GluingStage
