/-
The reached part and the closed components of a bordism between bordisms.
-/
import Canon.Bordism.TwoBordism
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.TwoAddClosed
import Canon.Lemmas.Bordism.TwoEquiv

/-!
# Reached parts and closed components of bordisms with corners

A bordism between bordisms is *reached* when each of its components meets the boundary.  Every
bordism is a reached one with finitely many connected closed manifolds added.

## Main definitions

* `BordismPresentation.Signature.IsReached X`: every component meets the boundary.
* `BordismPresentation.Signature.clopenPart`: an open and closed part containing the boundary.
* `BordismPresentation.Signature.IsReachedSplit`: a reached bordism with connected closed
  manifolds added.

## Main results

* `BordismPresentation.Signature.exists_isReachedSplit_equiv`: the splitting.
-/

open scoped Manifold ContDiff
open Set Function Topology TopologicalSpace BordismB

noncomputable section

namespace BordismPresentation.Signature

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The model of bordisms with corners is locally connected. -/
instance locallyConnectedSpace_twoBordism (X : TwoBordism S T) :
    LocallyConnectedSpace X.carrier := by
  have hI := ((𝓡∂ 1).prod (𝓡∂ (m + 1))).isClosedEmbedding.isEmbedding.toHomeomorph
  have := ((𝓡∂ 1).prod (𝓡∂ (m + 1))).convex_range.locallyPathConnectedSpace
  have := hI.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X.carrier

/-- Every component of the bordism meets its boundary. -/
def IsReached (X : TwoBordism S T) : Prop :=
  ∀ p : X.carrier, ∃ q ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary X.carrier,
    q ∈ connectedComponent p

section Part

variable {F X : Type} [TopologicalSpace F] [TopologicalSpace X]

/-- A line of a collar lies in an open and closed part with its boundary point. -/
theorem collar_mem_of_zero_mem {c : EuclideanHalfSpace 1 × F → X} (hc : Continuous c) {U : Opens X}
    (hU : IsClosed (U : Set X)) (h0 : ∀ p, p.1.1 0 = 0 → c p ∈ U)
    (p : EuclideanHalfSpace 1 × F) : c p ∈ U := by
  have hline : Continuous fun s : ℝ => c (Manifold.halfLineMk s, p.2) :=
    hc.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)
  have h := IsClopen.connectedComponent_subset (IsClopen.preimage ⟨hU, U.2⟩ hline)
    (x := (0 : ℝ)) (h0 _ ((halfLine_coord_eq_zero_iff _).2 rfl))
    (PreconnectedSpace.connectedComponent_eq_univ (0 : ℝ) ▸ mem_univ (Manifold.halfLineCoord p.1))
  simpa [Manifold.halfLineMk_coord] using h

end Part

variable (X : TwoBordism S T) (R : Opens X.carrier)

/-- An open and closed part containing the boundary, as a bordism with the same faces. -/
def clopenPart (hR : IsClosed (R : Set X.carrier))
    (hb : ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary X.carrier ⊆ R) : TwoBordism S T :=
  have hmem : (∀ p, X.sourceCollar p ∈ R) ∧ (∀ p, X.targetCollar p ∈ R) ∧
      (∀ p, X.inCollar p ∈ R) ∧ ∀ p, X.outCollar p ∈ R := by
    refine ⟨collar_mem_of_zero_mem X.isLocalDiffeomorph_sourceCollar.contMDiff.continuous hR ?_,
      collar_mem_of_zero_mem X.isLocalDiffeomorph_targetCollar.contMDiff.continuous hR ?_,
      collar_mem_of_zero_mem X.isLocalDiffeomorph_inCollar.contMDiff.continuous hR ?_,
      collar_mem_of_zero_mem X.isLocalDiffeomorph_outCollar.contMDiff.continuous hR ?_⟩ <;>
    · intro p hp
      refine hb ?_
      rw [X.boundary_eq]
      simp only [mem_union]
      first
        | exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
        | exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
        | exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
        | exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  { carrier := R
    compactSpace := isCompact_iff_compactSpace.1 hR.isCompact
    orientation := X.orientation.restrictOpens R
    sourceCollar := fun p => ⟨X.sourceCollar p, hmem.1 p⟩
    targetCollar := fun p => ⟨X.targetCollar p, hmem.2.1 p⟩
    inCollar := fun p => ⟨X.inCollar p, hmem.2.2.1 p⟩
    outCollar := fun p => ⟨X.outCollar p, hmem.2.2.2 p⟩
    isLocalDiffeomorph_sourceCollar := fun p =>
      Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val R _) (X.isLocalDiffeomorph_sourceCollar p)
      (X.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.subtype_mk _).continuousAt
    injective_sourceCollar := fun p q h => X.injective_sourceCollar (congrArg Subtype.val h)
    preserves_sourceCollar := fun p =>
      Manifold.Orientation.PreservesAt.of_comp_left
        (X.orientation.restrictOpens_preserves R _) (X.preserves_sourceCollar p)
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
        ((Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
          (Manifold.isLocalDiffeomorph_subtype_val R _) (X.isLocalDiffeomorph_sourceCollar p)
          (X.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.subtype_mk
            hmem.1).continuousAt).mdifferentiableAt (by simp))
    isLocalDiffeomorph_targetCollar := fun p =>
      Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val R _) (X.isLocalDiffeomorph_targetCollar p)
      (X.isLocalDiffeomorph_targetCollar.contMDiff.continuous.subtype_mk _).continuousAt
    injective_targetCollar := fun p q h => X.injective_targetCollar (congrArg Subtype.val h)
    reverses_targetCollar := fun p =>
      Manifold.Orientation.PreservesAt.of_comp_left
        ((-X.orientation).restrictOpens_preserves R _) (X.reverses_targetCollar p)
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
        ((Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
          (Manifold.isLocalDiffeomorph_subtype_val R _) (X.isLocalDiffeomorph_targetCollar p)
          (X.isLocalDiffeomorph_targetCollar.contMDiff.continuous.subtype_mk
            hmem.2.1).continuousAt).mdifferentiableAt (by simp))
    isLocalDiffeomorph_inCollar := fun p => Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val R _) (X.isLocalDiffeomorph_inCollar p)
      (X.isLocalDiffeomorph_inCollar.contMDiff.continuous.subtype_mk _).continuousAt
    injective_inCollar := fun p q h => X.injective_inCollar (congrArg Subtype.val h)
    isLocalDiffeomorph_outCollar := fun p => Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val R _) (X.isLocalDiffeomorph_outCollar p)
      (X.isLocalDiffeomorph_outCollar.contMDiff.continuous.subtype_mk _).continuousAt
    injective_outCollar := fun p q h => X.injective_outCollar (congrArg Subtype.val h)
    disjoint_range_sourceCollar_targetCollar := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
      disjoint_left.1 X.disjoint_range_sourceCollar_targetCollar ⟨p, congrArg Subtype.val hp⟩
        ⟨q, congrArg Subtype.val hq⟩
    disjoint_range_inCollar_outCollar := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
      disjoint_left.1 X.disjoint_range_inCollar_outCollar ⟨p, congrArg Subtype.val hp⟩
        ⟨q, congrArg Subtype.val hq⟩
    exists_sourceCollar_inCollar :=
      let ⟨ε, hε, h⟩ := X.exists_sourceCollar_inCollar
      ⟨ε, hε, fun s t x hs ht => Subtype.ext (h s t x hs ht)⟩
    exists_sourceCollar_outCollar :=
      let ⟨ε, hε, h⟩ := X.exists_sourceCollar_outCollar
      ⟨ε, hε, fun s t x hs ht => Subtype.ext (h s t x hs ht)⟩
    exists_targetCollar_inCollar :=
      let ⟨ε, hε, h⟩ := X.exists_targetCollar_inCollar
      ⟨ε, hε, fun s t x hs ht => Subtype.ext (h s t x hs ht)⟩
    exists_targetCollar_outCollar :=
      let ⟨ε, hε, h⟩ := X.exists_targetCollar_outCollar
      ⟨ε, hε, fun s t x hs ht => Subtype.ext (h s t x hs ht)⟩
    boundary_eq := by
      rw [ModelWithCorners.boundary_open, X.boundary_eq]
      ext w
      simp only [mem_preimage, mem_union, mem_image, Subtype.ext_iff] }

/-- **A bordism is a part containing the boundary with the rest, a closed manifold, added.** -/
theorem equiv_clopenPart_addClosed (hR : IsClosed (R : Set X.carrier))
    (hb : ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary X.carrier ⊆ R) (U : Opens X.carrier)
    (hRU : (U : Set X.carrier) = (R : Set X.carrier)ᶜ) [CompactSpace U]
    [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) U] :
    X.Equiv ((clopenPart X R hR hb).addClosed U (X.orientation.restrictOpens U)) := by
  refine TwoBordism.Equiv.symm ?_
  let f : (clopenPart X R hR hb).carrier ⊕ U → X.carrier := Sum.elim Subtype.val Subtype.val
  have hbij : Bijective f := by
    refine ⟨?_, fun z => ?_⟩
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd (show b.1 ∈ (R : Set X.carrier) from (show a.1 = b.1 from h) ▸ a.2)
          (show b.1 ∈ (R : Set X.carrier)ᶜ from hRU ▸ b.2)
      · exact absurd (show a.1 ∈ (R : Set X.carrier) from (show a.1 = b.1 from h) ▸ b.2)
          (show a.1 ∈ (R : Set X.carrier)ᶜ from hRU ▸ a.2)
      · exact congrArg Sum.inr (Subtype.ext h)
    · by_cases hz : z ∈ R
      · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
      · exact ⟨Sum.inr ⟨z, (hRU ▸ hz : z ∈ (U : Set X.carrier))⟩, rfl⟩
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f := by
    rintro (a | a)
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (Manifold.isLocalDiffeomorph_subtype_val R a)
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 (Manifold.isLocalDiffeomorph_subtype_val U a)
  refine ⟨hloc.diffeomorphOfBijective hbij, ?_, 1, one_pos, ?_⟩
  · exact (Manifold.Orientation.preserves_sum_iff _ _ _ f).2
      ⟨X.orientation.restrictOpens_preserves R, X.orientation.restrictOpens_preserves U⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A reached bordism with connected closed manifolds added. -/
inductive IsReachedSplit : TwoBordism S T → Prop
  /-- A reached bordism. -/
  | reached {W : TwoBordism S T} : IsReached W → IsReachedSplit W
  /-- One further connected closed manifold. -/
  | add {W : TwoBordism S T} (C : Type) [TopologicalSpace C] [T2Space C] [CompactSpace C]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) C]
      [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ C]
      [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C] [ConnectedSpace C]
      (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C) :
      IsReachedSplit W → IsReachedSplit (W.addClosed C o)

/-- Adding one closed manifold respects the equivalence. -/
theorem equiv_addClosed {W W' : TwoBordism S T} (h : W.Equiv W') (C : Type) [TopologicalSpace C]
    [T2Space C] [CompactSpace C]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) C]
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ C]
    [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C]
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C) :
    (W.addClosed C o).Equiv (W'.addClosed C o) := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := h
  refine ⟨ψ.sumCongr (Diffeomorph.refl _ C ∞), ?_, ε, hε, fun p hp => congrArg Sum.inl (hs p hp),
    fun p hp => congrArg Sum.inl (ht p hp), fun p hp => congrArg Sum.inl (hi p hp),
    fun p hp => congrArg Sum.inl (ho p hp)⟩
  exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨(Manifold.Orientation.preserves_inl_comp_iff _ _ _ ψ).2 hψ,
      Manifold.Orientation.preserves_inr _ _⟩

/-- **Every bordism is a reached one with connected closed manifolds added.** -/
theorem exists_isReachedSplit_equiv (X : TwoBordism S T) :
    ∃ Y : TwoBordism S T, IsReachedSplit Y ∧ X.Equiv Y := by
  classical
  suffices key : ∀ n, ∀ X : TwoBordism S T, Nat.card (ConnectedComponents X.carrier) = n →
      ∃ Y : TwoBordism S T, IsReachedSplit Y ∧ X.Equiv Y from key _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hn
    by_cases hX : IsReached X
    · exact ⟨X, .reached hX, TwoBordism.Equiv.refl X⟩
    simp only [IsReached, not_forall, not_exists, not_and] at hX
    obtain ⟨p, hp⟩ := hX
    let U : Opens X.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
    let R : Opens X.carrier := ⟨(connectedComponent p)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
    have hR : IsClosed (R : Set X.carrier) := isOpen_connectedComponent.isClosed_compl
    have hb : ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary X.carrier ⊆ R := fun q hq => hp q hq
    have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) U :=
      ⟨fun q => ((𝓡∂ 1).prod (𝓡∂ (m + 1))).isInteriorPoint_iff_isInteriorPoint_val.2
        ((((𝓡∂ 1).prod (𝓡∂ (m + 1))).isInteriorPoint_or_isBoundaryPoint q.1).resolve_right
          fun hq => hp q.1 hq q.2)⟩
    let W := clopenPart X R hR hb
    have : CompactSpace (ConnectedComponents X.carrier) := Quotient.compactSpace
    have : Finite (ConnectedComponents X.carrier) := finite_of_compact_of_discrete
    have hlt : Nat.card (ConnectedComponents W.carrier) < n := by
      have hval : Continuous (Subtype.val : W.carrier → X.carrier) := continuous_subtype_val
      have hinj : Injective hval.connectedComponentsMap := by
        intro c c' h
        obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
        obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c'
        refine (ConnectedComponents.coe_eq_coe'.2 ?_).symm
        exact ClosedOrientedManifold.mem_connectedComponent_subtype ⟨hR, R.2⟩ a.2 b.2
          (ConnectedComponents.coe_eq_coe'.1 h.symm)
      have hns : ¬ Surjective hval.connectedComponentsMap := fun hs => by
        obtain ⟨c, hc⟩ := hs (ConnectedComponents.mk p)
        obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
        exact a.2 (ConnectedComponents.coe_eq_coe'.1 hc)
      have : Finite (ConnectedComponents W.carrier) := Finite.of_injective _ hinj
      have := Fintype.ofFinite (ConnectedComponents W.carrier)
      have := Fintype.ofFinite (ConnectedComponents X.carrier)
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_not_surjective _ hinj hns
    obtain ⟨Y, hY, hWY⟩ := ih _ hlt W rfl
    exact ⟨Y.addClosed U (X.orientation.restrictOpens U), .add U _ hY,
      (equiv_clopenPart_addClosed X R hR hb U (compl_compl _).symm).trans
        (equiv_addClosed hWY U _)⟩

end BordismPresentation.Signature
