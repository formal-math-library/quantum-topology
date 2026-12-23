/-
The part of a bounding manifold over an open and closed subset.
-/
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Parts of bounding manifolds

An open and closed subset `U` of a bounding manifold `W` of `P` is a bounding manifold of the
points of `P` which lie in `U`.  The boundary `P` has no boundary, and in a componentwise
bounding manifold every open and closed subset of `P` is the boundaryPart of one of `W`.

## Main definitions

* `BordismB.Bounding.boundaryPart W U`, `BordismB.Bounding.restrict W U hU`.

## Main results

* `BordismB.Bounding.isInteriorPoint_boundary`: `P` has no boundary.
* `BordismB.IsComponentwise.exists_opens_preimage_eq`: extension of open and closed subsets.
* `BordismB.IsComponentwise.exists_isLocallyConstant`: extension of locally constant functions.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace BordismB

namespace IsComponentwise

variable {P W : Type*} [TopologicalSpace P] [TopologicalSpace W] [LocallyConnectedSpace W]
  {i : P → W}

/-- Along a componentwise map every locally constant function extends. -/
theorem exists_isLocallyConstant (h : IsComponentwise i) {Y : Type*} {μ : P → Y}
    (hμ : IsLocallyConstant μ) : ∃ ν : W → Y, IsLocallyConstant ν ∧ ∀ x, ν (i x) = μ x := by
  choose g hg using h.1
  have hkey : ∀ w x, i x ∈ connectedComponent w → μ (g w) = μ x := fun w x hx => by
    have h1 : i x ∈ connectedComponent (i (g w)) := by
      rwa [← connectedComponent_eq (hg w)]
    exact (hμ.apply_eq_of_isPreconnected isPreconnected_connectedComponent (h.2 _ _ h1)
      mem_connectedComponent).symm
  refine ⟨fun w => μ (g w), (IsLocallyConstant.iff_exists_open _).2 fun w =>
    ⟨connectedComponent w, isOpen_connectedComponent, mem_connectedComponent, fun w' hw' => ?_⟩,
    fun x => hkey _ _ mem_connectedComponent⟩
  exact hkey w' (g w) (by rw [← connectedComponent_eq hw']; exact hg w)

/-- Along a componentwise map every open and closed subset is a preimage of one. -/
theorem exists_opens_preimage_eq (h : IsComponentwise i) {A : Set P} (hA : IsClopen A) :
    ∃ U : Opens W, IsClosed (U : Set W) ∧ i ⁻¹' U = A := by
  classical
  obtain ⟨ν, hν, hνi⟩ := h.exists_isLocallyConstant (μ := fun x => decide (x ∈ A))
    ((IsLocallyConstant.iff_exists_open _).2 fun x => by
      by_cases hx : x ∈ A
      · exact ⟨A, hA.isOpen, hx, fun y hy => by simp [hx, hy]⟩
      · exact ⟨Aᶜ, hA.compl.isOpen, hx, fun y hy => by simp [hx, show y ∉ A from hy]⟩)
  refine ⟨⟨ν ⁻¹' {true}, (hν.isClopen_fiber true).isOpen⟩, (hν.isClopen_fiber true).isClosed, ?_⟩
  ext x
  show ν (i x) = true ↔ x ∈ A
  rw [hνi, decide_eq_true_iff]

end IsComponentwise

namespace Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (W : Bounding I P o)

/-- The collar of a bounding manifold is an open embedding. -/
theorem isOpenEmbedding_collar : Topology.IsOpenEmbedding W.collar :=
  .of_continuous_injective_isOpenMap W.isLocalDiffeomorph_collar.contMDiff.continuous
    W.injective_collar W.isLocalDiffeomorph_collar.isOpenMap

/-- A point of the collar is a boundary point exactly when its height is zero. -/
theorem collar_mem_boundary_iff (t : EuclideanHalfSpace 1) (x : P) :
    W.collar (t, x) ∈ ((𝓡∂ 1).prod I).boundary W.carrier ↔ Manifold.halfLineCoord t = 0 := by
  rw [W.boundary_eq]
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain rfl := W.injective_collar hpx
    exact hp
  · exact fun h => ⟨(t, x), h, rfl⟩

include W in
/-- The boundary of a bounding manifold has no boundary. -/
theorem isInteriorPoint_boundary (x : P) : I.IsInteriorPoint x := by
  refine (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hx => ?_
  have hp : (Manifold.halfLineMk 1, x) ∈
      ((𝓡∂ 1).prod I).boundary (EuclideanHalfSpace 1 × P) := by
    rw [ModelWithCorners.boundary_prod]
    exact Or.inl ⟨mem_univ _, hx⟩
  have h : W.collar (Manifold.halfLineMk 1, x) ∈ ((𝓡∂ 1).prod I).boundary W.carrier :=
    ((W.isLocalDiffeomorph_collar _).isBoundaryPoint_iff (by simp)).1 hp
  rw [W.collar_mem_boundary_iff, Manifold.halfLineCoord_mk_of_nonneg zero_le_one] at h
  exact one_ne_zero h

instance : LocallyConnectedSpace W.carrier := by
  have hI := ((𝓡∂ 1).prod I).isClosedEmbedding.isEmbedding.toHomeomorph
  have := ((𝓡∂ 1).prod I).convex_range.locallyPathConnectedSpace
  have := hI.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace (ModelProd (EuclideanHalfSpace 1) H) W.carrier

/-- The points of the boundary in the subset `U`. -/
def boundaryPart (U : Opens W.carrier) : Opens P :=
  ⟨(fun x => W.collar (Manifold.halfLineMk 0, x)) ⁻¹' U, U.2.preimage
    (W.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk continuous_id))⟩

/-- A line of the collar lies in an open and closed subset or misses it. -/
theorem collar_mem_iff {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
    (t : EuclideanHalfSpace 1) (x : P) :
    W.collar (t, x) ∈ U ↔ W.collar (Manifold.halfLineMk 0, x) ∈ U := by
  have hc : Continuous fun s : ℝ => W.collar (Manifold.halfLineMk s, x) :=
    W.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (Manifold.continuous_halfLineMk.prodMk continuous_const)
  rcases isClopen_iff.1 (IsClopen.preimage ⟨hU, U.2⟩ hc) with h | h
  · have hn : ∀ s, W.collar (Manifold.halfLineMk s, x) ∉ U := fun s hs =>
      eq_empty_iff_forall_notMem.1 h s hs
    refine iff_of_false ?_ (hn 0)
    rw [← Manifold.halfLineMk_coord t]
    exact hn _
  · have hy : ∀ s, W.collar (Manifold.halfLineMk s, x) ∈ U := fun s =>
      eq_univ_iff_forall.1 h s
    refine iff_of_true ?_ (hy 0)
    rw [← Manifold.halfLineMk_coord t]
    exact hy _

/-- The collar restricted to an open and closed subset is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar_restrict {U : Opens W.carrier}
    (hU : IsClosed (U : Set W.carrier)) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      fun p : EuclideanHalfSpace 1 × W.boundaryPart U =>
        (⟨W.collar (p.1, p.2), (W.collar_mem_iff hU _ _).2 p.2.2⟩ : U) := fun p => by
  refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U _) ?_
    (Continuous.subtype_mk (W.isOpenEmbedding_collar.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _).continuousAt
  exact (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap
    (Manifold.isLocalDiffeomorph_subtype_val (W.boundaryPart U) p.2)).comp _ _
        (W.isLocalDiffeomorph_collar _)

/-- **A part of a bounding manifold**: an open and closed subset bounds its boundaryPart. -/
def restrict (U : Opens W.carrier) (hU : IsClosed (U : Set W.carrier)) :
    Bounding I (W.boundaryPart U) (o.restrictOpens (W.boundaryPart U)) where
  carrier := U
  compactSpace := isCompact_iff_compactSpace.1 hU.isCompact
  orientation := W.orientation.restrictOpens U
  collar p := ⟨W.collar (p.1, p.2), (W.collar_mem_iff hU _ _).2 p.2.2⟩
  isLocalDiffeomorph_collar := W.isLocalDiffeomorph_collar_restrict hU
  injective_collar := fun p q h => by
    have h' := W.injective_collar (congrArg Subtype.val h)
    exact Prod.ext (congrArg Prod.fst h' :) (Subtype.ext (congrArg Prod.snd h' :))
  reverses_collar := fun p => by
    have hd : MDifferentiable ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I)
        (Prod.map id Subtype.val : EuclideanHalfSpace 1 × W.boundaryPart U → EuclideanHalfSpace 1 ×
            P) :=
      mdifferentiable_id.prodMap ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
    have h1 : (BordismB.halfLine.prod (o.restrictOpens (W.boundaryPart U))).PreservesAt
        (-W.orientation)
        (W.collar ∘ Prod.map id Subtype.val) p :=
      Manifold.Orientation.PreservesAt.comp (W.reverses_collar _)
        (Manifold.Orientation.Preserves.prodMap (fun t => BordismB.halfLine.preservesAt_id t)
          (o.restrictOpens_preserves (W.boundaryPart U)) mdifferentiable_id
          ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) p)
        (W.isLocalDiffeomorph_collar.contMDiff.mdifferentiable (by simp) _) (hd p)
    refine Manifold.Orientation.PreservesAt.of_comp_left
      ((-W.orientation).restrictOpens_preserves U _) h1
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _) ?_
    exact ((W.isLocalDiffeomorph_collar_restrict hU) p).mdifferentiableAt (by simp)
  boundary_eq := by
    rw [ModelWithCorners.boundary_open, W.boundary_eq]
    ext w
    constructor
    · rintro ⟨p, hp, hpw⟩
      have hmem : W.collar p ∈ U := hpw ▸ w.2
      exact ⟨(p.1, ⟨p.2, (W.collar_mem_iff hU p.1 p.2).1 hmem⟩), hp, Subtype.ext hpw⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2), hp, rfl⟩

end Bounding

end BordismB
