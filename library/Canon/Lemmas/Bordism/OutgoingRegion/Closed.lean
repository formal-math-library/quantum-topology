/-
Regions of a closed manifold charted over Euclidean space.
-/
import Canon.Bordism.GlueAlong
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.OutgoingRegion.Cut
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Regions of closed manifolds without boundary

A closed oriented manifold charted over `ℝ^(m + 1)` is read as a bordism between empty manifolds
by changing its model space (`BordismB.ClosedOrientedManifold.toBordism`).  This file restates the
operations on regions for such manifolds: image under a local diffeomorphism, change of sign of
the orientation, disjoint union, the whole manifold, and the cut along a bicollar.

## Main results

* `BordismB.IsOutgoingRegion.map`: regions are carried forward by local diffeomorphisms.
* `BordismB.IsOutgoingRegion.oppositeRegion`: the region with the opposite orientation.
* `BordismB.IsOutgoingRegion.sum`: the union of two disjoint regions.
* `BordismB.ClosedOrientedManifold.exists_outgoingRegions_isGluing`: the cut along a bicollar.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- A closed oriented manifold charted over `ℝ^(m + 1)` as a bordism between empty manifolds. -/
abbrev ClosedOrientedManifold.toBordism (M : ClosedOrientedManifold (m + 1)) :
    BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m) :=
  ofClosed (Manifold.OverHalfSpace (m + 1) M.carrier)
    (Manifold.OverHalfSpace.orientation (m + 1) M.orientation)

namespace ClosedOrientedManifold

variable {M N : ClosedOrientedManifold (m + 1)}

/-- A local diffeomorphism between closed manifolds is one between their bordisms. -/
theorem isLocalDiffeomorphAt_toBordism {φ : M.carrier → N.carrier} {x : M.carrier}
    (h : IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ φ x) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
      (fun y : M.toBordism.carrier =>
        (Manifold.OverHalfSpace.diffeomorph (m + 1) N.carrier ∞
          (φ ((Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞).symm y)) :
            N.toBordism.carrier))
      (Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞ x) := by
  have h1 : IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞
      (fun z : M.carrier =>
        (Manifold.OverHalfSpace.diffeomorph (m + 1) N.carrier ∞ (φ z) : N.toBordism.carrier)) x :=
    IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) _ h
      ((Manifold.OverHalfSpace.diffeomorph (m + 1) N.carrier ∞).isLocalDiffeomorph _)
  refine IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) _
    (((Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞).symm).isLocalDiffeomorph _) ?_
  rw [Diffeomorph.symm_apply_apply]
  exact h1

/-- A map into a closed manifold which is a local diffeomorphism is one into its bordism. -/
theorem isLocalDiffeomorphAt_into_toBordism {L : ClosedOrientedManifold m}
    {β : ℝ × L.carrier → M.carrier} {p : ℝ × L.carrier}
    (h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ β p) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (fun q => (Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞ (β q) :
        M.toBordism.carrier)) p :=
  IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) _ h
    ((Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞).isLocalDiffeomorph _)

/-- A map into a closed manifold which preserves orientation does so as a map into its
bordism. -/
theorem preservesAt_into_toBordism {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J 1 Y] {oY : Manifold.Orientation J Y}
    {f : Y → M.carrier} {y : Y} (h : oY.PreservesAt M.orientation f y)
    (hd : MDifferentiableAt J (𝓡 (m + 1)) f y) :
    oY.PreservesAt M.toBordism.orientation
      (fun z => (Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞ (f z) :
        M.toBordism.carrier)) y :=
  (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hd).2 h

/-- A map between closed manifolds which preserves orientation for some orientation of the
target does so as a map between their bordisms. -/
theorem preservesAt_toBordism {φ : M.carrier → N.carrier} {x : M.carrier}
    {oN : Manifold.Orientation (𝓡 (m + 1)) N.carrier}
    (h : M.orientation.PreservesAt oN φ x)
    (hd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) φ x) :
    M.toBordism.orientation.PreservesAt (Manifold.OverHalfSpace.orientation (m + 1) oN)
      (fun y : M.toBordism.carrier =>
        (Manifold.OverHalfSpace.diffeomorph (m + 1) N.carrier ∞
          (φ ((Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞).symm y)) :
            N.toBordism.carrier))
      (Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞ x) :=
  (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff _ _
    (((Manifold.OverHalfSpace.diffeomorph (m + 1) N.carrier ∞).mdifferentiable (by simp) _).comp x
      hd)).2 ((Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hd).2 h)

/-- **A closed manifold cut along a bicollar**, charted over Euclidean space: two regions, the
second one for the opposite orientation, whose bordisms glue to the manifold. -/
theorem exists_outgoingRegions_isGluing (M : ClosedOrientedManifold (m + 1))
    (L : ClosedOrientedManifold m) (β : ℝ × L.carrier → M.carrier) {δ : ℝ} (hδ : 0 < δ)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ β p)
    (hinj : Set.InjOn β {p | |p.1| < δ})
    (ho : ∀ p : ℝ × L.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt M.orientation β p)
    {P Q : Set M.carrier} (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ)
    (hβP : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ P ↔ p.1 ≤ 0))
    (hβQ : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ Q ↔ 0 ≤ p.1))
    (hmeet : P ∩ Q ⊆ β '' {p | p.1 = 0}) :
    ∃ (W₁ W₂ : BordismB (ClosedOrientedManifold.empty m) L)
      (j₁ : W₁.carrier → M.toBordism.carrier) (j₂ : W₂.carrier → M.toBordism.carrier),
      IsOutgoingRegion M.toBordism.orientation P W₁ j₁ ∧
      IsOutgoingRegion (-M.toBordism.orientation) Q W₂ j₂ ∧
      IsGluing W₁ W₂.reverse M.toBordism j₁ j₂ :=
  BordismB.exists_outgoingRegions_isGluing M.toBordism L β hδ
    (fun p hp => isLocalDiffeomorphAt_into_toBordism (hβ p hp)) hinj
    (fun p hp => preservesAt_into_toBordism (ho p hp) ((hβ p hp).mdifferentiableAt (by simp)))
    hP hQ hPQ hβP hβQ hmeet

end ClosedOrientedManifold

namespace IsOutgoingRegion

variable {L L' : ClosedOrientedManifold m} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {P P' : Set X}
  {W : BordismB (ClosedOrientedManifold.empty m) L} {j : W.carrier → X}
  {W' : BordismB (ClosedOrientedManifold.empty m) L'} {j' : W'.carrier → X}

/-- A region is carried forward by a local diffeomorphism injective on it. -/
theorem map (h : IsOutgoingRegion o P W j) {X' : Type} [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X'] [IsManifold (𝓡∂ (m + 1)) ∞ X']
    {o' : Manifold.Orientation (𝓡∂ (m + 1)) X'} {φ : X → X'}
    (hφ : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ x)
    (hφo : ∀ x ∈ P, o.PreservesAt o' φ x) (hinj : Set.InjOn φ P) :
    IsOutgoingRegion o' (φ '' P) W (φ ∘ j) := by
  have hmem : ∀ w, j w ∈ P := fun w => h.range_eq ▸ mem_range_self w
  refine ⟨?_, ?_, by rw [range_comp, h.range_eq], fun w hw => ?_, fun w hw => ?_, fun y => ?_⟩
  · refine continuous_iff_continuousAt.2 fun w => ?_
    exact (hφ _ (hmem w)).contMDiffAt.continuousAt.comp h.continuous.continuousAt
  · exact fun a b hab => h.injective (hinj (hmem a) (hmem b) hab)
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X' (h.isLocalDiffeomorphAt w hw) (hφ _ (hmem w))
  · exact Manifold.Orientation.PreservesAt.comp (hφo _ (hmem w)) (h.preservesAt w hw)
      ((hφ _ (hmem w)).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt w hw).mdifferentiableAt (by simp))
  · obtain ⟨β, hβ, hev⟩ := h.exists_bicollar y
    refine ⟨φ ∘ β, ?_, hev.mono fun p hp => congrArg φ hp⟩
    refine IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X' hβ (hφ _ ?_)
    have h0 := hev.self_of_nhds
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h0
    exact h0 ▸ hmem _

/-- A region with the opposite orientation is realised by the opposite bordism. -/
theorem oppositeRegion (h : IsOutgoingRegion o P W j) :
    IsOutgoingRegion (-o) P W.opposite j :=
  ⟨h.continuous, h.injective, h.range_eq, h.isLocalDiffeomorphAt,
    fun w hw => Manifold.Orientation.PreservesAt.neg (h.preservesAt w hw), h.exists_bicollar⟩

/-- The disjoint union of two bordisms from the empty manifold, with empty incoming end. -/
abbrev sumBordism (W : BordismB (ClosedOrientedManifold.empty m) L)
    (W' : BordismB (ClosedOrientedManifold.empty m) L') :
    BordismB (ClosedOrientedManifold.empty m) (L.sum L') :=
  (W.sum W').relabelIn (ClosedOrientedManifold.emptySum (ClosedOrientedManifold.empty m)).symm
    (ClosedOrientedManifold.preserves_emptySum _).diffeomorph_symm

/-- The union of two disjoint regions is realised by the disjoint union of their bordisms. -/
theorem sum [T2Space X] (h : IsOutgoingRegion o P W j) (h' : IsOutgoingRegion o P' W' j')
    (hd : Disjoint P P') :
    IsOutgoingRegion o (P ∪ P') (sumBordism W W') (Sum.elim j j') := by
  refine ⟨h.continuous.sumElim h'.continuous, h.injective.sumElim h'.injective fun a b hab => ?_,
    (Set.Sum.elim_range j j').trans (congrArg₂ (· ∪ ·) h.range_eq h'.range_eq), ?_, ?_, ?_⟩
  · exact Set.disjoint_left.1 hd (h.range_eq ▸ mem_range_self a)
      (hab ▸ h'.range_eq ▸ mem_range_self b)
  · rintro (w | w) hw
    · refine isLocalDiffeomorphAt_comp_inl_iff.1 (h.isLocalDiffeomorphAt w ?_)
      rintro ⟨p, hp, rfl⟩
      exact hw ⟨(p.1, Sum.inl p.2), hp, rfl⟩
    · refine isLocalDiffeomorphAt_comp_inr_iff.1 (h'.isLocalDiffeomorphAt w ?_)
      rintro ⟨p, hp, rfl⟩
      exact hw ⟨(p.1, Sum.inr p.2), hp, rfl⟩
  · rintro (w | w) hw
    · refine (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1 (h.preservesAt w ?_)
      rintro ⟨p, hp, rfl⟩
      exact hw ⟨(p.1, Sum.inl p.2), hp, rfl⟩
    · refine (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1 (h'.preservesAt w ?_)
      rintro ⟨p, hp, rfl⟩
      exact hw ⟨(p.1, Sum.inr p.2), hp, rfl⟩
  · rintro (y | y)
    · obtain ⟨β, hβ, hev⟩ := h.exists_bicollar y
      refine ⟨Manifold.elimCollar β fun _ => β (0, y),
        Manifold.isLocalDiffeomorphAt_elimCollar_inl (M := L.carrier) (M' := L'.carrier) hβ, ?_⟩
      have he : Topology.IsOpenEmbedding
          (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
            (Sum.inl : L.carrier → L.carrier ⊕ L'.carrier)) :=
        Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inl
      exact (he.map_nhds_eq (Manifold.halfLineMk 0, y)).ge (Filter.eventually_map.2 hev)
    · obtain ⟨β, hβ, hev⟩ := h'.exists_bicollar y
      refine ⟨Manifold.elimCollar (fun _ => β (0, y)) β,
        Manifold.isLocalDiffeomorphAt_elimCollar_inr (M := L.carrier) (M' := L'.carrier) hβ, ?_⟩
      have he : Topology.IsOpenEmbedding
          (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
            (Sum.inr : L'.carrier → L.carrier ⊕ L'.carrier)) :=
        Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inr
      exact (he.map_nhds_eq (Manifold.halfLineMk 0, y)).ge (Filter.eventually_map.2 hev)

end IsOutgoingRegion

end BordismB
