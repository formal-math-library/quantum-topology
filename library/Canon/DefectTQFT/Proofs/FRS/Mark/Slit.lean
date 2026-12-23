/-
Networks in a slit ring with connected parts give one vector.
-/
import Canon.DefectTQFT.Proofs.FRS.Cube.Disc
import Canon.Lemmas.DefectTQFT.FRS.Net.Slit.Disc

/-!
# The move in a slit ring

Two networks which are planar in a slit ring, connected there, cross its boundary transversally
and agree off a compact part of it give the same vector: a large disc of the chart of the ring
shows disc parts with the same linking.

## Main definitions

* `DefectTQFT.FRS.IsSlitPart`: the condition on one network.

## Main results

* `DefectTQFT.FRS.fillingVector_eq_of_slit`: the move.
-/

open CategoryTheory MonObj ComonObj Set Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (slitBoundary IsSlitCrossing)

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The network is planar and connected in the slit ring, has no free end there, and crosses its
boundary transversally, at least once. -/
structure IsSlitPart (N : Network X) (W : Net.Disc X.carrier) (α r R : ℝ) : Prop where
  planar : N.IsPlanarIn (W.slitRegion α r R)
  ends : ∀ b, (N.strand b.1 (RibbonGraphB.level b.2)).1 ∈ W.slitRegion α r R →
    ∃ c top, b ∈ N.graph.legs c top
  crossing : ∀ p ∈ slitBoundary W.centre α r R, W.coord.symm p ∈ N.trace →
    IsSlitCrossing (closedBall W.centre W.radius ∩ W.coord.symm ⁻¹' N.trace) W.centre α r R p
  connected : IsPreconnected (N.trace ∩ W.slitRegion α r R)
  enters : ∃ p ∈ slitBoundary W.centre α r R, W.coord.symm p ∈ N.trace

/-- A disc in a slit ring with the coupons inside is a disc part. -/
theorem IsSlitPart.isDiscPart {N : Network X} {W D : Net.Disc X.carrier} {α r R : ℝ}
    (h : IsSlitPart N W α r R) (hopen : IsOpen (W.slitRegion α r R))
    (hsub : D.carrier ⊆ W.slitRegion α r R)
    (hc : ∀ c, N.plaque c '' RibbonGraphB.unitSquare ⊆ W.slitRegion α r R →
      N.plaque c '' RibbonGraphB.unitSquare ⊆ D.openPart)
    (hcuts : Net.CutsCleanly (markSet X) N.trace D)
    (hconn : IsPreconnected (N.trace ∩ D.carrier)) (hne : (N.trace ∩ D.rim).Nonempty) :
    IsDiscPart N D where
  planar := ⟨_, hopen, hsub, h.planar⟩
  ends b hb := h.ends b (hsub hb)
  coupon c := by
    by_cases hm : ∃ q ∈ RibbonGraphB.unitSquare, N.plaque c q ∈ W.slitRegion α r R
    · obtain ⟨q, hq, hqW⟩ := hm
      exact Or.inl (hc c (h.planar.coupon_subset c q hq hqW))
    · push Not at hm
      refine Or.inr (disjoint_left.2 ?_)
      rintro _ ⟨q, hq, rfl⟩ hx
      exact hm q hq (hsub hx)
  cuts := hcuts
  linked x hx := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, hp, hconn.subset_connectedComponentIn hx Subset.rfl
      ⟨hp.1, D.rim_subset_carrier hp.2⟩⟩

end

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
  (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {X : WorldSheet k A} {D : Double X}

include hθ hd hs hμΔ in
/-- **The move in a slit ring.** -/
theorem fillingVector_eq_of_slit (W : Net.Disc X.carrier)
    (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) (α : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : R < W.radius) (hM : Disjoint (markSet X) (W.slitRegion α r R)) {N N' : Network X}
    (h : IsSlitPart N W α r R) (h' : IsSlitPart N' W α r R) {K : Set X.carrier}
    (hK : IsCompact K) (hKS : K ⊆ W.slitRegion α r R)
    (hagree : Network.AgreeOn D.height N N' Kᶜ)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hMN : IsCarried D N M)
    (hM'N : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  classical
  have hc0 : W.radius < W.centre 0 := W.centred.resolve_left fun h0 =>
    (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
      (hW (W.openPart_subset_carrier W.centrePt_mem_openPart))
      (W.isBoundaryPoint_centrePt_iff.2 h0)
  have hcarW : W.slitRegion α r R ⊆ W.carrier := fun y hy =>
    ⟨hy.1, mem_closedBall.2 (hy.2.1.2.trans hR).le⟩
  let cpn : Network X → Set X.carrier := fun N₁ =>
    ⋃ c ∈ {c | N₁.plaque c '' RibbonGraphB.unitSquare ⊆ W.slitRegion α r R},
      N₁.plaque c '' RibbonGraphB.unitSquare
  have hcpn : ∀ N₁, IsCompact (cpn N₁) := fun N₁ =>
    (toFinite _).isCompact_biUnion fun c _ => N₁.isCompact_image_plaque c
  obtain ⟨E, hE0, hEsub, hKE, hEH⟩ := W.exists_slitDisc hc0 α hr hrR hR N.isClosed_trace
    N'.isClosed_trace hM
    (fun H hH p hp hpH => by
      rcases hH with rfl | rfl
      exacts [h.crossing p hp hpH, h'.crossing p hp hpH])
    ((hK.union (hcpn N)).union (hcpn N'))
    (union_subset (union_subset hKS (iUnion₂_subset fun c hc => hc))
      (iUnion₂_subset fun c hc => hc))
  obtain ⟨hcut, hconn, hne⟩ := hEH N.trace (Or.inl rfl)
  obtain ⟨hcut', hconn', hne'⟩ := hEH N'.trace (Or.inr rfl)
  have hd₁ := h.isDiscPart (W.isOpen_slitRegion α r R) hEsub
    (fun c hc => ((subset_union_right.trans subset_union_left).trans hKE).trans'
      (subset_biUnion_of_mem (u := fun c => N.plaque c '' _) hc)) hcut
    (hconn h.connected) (hne h.enters)
  have hd₂ := h'.isDiscPart (W.isOpen_slitRegion α r R) hEsub
    (fun c hc => (subset_union_right.trans hKE).trans'
    (subset_biUnion_of_mem (u := fun c => N'.plaque c '' _) hc)) hcut'
    (hconn' h'.connected) (hne' h'.enters)
  have hag : Network.AgreeOn D.height N N' E.openPartᶜ := hagree.mono
    (compl_subset_compl.2 ((subset_union_left.trans subset_union_left).trans hKE))
  refine fillingVector_eq_of_disc Z hθ hd hs hμΔ E (hEsub.trans (hcarW.trans hW)) hd₁ hd₂ hag
    (fun p hp p' hp' => ?_) hMN hM'N
  have hmem : ∀ x ∈ N.trace ∩ E.rim, x ∈ N'.trace := fun x hx => by
    have hxS := hEsub (E.rim_subset_carrier hx.2)
    refine hag.mem_trace (fun r s hs e => h.planar.slice r s hs (e ▸ hxS)) hx.1 (fun ho => ?_) ?_
    · exact (mem_ball.1 ho.2).ne (mem_sphere.1 hx.2.2)
    · refine (D.isBoundaryDefining.nonneg _).lt_of_ne' fun e => ?_
      exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hW (hcarW hxS))
        ((D.isBoundaryDefining.eq_zero_iff _).1 e)
  exact iff_of_true
    ((hconn h.connected).subset_connectedComponentIn ⟨hp.1, E.rim_subset_carrier hp.2⟩ Subset.rfl
      ⟨hp'.1, E.rim_subset_carrier hp'.2⟩)
    ((hconn' h'.connected).subset_connectedComponentIn
      ⟨hmem p hp, E.rim_subset_carrier hp.2⟩ Subset.rfl
      ⟨hmem p' hp', E.rim_subset_carrier hp'.2⟩)

end DefectTQFT.FRS

end
