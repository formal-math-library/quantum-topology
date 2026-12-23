/-
Johnson's generators as bounding pair maps of the other part of the library in the Torelli group.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairBase
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundingPairHomology

/-!
# Bounding pair maps in the Torelli group

The product of a Dehn twist about the first curve of a bounding pair of genus one with the inverse
of one about the second is represented by a bounding pair map, and so fixes the first homology of
the complement of the marks.  For a connected decorated surface the bands can avoid the base
point.

## Main results

* `Surface.IsGenusOneBoundingPair.mul_inv_mem_torelli`
* `CGP.DecoratedSurface.exists_isBoundingPair`
-/

noncomputable section

open Set Function Topology AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

namespace Surface

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The complement of the marks of a bounding pair is path connected: two connected open sets
cover it. -/
private theorem isPathConnected_compl [ConnectedSpace S.carrier] {P a b : Set S.carrier}
    (hP : P.Finite) (h : IsGenusOneBoundingPair P a b) : IsPathConnected Pᶜ := by
  obtain ⟨⟨γa, hγa, hra⟩, ⟨γb, hγb, hrb⟩, hab, haP, hbP, hca, hcb, -⟩ := h
  have hac : IsClosed a := hra ▸ (isCompact_range hγa.continuous).isClosed
  have hbc : IsClosed b := hrb ▸ (isCompact_range hγb.continuous).isClosed
  have hane : a.Nonempty := hra ▸ range_nonempty γa
  obtain ⟨y, hya, hyb⟩ : ((a ∪ P)ᶜ ∩ (b ∪ P)ᶜ).Nonempty := by
    refine nonempty_iff_ne_empty.2 fun hemp => ?_
    have hab' : (a ∪ P)ᶜ = b := Subset.antisymm
      (fun x hx => by_contra fun hxb => eq_empty_iff_forall_notMem.1 hemp x
        ⟨hx, fun h => h.elim hxb fun hxP => hx (Or.inr hxP)⟩)
      fun x hx h => h.elim (fun hxa => disjoint_left.1 hab hxa hx) (disjoint_left.1 hbP hx)
    have hclopen : IsClopen b :=
      ⟨hbc, hab' ▸ (hac.union hP.isClosed).isOpen_compl⟩
    obtain ⟨z, hz⟩ := hane
    exact disjoint_left.1 hab hz (hclopen.eq_univ (hrb ▸ range_nonempty γb) ▸ mem_univ z)
  have hU : (a ∪ P)ᶜ ∪ (b ∪ P)ᶜ = Pᶜ := by
    rw [← compl_inter, ← inter_union_distrib_right, hab.inter_eq, empty_union]
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  exact hP.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1
    (hU ▸ hca.union ⟨y, hya, hyb⟩ hcb)

/-- A representative of a bounding pair map of the other part of the library fixes homology. -/
private theorem homologyAction_eq_id {P : Set S.carrier} [PathConnectedSpace ↥Pᶜ]
    {ea eb : ℝ × ℝ → S.carrier} (hab : Canon.IsBoundingPair S.orientation.toOther P 1 ea eb)
    (f : diffeoGroup S.orientation P)
    (hf : ∀ x, (f : S.carrier ≃ₜ S.carrier) x = (hab.map : S.carrier ≃ₜ S.carrier) x) :
    homologyAction S.orientation P f = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  refine (otherHomologyEquiv 1 ↥Pᶜ).injective ?_
  refine (otherHomologyEquiv_naturality _ 1 c).trans ?_
  rw [show Homeomorph.complRestrict (f : S.carrier ≃ₜ S.carrier) f.2.2 = hab.complMap from
    ContinuousMap.ext fun x => Subtype.ext (hf x)]
  exact hab.singularHomologyMap_complMap finrank_euclideanSpace_fin _

/-- **Johnson's generators lie in the Torelli group.** -/
theorem IsGenusOneBoundingPair.mul_inv_mem_torelli [ConnectedSpace S.carrier]
    {P a b : Set S.carrier} (hP : P.Finite) (h : IsGenusOneBoundingPair P a b)
    {φa φb : Mod S.orientation P} (ha : IsDehnTwist S.orientation P a φa)
    (hb : IsDehnTwist S.orientation P b φb) : φa * φb⁻¹ ∈ torelli S.orientation P := by
  have : PathConnectedSpace ↥Pᶜ := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl hP h)
  obtain ⟨ea, eb, hab, -, -, f, hf, hφ⟩ :=
    exists_isBoundingPair hP finite_empty h (empty_disjoint _) ha hb
  exact ⟨f, hφ, homologyAction_eq_id hab f hf⟩

end Surface

namespace CGP.DecoratedSurface

/-- **Johnson's generators as bounding pair maps of the other part of the library.**  On a connected decorated
surface the product of Dehn twists about a bounding pair of genus one is the class of a bounding
pair map whose bands avoid the marks and the base point. -/
theorem exists_isBoundingPair {r : ℕ} (S : DecoratedSurface r) [ConnectedSpace S.surface.carrier]
    {a b : Set S.surface.carrier}
    (h : Surface.IsGenusOneBoundingPair (MarkedPoint.pt '' S.marks) a b)
    {φa φb : Surface.Mod S.surface.orientation (MarkedPoint.pt '' S.marks)}
    (ha : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) a φa)
    (hb : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) b φb) :
    ∃ (ea eb : ℝ × ℝ → S.surface.carrier)
      (hab : Canon.IsBoundingPair S.surface.orientation.toOther (MarkedPoint.pt '' S.marks) 1
        ea eb),
      Disjoint (range ea) (range S.base) ∧ Disjoint (range eb) (range S.base) ∧
      ∃ f : Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks),
        (∀ x, (f : S.surface.carrier ≃ₜ S.surface.carrier) x =
          (hab.map : S.surface.carrier ≃ₜ S.surface.carrier) x) ∧
        (QuotientGroup.mk f : Surface.Mod S.surface.orientation (MarkedPoint.pt '' S.marks)) =
          φa * φb⁻¹ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S.surface.carrier)
  obtain ⟨i, -, hi⟩ := S.existsUnique_base x
  have hrange : range S.base = {S.base i} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_range_self i))
    rintro _ ⟨j, rfl⟩
    rw [mem_singleton_iff, hi j (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)]
  obtain ⟨ea, eb, hab, hea, heb, hf⟩ := Surface.exists_isBoundingPair_notMem
    (S.finite_marks.image _) (x := S.base i)
    (fun ⟨p, hp, hpe⟩ => S.base_notMem i ⟨p, hp, hpe⟩) h ha hb
  exact ⟨ea, eb, hab, hrange ▸ disjoint_singleton_right.2 hea,
    hrange ▸ disjoint_singleton_right.2 heb, hf⟩

end CGP.DecoratedSurface
