import Canon.Lemmas.Disproofs.FactorizationHomology.EndlessKnotting
import Canon.Lemmas.Disproofs.FactorizationHomology.TrochoidCovering
import Canon.Lemmas.Disproofs.FactorizationHomology.TrochoidRetraction
import Canon.Lemmas.Disproofs.FactorizationHomology.TrochoidSectors
import Canon.Lemmas.Disproofs.FactorizationHomology.TrochoidTube

/-!
# A finitary manifold that is not contractible at infinity

The telescope of a thin tube around the trochoid is a finitary manifold of dimension three.  It is
not contractible at infinity, since the complement of the trochoid in the one-point compactification
of the solid torus is not simply connected.

## Main result

* `Disproofs.Trochoid.exists_isFinitaryManifold_not_contractibleAtInfinity`.
-/

open Set Topology OnePoint

namespace Disproofs.Trochoid

/-- There is a finitary manifold of dimension three that is not contractible at infinity. -/
theorem exists_isFinitaryManifold_not_contractibleAtInfinity :
    ∃ (M : Type) (_ : TopologicalSpace M), FactorizationHomology.IsFinitaryManifold 3 M ∧
      ¬ ContractibleAtInfinity M := by
  obtain ⟨x, γ, hγ, hγ'⟩ := exists_not_homotopic_refl
  choose c hc using fun s => OnePoint.ne_infty_iff_exists.1 (hγ s)
  have hcc : Continuous c := by
    rw [isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (continuous_subtype_val.comp γ.continuous).congr fun s => (hc s).symm
  obtain ⟨g, hg, hgK, hgO, hgA⟩ := exists_tube (O := (range c)ᶜ)
    (isCompact_range hcc).isClosed.isOpen_compl (by
      rintro _ hv ⟨s, rfl⟩
      exact (γ s).2 ⟨c s, hv, hc s⟩)
  obtain ⟨M, _, ι, _, hι, hs, hu⟩ := exists_telescope hg
  obtain ⟨r, Q, hr, hrK, hQ, hrQ⟩ := exists_retraction
  exact ⟨M, _, isFinitaryManifold_telescope hgA hι hs hu,
    not_contractibleAtInfinity_of_telescope hι hs hu (isCompact_singleton.prod isCompact_univ) hgK
      hQ hr.continuousOn hrK hrQ γ (fun s => ⟨c s, fun h => hgO h ⟨s, rfl⟩, hc s⟩) hγ'⟩

end Disproofs.Trochoid

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
