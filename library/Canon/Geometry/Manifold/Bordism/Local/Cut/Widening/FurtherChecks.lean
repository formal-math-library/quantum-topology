import Canon.Geometry.Manifold.Bordism.Local.Cut
import Mathlib.Topology.Maps.Proper.CompactlyGenerated


open CategoryTheory

namespace StructuredManifoldSite.FEmb.FurtherChecks

variable {S : StructuredManifoldSite} {d : ℕ} {X : S.FEmb d} {m : Multisimplex d}

theorem isProperMap_domRestrict_iff (s : Set X.redTotal) :
    IsProperMap (s.domRestrict X.redProj) ↔
      ∀ K : Set X.redBase, _root_.IsCompact K → _root_.IsCompact (s ∩ X.redProj ⁻¹' K) := by
  rw [isProperMap_iff_isCompact_preimage]
  have hc : Continuous (s.domRestrict X.redProj) :=
    (ContMDiffMap.contMDiff X.redProj).continuous.comp continuous_subtype_val
  have himg : ∀ K : Set X.redBase,
      ((↑) : s → X.redTotal) '' (s.domRestrict X.redProj ⁻¹' K) = s ∩ X.redProj ⁻¹' K := by
    intro K
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hs, hK⟩
      exact ⟨⟨x, hs⟩, hK, rfl⟩
  constructor
  · rintro ⟨-, h⟩ K hK
    rw [← himg]
    exact (h hK).image continuous_subtype_val
  · intro h
    refine ⟨hc, fun K hK => ?_⟩
    rw [Subtype.isCompact_iff, himg]
    exact h K hK

theorem isCompact_iff_forall_isCompact_inter_preimage (C : X.CutGrid m) :
    C.IsCompact ↔ ∀ j j' : ∀ i, Fin ((m i).len + 1), (∀ i, j i ≤ j' i) →
      ∀ K : Set X.redBase, _root_.IsCompact K →
        _root_.IsCompact (C.closedRegion Finset.univ j j' ∩ X.redProj ⁻¹' K) := by
  unfold CutGrid.IsCompact
  exact forall₂_congr fun _ _ => imp_congr_right fun _ => isProperMap_domRestrict_iff _

end StructuredManifoldSite.FEmb.FurtherChecks
