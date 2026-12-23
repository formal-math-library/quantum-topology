/-
A relative cycle of a compact oriented 4-manifold and the cycle which it bounds.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Survival.BoundaryCycle
import Canon.Lemmas.MixedLemmas.HalfSolvable.EvenNumber

/-!
# Oriented fillings

A compact oriented 4-manifold has a relative cycle that represents the orientation on the compact
subsets of the interior; its boundary is a cycle which represents an orientation of the boundary.

## Main results

* `TopManifold.exists_orientedFilling`.
-/

open AlgebraicTopology FarTopology.Rank Set Topology

noncomputable section

namespace TopManifold

/-- **Oriented fillings.**  A relative cycle of a compact oriented 4-manifold represents the
orientation in the interior, and its boundary orients the boundary. -/
theorem exists_orientedFilling {V W : Type} [TopologicalSpace V] [T2Space V] [TopologicalSpace W]
    [CompactSpace W] (hW : IsTopologicalManifold 4 W) (o : Orientation 4 W) {i : C(V, W)}
    (hi : IsEmbedding i) (hir : range i = boundary 4 W) :
    ∃ (O : singularChain V 3 → V → Prop) (O' : singularChain ↥(manifoldInterior 4 W) 4 →
      ↥(manifoldInterior 4 W) → Prop) (w : singularChain W 4) (m : singularChain V 3),
      IsOrientation O ∧ IsOrientation O' ∧
      singularChainBoundary W 4 w = singularChainPush 3 i m ∧ singularChainBoundary V 3 m = 0 ∧
      IsOrientedFundamentalChain O univ m ∧ ∀ K : Set ↥(manifoldInterior 4 W), IsCompact K →
        ∀ μ, IsOrientedFundamentalChain O' K μ → HomologousRel (Subtype.val '' K)ᶜ w
          (singularChainPush 4 ⟨Subtype.val, continuous_subtype_val⟩ μ) := by
  have := hW.t2Space
  obtain ⟨O', hO', hO'o⟩ := o.exists_isOrientation hW
  obtain ⟨w, hw, hwo⟩ := MixedLemmas.exists_relativeCycle (n := 3) hW o
  have hwO : ∀ K : Set ↥(manifoldInterior 4 W), IsCompact K → ∀ μ,
      IsOrientedFundamentalChain O' K μ → HomologousRel (Subtype.val '' K)ᶜ w
        (singularChainPush 4 ⟨Subtype.val, continuous_subtype_val⟩ μ) := fun K hK μ hμ =>
    hwo K hK μ hμ.1 fun p hp => ((hO'o μ p).1 (hμ.2 p hp)).2
  let ι : C(↥(manifoldInterior 4 W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hz : IsRhoInvariant.IsRelativeFundamentalCycle w := by
    refine ⟨hw, fun x hx c hc => ?_⟩
    set p : ↥(manifoldInterior 4 W) := ⟨x, hx⟩
    have himg : ι '' {p} = {x} := image_singleton
    obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' (isCompact_singleton (x := p))
    obtain ⟨c', hc', hcc⟩ := exists_homologousRel_singularChainPush hι (K := {p})
      (by rw [himg]; exact isClosed_singleton) c (by rwa [himg])
    obtain ⟨m, hm⟩ := hO'.exists_homologousRel_zsmul (by norm_num) (hz.2 p rfl) c' hc'
    have hm' := hm.singularChainPush_compl hι.injective
    have hwz := hwO _ isCompact_singleton z hz
    rw [show Subtype.val '' {p} = {x} from himg] at hwz
    rw [himg, map_zsmul] at hm'
    rw [himg] at hcc
    obtain ⟨w', u', hu', hw'⟩ := ((hcc.trans hm').trans (hwz.symm.zsmul m)).symm
    exact ⟨m, w', u', hu', hw'⟩
  obtain ⟨m, hm, hdm, hgen⟩ := exists_boundaryCycle hW hi hir hz
  obtain ⟨O, hO, hmO⟩ := exists_orientation_boundaryCycle hi hir hdm hgen
  exact ⟨O, O', w, m, hO, hO', hm.symm, hdm, hmO, hwO⟩

end TopManifold
