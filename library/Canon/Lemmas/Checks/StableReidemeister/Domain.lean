/-
Compact parts of an open oriented surface lie in compact surfaces with boundary.
-/
import Canon.Lemmas.Checks.StableReidemeister.Relation
import Canon.Lemmas.Surface.OddCut.Domain

/-!
# Compact domains

A compact subset of an oriented surface without boundary lies in the interior of a compact
surface with smooth boundary embedded in it: a sublevel set of a proper function at a regular
value.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.StableReidemeister

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M]

/-- **Compact sets lie in compact surfaces with boundary.**  Every compact subset of an oriented
surface without boundary lies in the image of the interior of a compact oriented surface under an
orientation preserving embedding. -/
theorem exists_isOrientedEmbedding_of_isCompact (o : Manifold.Orientation (𝓡∂ 2) M) {K : Set M}
    (hK : IsCompact K) :
    ∃ (W : CompactSurface) (j : W.carrier → M), IsOrientedEmbedding W.orientation o j ∧
      K ⊆ j '' (𝓡∂ 2).interior W.carrier := by
  obtain ⟨f, hf, hproper, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡∂ 2) (F := M)
      fun x => BoundarylessManifold.isInteriorPoint' x
  obtain ⟨c₀, hc₀⟩ := (hK.image hf.continuous).bddAbove
  obtain ⟨c, hc, hregc⟩ := hreg c₀
  obtain ⟨D⟩ := Surface.nonempty_levelCollar o hf hproper hregc
  obtain ⟨W, j, h1, h2, -, h4, h5, ε, hε, h6⟩ :=
    D.exists_bordism_preimage_Iic_collar hf.continuous (hproper c)
  refine ⟨⟨W.carrier, W.orientation⟩, j, ⟨h1, h2, fun w => ?_⟩, fun x hx => ?_⟩
  · by_cases hw : w ∈ (𝓡∂ 2).interior W.carrier
    · exact (h4 w hw).2
    · have hb : w ∈ (𝓡∂ 2).boundary W.carrier := by
        rw [← ModelWithCorners.compl_interior]
        exact hw
      rw [W.boundary_eq] at hb
      rcases hb with ⟨p, -, -⟩ | ⟨p, hp, rfl⟩
      · exact isEmptyElim p.2
      · have hp' : p.1.1 0 = 0 := hp
        have e1 : ∀ᶠ q : EuclideanHalfSpace 1 × D.L.carrier in 𝓝 p, q.1.1 0 < ε := by
          have hcont : Continuous fun q : EuclideanHalfSpace 1 × D.L.carrier => q.1.1 0 :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
              (continuous_subtype_val.comp continuous_fst)
          exact (isOpen_lt hcont continuous_const).mem_nhds (hp'.trans_lt hε)
        have h7 : (BordismB.halfLine.prod D.L.orientation).PreservesAt (-o) (j ∘ W.outCollar) p :=
          (D.preservesAt_β_neg p (by rw [hp']; exact D.δ_pos)).congr_of_eventuallyEq
            (e1.mono fun q hq => (h6 q hq).symm)
        exact Manifold.Orientation.preservesAt_neg_neg_iff.1
          ((W.reverses_outCollar p).of_comp_right h7 ((h1 _).mdifferentiableAt (by simp))
            ((W.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp)))
  · rw [h5]
    exact (hc₀ (mem_image_of_mem f hx)).trans_lt hc

end Checks.StableReidemeister
