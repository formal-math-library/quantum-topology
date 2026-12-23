/-
A handle of index one is determined by its belt.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.BeltPieces
import Canon.Lemmas.BordismPresentation.Generation.Handle.TubeIsotopy
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandleEnds

/-!
# Naturality of belts

If a diffeomorphism of surfaces carries the belt of one handle of index one to a circle isotopic
to the belt of another, then the first handle followed by the diffeomorphism is the second one
preceded by the class of a diffeomorphism of the incoming surfaces.  The isotopy is improved to
carry tube to tube, the handles are then homeomorphic relative to the outgoing end, and the
homeomorphism is smoothed.

## Main results

* `BordismPresentation.Handle.exists_eq_comp_of_hasBelt`: naturality of belts.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Topology CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Handle

open Generation

variable {L L' M M' : ClosedOrientedManifold 2} {W : BordismB L M} {W' : BordismB L' M'}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}

/-- Every component of a handle of index one meets the outgoing end. -/
theorem IsHandlePieces.exists_outEnd_mem_connectedComponent (H : IsHandlePieces W d e h)
    (w : W.carrier) : ∃ y, W.outEnd y ∈ connectedComponent w := by
  have hball : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  obtain ⟨y₀, hy₀⟩ := (H.mem_range_outEnd_iff
    (0, ⟨EuclideanSpace.single 0 1, by simp⟩)).2 (by simp)
  have hh : ∀ q, W.outEnd y₀ ∈ connectedComponent (h q) := fun q => by
    rw [hy₀]
    exact (isPreconnected_range H.continuous).subset_connectedComponent ⟨q, rfl⟩ ⟨_, rfl⟩
  rcases (H.cover.symm ▸ mem_univ w : w ∈ range e ∪ range h) with ⟨⟨x, s⟩, rfl⟩ | ⟨q, rfl⟩
  swap
  · exact ⟨y₀, hh q⟩
  have hline : e (x, 1) ∈ connectedComponent (e (x, s)) :=
    (isPreconnected_range (H.cylinder.continuous.comp (continuous_const.prodMk continuous_id) :
      Continuous fun t : I => e (x, t))).subset_connectedComponent ⟨s, rfl⟩ ⟨1, rfl⟩
  rw [connectedComponent_eq hline]
  by_cases hx : ∀ i v, ‖v‖ < 1 → d i v ≠ x
  · obtain ⟨y, hy⟩ := H.mem_range_outEnd_top hx
    exact ⟨y, hy ▸ mem_connectedComponent⟩
  · push Not at hx
    obtain ⟨i, v, hv, rfl⟩ := hx
    exact ⟨y₀, H.apply_end i ⟨v, mem_closedBall_zero_iff.2 hv.le⟩ ▸ hh _⟩

/-- **Naturality of belts.** -/
theorem exists_eq_comp_of_hasBelt {c : Set M.carrier} {c' : Set M'.carrier}
    (hW : HasBelt W c) (hW' : HasBelt W' c') (Φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier)
    (hΦ : M.orientation.Preserves M'.orientation Φ)
    (hc : Surface.IsotopicWithCompactSupport (Φ '' c) c') :
    ∃ q : L ⟶ L', diffeoClasses 2 q ∧
      CategoryStruct.comp (X := L) (Y := M) (Z := M') (Hom.mk W) (Hom.ofDiffeo Φ hΦ) =
        CategoryStruct.comp (X := L) (Y := L') (Z := M') q (Hom.mk W') := by
  obtain ⟨d, e, h, H, hb⟩ := hW.exists_pieces
  obtain ⟨d', e', h', H', hb'⟩ := hW'.exists_pieces
  let W₁ := W.relabelOut Φ hΦ
  have hout₁ : ∀ y, W₁.outEnd (Φ y) = W.outEnd y := fun y => by
    show W.outCollar (_, Φ.symm (Φ y)) = _
    rw [Φ.symm_apply_apply]
    rfl
  have H₁ : IsHandlePieces W₁ d e h :=
    ⟨H.disc, ⟨H.cylinder.continuous, H.cylinder.injective, H.cylinder.apply_zero⟩,
      H.continuous, H.injective, H.cover, H.apply_end, H.meet⟩
  -- the tubes
  obtain ⟨τ, hτ, hband, hmid⟩ := H₁.exists_openTube
  obtain ⟨τ', hτ', hband', hmid'⟩ := H'.exists_openTube
  have hc₁ : τ '' (univ ×ˢ {0}) = Φ '' c := by
    refine (injective_outEnd W₁).image_injective (hmid.trans (hb.symm.trans ?_))
    rw [image_image]
    exact image_congr fun y _ => (hout₁ y).symm
  have hc₂ : τ' '' (univ ×ˢ {0}) = c' :=
    (injective_outEnd W').image_injective (hmid'.trans hb'.symm)
  -- an isotopy which carries tube to tube
  obtain ⟨g, hgc, hg0, -, hg1⟩ := hc
  obtain ⟨k, hkc, hk0, -, hk1⟩ := isotopicWithCompactSupport_tube
    ((g 1).isOpenEmbedding.comp hτ) hτ' (by rw [image_comp, hc₁, hg1, hc₂])
  let γ : I → M'.carrier ≃ₜ M'.carrier := fun t => (g t).trans (k t)
  have hγc : Continuous fun p : I × M'.carrier => γ p.1 p.2 :=
    hkc.comp (continuous_fst.prodMk hgc)
  have hT : γ 1 '' (W₁.outEnd ⁻¹' range h) = W'.outEnd ⁻¹' range h' := by
    rw [← hband, ← hband', ← image_comp (γ 1), ← hk1, ← image_comp (k 1)]
    rfl
  obtain ⟨ψ, hψ⟩ := H₁.exists_homeomorph_of_tube H' (γ 1) hT
  -- the isotopy is absorbed in the collar
  let Θ : I × M'.carrier ≃ₜ I × M'.carrier :=
    (Continuous.homeoOfEquivCompactToT2
      (f := (Equiv.refl I).prodShear fun t => (γ t).toEquiv)
      (continuous_fst.prodMk hγc)).symm
  have hΘ : ∀ p, Θ p = (p.1, (γ p.1).symm p.2) := fun p => rfl
  obtain ⟨G, hG, -⟩ := exists_homeomorph_of_end_isotopy W'.isOpenEmbedding_outCollar Θ
    (fun p => by rw [hΘ]) (fun y => by rw [hΘ]; simp [γ, hg0, hk0]) one_pos
  have hψ' : ∀ y, (ψ.trans G) (W₁.outEnd y) = W'.outEnd y := fun y => by
    show G (ψ (W₁.outEnd y)) = _
    rw [hψ]
    refine (hG _).trans (congrArg (fun z => W'.outCollar (Manifold.halfLineMk 0, z)) ?_)
    rw [hΘ]
    exact (γ 1).symm_apply_apply y
  -- smoothing, read backwards
  obtain ⟨q, hq, hqe⟩ := exists_eq_comp_of_homeomorph (W := W'.reverse) (W' := W₁.reverse)
    (ψ.trans G).symm
    (fun y => (ψ.trans G).symm_apply_eq.2 (hψ' y).symm)
    (fun w => H'.exists_outEnd_mem_connectedComponent w)
  refine ⟨Hom.reverse q, hq.reverse, ?_⟩
  have h₁ := congrArg Hom.reverse hqe
  rw [Hom.reverse_comp_eq, Hom.reverse_mk, Hom.reverse_mk, BordismB.reverse_reverse,
    BordismB.reverse_reverse] at h₁
  rw [← h₁]
  exact Hom.mk_comp_ofDiffeo W Φ hΦ

end BordismPresentation.Handle
