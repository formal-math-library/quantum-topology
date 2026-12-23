/-
The function of a node which carries a knot is adapted to the knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotHeight
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotTangent

/-!
# The adapted function of a node which carries a knot

A flow with one source and one sink which carries a smoothly embedded knot has a Morse function
which rises along both arcs of the knot and is cut by the middle surface.

## Main results

* `FloerAnalysis.exists_isKnotHeight_isSplitting`: that function.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis

open Canon

variable {M : ClosedOrientedManifold 3}

/-- The middle surface of a flow carrying a knot cuts a Morse function which is adapted to the
knot, for which the field of the flow is gradient-like. -/
theorem exists_isKnotHeight_isSplitting {H : HeegaardFlow M} (m : H.MiddleSurface)
    {K : Circle → M.carrier} (hcK : H.toLinearZeroFlow.CarriesKnot K)
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) :
    ∃ f h : M.carrier → ℝ, IsMorseFunction (𝓡 3) f ∧ IsKnotHeight K f ∧
      IsGradientLike f H.field ∧ IsSplitting f H.field h ∧ {x | h x < 0} = m.lowSide := by
  obtain ⟨f, h, hf, hg, hcut, hsign, hlo, hhi, hidx, hval, hmorse⟩ := m.exists_isGradientLike_cut
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i := fun p hp =>
    (hmorse p hp).imp fun i hi => hi.choose_spec.1
  have h0 : f (K 1) = 0 := by simpa using (hval 0 _ hcK.source_mem).2
  have h3 : f (K (-1)) = 3 := by simpa using (hval 3 _ hcK.sink_mem).2
  have hend : ∀ {i : ℕ} {p : M.carrier}, p ∈ H.zeros i → ∀ v, v ≠ 0 →
      ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)),
        chartHessian (𝓡 3) f p v v = ∑ l, 2 * morseSign i l * A v l * A v l ∧
          ∃ l, A v l ≠ 0 := fun {i p} hp v hv => by
    obtain ⟨j, ψ, hj, hψ⟩ := hmorse p (hval i p hp).1
    obtain rfl := LinearZeroFlow.eq_of_mem_zeros hp hj
    obtain ⟨A, hA⟩ := hψ.exists_chartHessian_eq
    refine ⟨A, hA v v, ?_⟩
    by_contra! hall
    exact hv (A.map_eq_zero_iff.1 (PiLp.ext fun l => by simpa using hall l))
  refine ⟨f, h, hf, ⟨hf.1, fun θ hθ => ?_, (hval 0 _ hcK.source_mem).1,
    (hval 3 _ hcK.sink_mem).1, fun v hv => ?_, fun v hv => ?_⟩, hg, ⟨⟨H.contMDiff_field,
    fun p hp => ?_, hg.2.1⟩, hcut, fun p hp => ?_⟩, ?_⟩
  · exact sin_mul_deriv_height_pos hcK hK hf.1 hg hcrit (by rw [h0, h3]; norm_num) hθ
  · obtain ⟨A, hA, l, hl⟩ := hend hcK.source_mem v hv
    rw [hA]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨l, Finset.mem_univ l, ?_⟩
    · simp [morseSign, mul_assoc, mul_self_nonneg]
    · simp [morseSign, mul_assoc, mul_self_pos.2 hl]
  · obtain ⟨A, hA, l, hl⟩ := hend hcK.sink_mem v hv
    rw [hA]
    refine Finset.sum_neg' (fun j _ => ?_) ⟨l, Finset.mem_univ l, ?_⟩
    · simp [morseSign, mul_assoc, mul_self_nonneg]
    · simp [morseSign, mul_assoc, mul_self_pos.2 hl]
  · exact LinearZeroFlow.field_eq_zero (hcrit p hp).choose_spec
  · obtain ⟨i, ψ, hi, hψ⟩ := hmorse p hp
    rw [hψ.isLowCritical_iff (hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)), hidx i p hi]
  · ext x
    by_cases hx : x ∈ range m.collar
    · obtain ⟨⟨p, s⟩, rfl⟩ := hx
      refine (hsign p s).1.trans ⟨fun hs => .inr ⟨(p, s), ⟨mem_univ p, hs⟩, rfl⟩, ?_⟩
      rintro (h' | ⟨z, hz, e⟩)
      · exact absurd ⟨_, rfl⟩ (m.mem_lowGraph_union_highGraph_iff.1 (.inl h'))
      · obtain rfl := m.injective e
        exact hz.2
    · rcases m.mem_lowGraph_union_highGraph_iff.2 hx with hl | hh
      · exact iff_of_true (hlo x hl) (.inl hl)
      · refine iff_of_false (hhi x hh).asymm ?_
        rintro (h' | ⟨z, -, rfl⟩)
        · exact disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph
            H.hasBranchesToExtrema) h' hh
        · exact hx ⟨z, rfl⟩

end FloerAnalysis

end
