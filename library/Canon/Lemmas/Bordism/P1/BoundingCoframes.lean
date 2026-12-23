/-
Complex coframes on a bounding four-manifold with p₁-structure on the boundary.
-/
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.Bordism.P1.CollarData
import Canon.Lemmas.Bordism.P1.CoframePair

/-!
# Complex coframes on a bounding manifold

The trivialisation of the complexified tangent bundle of a four-manifold by the outward normal and a
p₁-structure on the boundary continues to two complex coframes with equal determinants, one of which
is a trivialisation at every point.

## Main results

* `BordismB.Bounding.exists_coframe_pair`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold

noncomputable section

namespace BordismB.Bounding

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (W : Bounding (𝓡 3) M o)

/-- **Two coframes with equal determinants** on a bounding manifold, the first of which is the given
trivialisation near the boundary; `l` interpolates between them. -/
theorem exists_coframe_pair {β : P1Lift o 0} (hβ : IsSmoothP1 β) {ν : W.carrier → ℂ}
    (hν : ∀ x, IsSmoothDensityAt boundingCorners ν x) (hν0 : ∀ x, ν x ≠ 0)
    (hνβ : ∀ p, p.1.1 0 < 1 →
      (Matrix.of fun i j => collarValue W β p (boundingBasis j) i).det = ν (W.collar p)) :
    ∃ (T T' : W.carrier → BoundingModel →L[ℝ] (Fin 4 → ℂ)) (U U' : Set W.carrier)
      (l : W.carrier → ℝ), IsOpen U ∧ IsOpen U' ∧ U ∪ U' = univ ∧
      (∀ x, IsSmoothCoframeAt boundingCorners T x) ∧
      (∀ x, IsSmoothCoframeAt boundingCorners T' x) ∧
      (∀ x ∈ U, (Matrix.of fun i j => T x (boundingBasis j) i).det = ν x) ∧
      (∀ x ∈ U', (Matrix.of fun i j => T' x (boundingBasis j) i).det = ν x) ∧
      ContMDiff boundingCorners 𝓘(ℝ) ∞ l ∧ tsupport (fun x => 1 - l x) ⊆ U ∧ tsupport l ⊆ U' ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → (∀ᶠ y in 𝓝 (W.collar p), l y = 0) ∧
        ∀ w, T (W.collar p) w = collarValue W β p w := by
  have := W.compactSpace_boundary
  have hcont := W.isLocalDiffeomorph_collar.contMDiff.continuous
  obtain ⟨T₀, hT₀, hT₀β⟩ : ∃ T₀ : W.carrier → BoundingModel →L[ℝ] (Fin 4 → ℂ),
      (∀ x ∈ range W.collar, IsSmoothCoframeAt boundingCorners T₀ x) ∧
      ∀ p w, T₀ (W.collar p) w = collarValue W β p w := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨0, fun x ⟨p, _⟩ => hM.elim p.2, fun p => hM.elim p.2⟩
    obtain ⟨Φ, Ψ, hΦ, hΦc⟩ := (collarData (P1Lift.isSmoothFamily_const_iff.2 hβ)
      ).exists_pushforward W.isLocalDiffeomorph_collar W.injective_collar
    refine ⟨Φ, fun x hx => (hΦ x hx).1, fun p w => ?_⟩
    have hi := isInvertible_mfderiv (W.isLocalDiffeomorph_collar p)
    have h := DFunLike.congr_fun (hΦc p).1
      ((show BoundingModel →L[ℝ] BoundingModel from mfderiv boundingCorners boundingCorners
        W.collar p).inverse w)
    refine Eq.trans ?_ h
    exact congrArg (Φ (W.collar p)) (hi.self_apply_inverse w).symm
  obtain ⟨T, T', U, U', l, hU, hU', hUU, hT, hT', hTU, hTU', hl, hl1, hl0, hC⟩ :=
    Manifold.exists_coframe_pair (b := boundingBasis) hν hν0 (T₀ := T₀)
      (C := W.collar '' {p | halfLineCoord p.1 ≤ 1 / 2})
      (N := W.collar '' {p | halfLineCoord p.1 < 1}) (isClosed_image_halfLineCoord_le hcont _)
      (W.isLocalDiffeomorph_collar.isLocalHomeomorph.isOpenMap _
        (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
      (image_mono fun p hp => lt_of_le_of_lt (show halfLineCoord p.1 ≤ 1 / 2 from hp) (by norm_num))
      (fun x hx => hT₀ x (image_subset_range _ _ hx)) (by
        rintro _ ⟨p, hp, rfl⟩
        rw [← hνβ p hp, coframeDet]
        simp only [hT₀β])
  exact ⟨T, T', U, U', l, hU, hU', hUU, hT, hT', hTU, hTU', hl, hl1, hl0, 1 / 2, by norm_num,
    fun p hp => ⟨(hC _ ⟨p, le_of_lt hp, rfl⟩).2, fun w => by
      rw [(hC _ ⟨p, le_of_lt hp, rfl⟩).1, hT₀β]⟩⟩

end BordismB.Bounding

end
