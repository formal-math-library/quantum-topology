/-
Compressing a sheet in a piece whose spheres bound balls.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CompressionDisc

/-!
# Compressing a sheet in a piece whose spheres bound balls

Let a disc in the interior of a piece whose spheres bound balls lie in a regular level, with rim in
a sheet that is transversal to the level near the disc.  Then the sheet can be compressed along a
disc in the level and relieved of spheres, in any manifold, by a lift that vanishes on the edge:
the Euler characteristic does not fall, and the new sheet meets the level only in old points,
fewer of them.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_compressed_of_spheresBoundBalls`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- In a piece whose spheres bound balls a sheet is compressed along a disc in a regular level and
relieved of spheres, by a lift that vanishes on the edge. -/
theorem IsSheet.exists_compressed_of_spheresBoundBalls (hN : IsOrientableManifold 3 N)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x})
    (hφ : P.IsSheet φ) (hfree : SphereFree (P.sheet φ)) {O : Set N} (hO : IsOpen O)
    (hOP : ∀ x ∈ O, 0 < P.height x) {G : N → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0) {g : ℂ → N} (hg : IsDiscMap g)
    (hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O ∧ G (g z) = 0)
    (hrim : ∀ z ∈ sphere (0 : ℂ) 1, φ (g z) = 1)
    (hind : ∀ x ∈ O, G x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, (φ y).im)) x)) :
    ∃ φ' : N → ℂ, P.IsSheet φ' ∧ SphereFree (P.sheet φ') ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      EqOn φ' φ P.edge ∧ (∀ x ∈ P.sheet φ', (x ∈ O → G x = 0) → φ' =ᶠ[𝓝 x] φ) ∧
      (∃ x ∈ O, G x = 0 ∧ φ x = 1 ∧ φ' x ≠ 1) ∧
      ∃ θ : N → ℝ, ContinuousOn θ P.side ∧ EqOn θ 0 P.edge ∧
        ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ) := by
  classical
  obtain ⟨W, H₁, n, s, φ₀, hW, hWO, hH₁, hs, hW1, hφW, hφ₀, hφ₀i, hrange, hrim₀, hreg₁, hind₁⟩ :=
    hφ.exists_turn_disc hO hOP hG hdG hg hgO hrim hind
  obtain ⟨c, f, hc, hf, hcφ, hcH, hcW⟩ :=
    exists_chart_of_turn hW hWO hG hdG hH₁ hφ₀ hφ₀i hrange hrim₀ hreg₁ hind₁
  obtain ⟨φ₁, η, K, hφ₁sheet, hK, hKc, hedgeK, hfar, hη, hη0, hφ₁η, hS₁, hc'⟩ :=
    hφ.exists_compressedMap hW (fun x hx => hOP x (hWO hx)) hs hH₁ hW1 hφW hreg₁ hc hf hcH hcW
  let := spaceHalfCharts N
  have hKe : Disjoint K P.edge := disjoint_right.2 fun x hx => hedgeK x hx
  have hχ := hφ.eulerCharacteristic_le_compressed hN hfree hφ₁sheet hc' hS₁ hK hKc hKe
    fun x hx => by
      have h1 := (hfar x hx).eq_of_nhds
      exact ⟨fun h => ⟨h.1, h1 ▸ h.2⟩, fun h => ⟨h.1, h1.trans h.2⟩⟩
  have hsrc : ∀ q : closedBall (0 : E2) 1, ((q : E2), (0 : ℝ)) ∈ c.source := fun q =>
    hc.mem_source (p := ((q : E2), (0 : ℝ)))
      ((mem_closedBall_zero_iff.1 q.2).trans_lt one_lt_two)
      (show |(0 : ℝ)| < 1 by rw [abs_zero]; exact one_pos)
  -- nothing of the level is left near the disc
  have hlevel : ∀ x ∈ c.target, G x = 0 → φ₁ x ≠ 1 := fun x hxt hxG h => by
    have hp := c.map_target hxt
    have h0 : ‖(c.symm x).1‖ ^ 2 = compressionProfile (c.symm x).2 := by
      rw [← IsCompressionChart.mem_compressed_iff (S := P.sheet φ) hp, c.right_inv hxt, ← hS₁]
      exact ⟨(hOP x (hWO (hcW hxt))).le, h⟩
    have hn := norm_nonneg (c.symm x).1
    rcases lt_or_ge (H₁ x) 0 with hneg | hpos
    · have h1 : ¬ ‖(c.symm x).1‖ ≤ 1 := fun hle =>
        ((hcH _ hp).2 hle).not_gt (by rwa [c.right_inv hxt])
      nlinarith [compressionProfile.le_one (c.symm x).2, not_le.1 h1]
    · obtain ⟨q, hq⟩ := hrange.ge ⟨hcW hxt, hxG, hpos⟩
      rw [← hcφ q] at hq
      have h1 := congrArg c.symm hq
      rw [c.left_inv (hsrc q)] at h1
      rw [← h1] at h0
      simp only [compressionProfile.apply_zero] at h0
      nlinarith
  obtain ⟨φ₂, hφ₂, hfree₂, hsheet₂, hedge₂, hev₂, θ₂, hθ₂c, hθ₂p, hθ₂⟩ := 
    hφ₁sheet.exists_sphereFree_of_spheresBoundBalls hB
  refine ⟨φ₂, hφ₂, hfree₂, ?_, fun x hx => (hedge₂ hx).trans (hfar x (hedgeK x hx)).eq_of_nhds,
    fun x hx hxG => ?_, ?_, fun x => η x + θ₂ x, hη.continuousOn.add hθ₂c,
    fun x hx => by simp [hη0 x (hedgeK x hx), hθ₂p hx], fun x hx => ?_⟩
  · rw [hsheet₂]
    exact hχ
  · refine (hev₂ x hx).trans (hfar x fun hxK => ?_)
    have hxt := hKc hxK
    exact hlevel x hxt (hxG (hWO (hcW hxt)))
      ((hev₂ x hx).eq_of_nhds.symm.trans hx.2)
  · let q : closedBall (0 : E2) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨hq1, hq2, -⟩ := hrange.le ⟨q, rfl⟩
    have hqt : φ₀ q ∈ c.target := by
      rw [← hcφ q]
      exact c.map_source (hsrc q)
    refine ⟨φ₀ q, hWO hq1, hq2, ?_, fun h => ?_⟩
    · rw [hφW _ hq1, (hrim₀ q).2 (by simp [q]), mul_zero, add_zero,
        show 2 * π * (n : ℝ) = n * (2 * π) by ring, Circle.exp_int_mul_two_pi, Circle.coe_one]
    have hm : φ₀ q ∈ P.sheet φ₂ := ⟨(hOP _ (hWO hq1)).le, h⟩
    exact hlevel _ hqt hq2 ((hev₂ _ hm).eq_of_nhds.symm.trans h)
  · rw [hθ₂ x hx, hφ₁η x, Circle.exp_add, Circle.coe_mul, mul_assoc]

end Canon.Sutured.Piece

end
