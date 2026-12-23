/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Family
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Translate
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Moved
import Canon.Lemmas.Knot.SumPrinciple.GermNormalisation
import Canon.Lemmas.Knot.StereographicParallel
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# The kept strands of a drawing and the drawing of their word

A diffeomorphism of the sphere, at rest high above the pages, carries the drawn arcs and coupons of
the kept slots of a word to those of the word of the kept letters; about the angle `0` it keeps
pages and heights.

## Main results

* `ShortProofs.SurgeryHQFT.exists_sphereDiffeo_dropWord`: the diffeomorphism.
-/

open Set Function Braid Braid.ClosedBraid IsotopyExtension
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- A radial line that is carried into itself, fixed near the axis and far away, covers it. -/
private theorem exists_radius {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : Continuous ψ) {R : ℝ} (hfar : ∀ x, R ≤ ‖x‖ → ψ x = x)
    (haxis : ∀ x, x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 9 → ψ x = x) {θ z : ℝ}
    (hline : ∀ t, 0 < t → ∃ q, ψ (cyl (t, z) θ) = cyl (q, z) θ) {a : ℝ} (ha : 0 < a) :
    ∃ t, 0 < t ∧ ψ (cyl (t, z) θ) = cyl (a, z) θ := by
  have hnear : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → ψ (cyl (t, z) θ) = cyl (t, z) θ := fun t h₀ h => by
    refine haxis _ ?_
    have : (cyl (t, z) θ) 0 ^ 2 + (cyl (t, z) θ) 1 ^ 2 = t ^ 2 := by
      simp [cyl]
      linear_combination t ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [this]
    nlinarith
  by_cases h₁ : a ≤ 1 / 3
  · exact ⟨a, ha, hnear a ha.le h₁⟩
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => x 0 * Real.cos θ + x 1 * Real.sin θ
  have hg : ∀ t : ℝ, g (cyl (t, z) θ) = t := fun t => by
    simp [g, cyl]
    linear_combination t * Real.cos_sq_add_sin_sq θ
  set T : ℝ := max a |R| with hT
  have hTfix : ψ (cyl (T, z) θ) = cyl (T, z) θ := by
    refine hfar _ ?_
    have h₂ : |g (cyl (T, z) θ)| ≤ ‖cyl (T, z) θ‖ := by
      rw [hg, EuclideanSpace.norm_eq, abs_of_nonneg ((abs_nonneg R).trans (le_max_right _ _))]
      refine Real.le_sqrt_of_sq_le ?_
      simp [cyl, Fin.sum_univ_three]
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg z]
    rw [hg] at h₂
    linarith [le_max_right a |R|, le_abs_self T, le_abs_self R]
  have hc : Continuous fun t : ℝ => g (ψ (cyl (t, z) θ)) := by
    have : Continuous fun t : ℝ => cyl (t, z) θ := by
      unfold cyl
      fun_prop
    have := hψ.comp this
    simp only [g]
    fun_prop
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc
    (show (1 / 3 : ℝ) ≤ T from le_trans (le_of_not_ge h₁) (le_max_left _ _)) hc.continuousOn
    (show a ∈ Icc (g (ψ (cyl (1 / 3, z) θ))) (g (ψ (cyl (T, z) θ))) by
      rw [hnear _ (by norm_num) le_rfl, hTfix, hg, hg]
      exact ⟨le_of_not_ge h₁, le_max_left _ _⟩)
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  obtain ⟨q, hq⟩ := hline t ht₀
  refine ⟨t, ht₀, ?_⟩
  simp only [hq, hg] at e
  rw [hq, e]

variable {n n' : ℕ} {K : Fin n → Bool}

/-- **From the kept strands to the drawing of their word**: a diffeomorphism of the sphere, at rest
high above, carries the drawn boxes of kept slots to those of the word of kept letters and keeps
pages and heights about the angle `0`. -/
theorem exists_sphereDiffeo_dropWord (w : List (Fin (n - 1) × Bool)) (hn : slotRank K n = n')
    (hinv : ∀ k, K (strandPerm w k) = K k) :
    ∃ Ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 → Ξ (Knot.stereoInv p) = Knot.stereoInv p) ∧
      (∀ (i : Fin n') (r : ℕ), ∀ q ∈ box, Ξ (Knot.stereoInv (drawnArc w (keptSlot hn i) r q)) =
        Knot.stereoInv (drawnArc (dropWord n' w K) i r q)) ∧
      (∀ (i : Fin n') (r : ℕ), 0 < r →
        (∀ j < r, ∃ h : i.val + j < n',
          (keptSlot hn ⟨i.val + j, h⟩).val = (keptSlot hn i).val + j) →
        ∀ q ∈ box, Ξ (Knot.stereoInv (drawnCoupon n (keptSlot hn i) r q)) =
          Knot.stereoInv (drawnCoupon n' i r q)) ∧
      (∀ (i : Fin n') (θ : ℝ) (v : ℂ), Complex.normSq v ≤ 1 / 16 →
        Ξ (Knot.stereoInv (spacePoint n (drawnPoint w (keptSlot hn i) θ + v) θ)) =
          Knot.stereoInv (spacePoint n' (drawnPoint (dropWord n' w K) i θ + v) θ)) ∧
      ∀ θ, |θ| ≤ Real.pi / 2 → ∀ z : ℂ, z.re < n' → ∃ q : ℂ, q.re < n ∧ q.im = z.im ∧
        Ξ (Knot.stereoInv (spacePoint n q θ)) = Knot.stereoInv (spacePoint n' z θ) := by
  obtain ⟨H, hH, ⟨R, hfar⟩, hhigh, haxis, hdisc, hrun, hpage⟩ :=
    exists_isotopy_translate_strands (strandPerm (dropWord n' w K)) (keptFamily hn w) (keptPlace hn)
      (contDiff_keptFamily hn w hinv) (keptFamily_add_two_pi hn w)
      (fun u i θ => (keptFamily_mem hn w u i θ).1) (fun u i θ => (keptFamily_mem hn w u i θ).2)
      (fun u θ _ _ hij => one_le_keptFamily_dist hn w u hij θ)
      (fun u i _ hθ => keptFamily_of_abs_le hn w hinv u i hθ)
  obtain ⟨D, hD⟩ := FieldTheoryResults.Orbifold.exists_diffeomorph_of_isotopy hH
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := isCompact_closedBall _ _
  have hDK : ∀ x, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R → D x = x := fun x hx =>
    (hD x).trans (hfar 1 x (le_of_lt (by simpa using hx)))
  have hΞ : ∀ p, Knot.stereoExtendDiffeo D hK hDK (Knot.stereoInv p) =
      Knot.stereoInv (H 1 p) := fun p => by
    rw [Knot.stereoExtendDiffeo_apply, Knot.stereoExtend_stereoInv, hD]
  refine ⟨Knot.stereoExtendDiffeo D hK hDK, ?_, fun p hp => ?_, fun i r q hq => ?_,
    fun i r hr hsucc q hq => ?_, fun i θ v hv => ?_, fun θ hθ z hz => ?_⟩
  · refine preserves_stereoExtendDiffeo hK hDK
      (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun y =>
        Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    rw [show (D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = H 1 from funext hD]
    exact hH.det_pos 1 y
  · rw [hΞ, hhigh 1 p (hp.trans (le_abs_self _))]
  · obtain ⟨h1, -, h3⟩ := hq
    rw [hΞ]
    set θ := drawnAngle r (1 - q.2.1)
    let v : ℝ × ℝ := (-((q.1 - 1 / 2) / 4), q.2.2 / 8)
    have hpt : ∀ (m : ℕ) (y : ℂ), spacePoint m
        (y + (((q.1 - 1 / 2) / 4 : ℝ) : ℂ) - (q.2.2 / 8 : ℝ) * Complex.I) θ =
          cyl (pagePos m y + v) θ := fun m y => by
      unfold spacePoint
      congr 1
      refine Prod.ext ?_ ?_ <;> simp [pagePos, v] <;> ring
    refine congrArg Knot.stereoInv ?_
    show H 1 (spacePoint n _ θ) = spacePoint n' _ θ
    rw [hpt, hpt, ← keptFamily_zero hn w hinv, ← keptFamily_one hn w]
    exact hdisc i θ v (by simp only [v]; nlinarith [h1.1, h1.2, h3.1, h3.2])
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hq
    choose hlt hval using hsucc
    let f : Fin (r + 1) → Fin n' := fun j => ⟨i.val + j, hlt j j.isLt⟩
    have hf0 : f 0 = i := Fin.ext (by simp [f])
    have hsteps : ∀ u j, keptPlace hn u (f j) = keptPlace hn u (f 0) - (j : ℕ) := fun u j => by
      rw [hf0]
      simp only [keptPlace, f, hval j j.isLt]
      push_cast
      ring
    have hplace : keptPlace hn 0 i = (n : ℝ) - (keptSlot hn i).val ∧
        keptPlace hn 1 i = (n' : ℝ) - i.val := by
      simp [keptPlace, stage_zero, stage_one one_le_two]
    rw [hΞ]
    refine congrArg Knot.stereoInv ?_
    simp only [drawnCoupon, spacePoint, pagePos]
    set θ := Real.pi / 4 * (1 - 2 * q.2.1)
    have hθ : |θ| ≤ Real.pi / 2 := abs_le.2
      ⟨by simp only [θ]; nlinarith [Real.pi_pos, h2.2], by simp only [θ]; nlinarith [Real.pi_pos, h2.1]⟩
    refine (hrun r f hsteps θ _ hθ ?_ ?_).trans ?_
    · rw [hf0, hplace.1]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, sub_self, sub_zero]
      push_cast
      constructor <;> nlinarith [h1.1, h1.2]
    · simpa using show |q.2.2 / 8| ≤ 1 / 8 from
        abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · rw [hf0, hplace.1, hplace.2]
      congr 1
      exact Prod.ext (by simp; ring) (by simp)
  · have hpt : ∀ (m : ℕ) (y : ℂ),
        spacePoint m (y + v) θ = cyl (pagePos m y + (-v.re, -v.im)) θ := fun m y => by
      unfold spacePoint
      congr 1
      refine Prod.ext ?_ ?_ <;> simp [pagePos] <;> ring
    rw [hΞ]
    refine congrArg Knot.stereoInv ?_
    rw [hpt, hpt, ← keptFamily_zero hn w hinv, ← keptFamily_one hn w]
    exact hdisc i θ _ (by simpa [Complex.normSq_apply, sq] using hv)
  · have ha : 0 < (n' : ℝ) - z.re := sub_pos.2 hz
    obtain ⟨t, ht, e⟩ := exists_radius (ψ := H 1) (hH.1.comp (contDiff_prodMk_right 1)).continuous
      (hfar 1) (haxis 1) (θ := θ) (z := -z.im)
      (fun t ht => let ⟨q, _, e⟩ := hpage θ (t, -z.im) hθ ht; ⟨q, e⟩) ha
    refine ⟨⟨n - t, z.im⟩, by simpa using ht, rfl, ?_⟩
    rw [hΞ]
    refine congrArg Knot.stereoInv ?_
    simpa [spacePoint, pagePos] using e

end ShortProofs.SurgeryHQFT

end
