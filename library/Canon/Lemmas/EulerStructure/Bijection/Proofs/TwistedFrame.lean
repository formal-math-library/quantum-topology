/-
Frames along closed curves which orientation may turn over.
-/
import Canon.Lemmas.Analysis.IdempotentSection
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.LoopTube.Frame

/-!
# Frames along closed curves

The tangent spaces along a closed curve in a three-manifold inside a Euclidean space are the ranges
of a periodic family of projections of rank three.  The velocity, a constant vector and a field of
unit vectors give a frame; after one period the last vector is the same or its negative, the second
if the curve turns the orientation over.

## Main results

* `SmoothEulerStructure.exists_twisted_frame`: the frame.
-/

open Module
open FloerAnalysis.LoopSurgery
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SmoothEulerStructure

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The projection off a vector fixed by an idempotent lowers its rank. -/
theorem finrank_range_starProjection_mul_lt [FiniteDimensional ℝ F] {Q : F →L[ℝ] F} {u : F}
    (hu : Q u = u) (h0 : u ≠ 0) :
    finrank ℝ (LinearMap.range ((ℝ ∙ u)ᗮ.starProjection * Q : F →L[ℝ] F).toLinearMap) <
      finrank ℝ (LinearMap.range Q.toLinearMap) := by
  have h := (((ℝ ∙ u)ᗮ.starProjection : F →ₗ[ℝ] F).domRestrict
    (LinearMap.range Q.toLinearMap)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp] at h
  have h1 : 0 < finrank ℝ (LinearMap.ker (((ℝ ∙ u)ᗮ.starProjection : F →ₗ[ℝ] F).domRestrict
      (LinearMap.range Q.toLinearMap))) := by
    refine finrank_pos_iff_exists_ne_zero.2 ⟨⟨⟨u, u, hu⟩,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero u⟩, fun e => h0 ?_⟩
    exact congrArg (fun x => (x.1 : F)) e
  change finrank ℝ (LinearMap.range (((ℝ ∙ u)ᗮ.starProjection : F →ₗ[ℝ] F).comp Q.toLinearMap)) < _
  omega

/-- The projection off a vector fixed by an idempotent gives an idempotent. -/
theorem starProjection_mul_idempotent {Q : F →L[ℝ] F} (hQ : Q * Q = Q) {u : F} (hu : Q u = u) :
    ((ℝ ∙ u)ᗮ.starProjection * Q) * ((ℝ ∙ u)ᗮ.starProjection * Q) =
      (ℝ ∙ u)ᗮ.starProjection * Q := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : ∀ y, Q ((ℝ ∙ u)ᗮ.starProjection y) = Q y - (⟪u, y⟫_ℝ / ‖u‖ ^ 2 : ℝ) • u := fun y => by
    rw [Submodule.starProjection_orthogonal_val, map_sub, Submodule.starProjection_singleton,
      map_smul, hu]
    simp
  show (ℝ ∙ u)ᗮ.starProjection (Q ((ℝ ∙ u)ᗮ.starProjection (Q x))) = (ℝ ∙ u)ᗮ.starProjection (Q x)
  rw [h1, map_sub, map_smul, Submodule.starProjection_orthogonalComplement_singleton_eq_zero,
    smul_zero, sub_zero]
  exact congrArg _ (DFunLike.congr_fun hQ x)

/-- **A frame along a closed curve.**  Along a smooth periodic family of projections of rank three
and a smooth periodic family `w` of non-zero vectors in their ranges, there are a constant vector
and a smooth family of unit vectors, which after one period is the same or its negative, whose
projections form a basis together with `w`. -/
theorem exists_twisted_frame [FiniteDimensional ℝ F] {P : ℝ → F →L[ℝ] F} (hP : ContDiff ℝ ∞ P)
    (hPP : ∀ s, P s * P s = P s) (hr : ∀ s, finrank ℝ (LinearMap.range (P s).toLinearMap) = 3)
    {w : ℝ → F} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ s, w s ≠ 0) (hPw : ∀ s, P s (w s) = w s) {T : ℝ}
    (hPT : ∀ s, P (s + T) = P s) (hwT : ∀ s, w (s + T) = w s) :
    ∃ (k : F) (n : ℝ → F), ContDiff ℝ ∞ n ∧
      ((∀ s, n (s + T) = n s) ∨ ∀ s, n (s + T) = -n s) ∧
      ∀ s (a b d : ℝ), a • w s + b • P s k + d • P s (n s) = 0 → a = 0 ∧ b = 0 ∧ d = 0 := by
  -- off the velocity
  let Q₁ : ℝ → F →L[ℝ] F := fun s => (ℝ ∙ w s)ᗮ.starProjection * P s
  have hQ₁ : ContDiff ℝ ∞ Q₁ := (contDiff_starProjection_orthogonal_singleton hw hw0).clm_comp hP
  have hQ₁Q₁ : ∀ s, Q₁ s * Q₁ s = Q₁ s := fun s => starProjection_mul_idempotent (hPP s) (hPw s)
  have hr₁ : ∀ s, finrank ℝ (LinearMap.range (Q₁ s).toLinearMap) = 2 := fun s => by
    have h1 := finrank_range_starProjection_mul_lt (hPw s) (hw0 s)
    have h2 := finrank_range_le_starProjection_orthogonal_singleton (w s) (P s).toLinearMap
    rw [hr] at h1 h2
    change 3 ≤ finrank ℝ (LinearMap.range (Q₁ s).toLinearMap) + 1 at h2
    change finrank ℝ (LinearMap.range (Q₁ s).toLinearMap) < 3 at h1
    omega
  obtain ⟨k, hk⟩ := Knot.exists_forall_apply_ne_zero hQ₁ fun s => (hr₁ s).ge
  -- off the constant vector
  let q : ℝ → F := fun s => Q₁ s k
  have hq : ContDiff ℝ ∞ q := hQ₁.clm_apply contDiff_const
  have hQ₁q : ∀ s, Q₁ s (q s) = q s := fun s => DFunLike.congr_fun (hQ₁Q₁ s) k
  let Q₂ : ℝ → F →L[ℝ] F := fun s => (ℝ ∙ q s)ᗮ.starProjection * Q₁ s
  have hQ₂ : ContDiff ℝ ∞ Q₂ := (contDiff_starProjection_orthogonal_singleton hq hk).clm_comp hQ₁
  have hQ₂Q₂ : ∀ s, Q₂ s * Q₂ s = Q₂ s := fun s => starProjection_mul_idempotent (hQ₁Q₁ s) (hQ₁q s)
  have hr₂ : ∀ s, finrank ℝ (LinearMap.range (Q₂ s).toLinearMap) = 1 := fun s => by
    have h1 := finrank_range_starProjection_mul_lt (hQ₁q s) (hk s)
    have h2 := finrank_range_le_starProjection_orthogonal_singleton (q s) (Q₁ s).toLinearMap
    rw [hr₁] at h1 h2
    change 2 ≤ finrank ℝ (LinearMap.range (Q₂ s).toLinearMap) + 1 at h2
    change finrank ℝ (LinearMap.range (Q₂ s).toLinearMap) < 2 at h1
    omega
  -- the unit vectors of the line which is left
  obtain ⟨⟨v, u, hu⟩, hv⟩ := finrank_pos_iff_exists_ne_zero.1 (zero_lt_one.trans_eq (hr₂ 0).symm)
  obtain ⟨m, hm, hQm, hm0⟩ := LinearEquationLine.exists_contDiff_apply_eq_self hQ₂ hQ₂Q₂ (s₀ := 0)
    (v := v) (by rw [← hu]; exact DFunLike.congr_fun (hQ₂Q₂ 0) u) fun h => hv (Subtype.ext h)
  let n : ℝ → F := fun s => ‖m s‖⁻¹ • m s
  have hn : ContDiff ℝ ∞ n := ((hm.norm ℝ hm0).inv fun s => norm_ne_zero_iff.2 (hm0 s)).smul hm
  have hn1 : ∀ s, ‖n s‖ = 1 := fun s => norm_smul_inv_norm (𝕜 := ℝ) (hm0 s)
  have hQn : ∀ s, Q₂ s (n s) = n s := fun s => by rw [map_smul, hQm]
  have hQT : ∀ s, Q₂ (s + T) = Q₂ s := fun s => by simp only [Q₂, q, Q₁, hPT, hwT]
  have hnT : ∀ s, n (s + T) = n s ∨ n (s + T) = -n s := fun s => by
    obtain ⟨⟨e, he⟩, h⟩ := finrank_le_one_iff.1 (hr₂ s).le
    obtain ⟨a, ha⟩ := h ⟨n s, n s, hQn s⟩
    obtain ⟨b, hb⟩ := h ⟨n (s + T), n (s + T), by rw [← hQT]; exact hQn _⟩
    replace ha : a • e = n s := congrArg Subtype.val ha
    replace hb : b • e = n (s + T) := congrArg Subtype.val hb
    have ha' : |a| * ‖e‖ = 1 := by rw [← Real.norm_eq_abs, ← norm_smul, ha, hn1]
    have hb' : |b| * ‖e‖ = 1 := by rw [← Real.norm_eq_abs, ← norm_smul, hb, hn1]
    have he0 : ‖e‖ ≠ 0 := fun h0 => by simp [h0] at ha'
    rw [← ha, ← hb]
    rcases abs_eq_abs.1 (mul_right_cancel₀ he0 (ha'.trans hb'.symm)) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  refine ⟨k, n, hn, ?_, fun s a b d h => ?_⟩
  · have h := isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_univ (α := ℝ))
      {s | n (s + T) = n s} {s | n (s + T) = -n s}
      (isClosed_eq (hn.continuous.comp (by fun_prop)) hn.continuous)
      (isClosed_eq (hn.continuous.comp (by fun_prop)) hn.continuous.neg) (fun s _ => hnT s)
      (Set.eq_empty_of_forall_notMem fun s ⟨_, h1, h2⟩ => by
        have h3 : n s + n s = 0 := eq_neg_iff_add_eq_zero.1 ((Eq.symm h1).trans h2)
        rw [← two_smul ℝ, smul_eq_zero, or_iff_right two_ne_zero] at h3
        simpa [h3] using hn1 s)
    exact h.imp (fun h s => h (Set.mem_univ s)) fun h s => h (Set.mem_univ s)
  · have hkill := Submodule.starProjection_orthogonalComplement_singleton_eq_zero (𝕜 := ℝ) (E := F)
    have e₁ : b • Q₁ s k + d • Q₁ s (n s) = 0 := by
      have := congrArg (ℝ ∙ w s)ᗮ.starProjection h
      rwa [map_add, map_add, map_smul, map_smul, map_smul, map_zero, hkill, smul_zero,
        zero_add] at this
    have e₂ : d • Q₂ s (n s) = 0 := by
      have := congrArg (ℝ ∙ q s)ᗮ.starProjection e₁
      rwa [map_add, map_smul, map_smul, map_zero, hkill, smul_zero, zero_add] at this
    have hn0 : n s ≠ 0 := fun h0 => by simpa [h0] using hn1 s
    obtain rfl : d = 0 := (smul_eq_zero.1 e₂).resolve_right (by rwa [hQn])
    obtain rfl : b = 0 := (smul_eq_zero.1 (by simpa using e₁)).resolve_right (hk s)
    exact ⟨(smul_eq_zero.1 (by simpa using h)).resolve_right (hw0 s), rfl, rfl⟩

end SmoothEulerStructure
