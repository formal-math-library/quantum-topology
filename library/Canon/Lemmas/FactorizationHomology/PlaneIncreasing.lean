/-
Maps of the plane whose derivative moves every vector by an acute angle.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.FactorizationHomology.PlaneProduct

/-!
# Increasing maps of the plane

A smooth map of the plane is called *increasing* here when its derivative at each point moves every
vector by an acute angle.  Such maps are injective and preserve the orientation, and their convex
combinations are again such maps, so that straight homotopies between them consist of embeddings.

* `PlaneMap.IsIncreasing`: these maps; `PlaneMap.IsIncreasing.injective`,
  `PlaneMap.IsIncreasing.det_pos`, `PlaneMap.IsIncreasing.mix`.
* `PlaneMap.isIncreasing_prod`: products of increasing maps of the line;
  `PlaneMap.IsIncreasing.conj`: the conjugate by a rotation.
-/

open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FactorizationHomology.PlaneMap

variable {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- A smooth map of the plane whose derivative at each point moves every vector by an acute
angle. -/
structure IsIncreasing (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop where
  contDiff : ContDiff ℝ ∞ F
  inner_pos : ∀ p v, v ≠ 0 → 0 < ⟪fderiv ℝ F p v, v⟫

namespace IsIncreasing

theorem hasFDerivAt (hF : IsIncreasing F) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt F (fderiv ℝ F p) p :=
  (hF.contDiff.differentiable (by simp) p).hasFDerivAt

/-- An increasing map of the plane is injective: it increases along every line. -/
theorem injective (hF : IsIncreasing F) : Function.Injective F := by
  intro p q h
  by_contra hpq
  have hv : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ⟪F (p + t • (q - p)), q - p⟫)
      ⟪fderiv ℝ F (p + t • (q - p)) (q - p), q - p⟫ t := fun t => by
    have h₁ : HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    simpa using ((hF.hasFDerivAt _).comp_hasDerivAt t h₁).inner ℝ (hasDerivAt_const t (q - p))
  have hmono := strictMono_of_deriv_pos fun t => (hd t).deriv ▸ hF.inner_pos _ _ hv
  refine (hmono zero_lt_one).ne ?_
  simp [h]

/-- An increasing map of the plane preserves the orientation. -/
theorem det_pos (hF : IsIncreasing F) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ F p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨M, hM⟩ := EquivLike.surjective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
    (fderiv ℝ F p)
  have key : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      0 < (M 0 0 * x + M 0 1 * y) * x + (M 1 0 * x + M 1 1 * y) * y := fun x y hxy => by
    have h := hF.inner_pos p !₂[x, y] fun h => by
      have h₀ : x = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      have h₁ : y = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
      exact hxy.elim (· h₀) (· h₁)
    rw [← hM, PiLp.inner_apply, Fin.sum_univ_two, toEuclideanCLM_apply_zero,
      toEuclideanCLM_apply_one] at h
    simpa [mul_comm] using h
  rw [← hM, det_toEuclideanCLM, Matrix.det_fin_two]
  have h₁ := key 1 0 (Or.inl one_ne_zero)
  have h₂ := key (M 0 1 + M 1 0) (-2 * M 0 0) (Or.inr (by
    intro h
    simp at h
    simp [h] at h₁))
  simp only [mul_one, mul_zero, add_zero] at h₁
  have h₃ : 0 < M 0 0 * (4 * (M 0 0 * M 1 1) - (M 0 1 + M 1 0) ^ 2) := by linarith
  have h₄ := (mul_pos_iff_of_pos_left h₁).1 h₃
  nlinarith [sq_nonneg (M 0 1 - M 1 0)]

/-- A convex combination of increasing maps of the plane is increasing. -/
theorem mix (hF : IsIncreasing F) (hG : IsIncreasing G) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    IsIncreasing fun p => (1 - s) • F p + s • G p where
  contDiff := (hF.contDiff.const_smul (1 - s)).add (hG.contDiff.const_smul s)
  inner_pos p v hv := by
    have hd : fderiv ℝ (fun p => (1 - s) • F p + s • G p) p =
        (1 - s) • fderiv ℝ F p + s • fderiv ℝ G p :=
      (((hF.hasFDerivAt p).const_smul (1 - s)).add ((hG.hasFDerivAt p).const_smul s)).fderiv
    rw [hd]
    have hF' := hF.inner_pos p v hv
    have hG' := hG.inner_pos p v hv
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    rcases h₀.eq_or_lt with rfl | h
    · simpa using hF'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h₁) hF'.le) (mul_pos h hG')

/-- The conjugate of an increasing map of the plane by a rotation is increasing. -/
theorem conj (hF : IsIncreasing F) (θ : ℝ) : IsIncreasing fun p => rot θ (F (rot (-θ) p)) where
  contDiff := (contDiff_rot θ).comp (hF.contDiff.comp (contDiff_rot (-θ)))
  inner_pos p v hv := by
    have hR : ∀ θ q, HasFDerivAt (rot θ) (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]) q := fun θ q => by
      rw [rot_eq_toEuclideanCLM]
      exact ContinuousLinearMap.hasFDerivAt _
    have hd : fderiv ℝ (fun p => rot θ (F (rot (-θ) p))) p v =
        rot θ (fderiv ℝ F (rot (-θ) p) (rot (-θ) v)) := by
      have h := ((hR θ _).comp p ((hF.hasFDerivAt _).comp p (hR (-θ) p))).fderiv
      rw [rot_eq_toEuclideanCLM (-θ), rot_eq_toEuclideanCLM θ] at *
      exact DFunLike.congr_fun h v
    have hv' : rot (-θ) v ≠ 0 := fun h => hv (injective_rot (-θ) (h.trans (PiLp.ext fun i => by
      fin_cases i <;> simp [rot])))
    have hi : ∀ w, ⟪rot θ w, v⟫ = ⟪w, rot (-θ) v⟫ := fun w => by
      simp [PiLp.inner_apply, rot]
      ring
    rw [hd, hi]
    exact hF.inner_pos _ _ hv'

end IsIncreasing

/-- A product of increasing maps of the line is an increasing map of the plane. -/
theorem isIncreasing_prod (a b : IncreasingMap) : IsIncreasing (prod a b) where
  contDiff := contDiff_prod a.contDiff b.contDiff
  inner_pos p v hv := by
    rw [(hasFDerivAt_prod (a.hasDerivAt _) (b.hasDerivAt _)).fderiv, PiLp.inner_apply,
      Fin.sum_univ_two, toEuclideanCLM_apply_zero, toEuclideanCLM_apply_one]
    have ha := a.deriv_pos (p 0)
    have hb := b.deriv_pos (p 1)
    have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      exact hv (PiLp.ext fun i => by fin_cases i; exacts [h.1, h.2])
    have h' : 0 < deriv a (p 0) * v 0 ^ 2 + deriv b (p 1) * v 1 ^ 2 := by
      rcases h with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos ha (by positivity)) (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hb (by positivity))
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h'

end FactorizationHomology.PlaneMap
