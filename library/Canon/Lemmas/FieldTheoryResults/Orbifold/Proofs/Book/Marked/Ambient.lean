/-
Changes of parameters of curves off a closed set, and maps of space on the sphere.
-/
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Section

/-!
# Parameters and the point at infinity

Two parametrisations of closed curves that miss a closed set differ by an isotopy relative to this
set, and an oriented embedding of space agrees on any ball with a diffeomorphism of the sphere.

## Main results

* `FieldTheoryResults.Orbifold.exists_isotopy_reparam`: a change of parameters is an isotopy.
* `FieldTheoryResults.Orbifold.exists_sphereDiffeomorph`: the diffeomorphism of the sphere.
-/

open Set Function Metric
open IsotopyExtension
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **A change of parameters is an isotopy.**  For increasing changes of parameters `φ c` of closed
curves `γ c` off a closed set `B` an isotopy relative to `B` carries `γ c (φ c t)` to `γ c t`. -/
theorem exists_isotopy_reparam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {B : Set E} (hB : IsClosed B)
    {γ : ι → ℝ → E} (hγ : ∀ c, ContDiff ℝ ∞ (γ c)) (hper : ∀ c, Periodic (γ c) (2 * Real.pi))
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hder : ∀ c t, deriv (γ c) t ≠ 0) (hoff : ∀ c t, γ c t ∉ B) {φ : ι → ℝ → ℝ}
    (hφ : ∀ c, ContDiff ℝ ∞ (φ c) ∧ (∀ t, 0 < deriv (φ c) t) ∧
      ∀ t, φ c (t + 2 * Real.pi) = φ c t + 2 * Real.pi) :
    ∃ ψ : ℝ → E → E, IsAmbientIsotopyRel B ψ ∧ ∀ c t, ψ 1 (γ c (φ c t)) = γ c t := by
  let ρ : ι → ℝ → ℝ → ℝ := fun c u t =>
    Real.smoothTransition u * t + (1 - Real.smoothTransition u) * φ c t
  have hρ : ∀ c, ContDiff ℝ ∞ fun x : ℝ × ℝ => ρ c x.1 x.2 := fun c => by
    have hτ : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition x.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (hτ.mul contDiff_snd).add ((contDiff_const.sub hτ).mul ((hφ c).1.comp contDiff_snd))
  have hρd : ∀ c u t, HasDerivAt (ρ c u)
      (Real.smoothTransition u + (1 - Real.smoothTransition u) * deriv (φ c) t) t := fun c u t => by
    have h1 : HasDerivAt (φ c) (deriv (φ c) t) t :=
      (((hφ c).1.differentiable (by simp)) t).hasDerivAt
    exact (((hasDerivAt_id' t).const_mul _).add (h1.const_mul _)).congr_deriv (by ring)
  have hpos : ∀ c u t, 0 < Real.smoothTransition u +
      (1 - Real.smoothTransition u) * deriv (φ c) t := fun c u t => by
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with h | h
    · rw [← h]; linarith [(hφ c).2.1 t]
    · nlinarith [(hφ c).2.1 t, Real.smoothTransition.le_one u]
  have hmono : ∀ c u, StrictMono (ρ c u) := fun c u =>
    strictMono_of_deriv_pos fun t => by rw [(hρd c u t).deriv]; exact hpos c u t
  have hshift : ∀ c u t, ρ c u (t + 2 * Real.pi) = ρ c u t + 2 * Real.pi := fun c u t => by
    simp only [ρ, (hφ c).2.2]
    ring
  have hshiftZ : ∀ c u t (k : ℤ), ρ c u (t + k * (2 * Real.pi)) = ρ c u t + k * (2 * Real.pi) := by
    intro c u t k
    induction k using Int.induction_on generalizing t with
    | zero => simp
    | succ i hi =>
      push_cast
      rw [show t + ((i : ℝ) + 1) * (2 * Real.pi) = t + (i : ℤ) * (2 * Real.pi) + 2 * Real.pi by
        push_cast; ring, hshift, hi]
      push_cast; ring
    | pred i hi =>
      have h := hshift c u (t + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      rw [show t + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        t + ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, hi] at h
      push_cast at h ⊢
      linarith
  obtain ⟨ψ, hψ, hψ1⟩ := exists_isotopyRel_of_closedFamily hB
    (g := fun c u t => γ c (ρ c u t)) (fun c => (hγ c).comp (hρ c))
    (fun c u t => by simp only [hshift, hper c _])
    (fun u i j s t e => by
      obtain ⟨rfl, k, hk⟩ := hinj i j _ _ e
      refine ⟨rfl, k, ?_⟩
      have h : ρ i u s = ρ i u (t + k * (2 * Real.pi)) := by rw [hshiftZ]; linarith
      linarith [(hmono i u).injective h])
    (fun c u t => by
      have h := (((hγ c).differentiable (by simp)) (ρ c u t)).hasDerivAt.scomp t (hρd c u t)
      show deriv (γ c ∘ ρ c u) t ≠ 0
      rw [h.deriv]
      exact smul_ne_zero (hpos c u t).ne' (hder c _))
    fun c u t => hoff c _
  exact ⟨ψ, hψ, fun c t => by
    simpa [ρ, Real.smoothTransition.zero, Real.smoothTransition.one] using hψ1 c t⟩

/-- **A diffeomorphism of the sphere for a map of space.**  On a ball an embedding of space with
positive Jacobian is an orientation-preserving diffeomorphism of the sphere. -/
theorem exists_sphereDiffeomorph {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hs : ContDiff ℝ ∞ F) (hi : Injective F)
    (hdet : ∀ x, 0 < (fderiv ℝ F x).det) {R : ℝ} (hR : 0 < R) :
    ∃ Ξ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ R → Ξ (Knot.stereoInv x) = Knot.stereoInv (F x) := by
  have key : ∀ (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ F → Injective
      F →
      (∀ x, 0 < (fderiv ℝ F x).det) →
      ∃ (g : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3)))
          (C : Set (EuclideanSpace ℝ (Fin 3))), IsCompact C ∧ (∀ x ∉ C, g x = x) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 1 → g x = F x := fun F hF hFi hFd => by
    obtain ⟨g, C, hC, hid, hg⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
      isOpen_univ (subset_univ _) hF.contDiffOn hFi.injOn
      (fun x _ => (LinearMap.equivOfDetNeZero (fderiv ℝ F x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 3)))
        (hFd x).ne').bijective) (hFd 0)
    exact ⟨g, C, hC, hid, fun x hx => hg x (by simpa using hx)⟩
  have hsd : ∀ x : EuclideanSpace ℝ (Fin 3), fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin 3)) => R • y)
      x = R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun x => ((hasFDerivAt_id x).const_smul R).fderiv
  have hscale : ∀ x : EuclideanSpace ℝ (Fin 3), 0 <
      (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin 3)) => R • y) x).det := fun x => by
    rw [hsd, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simpa using pow_pos hR 3
  obtain ⟨g₁, C₁, hC₁, hid₁, hg₁⟩ := key (fun y => F (R • y))
    (hs.comp (contDiff_const_smul R))
    (hi.comp (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hR.ne')) fun x => by
      have h := fderiv_comp (𝕜 := ℝ) (g := F) (f := fun y => R • y) x
        ((hs.differentiable (by simp)) (R • x))
        (((contDiff_const_smul (n := ∞) R).differentiable (by simp)) x)
      rw [show (fun y => F (R • y)) = F ∘ fun y => R • y from rfl, h, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (hdet _) (hscale x)
  obtain ⟨g₂, C₂, hC₂, hid₂, hg₂⟩ := key (fun y => R • y) (contDiff_const_smul R)
    (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hR.ne') hscale
  have hout : ∀ v ∉ C₁ ∪ C₂, (g₂.symm.trans g₁) v = v := fun v hv => by
    rw [mem_union, not_or] at hv
    have h2 : g₂.symm v = v := by
      conv_lhs => rw [← hid₂ v hv.2]
      exact g₂.symm_apply_apply v
    simp [h2, hid₁ v hv.1]
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Knot.stereoInv : EuclideanSpace ℝ (Fin 3) → sphere
      (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡 3) (J := 𝓡 3) (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => Knot.contMDiff_stereoInv y)
      (Knot.mfderiv_stereoInv_bijective x)
  obtain ⟨Ξ, hΞo, hΞ, -⟩ := Manifold.exists_diffeomorph_extend_ball hl Knot.stereoInv_injective
    (g₂.symm.trans g₁) (hC₁.union hC₂) hout
  refine ⟨Ξ, hΞo _, fun x hx => ?_⟩
  have hn : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_one₀ hR]
    exact hx
  have h2 : g₂.symm x = R⁻¹ • x := by
    conv_lhs => rw [← smul_inv_smul₀ hR.ne' x, ← hg₂ _ hn]
    exact g₂.symm_apply_apply _
  rw [hΞ, Diffeomorph.coe_trans, comp_apply, h2, hg₁ _ hn, smul_inv_smul₀ hR.ne']

end FieldTheoryResults.Orbifold

end
