/-
Coordinates near a closed orbit for the covers of the orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Tube

/-!
# Coordinates near a cover of a closed orbit

In coordinates `(a, θ, w)` near a closed orbit, with the height `a` divided by the period, the map
`(a, θ, w) ↦ (c a, c θ, w)` with an integer `c ≠ 0` gives coordinates in which the orbit is run
through `c` times.

## Main definitions

* `EmbeddedContact.Ends.stretch c`: the linear map `(a, θ, w) ↦ (c a, c θ, w)`.

## Main results

* `EmbeddedContact.Ends.isTubeStructure_pulledBack`, `EmbeddedContact.Ends.normalTerm_pulledBack`:
  the structure in these coordinates.
* `EmbeddedContact.Ends.IsTube.cover`: coordinates near the `m`-fold cover of an orbit.
-/

open Complex Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

/-- The linear map `(a, θ, w) ↦ (c a, c θ, w)`. -/
def stretch (c : ℝ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  (c • ContinuousLinearMap.id ℝ ℝ).prodMap
    ((c • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ))

theorem stretch_apply (c : ℝ) (v : ℝ × ℝ × ℂ) : stretch c v = (c * v.1, c * v.2.1, v.2.2) := rfl

theorem stretch_inv_stretch {c : ℝ} (hc : c ≠ 0) (v : ℝ × ℝ × ℂ) :
    stretch c⁻¹ (stretch c v) = v := by
  simp [stretch_apply, inv_mul_cancel_left₀ hc]

theorem stretch_stretch_inv {c : ℝ} (hc : c ≠ 0) (v : ℝ × ℝ × ℂ) :
    stretch c (stretch c⁻¹ v) = v := by
  simp [stretch_apply, mul_inv_cancel_left₀ hc]

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {c : ℤ}

theorem pulledBack_apply (c : ℤ) (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (p : ℝ × ℂ)
    (v : ℝ × ℝ × ℂ) :
    pulledBack c K p v = stretch (c : ℝ)⁻¹ (K (c * p.1, p.2) (stretch c v)) := rfl

theorem contDiff_pulledBack (hK : ContDiff ℝ ∞ K) (c : ℤ) : ContDiff ℝ ∞ (pulledBack c K) :=
  contDiff_const.clm_comp
    ((hK.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).clm_comp contDiff_const)

theorem hasFDerivAt_normalTerm (hK : ContDiff ℝ ∞ K) (θ : ℝ) :
    HasFDerivAt (fun w : ℂ => (K (θ, w) (0, 1, 0)).2.2) (normalTerm K θ) 0 := by
  have h₁ : HasFDerivAt K (fderiv ℝ K (θ, 0)) (θ, 0) :=
    (hK.differentiable (by simp) _).hasFDerivAt
  have h₂ : HasFDerivAt (fun w : ℂ => K (θ, w))
      ((fderiv ℝ K (θ, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 :=
    h₁.comp (0 : ℂ) (hasFDerivAt_prodMk_right θ (0 : ℂ))
  refine (((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).hasFDerivAt.comp (0 : ℂ)
      (h₂.clm_apply (hasFDerivAt_const ((0, 1, 0) : ℝ × ℝ × ℂ) (0 : ℂ)))).congr_fderiv ?_
  ext1 h
  simp [normalTerm]

theorem normalTerm_pulledBack (hK : IsTubeStructure K) (c : ℤ) (θ : ℝ) :
    normalTerm (pulledBack c K) θ = (c : ℝ) • normalTerm K (c * θ) := by
  have e : (fun w : ℂ => (pulledBack c K (θ, w) (0, 1, 0)).2.2) =
      fun w : ℂ => (c : ℝ) • (K (c * θ, w) (0, 1, 0)).2.2 := by
    funext w
    have h : stretch c ((0, 1, 0) : ℝ × ℝ × ℂ) = (c : ℝ) • (0, 1, 0) := by simp [stretch_apply]
    rw [pulledBack_apply, h, map_smul, map_smul, stretch_apply]
    rfl
  refine (hasFDerivAt_normalTerm (contDiff_pulledBack hK.contDiff c) θ).unique ?_
  rw [e]
  exact (hasFDerivAt_normalTerm hK.contDiff (c * θ)).const_smul (c : ℝ)

theorem IsSymmetricLoop.comp_mul {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S) (c : ℤ) :
    IsSymmetricLoop fun θ => (c : ℝ) • S (c * θ) where
  contDiff := (hS.contDiff.comp (contDiff_const.mul contDiff_id)).const_smul (c : ℝ)
  periodic θ := by
    have h := (hS.periodic.int_mul c) (c * θ)
    rw [mul_one] at h
    simp only [mul_add, mul_one, h]
  inner_apply t v w := by
    simp only [smul_apply, real_inner_smul_left, real_inner_smul_right, hS.inner_apply]

theorem isTubeStructure_pulledBack (h : IsTubeStructure K) (hc : c ≠ 0) :
    IsTubeStructure (pulledBack c K) where
  contDiff := contDiff_pulledBack h.contDiff c
  periodic θ w := by
    have hp : Function.Periodic (fun θ : ℝ => K (θ, w)) 1 := fun θ => h.periodic θ w
    have := (hp.int_mul c) (c * θ)
    rw [mul_one] at this
    simp only [pulledBack, mul_add, mul_one, this]
  apply_apply p v := by
    have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    rw [pulledBack_apply, pulledBack_apply, stretch_stretch_inv hc', h.apply_apply, map_neg,
      stretch_inv_stretch hc']
  apply_height θ := by
    have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have h₁ : stretch c ((1, 0, 0) : ℝ × ℝ × ℂ) = (c : ℝ) • (1, 0, 0) := by
      simp [stretch_apply]
    rw [pulledBack_apply, h₁, map_smul, h.apply_height, stretch_apply]
    simp [inv_mul_cancel₀ hc']
  apply_normal θ w := by
    have h₁ : stretch c ((0, 0, w) : ℝ × ℝ × ℂ) = (0, 0, w) := by simp [stretch_apply]
    rw [pulledBack_apply, h₁, h.apply_normal, stretch_apply]
    simp
  isSymmetricLoop := by
    rw [funext (normalTerm_pulledBack h c)]
    exact h.isSymmetricLoop.comp_mul c

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {γ : ℝ → M}
  {T : ℝ} {Ψ : ℝ × ℂ → M}

theorem mfderiv_comp_stretch (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) (c : ℝ) (p v : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q : ℝ × ℂ => Ψ (c * q.1, q.2)) p v =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (c * p.1, p.2) (c * v.1, v.2) := by
  have h : HasFDerivAt (fun q : ℝ × ℂ => (c * q.1, q.2))
      ((c • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)) p :=
    ((c • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)).hasFDerivAt
  have h₁ := ((hΨ.mdifferentiable (by simp) (c * p.1, p.2)).hasMFDerivAt.comp p
    h.hasMFDerivAt).mfderiv
  exact congrArg (fun A => A v) h₁

/-- Coordinates near a closed orbit give coordinates near each of its covers. -/
theorem IsTube.cover (h : IsTube X γ T Ψ K) {m : ℕ} (hm : 0 < m) :
    IsTube X γ (m * T) (fun p => Ψ (m * p.1, p.2)) (pulledBack m K) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hd (p : ℝ × ℂ) : tubeDeriv (m * T) (fun p => Ψ (m * p.1, p.2)) p =
      (tubeDeriv T Ψ (m * p.1, p.2)).comp (stretch m) :=
    ContinuousLinearMap.ext fun v => Prod.ext
      (show m * T * v.1 = T * (m * v.1) by ring) (mfderiv_comp_stretch h.contMDiff m p v.2)
  refine ⟨isTubeStructure_pulledBack h.isTubeStructure (by exact_mod_cast hm.ne'), ?_, ?_, ?_, ?_,
    ?_⟩
  · exact h.contMDiff.comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contMDiff
  · intro θ w
    have hp : Function.Periodic (fun θ : ℝ => Ψ (θ, w)) 1 := fun θ => h.map_add_one θ w
    simpa only [mul_add, mul_one] using hp.nat_mul m (m * θ)
  · intro θ
    rw [h.map_zero, mul_left_comm, mul_assoc]
  · intro θ
    rw [hd]
    exact (h.injective_tubeDeriv (m * θ)).comp fun v w e => by
      rw [← stretch_inv_stretch hm' v, ← stretch_inv_stretch hm' w]
      exact congrArg _ e
  · filter_upwards [h.eventually_comp] with w hw θ
    rw [hd]
    refine ContinuousLinearMap.ext fun v => ?_
    have e := congrArg (fun A => A (stretch m v)) (hw (m * θ))
    simp only [ContinuousLinearMap.comp_apply] at e ⊢
    rw [← e, pulledBack_apply, Int.cast_natCast, stretch_stretch_inv hm']

end EmbeddedContact.Ends
