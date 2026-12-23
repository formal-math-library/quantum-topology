/-
Coordinates near the cylinder over a closed orbit in which the planes across it are complex lines.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.Ends.TubeLift
import Canon.Lemmas.EmbeddedContact.Ends.TubeTurned
import Canon.Lemmas.EmbeddedContact.Flat.TubeCriterion
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Chart
import Canon.Lemmas.EmbeddedContact.SheetedEnd.FibredTubes
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ShortCovers
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TamedTube
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action

/-!
# Fibred charts exist

In a neighbourhood of each closed orbit of a contact form there are coordinates on the product with
the line in which the planes across the cylinder over the orbit are complex lines, for every tamed
structure. The covers of the orbit of small period are nondegenerate in these coordinates.

## Main definitions

* `EmbeddedContact.Ends.narrow c`: the linear map `(a, θ, w) ↦ (a, θ, c w)`.
* `EmbeddedContact.Ends.narrowed c K`: the structure pulled back under this map.

## Main result

* `EmbeddedContact.Ends.exists_isFibredChart`
-/

open Complex Filter Topology Function Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {c : ℝ}

/-- The linear map `(a, θ, w) ↦ (a, θ, c w)`. -/
def narrow (c : ℝ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ ℂ))

theorem narrow_apply (c : ℝ) (v : ℝ × ℝ × ℂ) : narrow c v = (v.1, v.2.1, c • v.2.2) := rfl

theorem narrow_narrow_inv (hc : c ≠ 0) (v : ℝ × ℝ × ℂ) : narrow c (narrow c⁻¹ v) = v := by
  simp [narrow_apply, hc]

/-- The structure `K` pulled back under `(a, θ, w) ↦ (a, θ, c w)`. -/
def narrowed (c : ℝ) (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (p : ℝ × ℂ) :
    ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  (narrow c⁻¹).comp ((K (p.1, c • p.2)).comp (narrow c))

theorem narrowed_apply (c : ℝ) (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (p : ℝ × ℂ)
    (v : ℝ × ℝ × ℂ) : narrowed c K p v = narrow c⁻¹ (K (p.1, c • p.2) (narrow c v)) := rfl

theorem contDiff_narrowed (hK : ContDiff ℝ ∞ K) (c : ℝ) : ContDiff ℝ ∞ (narrowed c K) :=
  contDiff_const.clm_comp ((hK.comp (by fun_prop)).clm_comp contDiff_const)

theorem normalTerm_narrowed (hK : ContDiff ℝ ∞ K) (hc : c ≠ 0) :
    normalTerm (narrowed c K) = normalTerm K := by
  funext θ
  have h1 : HasFDerivAt (fun w : ℂ => c • w) (c • ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (0 : ℂ)).const_smul c
  have h2 : HasFDerivAt (fun w : ℂ => (K (θ, w) (0, 1, 0)).2.2) (normalTerm K θ) (c • (0 : ℂ)) := by
    rw [smul_zero]
    exact hasFDerivAt_normalTerm hK θ
  refine (hasFDerivAt_normalTerm (contDiff_narrowed hK c) θ).unique
    (((h2.comp (0 : ℂ) h1).const_smul c⁻¹).congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall ?_))
  · ext1 v
    simp [hc]
  · intro w
    simp [narrowed_apply, narrow_apply]

/-- **Fibred tubes** in other coordinates across the orbit. -/
theorem IsFibredTube.narrowed (hK : IsFibredTube K) (hc : c ≠ 0) : IsFibredTube (narrowed c K) where
  contDiff := contDiff_narrowed hK.contDiff c
  periodic θ w := by simp only [Ends.narrowed, hK.periodic]
  apply_apply p v := by
    rw [narrowed_apply, narrowed_apply, narrow_narrow_inv hc, hK.apply_apply, map_neg]
    simp [narrow_apply, hc]
  apply_height θ := by simp [narrowed_apply, narrow_apply, hK.apply_height]
  apply_normal θ h := by simp [narrowed_apply, narrow_apply, hK.apply_normal, mul_left_comm I, hc]
  isSymmetricLoop := normalTerm_narrowed hK.contDiff hc ▸ hK.isSymmetricLoop
  apply_fibre p h := by simp [narrowed_apply, narrow_apply, hK.apply_fibre, mul_left_comm I, hc]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {C : Set M}

/-- **Fibred charts exist** in every neighbourhood of a closed orbit. -/
theorem exists_isFibredChart (hX : IsTamedStructure α X) (hα : IsContactForm o α) {L : ℝ}
    (hn : IsNondegenerateBelow α L) (hC : C ∈ reebOrbits α) (σ : ℤˣ) {U : Set M} (hU : IsOpen U)
    (hCU : C ⊆ U) : ∃ K Φ, IsFibredChart α X σ C K Φ ∧
      (∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 → (Φ p).2 ∈ U) ∧
      ∀ N : ℕ, action α (Finsupp.single C N) < L → IsNondegenerateTube N K := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨Ψ₀, K₀, hΨ₀⟩ := hX.exists_isTube hα hγ
  have hΨ := hΨ₀.turned σ
  set Ψ : ℝ × ℂ → M := fun p => Ψ₀ ((σ : ℤ) * p.1, p.2)
  obtain ⟨K₁, G, r, hr, hK₁, hKn, hG, hG1, hG0, hGd, hGK⟩ := hΨ.isTubeStructure.exists_isFibredTube
  let P (p : ℝ × ℂ) : M := Ψ (G p).2
  have hP : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P := hΨ.contMDiff.comp hG.snd.contMDiff
  have hP1 (θ : ℝ) (z : ℂ) : P (θ + 1, z) = P (θ, z) := by
    have h1 : (G (θ + 1, z)).2 = ((G (θ, z)).2.1 + 1, (G (θ, z)).2.2) := by
      rw [hG1]
      exact Prod.ext rfl (add_zero _)
    exact (congrArg Ψ h1).trans (hΨ.map_add_one _ _)
  have hP0 (θ : ℝ) : P (θ, 0) = γ ((σ : ℤ) * (T * θ)) := by
    simp only [P, hG0]
    exact hΨ.map_zero θ
  have hGd' (θ : ℝ) (v : ℝ × ℂ) : (fderiv ℝ G (θ, 0) v).2 = v := by
    have h1 : HasFDerivAt (fun θ : ℝ => G (θ, 0)) _ θ := HasFDerivAt.comp
      (f := fun θ : ℝ => (θ, (0 : ℂ))) θ (hG.differentiable (by simp) (θ, 0)).hasFDerivAt
      ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const _ _))
    have h2 : HasFDerivAt (fun θ : ℝ => ((0, θ, 0) : ℝ × ℝ × ℂ)) _ θ :=
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt
    simp only [hG0] at h1
    have h3 : fderiv ℝ G (θ, 0) (v.1, 0) = (0, v.1, 0) := DFunLike.congr_fun (h1.unique h2) v.1
    have h4 : v = (v.1, 0) + (0, v.2) := by simp
    rw [h4, map_add, h3, hGd]
    simp
  have hPd (p v : ℝ × ℂ) : modelDeriv P p v = modelDeriv Ψ (G p).2 (fderiv ℝ G p v).2 := by
    have h1 := (hΨ.contMDiff.mdifferentiable (by simp) (G p).2).hasMFDerivAt.comp p
      (hG.differentiable (by simp) p).hasFDerivAt.snd.hasMFDerivAt
    exact DFunLike.congr_fun h1.mfderiv v
  have hb (θ : ℝ) : Bijective (modelDeriv P (θ, 0)) := by
    have h1 : modelDeriv P (θ, 0) = modelDeriv Ψ (θ, 0) := ContinuousLinearMap.ext fun v => by
      rw [hPd, hGd', hG0]
    exact h1 ▸ hΨ.bijective_modelDeriv θ
  have hPp (θ : ℝ) (z : ℂ) : modelDeriv P (θ + 1, z) = modelDeriv P (θ, z) :=
    ContinuousLinearMap.ext fun v => Flat.modelDeriv_add hP hP1 θ z v
  -- the size of the chart
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ θ : ℝ, Bijective (modelDeriv P (θ, z)) := by
    refine eventually_forall_of_periodic (fun θ => ?_) fun z θ => by simp only [hPp]
    exact (continuous_swap.tendsto ((0 : ℂ), θ)).eventually
      (Manifold.eventually_bijective_mfderiv (hP.contMDiffAt.of_le (by simp)) (hb θ))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ θ : ℝ, P (θ, z) ∈ U := by
    refine eventually_forall_of_periodic (fun θ => ?_) fun z θ => by simp only [hP1]
    exact (hP.continuous.comp continuous_swap).continuousAt (x := ((0 : ℂ), θ))
      (hU.mem_nhds (hCU (by simp only [Function.comp_apply, Prod.swap, hP0, mem_range_self])))
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ θ : ℝ, (tubeDeriv T Ψ (G (θ, z)).2).comp
      (pulledBack σ K₀ (G (θ, z)).2) =
        (turned σ X (Ψ (G (θ, z)).2)).comp (tubeDeriv T Ψ (G (θ, z)).2) := by
    have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ θ : ℝ, ∀ θ' : ℝ, (tubeDeriv T Ψ (θ', (G (θ, z)).2.2)).comp
      (pulledBack σ K₀ (θ', (G (θ, z)).2.2)) = (turned σ X (Ψ (θ', (G (θ, z)).2.2))).comp
        (tubeDeriv T Ψ (θ', (G (θ, z)).2.2)) := by
      refine eventually_forall_of_periodic (fun θ => ?_) fun z θ => ?_
      · exact ((hG.continuous.snd.snd.comp continuous_swap).tendsto' ((0 : ℂ), θ) 0
          (by simp [hG0])).eventually hΨ.eventually_comp
      · simp [hG1]
    exact h4.mono fun z h θ => h θ _
  have h4 : ∀ᶠ e : ℂ × ℂ in 𝓝 0, ∀ θ θ' : ℝ, P (θ, e.1) = P (θ', e.2) →
      e.1 = e.2 ∧ ∃ k : ℤ, θ' = θ + k * 1 := by
    refine Flat.eventually_eq_of_apply_eq one_pos (fun a ha b hb h => ?_) hP.continuous hP1 hP0
      fun θ => (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hP.contMDiffAt)
          (hb θ)).exists_injOn
    obtain ⟨n, hn⟩ := exists_eq_add_zsmul hγ h
    have h5 : ((σ : ℤ) : ℝ) * (a - b) = n := by
      refine mul_right_cancel₀ hγ.1.ne' ?_
      rw [zsmul_eq_mul] at hn
      linarith
    have h6 : |(n : ℝ)| < 1 := by
      have h7 : |((σ : ℤ) : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.1 σ.isUnit
      rw [← h5, abs_mul, h7, one_mul, abs_lt]
      exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    have h7 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [h7, Int.cast_zero, mul_eq_zero, sub_eq_zero] at h5
    exact h5.resolve_left (by simp)
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, (∀ (θ : ℝ) (z : ℂ), ‖z‖ < ε → ‖z‖ < r ∧
      Bijective (modelDeriv P (θ, z)) ∧ P (θ, z) ∈ U ∧ (tubeDeriv T Ψ (G (θ, z)).2).comp
      (pulledBack σ K₀ (G (θ, z)).2) =
        (turned σ X (Ψ (G (θ, z)).2)).comp (tubeDeriv T Ψ (G (θ, z)).2)) ∧
      ∀ (θ θ' : ℝ) (z z' : ℂ), ‖z‖ < ε → ‖z'‖ < ε → P (θ, z) = P (θ', z') →
        z = z' ∧ ∃ k : ℤ, θ' = θ + k := by
    obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
    obtain ⟨δ', hδ', h6⟩ := Metric.eventually_nhds_iff_ball.1 h4
    refine ⟨min r (min δ δ'), lt_min hr (lt_min hδ hδ'), fun θ z hz => ?_,
      fun θ θ' z z' hz hz' h => ?_⟩
    · obtain ⟨h7, h8, h9⟩ := h5 z (mem_ball_zero_iff.2
        (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      exact ⟨hz.trans_le (min_le_left _ _), h7 θ, h8 θ, h9 θ⟩
    · have h7 := (min_le_right r (min δ δ')).trans (min_le_right _ _)
      obtain ⟨h8, k, hk⟩ := h6 (z, z') (mem_ball_zero_iff.2
        (max_lt (hz.trans_le h7) (hz'.trans_le h7))) θ θ' h
      exact ⟨h8, k, by rw [hk, mul_one]⟩
  have hs {z : ℂ} (hz : ‖z‖ < 1) : ‖ε • z‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε hz
  let Φ (p : ℝ × ℝ × ℂ) : ℝ × M := ((σ : ℤ) * (T * (p.1 + (G (narrow ε p).2).1)), P (narrow ε p).2)
  let F : ℝ × Space →L[ℝ] ℝ × Space :=
    (((σ : ℤ) : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap (.id ℝ Space)
  have hN (p : ℝ × ℝ × ℂ) : HasFDerivAt (fun p => (narrow ε p).2)
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp (narrow ε)) p :=
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp (narrow ε)).hasFDerivAt
  have hd1 (p v : ℝ × ℝ × ℂ) : (chartDeriv Φ p v).1 =
      (σ : ℤ) * (T * (v.1 + (fderiv ℝ G (narrow ε p).2 (narrow ε v).2).1)) := by
    have h5 := ((hasFDerivAt_fst.add ((hG.differentiable (by simp) _).hasFDerivAt.fst.comp p
      (hN p))).const_mul T).const_mul ((σ : ℤ) : ℝ)
    exact DFunLike.congr_fun h5.fderiv v
  have hd2 (p v : ℝ × ℝ × ℂ) :
      (chartDeriv Φ p v).2 = modelDeriv P (narrow ε p).2 (narrow ε v).2 := by
    have h5 := (hP.mdifferentiable (by simp) (narrow ε p).2).hasMFDerivAt.comp p
      (hN p).hasMFDerivAt
    exact DFunLike.congr_fun h5.mfderiv v
  have hd (p v : ℝ × ℝ × ℂ) : chartDeriv Φ p v = F (tubeDeriv T Ψ (G (narrow ε p).2).2
      (discsDeriv G (narrow ε p).2 (narrow ε v))) :=
    Prod.ext (hd1 p v) ((hd2 p v).trans ((hPd _ _).trans
      (congrArg (modelDeriv Ψ (G (narrow ε p).2).2) (zero_add _).symm)))
  have hσ : (((σ : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast σ.ne_zero
  refine ⟨narrowed ε K₁, Φ, ⟨hK₁.narrowed hε.ne', ?_, fun p => ?_, ⟨γ, T, hγ, rfl, fun s t => ?_,
    fun a p => ?_⟩, fun p p' hp hp' h => ?_, fun p hp v w h => ?_, fun p hp => ?_⟩,
    fun p hp => (hε'.1 _ _ (hs hp)).2.2.1, fun N hN => ?_⟩
  · exact ContMDiff.prodMk (contDiff_const.mul (contDiff_const.mul (contDiff_fst.add
      (hG.fst.comp (narrow ε).contDiff.snd)))).contMDiff (hP.comp (narrow ε).contDiff.snd.contMDiff)
  · have h5 : (narrow ε (p + (0, 1, 0))).2 = ((narrow ε p).2.1 + 1, (narrow ε p).2.2) := by
      simp [narrow_apply]
    simp only [Φ, h5, hG1, hP1]
    simp
  · simp [Φ, narrow_apply, hG0, hP0, mul_assoc]
  · have h5 : (narrow ε (p + (a, 0, 0))).2 = (narrow ε p).2 := by simp [narrow_apply]
    refine Prod.ext ?_ (congrArg P h5)
    simp only [Φ, h5, raise]
    simp
    ring
  · obtain ⟨h5, k, hk⟩ := hε'.2 _ _ _ _ (hs hp) (hs hp') (congrArg Prod.snd h)
    have h6 : Function.Periodic (fun θ => (G (θ, ε • p.2.2)).1) 1 := fun θ => by simp [hG1]
    have h7 := mul_left_cancel₀ hγ.1.ne' (mul_left_cancel₀ hσ (congrArg Prod.fst h))
    have h8 : (narrow ε p').2 = ((narrow ε p).2.1 + k, (narrow ε p).2.2) := Prod.ext hk h5.symm
    have h9 : (G (narrow ε p').2).1 = (G (narrow ε p).2).1 := by
      have h10 := h6.int_mul k p.2.1
      rw [mul_one] at h10
      rw [h8]
      exact h10
    refine ⟨k, Prod.ext ?_ (Prod.ext hk ?_)⟩
    · rw [h9] at h7
      simpa using (add_right_cancel h7).symm
    · simpa using (smul_right_injective ℂ hε.ne' h5).symm
  · have h5 : (narrow ε v).2 = (narrow ε w).2 :=
      (hε'.1 _ _ (hs hp)).2.1.1 ((hd2 p v).symm.trans ((congrArg Prod.snd h).trans (hd2 p w)))
    have h6 := (hd1 p v).symm.trans ((congrArg Prod.fst h).trans (hd1 p w))
    rw [h5] at h6
    exact Prod.ext (add_right_cancel (mul_left_cancel₀ hγ.1.ne' (mul_left_cancel₀ hσ h6)))
      (Prod.ext (Prod.ext_iff.1 h5).1 (smul_right_injective ℂ hε.ne' (Prod.ext_iff.1 h5).2))
  · have h5 := (hε'.1 p.2.1 _ (hs hp)).2.2.2
    refine ContinuousLinearMap.ext fun v => ?_
    have h6 := hGK p.2.1 (ε • p.2.2) (narrow ε v) (hε'.1 p.2.1 _ (hs hp)).1
    have h7 := DFunLike.congr_fun h5 (discsDeriv G (narrow ε p).2 (narrow ε v))
    have hF (u : ℝ × Space) : F (F u) = u := Prod.ext (unit_mul_unit_mul σ u.1) rfl
    have h8 : narrow ε (narrowed ε K₁ p.2 v) = K₁ (narrow ε p).2 (narrow ε v) :=
      narrow_narrow_inv hε.ne' _
    refine (hd p (narrowed ε K₁ p.2 v)).trans ?_
    rw [h8]
    exact (congrArg (fun u => F (tubeDeriv T Ψ (G (narrow ε p).2).2 u)) h6.symm).trans
      ((congrArg F h7).trans ((hF _).trans (congrArg (X (Φ p).2) (hd p v).symm)))
  · rw [action_single hα hγ] at hN
    intro m hm hmN hS
    have h5 : IsSymmetricLoop (normalTerm (pulledBack m K₀)) :=
      (isTubeStructure_pulledBack hΨ₀.isTubeStructure
        (Int.natCast_ne_zero.2 hm.ne')).isSymmetricLoop
    refine injective_loopOperator_turned σ (fun θ => ?_) h5 hS
      (hΨ₀.isNondegenerateTube hX hα hn hγ hN m hm hmN h5)
    rw [normalTerm_pulledBack (hK₁.narrowed hε.ne').toIsTubeStructure, normalTerm_narrowed
      hK₁.contDiff hε.ne', hKn, normalTerm_pulledBack hΨ₀.isTubeStructure,
      normalTerm_pulledBack hΨ₀.isTubeStructure, smul_comm, mul_left_comm]

end EmbeddedContact.Ends
