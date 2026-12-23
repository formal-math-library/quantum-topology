/-
A tube of a knot in which given arcs leave the knot along radii.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition.Core
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.GermTube
import Mathlib.RingTheory.Complex

/-!
# Tubes with given radii

Finitely many smooth arcs start at distinct points of a knot, in directions which are not tangent
to it.  Then the knot has a tube in which these arcs begin with radii of meridian discs.

## Main results

* `Checks.Tunnels.exists_radialTube`: the tube.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
/-- Coordinates at a point of the knot in which the knot is the axis and an arc starting there is a
ray. -/
theorem exists_radialGerm (T₀ : Knot.Tube K) (hT₀ : T₀.PreservesOrientation o) {γ : ℝ → M} {a : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (ha : γ 0 = K 0 a)
    (htr : ∀ c : ℝ, (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
      c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) :
    ∃ e : ℝ × ℂ → M, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ e 0 ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o e 0 ∧
      (∀ x : ℝ, e (x, 0) = K 0 (a + x)) ∧ ∀ᶠ u : ℝ in 𝓝 0, e (0, (u : ℂ)) = γ u := by
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T₀ 0) := T₀.contMDiff_self 0
  obtain ⟨Φ, hΦa, hΦ⟩ := T₀.isLocalDiffeomorphAt_self 0 (a, 0)
  -- the arc in the coordinates of the tube
  have hγ0 : Φ.toPartialEquiv (a, 0) = γ 0 := by rw [← hΦ hΦa, T₀.core, ha]
  set V := γ ⁻¹' Φ.target
  have hV : V ∈ 𝓝 (0 : ℝ) := (Φ.open_target.preimage hγ.continuous).mem_nhds
    (show γ 0 ∈ Φ.target from hγ0 ▸ Φ.map_source hΦa)
  set κ : ℝ → ℝ × ℂ := fun u => Φ.symm (γ u)
  have hκ : ContDiffOn ℝ ∞ κ V := (Φ.symm.contMDiffOn.comp hγ.contMDiffOn fun u hu => hu).contDiffOn
  have hκ0 : κ 0 = (a, 0) := by
    change Φ.toPartialEquiv.symm (γ 0) = (a, 0)
    rw [← hγ0, Φ.toPartialEquiv.left_inv hΦa]
  have hTκ : ∀ u ∈ V, T₀ 0 (κ u) = γ u := fun u hu =>
    (hΦ (Φ.toPartialEquiv.map_target hu)).trans (Φ.toPartialEquiv.right_inv hu)
  set v := deriv κ 0
  have hκd : HasDerivAt κ v 0 := ((hκ.contDiffAt hV).differentiableAt (by simp)).hasDerivAt
  -- its direction is not the one of the core
  have hTd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T₀ 0) (a, 0)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T₀ 0) (a, 0)) := (hT.mdifferentiableAt (by simp)).hasMFDerivAt
  have hv : v.2 ≠ 0 := fun h0 => htr v.1 (by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 _ := (HasMFDerivAt.comp (0 : ℝ) (g := T₀ 0) (f := κ)
      (by rw [hκ0]; exact hTd) hκd.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
        (eventually_of_mem hV fun u hu => (hTκ u hu).symm)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (K 0) a _ :=
      (HasMFDerivAt.comp a (g := T₀ 0) (f := fun x : ℝ => (x, (0 : ℂ))) hTd
        ((hasDerivAt_id a).prodMk (hasDerivAt_const a (0 : ℂ))).hasFDerivAt.hasMFDerivAt
        ).congr_of_eventuallyEq (Eventually.of_forall fun x => (T₀.core 0 x).symm)
    rw [h1.mfderiv, h2.mfderiv]
    have e : (1 : ℝ) • v = v.1 • (1 : ℝ) • ((1 : ℝ), (0 : ℂ)) := by
      rw [one_smul, one_smul]
      exact Prod.ext (by simp) (by simp [h0])
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T₀ 0) (a, 0)) e).trans (map_smul _ v.1 _))
  -- the coordinates
  set r : ℝ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  set L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (Complex.I * v.2))
  set E : ℝ × ℂ → ℝ × ℂ := fun p => κ (r p) + L p
  have hr : r ⁻¹' V ∈ 𝓝 (0 : ℝ × ℂ) := r.continuous.continuousAt.preimage_mem_nhds
    (by rwa [map_zero])
  have hEs : ContDiffOn ℝ ∞ E (r ⁻¹' V) :=
    (hκ.comp r.contDiff.contDiffOn fun p hp => hp).add L.contDiff.contDiffOn
  have hEd : HasFDerivAt E (r.smulRight v + L) 0 := by
    have h := (show HasDerivAt κ v (r 0) by rwa [map_zero]).hasFDerivAt.comp 0 r.hasFDerivAt
    exact (h.add L.hasFDerivAt).congr_fderiv (by ext <;> simp)
  have hdet : 0 < (r.smulRight v + L).det := by
    rw [ContinuousLinearMap.det, ← SeibergWitten.TorsionSide.BallCut.det_block_eq _
      (Prod.ext (by simp [r, L]) (by simp [r, L]))]
    have h : (((ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((r.smulRight v + L).comp
        (ContinuousLinearMap.inr ℝ ℝ ℂ)) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ v.2 := by
      refine LinearMap.ext fun w => ?_
      have hw : (w.re : ℂ) * v.2 + w.im * (Complex.I * v.2) = v.2 * w := by
        conv_rhs => rw [← Complex.re_add_im w]
        ring
      simpa [r, L] using hw
    rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 hv
  have hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex) E 0 :=
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by rwa [hEd.fderiv])
  have hEl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ E 0 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (by
        filter_upwards [eventually_mem_nhds_iff.2 hr] with p hp
        exact (hEs.contDiffAt hp).contMDiffAt) (by
        obtain ⟨A, hA, -⟩ := hor
        rw [show (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) E 0 : _ → _) = A from funext fun v => (hA v).symm]
        exact A.bijective)
  refine ⟨T₀ 0 ∘ E, hEl.comp _ _ (T₀.isLocalDiffeomorphAt_self 0 _),
    (hT₀ 0 (E 0)).comp hor (hT.mdifferentiableAt (by simp)) hEd.differentiableAt.mdifferentiableAt,
    fun x => ?_, ?_⟩
  · have h : E (x, 0) = (a + x, 0) := by simp [E, r, L, hκ0]
    rw [comp_apply, h, T₀.core]
  · filter_upwards [hV] with u hu
    have h : E (0, (u : ℂ)) = κ u := by simp [E, r, L]
    rw [comp_apply, h, hTκ u hu]

/-- **A tube with given radii.**  Finitely many smooth arcs start at distinct points of a knot, in
directions which are not tangent to it.  They begin with radii of one tube of the knot. -/
theorem exists_radialTube (T₀ : Knot.Tube K) (hT₀ : T₀.PreservesOrientation o) {ι : Type*}
    [Finite ι] {γ : ι → ℝ → M} {a : ι → ℝ} (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ k))
    (ha : ∀ k, γ k 0 = K 0 (a k)) (hne : Injective fun k => γ k 0)
    (htr : ∀ k (c : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
      c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) (a k) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) :
    ∃ T : Knot.Tube K, ∃ δ > 0, ∀ k, ∀ u ∈ Icc (0 : ℝ) δ, T 0 (a k, (u : ℂ)) = γ k u := by
  obtain ⟨r, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  choose e he hor hax hray using fun k => exists_radialGerm T₀ hT₀ (hγ k) (ha k) (htr k)
  obtain ⟨T, -, δ₀, hδ₀, hT⟩ := SeibergWitten.TorsionSide.BallCut.exists_germTube T₀ hT₀
    (fun k : Fin r => e (f.symm k)) (fun _ => 0) (fun k => a (f.symm k)) (fun _ => 1)
    (fun _ => one_pos) (fun k => he _) (fun k => hor _)
    (fun j k hjk => Or.inr fun z hz => hjk (f.symm.injective (hne (by
      change γ _ 0 = γ _ 0
      rw [ha, ha, ← T₀.core, ← T₀.core, T₀.apply_eq_iff]
      exact ⟨rfl, rfl, z, hz⟩))))
    fun k => Eventually.of_forall fun x => by rw [hax, one_mul]
  obtain ⟨δ₁, hδ₁, hray⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hray)
  refine ⟨T, min δ₀ (δ₁ / 2), lt_min hδ₀ (half_pos hδ₁), fun k u hu => ?_⟩
  rcases hu.1.eq_or_lt with rfl | h0
  · rw [Complex.ofReal_zero, T.core, ha]
  · have h := hT u ⟨h0, hu.2.trans (min_le_left _ _)⟩ (f k) (0, 1) (by simp)
    rw [← hray u (by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hu.1]
      linarith [hu.2.trans (min_le_right _ _)]) k]
    simpa using h.symm

end Checks.Tunnels

end
