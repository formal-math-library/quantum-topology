/-
The normal discs of a holomorphic curve as coordinates in which the curve is a plane.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Nearby.NormalChart
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscBounds
import Canon.Lemmas.EmbeddedContact.Nearby.NormalStructure

/-!
# Normal discs near a point of a curve

Near a point of an immersed holomorphic curve the points of the curve and of its normal discs are
coordinates in which the structure is the standard one at this point.

## Main result

* `EmbeddedContact.exists_isBox_constantMove`: the coordinates.
-/

open Complex FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **The curve and its normal discs** near a point. -/
theorem exists_isBox_constantMove (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
    {z₀ : u.Domain} (hz₀ : z₀ ∈ u.interior) : ∃ b : ℂ → ℂ, ContinuousAt b 0 ∧ b 0 ≠ 0 ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, let κ := fun z : ℂ => (chartAt ℂ z₀).symm (chartAt ℂ z₀ z₀ + s • z)
        let Φ := fun q : ℂ × ℂ => (constantMove α J E u f (s • q.2)).map (κ q.1)
        ∃ J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, IsBox (complexStructure α J) (ball 0 3) Φ J₀ ∧
          (∀ x, J₀ 0 x = I • x) ∧ (∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ x, ‖J₀ q x - I • x‖ ≤ ‖x‖ / 9) ∧
            ∀ q ∈ ball (0 : ℂ × ℂ) 3, chartAt ℂ z₀ z₀ + s • q.1 ∈ (chartAt ℂ z₀).target ∧
              κ q.1 ∈ u.interior ∧ ∀ x, boxDeriv Φ q x = normalDeriv α J E u f Y (κ q.1) (s • q.2)
                (b (s • q.1) * s • x.1, s • x.2) := by
  obtain ⟨r, hr, h1⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  obtain ⟨-, hT2, -, hman, -, huJ, -⟩ := hu.isCurve
  set χ := chartAt ℂ z₀
  set ζ₀ := χ z₀
  have h2 := isCoordinate_chart hu.isSurfaceField z₀
  set β := fun w => (conj (fieldInChart u Y z₀ w))⁻¹
  set Ω := χ.target ∩ χ.symm ⁻¹' u.interior
  have hχ : χ.symm ζ₀ = z₀ := χ.left_inv (mem_chart_source ℂ z₀)
  have hζ₀ : ζ₀ ∈ Ω := ⟨mem_chart_target ℂ z₀, by rwa [mem_preimage, hχ]⟩
  let Q (q : ℂ × ℂ) : ℝ × M := (constantMove α J E u f q.2).map (χ.symm q.1)
  have hQ (q : ℂ × ℂ) (hq : q ∈ Ω ×ˢ ball (0 : ℂ) r) :
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Q q := by
    have h3 := (h1 _ (h2.mem_interior hq.1) _ (mem_ball_zero_iff.1 hq.2)).1
    have h4 := h2.contMDiffOn.contMDiffAt (h2.isOpen.mem_nhds hq.1)
    exact ContMDiffAt.comp (f := fun q : ℂ × ℂ => (χ.symm q.1, q.2)) q h3
      ((h4.comp q contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt)
  have hQd (q : ℂ × ℂ) (hq : q ∈ Ω ×ˢ ball (0 : ℂ) r) (x : ℂ × ℂ) :
      boxDeriv Q q x = normalDeriv α J E u f Y (χ.symm q.1) q.2 (conj (β q.1) * x.1, x.2) :=
    modelDeriv_constantMove h2 hq.1 ((h1 _ (h2.mem_interior hq.1) _
      (mem_ball_zero_iff.1 hq.2)).1.mdifferentiableAt (by simp)) x
  -- the coordinates with the point at the origin
  let S (q : ℂ × ℂ) : ℂ × ℂ := (ζ₀ + q.1, q.2)
  have hS : ContDiff ℝ ∞ S := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hSd (q : ℂ × ℂ) : fderiv ℝ S q = ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_add ζ₀).prodMk hasFDerivAt_snd).fderiv
  have hS0 : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), S q ∈ Ω ×ˢ ball (0 : ℂ) r :=
    hS.continuous.continuousAt.eventually_mem ((h2.isOpen.prod isOpen_ball).mem_nhds
      ⟨by simpa [S] using hζ₀, by simpa [S] using hr⟩)
  have hP (q : ℂ × ℂ) (hq : S q ∈ Ω ×ˢ ball (0 : ℂ) r) (x : ℂ × ℂ) :
      boxDeriv (fun q => Q (S q)) q x =
        normalDeriv α J E u f Y (χ.symm (S q).1) (S q).2 (conj (β (S q).1) * x.1, x.2) := by
    rw [boxDeriv_comp ((hQ _ hq).of_le (by simp)) (hS.differentiable (by simp) q), hSd,
      ContinuousLinearMap.comp_id, hQd _ hq]
  have h0 := hS0.self_of_nhds
  have hX := (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure
  have h3 := hX.exists_isBox_of_injective (P := fun q => Q (S q))
    (hS0.mono fun q hq => (hQ _ hq).comp q hS.contMDiff.contMDiffAt) (fun x y hxy => ?_) fun x => ?_
  · have h4 : ContinuousAt β ζ₀ := (h2.contDiffOn.contDiffAt (h2.isOpen.mem_nhds hζ₀)).continuousAt
    refine ⟨fun w => conj (β (ζ₀ + w)), continuous_conj.continuousAt.comp (ContinuousAt.comp
      (g := β) (f := fun w => ζ₀ + w) (by simpa using h4) (by fun_prop)),
      by simpa using h2.ne_zero hζ₀, ?_⟩
    obtain ⟨ρ, hρ, hρS⟩ := Metric.eventually_nhds_iff_ball.1 hS0
    filter_upwards [h3, Ioo_mem_nhdsGT (show 0 < ρ / 3 by positivity)] with s ⟨J₀, h5, h6, h7⟩ hs
    refine ⟨J₀, h5, h6, h7, fun q hq => ?_⟩
    have h8 : S (s • q) ∈ Ω ×ˢ ball (0 : ℂ) r := hρS _ (by
      rw [mem_ball_zero_iff] at hq ⊢
      rw [norm_smul, Real.norm_of_nonneg hs.1.le]
      nlinarith [hs.1, hs.2, norm_nonneg q])
    refine ⟨h8.1.1, h8.1.2, fun x => ?_⟩
    have h9 := boxDeriv_comp (Φ := fun q => Q (S q)) (Ψ := fun q => s • q) (p := q)
      (((hQ _ h8).comp (s • q) hS.contMDiff.contMDiffAt).of_le (by simp)) (by fun_prop)
    have h10 : HasFDerivAt (fun q : ℂ × ℂ => s • q) (s • ContinuousLinearMap.id ℝ (ℂ × ℂ)) q :=
      (hasFDerivAt_id q).const_smul s
    exact (DFunLike.congr_fun h9 x).trans
      ((congrArg _ (DFunLike.congr_fun h10.fderiv x)).trans (hP _ h8 _))
  · rw [hP 0 h0, hP 0 h0] at hxy
    have h4 := Prod.ext_iff.1 ((h1 _ (h2.mem_interior h0.1) _
      (mem_ball_zero_iff.1 h0.2)).2.injective hxy)
    exact Prod.ext (mul_left_cancel₀ ((map_ne_zero conj).2 (h2.ne_zero h0.1)) h4.1) h4.2
  · have h4 := (h1 _ (h2.mem_interior h0.1) _ (mem_ball_zero_iff.1 h0.2)).2
    have h5 := normalStructure_zero hα hJ hE (huJ _ (h2.mem_interior h0.1)) h4
      (conj (β (S 0).1) * x.1, x.2)
    have h6 := h4.self_apply_inverse (complexStructure α J ((constantMove α J E u f (S 0).2).map
      (χ.symm (S 0).1)).2 (normalDeriv α J E u f Y (χ.symm (S 0).1) (S 0).2
        (conj (β (S 0).1) * x.1, x.2)))
    rw [hP 0 h0, hP 0 h0]
    refine Eq.trans ?_ h6
    refine congrArg _ (Eq.trans ?_ h5.symm)
    simp [mul_left_comm]

end EmbeddedContact
