/-
The turn of the meridian angle round the lower foot of the knot.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowAngle
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.Crossing
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.KnotFloer.GenusDetection.TurnAtPoint

/-!
# The turn round the lower foot

On the lower arc the flow runs against the knot and on the middle surface a positive frame is
followed by the field, so round the lower foot the surface runs against the meridian of a positive
tube.  A function of the meridian angle that loses one turn along the meridian gains one round it.

## Main results

* `Canon.Sutured.FilledFlow.Reading.eventually_displacement_eq_one`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1}

/-- A positive frame read in a positive tube has a positive determinant. -/
theorem det_pos_of_tube_frame {o : Manifold.Orientation (𝓡 3) M.carrier} {T : Knot.Tube K}
    (hT : T.PreservesOrientation o) {x : ℝ × ℂ} {g : M.carrier → ℝ × ℂ} (hgx : g (T 0 x) = x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (T 0 x))
    (hfg : ∀ᶠ y in 𝓝 (T 0 x), T 0 (g y) = y) {y : M.carrier} (hy : y = T 0 x)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y))
    (hb : b.orientation = o.toFun y) :
    0 < Manifold3.realComplexBasis.det fun k => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g y
      (b (Fin.cast finrank_euclideanSpace_fin.symm k)) := by
  subst hy
  obtain ⟨A, hA, hAo⟩ := hT 0 x
  have hcomp : ∀ v, A (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (T 0 x) v) = v := fun v => by
    have h1 : mfderiv (𝓡 3) (𝓡 3) (T 0 ∘ g) (T 0 x) =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) x).comp (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (T 0 x)) :=
      (mfderiv_comp_of_eq ((T.contMDiff_self 0 x).mdifferentiableAt (by simp)) hg hgx).trans
        (by rw [hgx])
    have h2 : mfderiv (𝓡 3) (𝓡 3) (T 0 ∘ g) (T 0 x) = mfderiv (𝓡 3) (𝓡 3) id (T 0 x) :=
      EventuallyEq.mfderiv_eq hfg
    rw [mfderiv_id] at h2
    exact (hA _).trans ((DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v))
  set A' : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  set c := ((Manifold3.realComplexBasis.reindex
    (finCongr Manifold3.finrank_real_prod_complex.symm)).map A').reindex (finCongr A'.finrank_eq)
  set b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := b
  have hco : c.orientation = b'.orientation := by
    refine Eq.trans ?_ hb.symm
    rw [← hAo]
    refine (Basis.orientation_reindex _ _).trans (congrArg
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)) ?_)
    rw [Basis.orientation_map, ← Manifold3.stdOrientationRealComplex_eq]
    rfl
  have hdet := (c.orientation_eq_iff_det_pos b').1 hco
  simp only [c, Basis.det_reindex, Basis.det_map] at hdet
  refine hdet.trans_eq (congrArg Manifold3.realComplexBasis.det (funext fun k => ?_))
  exact (A'.eq_symm_apply.2 (hcomp _)).symm

namespace FilledFlow.Reading

variable {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
  {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)
include R

/-- **The turn round the lower foot.** A map to the circle which near the lower foot is, in a
positive tube of the knot, a function of the meridian angle that loses one turn in one turn
gains one turn on the small circles round it. -/
theorem eventually_displacement_eq_one {T : Knot.Tube K}
    (hT : T.PreservesOrientation (Manifold.Orientation.ofOther M.orientation)) {r : ℝ} (hr : 0 < r)
    (Φ : C(↥(range (K.toCircle 0))ᶜ, Circle)) {g : ℝ → ℝ} (hg : Continuous g)
    (hg₂ : ∀ a, g (a + 2 * π) = g a - 2 * π)
    (hΦ : ∀ (t : ℝ) (w : ℂ), ‖w‖ < r → ∀ (hm : T 0 (t, w) ∈ (range (K.toCircle 0))ᶜ) (a : ℝ),
      w = (‖w‖ : ℂ) * Complex.exp (a * Complex.I) → Φ ⟨_, hm⟩ = Circle.exp (g a))
    (m : Fin D.k) {U : TopologicalSpace.Opens D.Surface} (u : C(U, Circle))
    (hu : ∀ᶠ p in 𝓝 (z m), ∀ hp : p ∈ U,
      ∃ hm : G.middle.collar (R.foot p, 0) ∈ (range (K.toCircle 0))ᶜ, u ⟨p, hp⟩ = Φ ⟨_, hm⟩) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ∀ ζ, FloerAnalysis.coordCircle (z m) ε ζ ∈ U)
      (hc : Continuous fun ζ => (⟨FloerAnalysis.coordCircle (z m) ε ζ, h ζ⟩ : U)),
      Circle.displacement u
        (FloerAnalysis.curvePath (fun ζ => (⟨FloerAnalysis.coordCircle (z m) ε ζ, h ζ⟩ : U)) hc 0
          (2 * π)) = 1 := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hK₁, -, himg, -⟩ := G.middle.exists_angles_of_carriesKnot G.carries
  set y₀ := G.middle.collar (R.foot (z m), 0) with hy₀
  have hy : y₀ = T 0 (t₁, 0) := by
    rw [hy₀, R.z_eq, ← hK₁, Knot.Link.toCircle_exp, T.core]
  obtain ⟨L₀, hL0, hL, hTL⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self 0) (t₁, 0)) (T.mfderiv_self_bijective 0 (t₁, 0))
  rw [← hy] at hL0 hL hTL
  have hLd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) L₀ y₀ := hL.mdifferentiableAt (by simp)
  set dL : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) L₀ y₀
  -- along the lower arc
  set γ : ℝ → ℝ × ℂ := fun σ => L₀ (G.middle.collar (R.foot (z m), σ))
  set v : ℝ × ℂ := dL (G.flow.field y₀)
  have hγ : HasDerivAt γ v 0 := by
    have h1 := HasMFDerivAt.comp (g := L₀) (0 : ℝ)
      (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) L₀ (G.flow.flow 0 y₀) dL by
        rw [G.flow.isFlow.map_zero]; exact hLd.hasMFDerivAt)
      (G.flow.isFlow.isIntegralCurve y₀ 0)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have e : γ = fun σ => L₀ (G.flow.flow σ y₀) :=
      funext fun σ => congrArg L₀ (G.middle.collar_eq_flow _ σ)
    rw [e]
    have h2 : HasFDerivAt (fun σ => L₀ (G.flow.flow σ y₀))
        (dL.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (G.flow.field (G.flow.flow 0 y₀)))) 0 := h1
    have h3 := h2.hasDerivAt
    simpa [v, G.flow.isFlow.map_zero] using h3
  have hline : ContinuousAt (fun σ => G.middle.collar (R.foot (z m), σ)) 0 :=
    (G.middle.isLocalDiffeomorph.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt
  have hback : ∀ᶠ σ in 𝓝 (0 : ℝ), T 0 (γ σ) = G.middle.collar (R.foot (z m), σ) ∧ (γ σ).2 = 0 := by
    filter_upwards [hline.eventually hTL] with σ hσ
    refine ⟨hσ, ?_⟩
    obtain ⟨c, hc⟩ : G.middle.collar (R.foot (z m), σ) ∈ range (K.toCircle 0) :=
      (G.middle.collar_mem_range_iff G.carries _ _).2 (Or.inr (R.z_eq m))
    rw [← Circle.exp_arg c, Knot.Link.toCircle_exp, ← T.core] at hc
    exact T.disc_eq_of_apply_eq (hσ.trans hc.symm)
  have hv2 : v.2 = 0 := HasDerivAt.unique
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ)
    ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (hback.mono fun σ hσ => hσ.2))
  have hγ0 : γ 0 = (t₁, 0) := hL0
  have hv1 : v.1 ≤ 0 := by
    refine le_of_tendsto (HasDerivAt.tendsto_slope_zero_right
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ)) ?_
    have hin : ∀ᶠ σ in 𝓝 (0 : ℝ), (γ σ).1 < t₂ :=
      hγ.continuousAt.fst.eventually
        (eventually_lt_nhds (by simp only [hγ0]; exact ht₁.2.trans ht₂.1))
    filter_upwards [nhdsWithin_le_nhds hback, nhdsWithin_le_nhds hin, self_mem_nhdsWithin]
      with σ ⟨hσ, hσ2⟩ hlt hpos
    simp only [comp_apply, ContinuousLinearMap.coe_fst', zero_add, hγ0, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt hpos)) (sub_nonpos.2 ?_)
    by_contra! hgt
    have hmem : K.toCircle 0 (Circle.exp (γ σ).1) ∈ G.middle.sideBelow 0 :=
      (himg.le ⟨_, ⟨hgt.le, hlt.le⟩, rfl⟩).2
    rw [Knot.Link.toCircle_exp, ← T.core,
      show ((γ σ).1, (0 : ℂ)) = γ σ from Prod.ext rfl hσ2.symm, hσ,
      G.middle.collar_mem_sideBelow_iff] at hmem
    exact absurd hmem (not_le.2 hpos)
  -- the coordinate on the surface
  obtain ⟨b, hbv, hbo⟩ := R.frame (z m)
  have hdet := det_pos_of_tube_frame hT (hy ▸ hL0) (hy ▸ hLd) (hy ▸ hTL) hy b hbo
  have hdiffC : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3)
      (fun q => G.middle.collar (R.foot q, (0 : ℝ))) (z m) :=
    (G.middle.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) (R.foot (z m), (0 : ℝ))).comp
      (z m) ((R.foot.contMDiff.mdifferentiable (by simp) _).prodMk mdifferentiableAt_const)
  set L : D.Surface → ℝ × ℂ := fun q => L₀ (G.middle.collar (R.foot q, 0))
  set dC : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (R.foot q, (0 : ℝ))) (z m)
  have hLm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) L (z m) (dL.comp dC) :=
    hLd.hasMFDerivAt.comp (z m) hdiffC.hasMFDerivAt
  set φ := chartAt ℂ (z m)
  have hLf : HasFDerivAt (fun ζ => L (φ.symm ζ)) (dL.comp dC) (φ (z m)) := by
    have h1 := hLm.2
    simp only [writtenInExtChartAt, mfld_simps] at h1
    exact hasFDerivWithinAt_univ.1 h1
  set B : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (dL.comp dC)
  set A : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp B
  have hA : HasFDerivAt (fun ζ => starRingEnd ℂ (L (φ.symm ζ)).2) A (φ (z m)) :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (φ (z m)) hLf.snd
  have hbr : ∀ k : Fin 3, dL (b (Fin.cast finrank_euclideanSpace_fin.symm k)) =
      ![dL (dC 1), dL (dC Complex.I), v] k := fun k => by
    rw [hbv]
    fin_cases k <;> rfl
  have hdetA : 0 < LinearMap.det A.toLinearMap := by
    have hM : 0 < Manifold3.realComplexBasis.det ![dL (dC 1), dL (dC Complex.I), v] := by
      rw [← funext hbr]
      exact hdet
    rw [Basis.det_apply, Matrix.det_fin_three] at hM
    simp only [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hv2, Complex.zero_re, Complex.zero_im] at hM
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
      ContinuousLinearMap.coe_coe, A, B, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_re, Complex.conj_im]
    nlinarith
  have hC : Continuous fun q => G.middle.collar (R.foot q, (0 : ℝ)) :=
    G.middle.isLocalDiffeomorph.contMDiff.continuous.comp
      (R.foot.continuous.prodMk continuous_const)
  refine mod_cast FloerAnalysis.eventually_displacement_coordCircle u
    (p := fun q => starRingEnd ℂ (L q).2) (by simp [L, hL0, ← hy₀]) hA hdetA ?_
    (G := fun a => g (-a)) (hg.comp continuous_neg) (d := 1) (fun a => ?_) ?_
  · have hc : ∀ᶠ y in 𝓝 y₀, ContinuousAt L₀ y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hL.of_le (by simp))).mono
        fun y hy => hy.continuousAt
    filter_upwards [hC.continuousAt.eventually hc] with q hq
    exact Complex.continuous_conj.continuousAt.comp
      (hq.comp (f := fun q => G.middle.collar (R.foot q, (0 : ℝ))) hC.continuousAt).snd
  · have e := hg₂ (-(a + 2 * π))
    rw [show -(a + 2 * π) + 2 * π = -a by ring] at e
    push_cast
    linarith
  · have hcL : ContinuousAt (fun q => ‖(L q).2‖) (z m) :=
      ((hL.continuousAt.comp (f := fun q => G.middle.collar (R.foot q, (0 : ℝ)))
        hC.continuousAt).snd).norm
    filter_upwards [hu, hC.continuousAt.eventually hTL,
      hcL.eventually (eventually_lt_nhds (show ‖(L (z m)).2‖ < r by simp [L, hL0, ← hy₀, hr]))]
      with q hq hTq hnr hqU a ha
    obtain ⟨hm, e⟩ := hq hqU
    rw [e]
    have hm' : T 0 ((L q).1, (L q).2) ∈ (range (K.toCircle 0))ᶜ := by
      show T 0 (L₀ (G.middle.collar (R.foot q, 0))) ∈ _
      rw [hTq]
      exact hm
    have ha' : (L q).2 = (‖(L q).2‖ : ℂ) * Complex.exp ((-a : ℝ) * Complex.I) := by
      have e' := congrArg (starRingEnd ℂ) ha
      simpa [← Complex.exp_conj] using e'
    rw [← hΦ _ _ hnr hm' (-a) ha']
    exact congrArg Φ (Subtype.ext hTq.symm)

end FilledFlow.Reading

end Canon.Sutured

end
