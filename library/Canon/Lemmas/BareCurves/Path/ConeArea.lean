/-
The area of the form of the cone for curves with boundary on the shifted conormal.
-/
import Canon.Lemmas.BareCurves.Path.FlatArea
import Canon.Lemmas.BareCurves.Path.FlatConifold

/-!
# The area of the form of the cone

The form of the cone of the resolved conifold is exact on all smooth curves with boundary on the
shifted conormal of a knot.  So its integral is a multiple of the winding number, also if the curve
meets the zero section.

## Main results

* `BareCurves.IsRestriction.mul_integral_eq`: the areas for two multiples of the form of the line.
* `BareCurves.IsFlatConormal.integral_coneForm`: the integral of the form of the cone.
-/

open AlgebraicTopology ConifoldTransition KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm coneForm_apply)
open Homfly (Annulus.region)
open FurtherProofs.OoguriVafa
open StatementNotions.CurveArea (isSmoothForm_and_extDeriv_eq_zero)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The form of the cone on the radial vector is `2 y dx`. -/
theorem coneForm_flatPoint_fderiv {q : Phase} (hq : q.2 ≠ 0) (v : Phase) :
    coneForm ![flatPoint q, fderiv ℝ flatPoint q v] = 2 * ⟪q.2, v.1⟫ := by
  have hO : IsOpen {q : Phase | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have h1 : HasDerivAt (fun s : ℝ => flatPoint (q.1, Real.exp s • q.2))
      (fderiv ℝ flatPoint q (0, q.2)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ((q.1, Real.exp s • q.2) : Phase)) (0, q.2) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) q.1).prodMk ((Real.hasDerivAt_exp 0).smul_const q.2)
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := flatPoint) ?_ h1
    simpa using ((contDiffOn_flatPoint.contDiffAt (hO.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => conifoldFlow s (flatPoint q))
      (0, (1 / 2 : ℝ) • (flatPoint q).2) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).exp
    exact (hasDerivAt_const (0 : ℝ) (flatPoint q).1).prodMk (h2.smul_const (flatPoint q).2)
  have h3 : fderiv ℝ flatPoint q (0, q.2) = (0, (1 / 2 : ℝ) • (flatPoint q).2) :=
    h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => flatPoint_smul q s))
  have h4 := coneForm_flatPoint hq (0, q.2) v
  have h5 : liouvillePairing (0, q.2) v = ⟪q.2, v.1⟫ := by
    simp [liouvillePairing]
  rw [h3, phaseForm_apply, h5, coneForm_apply] at h4
  rw [coneForm_apply]
  simp at h4 ⊢
  linear_combination 2 * h4

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]

/-- The area is affine in the factor of the form of the line. -/
theorem IsRestriction.mul_integral_eq (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {a b : ℝ} {σ σ' : SymplecticForm 𝓘(ℝ, E) X}
    (hσ : IsRestriction e σ fun x => coneForm + a • τ x)
    (hσ' : IsRestriction e σ' fun x => coneForm + b • τ x) {u : S → X}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) :
    b * integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u σ.toFun) =
    a * integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u σ'.toFun) +
    (b - a) * integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u p)) fun _ => coneForm) := by
  have hs (ρ : SymplecticForm 𝓘(ℝ, E) X) :=
    (isSmoothForm_and_extDeriv_eq_zero ρ).1.pullback hu |>.continuousInCharts
  have hc : ContinuousInCharts (𝓡∂ 2)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u p)) fun _ => coneForm) :=
    (((isSmoothForm_self_iff fun _ : Coord => coneForm).2
      contDiff_const).pullback (he.comp hu)).continuousInCharts
  have h2 (r : ℝ) {α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ}
      (hα : ContinuousInCharts (𝓡∂ 2) α) : ContinuousInCharts (𝓡∂ 2) fun p => r • α p :=
    fun c v => (hα c v).const_smul r
  have h1 := integral_add_of_continuousInCharts (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
    (h2 a (hs σ')) (h2 (b - a) hc) finrank_euclideanSpace_fin.symm
  rw [integral_const_smul, integral_const_smul] at h1
  refine (integral_const_smul b).symm.trans (Eq.trans ?_ h1)
  refine integral_congr_density (h2 b (hs σ))
    (fun c v => (h2 a (hs σ') c v).add (h2 (b - a) hc c v)) fun p => ?_
  have h3 (v : TangentSpace (𝓡∂ 2) p) : mfderiv (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u p)) p v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p v) :=
    DFunLike.congr_fun (mfderiv_comp p (he.mdifferentiableAt (by simp))
      (hu.mdifferentiableAt (by simp))) v
  have h4 (ρ : SymplecticForm 𝓘(ℝ, E) X) (v w : TangentSpace (𝓡∂ 2) p) :
      pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u ρ.toFun p ![v, w] =
        ρ.toFun (u p) ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p v, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p w] :=
    congrArg (ρ.toFun (u p)) (funext fun k => by fin_cases k <;> rfl)
  have h5 (v w : TangentSpace (𝓡∂ 2) p) :
      pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u p)) (fun _ => coneForm) p ![v, w] =
        coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p v),
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p w)] :=
    congrArg coneForm (funext fun k => by fin_cases k <;> exact h3 _)
  have h6 (v w : TangentSpace (𝓡∂ 2) p) :
      b * pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u σ.toFun p ![v, w] =
        a * pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u σ'.toFun p ![v, w] + (b - a) *
          pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u p)) (fun _ => coneForm) p ![v, w] := by
    rw [h4, h4, h5, hσ, hσ']
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  exact h6 (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)

variable [FiniteDimensional ℝ E] {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h : ℝ}
  {i : thickening Annulus.region → X}

/-- **The integral of the form of the cone** over a curve is a multiple of its winding number. -/
theorem IsFlatConormal.integral_coneForm (hK : IsFlatConormal E K b g N N' R h e i) {φ : ℝ → ℝ}
    {K₁ : SpaceKnot} {β : ℝ} (hφ : IsParameter K b φ K₁ β)
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd : IsDegree e i d) {u : S → X} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {A}
    (hA : HasClass (range i) u A) : integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Coord) (fun p => e (u p)) fun _ => coneForm) =
        (d A).1 * (2 * Real.pi * β) := by
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation S) fun _ => rfl
  obtain ⟨ϕ, ψ, -, hϕo, hψ, hϕψ⟩ := exists_flatInverse hK.isSmoothEmbedding hK.range_eq
  obtain ⟨-, hL, -⟩ := hasClass_iff.1 hA
  choose m hm using fun k t => hL ((hγ.1 k).2 t).2.1
  have hO : IsOpen {q : Phase | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hq (k t) : ∃ q : Phase, q.2 ≠ 0 ∧ ϕ q = u (γ k t) := by
    have h0 : (conormalPoint K b g N N' 0 0 0 (torusCoord 0 (m k t))).2 ≠ 0 := fun h0 => by
      have h1 := (inner_conormalPoint_zero hK.toIsConormalFrame (torusCoord 0 (m k t))).2.2
      rw [h0, inner_zero_left] at h1
      exact (hK.shift_pos _).1.ne h1
    exact ⟨_, h0, hK.isSmoothEmbedding.isEmbedding.injective
      ((hϕψ _ h0).2.trans ((hK.apply_eq _).symm.trans (congrArg e (hm k t))))⟩
  have hqs (k) : ContDiff ℝ ∞ fun t => ψ (u (γ k t)) := contMDiff_iff_contDiff.1 fun t => by
    obtain ⟨q, h0, hq⟩ := hq k t
    exact (hψ.contMDiffAt ((hϕo _ hO subset_rfl).mem_nhds ⟨q, h0, hq⟩)).comp t
      ((hu.comp (hγ.1 k).1) t)
  have hqe (k t) : (ψ (u (γ k t))).2 ≠ 0 ∧ e (u (γ k t)) = flatPoint (ψ (u (γ k t))) := by
    obtain ⟨q, h0, hq⟩ := hq k t
    rw [← hq, (hϕψ q h0).1]
    exact ⟨h0, (hϕψ q h0).2⟩
  have hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Coord) ∞ fun p => e (u p) :=
    hK.isSmoothEmbedding.contMDiff.comp hu
  -- the primitive of the form of the cone
  let B : Coord →L[ℝ] Coord →L[ℝ] ℝ := (1 / 2 : ℝ) •
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord) (F := ℝ)
      (0 : Fin 1)).symm : _ →L[ℝ] Coord →L[ℝ] ℝ).comp coneForm.curryLeft
  have hB (v w) : B v w = 1 / 2 * coneForm ![v, w] :=
    congrArg (1 / 2 * coneForm ·) (funext fun i => by fin_cases i <;> rfl)
  have hs (v w : Coord) : coneForm ![v, w] = -coneForm ![w, v] := by
    rw [coneForm_apply, coneForm_apply, ← mul_neg]
    simp only [← Finset.sum_neg_distrib, neg_sub]
  obtain ⟨a, ha, hav, had⟩ := exists_oneForm hw (B.contDiff.contMDiff.comp hw)
  have h1 (j p) : partialDeriv (B ∘ fun p => e (u p)) j p =
      B (partialDeriv (fun p => e (u p)) j p) := by
    have h2 := partialDeriv_comp_fderiv (A := B) (p := p) B.differentiableAt
      (hw.mdifferentiableAt (by simp)) j
    rwa [B.fderiv] at h2
  refine (integral_congr_density ?_ ha.extDeriv.continuousInCharts fun p => ?_).trans
    ((integral_extDeriv_eq_sum hγ ha).trans (Eq.trans ?_ (hK.sum_integral_eq hφ hd hA hγ hqs hqe)))
  · exact (((isSmoothForm_self_iff fun _ : Coord => coneForm).2
      contDiff_const).pullback hw).continuousInCharts
  · rw [had, h1, h1, hB, hB]
    refine Eq.trans (b := coneForm ![partialDeriv (fun p => e (u p)) 1 p,
      partialDeriv (fun p => e (u p)) 0 p]) (congrArg coneForm (funext fun j => ?_)) ?_
    · fin_cases j <;> rfl
    · rw [hs (partialDeriv _ 0 p)]
      ring
  · refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun t _ => ?_
    have h2 : DifferentiableAt ℝ (fun t => ψ (u (γ k t))) t := (hqs k).differentiable (by simp) t
    have h3 : deriv (fun t => (ψ (u (γ k t))).1) t = (deriv (fun t => ψ (u (γ k t))) t).1 :=
      ((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt t h2.hasDerivAt).deriv
    have h4 : deriv (fun t => e (u (γ k t))) t =
        fderiv ℝ flatPoint (ψ (u (γ k t))) (deriv (fun t => ψ (u (γ k t))) t) := by
      have h5 := ((contDiffOn_flatPoint.contDiffAt (hO.mem_nhds (hqe k t).1)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t h2.hasDerivAt
      exact (h5.congr_of_eventuallyEq (.of_forall fun t => (hqe k t).2)).deriv
    have h5 := coneForm_flatPoint_fderiv (hqe k t).1 (deriv (fun t => ψ (u (γ k t))) t)
    rw [← h4, ← (hqe k t).2, deriv_comp_loop_eq_smul hγ hw] at h5
    refine (congrArg (_ * ·) (hav (γ k t) 1)).trans
      (((B (e (u (γ k t)))).map_smul _ _).symm.trans ?_)
    rw [hB, h5, h3]
    ring

end BareCurves
