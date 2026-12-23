/-
The linearised equation of curves near a given one.
-/
import Canon.Lemmas.BareCurves.Persistence.Equation
import Canon.Lemmas.BareCurves.Persistence.MixedDerivatives

/-!
# The linearised equation of curves near a given one

## Main result

* `BareCurves.linearTerm_familyForm`: the linearised equation for functions, in terms of the
  linearised equation of the curve.
-/

open Filter Metric SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

section Linearisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ}
  {J : EndoField E X} {L : Set X} {u : S → X}
  {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E} {F : S → (Fin n → ℂ) → X} {ρ : ℝ}
  (hF : IsAddition L u a b F ρ) (hJ : IsAlmostComplexStructure J)
  (p : S) (v : EuclideanSpace ℝ (Fin 2))

include hF hJ

/-- The derivative of the equation, in the chart at `u p`. -/
private theorem hasFDerivAt_equation (c : Fin n → ℂ) : ∃ ψ' : (Fin n → ℂ) →L[ℝ] E,
    ψ' c = linearisedEquation J u (fun q => b q c) p v ∧
    HasFDerivAt (fun z => tangentCoordChange 𝓘(ℝ, E) (F p z) (u p) (F p z)
      (curveDeriv (fun q => F q z) p v + structureAt J (F p z)
        (curveDeriv (fun q => F q z) p (turn v)) : E)) ψ' 0 := by
  set x₀ := u p with hx₀
  have hFs := hF.contMDiffAt (p := p) (mem_ball_self hF.pos)
  have hF0 : F p 0 = x₀ := hF.apply_zero p
  let f (q : S) (z : Fin n → ℂ) : E := extChartAt 𝓘(ℝ, E) x₀ (F q z)
  have hf : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
      (fun q : S × (Fin n → ℂ) => f q.1 q.2) (p, 0) := by
    refine ContMDiffAt.comp (p, (0 : Fin n → ℂ)) ?_ hFs
    change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀) (F p 0)
    rw [hF0]
    exact contMDiffAt_extChartAt
  set N := structureInChart J x₀
  have hN : HasFDerivAt N (fderiv ℝ N (f p 0)) (f p 0) := by
    have h1 := (contDiffAt_structureInChart hJ
      (mem_extChartAt_source x₀)).differentiableAt (by simp)
    change HasFDerivAt N (fderiv ℝ N (extChartAt 𝓘(ℝ, E) x₀ (F p 0)))
      (extChartAt 𝓘(ℝ, E) x₀ (F p 0))
    rw [hF0]
    exact h1.hasFDerivAt
  let D (w : EuclideanSpace ℝ (Fin 2)) (z : Fin n → ℂ) : E :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (fun q => f q z) p w
  have hD (w : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ (D w) 0 := by
    have h1 : ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
        (fun q : (Fin n → ℂ) × S => f q.2 q.1) (0, p) :=
      hf.comp ((0 : Fin n → ℂ), p) (f := fun q => (q.2, q.1))
        (contMDiffAt_snd.prodMk contMDiffAt_fst)
    have h2 := (contMDiffAt_mfderiv_family (f := fun z q => f q z) (v := ((0 : Fin n → ℂ),
      (⟨p, w⟩ : TangentBundle (𝓡∂ 2) S))) h1).comp (0 : Fin n → ℂ)
        (f := fun z => (z, (⟨p, w⟩ : TangentBundle (𝓡∂ 2) S)))
          (contMDiffAt_id.prodMk contMDiffAt_const)
    exact h2.contDiffAt.differentiableAt (by simp)
  have hfz : DifferentiableAt ℝ (f p) 0 :=
    (hf.comp (0 : Fin n → ℂ) (f := fun z => (p, z))
      (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.differentiableAt (by simp)
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) x₀
  have hfp : f p 0 = extChartAt 𝓘(ℝ, E) x₀ x₀ := congrArg (extChartAt 𝓘(ℝ, E) x₀) hF0
  have hsrc : (extChartAt 𝓘(ℝ, E) x₀).source ∈ 𝓝 (F p 0) := by
    rw [hF0]
    exact extChartAt_source_mem_nhds x₀
  -- the directions of the fibre in the chart
  have h1 : ∀ᶠ q in 𝓝 p, fderiv ℝ (f q) 0 c =
      tangentCoordChange 𝓘(ℝ, E) (u q) x₀ (u q) (b q c) := by
    have h1 : ContinuousAt (fun q => F q 0) p := hFs.continuousAt.comp (f := fun q => (q, 0))
      (by fun_prop)
    filter_upwards [h1.preimage_mem_nhds hsrc] with q hq
    have h2 := mfderiv_extChartAt_comp (hF.hasMFDerivAt q).mdifferentiableAt hq c
    rw [(hF.hasMFDerivAt q).mfderiv, mfderiv_eq_fderiv, hF.apply_zero q] at h2
    exact h2
  have e1 (w : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (D w) 0 c = alongDeriv u (fun q => b q c) p w :=
    (fderiv_mfderiv_comm hf w c).trans (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L w)
      (Filter.EventuallyEq.mfderiv_eq h1))
  have hFz : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), F p z ∈ (extChartAt 𝓘(ℝ, E) x₀).source ∧
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) (fun q => F q z) p := by
    have h2 := (Continuous.prodMk_right p).tendsto (0 : Fin n → ℂ)
    filter_upwards [h2.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (hFs.of_le (by simp))), h2.eventually
        (hFs.continuousAt.preimage_mem_nhds hsrc)] with z hz hz'
    exact ⟨hz', (hz.comp p (f := fun q => (q, z))
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)⟩
  have e4 (w : EuclideanSpace ℝ (Fin 2)) : D w 0 = curveDeriv u p w := by
    obtain ⟨h2, h3⟩ := hFz.self_of_nhds
    refine (mfderiv_extChartAt_comp h3 h2 w).trans ?_
    have h4 : (fun q => F q 0) = u := funext hF.apply_zero
    rw [h4, hF0]
    exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (v := curveDeriv u p w) hx
  have h2 : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (tangentCoordChange 𝓘(ℝ, E) (F p z) (u p) (F p z)
      (curveDeriv (fun q => F q z) p v + structureAt J (F p z)
        (curveDeriv (fun q => F q z) p (turn v))) : E) = D v z + N (f p z) (D (turn v) z) := by
    filter_upwards [hFz] with z ⟨hz, hz'⟩
    have h3 (w : EuclideanSpace ℝ (Fin 2)) : D w z =
        tangentCoordChange 𝓘(ℝ, E) (F p z) x₀ (F p z) (curveDeriv (fun q => F q z) p w) :=
      mfderiv_extChartAt_comp hz' hz w
    rw [h3, h3, map_add, ← structureInChart_self]
    exact congrArg (_ + ·) (structureInChart_tangentCoordChange (mem_extChartAt_source _) hz _).symm
  refine ⟨_, ?_, ((hD v).hasFDerivAt.add ((hN.comp (0 : Fin n → ℂ) hfz.hasFDerivAt).clm_apply
    (hD (turn v)).hasFDerivAt)).congr_of_eventuallyEq h2⟩
  have e3 : fderiv ℝ (f p) 0 c = b p c :=
    h1.self_of_nhds.trans (tangentCoordChange_self hx)
  have e2 : N (f p 0) = structureAt J x₀ := by
    rw [hfp]
    exact structureInChart_self x₀
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, e1, e3, e4,
    Function.comp_apply, e2]
  rw [hfp, linearisedEquation, add_assoc]
  rfl

end Linearisation

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {n : ℕ} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P} {i : M → X} {L : Set X}
  {u : S → X} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}
  {F : S → (Fin n → ℂ) → X} {ρ r : ℝ} {m : ℕ}
  {μ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {τ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
  (hF : IsAddition L u a b F ρ) (hu : IsBorderedCurve (J' e₀) i u)
  (h : IsSummand (J' e₀) i u (fun _ => .id ℝ E) a b)
  (hC : IsCurveFamily r (familySurface P μ) (familyStructure J' e₀ a b F)
    (familyForm J' e₀ a b F μ τ))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
include hC in
/-- The terms of order zero are differentiable. -/
private theorem differentiableAt_familyForm (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun x : (P × (Fin m → ℝ)) × (Fin n → ℂ) =>
      familyForm J' e₀ a b F μ τ x.1 (⟨p, v⟩, x.2)) 0 := by
  have h1 := hC.contMDiffOn_inhomogeneous.contMDiffAt
    (x := (0, ((⟨p, v⟩ : TangentBundle (𝓡∂ 2) S), 0)))
    (prod_mem_nhds (ball_mem_nhds _ hC.pos) (prod_mem_nhds univ_mem (ball_mem_nhds _ hC.pos)))
  have h2 : ContMDiff 𝓘(ℝ, (P × (Fin m → ℝ)) × (Fin n → ℂ))
      (𝓘(ℝ, P × (Fin m → ℝ)).prod ((𝓡∂ 2).tangent.prod 𝓘(ℝ, Fin n → ℂ))) ∞
      fun x : (P × (Fin m → ℝ)) × (Fin n → ℂ) =>
        (x.1, ((⟨p, v⟩ : TangentBundle (𝓡∂ 2) S), x.2)) :=
    contDiff_fst.contMDiff.prodMk (contMDiff_const.prodMk contDiff_snd.contMDiff)
  exact (h1.comp (0 : (P × (Fin m → ℝ)) × (Fin n → ℂ)) h2.contMDiffAt).contDiffAt.differentiableAt
    (by simp)

include hF hu h hC in
/-- The derivative in the direction of the functions. -/
private theorem fderiv_familyForm_snd (p : S) (v : EuclideanSpace ℝ (Fin 2)) (c : Fin n → ℂ) :
    fderiv ℝ (fun x : (P × (Fin m → ℝ)) × (Fin n → ℂ) =>
      familyForm J' e₀ a b F μ τ x.1 (⟨p, v⟩, x.2)) 0 (0, c) =
        a p (linearisedEquation (J' e₀) u (fun q => b q c) p v) := by
  have hba (p : S) (e : E) : b p (a p e) = e := (h.apply_apply p e).1
  have hFs := hF.contMDiffAt (p := p) (mem_ball_self hF.pos)
  have hF0 : F p 0 = u p := hF.apply_zero p
  let g (z : Fin n → ℂ) : Fin n → ℂ := familyForm J' e₀ a b F μ τ (0 : P × (Fin m → ℝ)) (⟨p, v⟩, z)
  set D := fderiv ℝ (fun x : (P × (Fin m → ℝ)) × (Fin n → ℂ) =>
    familyForm J' e₀ a b F μ τ x.1 (⟨p, v⟩, x.2)) 0 with hD
  have hg : HasFDerivAt g (D.comp (.inr ℝ (P × (Fin m → ℝ)) (Fin n → ℂ))) 0 :=
    HasFDerivAt.comp (0 : Fin n → ℂ) (f := fun z => ((0 : P × (Fin m → ℝ)), z))
      (differentiableAt_familyForm hC p v).hasFDerivAt
        ((hasFDerivAt_const (0 : P × (Fin m → ℝ)) (0 : Fin n → ℂ)).prodMk (hasFDerivAt_id _))
  let T (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] E :=
    (tangentCoordChange 𝓘(ℝ, E) (F p z) (u p) (F p z)).comp (fibreDeriv F p z)
  have hT : DifferentiableAt ℝ T 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, (Fin n → ℂ) →L[ℝ] E) ∞ T 0 := by
      refine contMDiffAt_clm fun c => ?_
      have h2 := (contMDiffAt_field_iff.1 (contMDiffAt_fibreDeriv hFs c)).2
      rw [hF0] at h2
      exact h2.comp (0 : Fin n → ℂ) (f := fun z => (p, z)) (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h1.contDiffAt.differentiableAt (by simp)
  have hT0 : T 0 = b p := by
    refine ContinuousLinearMap.ext fun c => ?_
    have h1 : fibreDeriv F p 0 = b p := (hF.hasMFDerivAt p).mfderiv
    change tangentCoordChange 𝓘(ℝ, E) (F p 0) (u p) (F p 0) (fibreDeriv F p 0 c) = b p c
    rw [hF0, h1]
    exact tangentCoordChange_self (mem_extChartAt_source (u p))
  have hj : familySurface P μ (0 : P × (Fin m → ℝ)) p = turn := (hC.zero p).1
  have hg0 : g 0 = 0 := (hC.zero p).2.2 v
  obtain ⟨ψ', hψ, hψ'⟩ := hasFDerivAt_equation hF hu.isAlmostComplexStructure p v c
  have h1 : (fun z => T z (g z)) =ᶠ[𝓝 0] fun z => tangentCoordChange 𝓘(ℝ, E) (F p z) (u p) (F p z)
      (curveDeriv (fun q => F q z) p v + structureAt (J' e₀) (F p z)
        (curveDeriv (fun q => F q z) p (turn v))) := by
    filter_upwards [ball_mem_nhds (0 : Fin n → ℂ) hF.pos] with z hz
    have h2 : fibreDeriv F p z (g z) = curveDeriv (E := E) (fun q => F q z) p v +
        structureAt (J' (e₀ + (0 : P × (Fin m → ℝ)).1)) (F p z)
          (curveDeriv (fun q => F q z) p (familySurface P μ (0 : P × (Fin m → ℝ)) p v)) :=
      apply_pullbackForm (hF.fibreDeriv_proj hba hz) (hF.eq_zero p z hz) v
    rw [hj, Prod.fst_zero, add_zero] at h2
    exact congrArg (tangentCoordChange 𝓘(ℝ, E) (F p z) (u p) (F p z)) h2
  have h2 := congrArg (fun L : (Fin n → ℂ) →L[ℝ] E => L c)
    ((hT.hasFDerivAt.clm_apply hg).unique (hψ'.congr_of_eventuallyEq h1))
  simp only [ContinuousLinearMap.comp_apply, hg0, map_zero, add_zero, hT0, hψ,
    ContinuousLinearMap.inr_apply] at h2
  have h3 (z : Fin n → ℂ) : a p (b p (g z)) = g z := by
    have h4 : ∑ k, (0 : P × (Fin m → ℝ)).2 k • τ k p = 0 :=
      Finset.sum_eq_zero fun k _ => zero_smul ℝ (τ k p)
    have h5 : g z - a p (b p (g z)) = _ := sub_pullbackForm (hba p) v
    rw [h4] at h5
    exact (sub_eq_zero.1 (h5.trans (by simp))).symm
  have h4 : HasFDerivAt (fun z => a p (b p (g z))) _ 0 :=
    ((a p).comp (b p)).hasFDerivAt.comp (0 : Fin n → ℂ) hg
  have h5 := congrArg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => L c)
    (h4.unique (hg.congr_of_eventuallyEq (.of_forall h3)))
  rw [← h2]
  exact h5.symm

omit [FiniteDimensional ℝ E] in
include hF h hC in
/-- The derivative in the direction of the parameters. -/
private theorem fderiv_familyForm_fst (p : S) (v : EuclideanSpace ℝ (Fin 2)) (y : Fin m → ℝ) :
    fderiv ℝ (fun x : (P × (Fin m → ℝ)) × (Fin n → ℂ) =>
      familyForm J' e₀ a b F μ τ x.1 (⟨p, v⟩, x.2)) 0 ((0, y), 0) =
        ∑ k, y k • (a p (structureAt (J' e₀) (u p) (curveDeriv u p (μ k p v))) +
          ((τ k p v + Complex.I • τ k p (turn v)) -
            a p (b p (τ k p v + Complex.I • τ k p (turn v))))) := by
  have hba (p : S) (e : E) : b p (a p e) = e := (h.apply_apply p e).1
  let G (y : Fin m → ℝ) : Fin n → ℂ := familyForm J' e₀ a b F μ τ ((0 : P), y) (⟨p, v⟩, 0)
  set D := fderiv ℝ (fun x : (P × (Fin m → ℝ)) × (Fin n → ℂ) =>
    familyForm J' e₀ a b F μ τ x.1 (⟨p, v⟩, x.2)) 0 with hD
  have hG : HasFDerivAt G (D.comp ((ContinuousLinearMap.inl ℝ (P × (Fin m → ℝ)) (Fin n → ℂ)).comp
      (.inr ℝ P (Fin m → ℝ)))) 0 :=
    HasFDerivAt.comp (0 : Fin m → ℝ) (f := fun y => (((0 : P), y), (0 : Fin n → ℂ)))
      (differentiableAt_familyForm hC p v).hasFDerivAt
        (((ContinuousLinearMap.inl ℝ (P × (Fin m → ℝ)) (Fin n → ℂ)).comp
          (.inr ℝ P (Fin m → ℝ))).hasFDerivAt)
  have h1 : fibreDeriv F p 0 = b p := (hF.hasMFDerivAt p).mfderiv
  have h3 : liftAlong (a p) (b p) = a p := by
    have h4 : (b p).comp (a p) = .id ℝ E := ContinuousLinearMap.ext (hba p)
    rw [liftAlong, h4, ContinuousLinearMap.inverse_id, ContinuousLinearMap.comp_id]
  have h4 (y : Fin m → ℝ) : G y = a p (curveDeriv u p v + structureAt (J' e₀) (u p)
      (curveDeriv u p (tilted (∑ k, y k • μ k p) v))) +
        (ContinuousLinearMap.id ℝ (Fin n → ℂ) - (a p).comp (b p)) (∑ k, y k • τ k p v +
          Complex.I • ∑ k, y k • τ k p (tilted (∑ k, y k • μ k p) v)) := by
    have h5 : curveDeriv (E := E) (fun p => F p 0) p = curveDeriv u p :=
      congrArg (fun f => curveDeriv (E := E) f p) (funext hF.apply_zero)
    change pullbackForm (a p) (b p) (fibreDeriv F p 0) (structureAt (J' (e₀ + (0 : P))) (F p 0))
      (tilted (∑ k, y k • μ k p)) (curveDeriv (fun q => F q 0) p) (∑ k, y k • τ k p) v = _
    rw [pullbackForm, h1, h3, h5, hF.apply_zero, add_zero]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, sum_apply]
  have hR := hasFDerivAt_tilted (μ := fun k => μ k p) v
  have h6 : HasFDerivAt (fun y : Fin m → ℝ => ∑ k, y k • τ k p v)
      (∑ k, (ContinuousLinearMap.proj k : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (τ k p v)) 0 :=
    HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply k _).smul_const (τ k p v)
  have h7 : HasFDerivAt (fun y : Fin m → ℝ => ∑ k, y k • τ k p (tilted (∑ k, y k • μ k p) v))
      (∑ k, (ContinuousLinearMap.proj k : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (τ k p (turn v))) 0 := by
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasFDerivAt_apply k (0 : Fin m → ℝ)).smul
        ((τ k p).hasFDerivAt.comp (0 : Fin m → ℝ) hR)).congr_fderiv ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    have h8 : tilted (∑ k, (0 : Fin m → ℝ) k • μ k p) = turn :=
      (congrArg tilted (Finset.sum_eq_zero fun k _ => zero_smul ℝ (μ k p))).trans tilted_zero
    simp only [Function.comp_apply, h8]
    simp
  have h8 := (((a p).comp ((structureAt (J' e₀) (u p)).comp (curveDeriv u p))).hasFDerivAt.comp
    (0 : Fin m → ℝ) hR).const_add (a p (curveDeriv u p v))
  have h9 := (ContinuousLinearMap.id ℝ (Fin n → ℂ) - (a p).comp (b p)).hasFDerivAt.comp
    (0 : Fin m → ℝ) (h6.add (h7.const_smul Complex.I))
  have h10 := congrArg (fun L : (Fin m → ℝ) →L[ℝ] (Fin n → ℂ) => L y)
    (hG.unique ((h8.add h9).congr_of_eventuallyEq (.of_forall fun y => by
      rw [h4, map_add]
      rfl)))
  refine h10.trans ?_
  simp only [Finset.sum_add_distrib, smul_add, smul_sub, Finset.smul_sum, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, map_sum, map_add, map_smul, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_apply,
    ContinuousLinearMap.id_apply, Finset.sum_sub_distrib, smul_comm Complex.I]
  abel

include hF hu h hC in
/-- **The linearised equation** of the functions. -/
theorem linearTerm_familyForm (hτ : ∀ k, τ k ∈ antilinearForms S n) (y : Fin m → ℝ)
    (z : S → Fin n → ℂ) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    linearTerm (familyForm J' e₀ a b F μ τ) ((0 : P), y) z p v = dbar z p v +
      a p (linearisedEquation (J' e₀) u (fun q => b q (z p)) p v) +
        ∑ k, y k • (a p (structureAt (J' e₀) (u p) (curveDeriv u p (μ k p v))) +
          (2 : ℝ) • (τ k p v - a p (b p (τ k p v)))) := by
  have h1 : ((((0 : P), y), z p) : (P × (Fin m → ℝ)) × (Fin n → ℂ)) = (0, z p) + ((0, y), 0) := by
    simp
  have h2 (k : Fin m) : τ k p v + Complex.I • τ k p (turn v) = (2 : ℝ) • τ k p v := by
    rw [(hτ k).2, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, two_smul]
  rw [linearTerm, h1, map_add, fderiv_familyForm_snd hF hu h hC, fderiv_familyForm_fst hF h hC,
    ← add_assoc]
  simp only [h2, map_smul, smul_sub]

end Family

end BareCurves
