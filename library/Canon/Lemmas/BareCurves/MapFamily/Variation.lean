/-
The linearised equation of the functions that give holomorphic maps near a given one.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Variation
import Canon.Lemmas.BareCurves.Linear.Velocity
import Canon.Lemmas.BareCurves.MapFamily.Equation

/-!
# Variations of holomorphic maps

Holomorphic maps near a given one are solutions of an equation for functions.  When a function moves
the left side of its equation changes by the left side of the linearised equation of the map.

## Main results

* `BareCurves.hasDerivAt_mapVariation`: the derivative of `dw v + J (dw (j v))`.
* `BareCurves.IsAddition.exists_hasVariation`: **the linearised equation of functions** is that of
  maps.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **The derivative of `dw v + J (dw (j v))`** when the parameter `q` and the map `w` move, in the
chart at the point. -/
theorem hasDerivAt_mapVariation [IsManifold (𝓡∂ 2) ∞ S] {J' : Q → S → EndoField E X}
    {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {w : ℝ → S → X} {p : S}
    (hw : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun x : ℝ × S => w x.1 x.2) (0, p)) {q : Q}
    (hJ : ContDiffAt ℝ ∞ (fun x : Q × E => structureInChart (J' x.1 p) (w 0 p) x.2)
      (q, extChartAt 𝓘(ℝ, E) (w 0 p) (w 0 p))) {v : EuclideanSpace ℝ (Fin 2)}
    (hj : DifferentiableAt ℝ (fun q => j q p v) q) (c : Q) :
    HasDerivAt (fun s : ℝ => tangentCoordChange 𝓘(ℝ, E) (w s p) (w 0 p) (w s p)
        (curveDeriv (w s) p v + structureAt (J' (q + s • c) p) (w s p)
          (curveDeriv (w s) p (j (q + s • c) p v))))
      (mapVariation J' j q (w 0) c (fun p => velocity E (fun s => w s p) 0) p v) 0 := by
  have hq : HasDerivAt (fun s : ℝ => q + s • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add q
  have hq0 : q + (0 : ℝ) • c = q := by simp
  let D (s : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (fun q => extChartAt 𝓘(ℝ, E) (w 0 p) (w s q)) p
  let N (s : ℝ) : E →L[ℝ] E :=
    structureInChart (J' (q + s • c) p) (w 0 p) (extChartAt 𝓘(ℝ, E) (w 0 p) (w s p))
  have hD : HasDerivAt D _ 0 := hasDerivAt_mfderiv_inChart hw
  have hN : HasDerivAt N _ 0 :=
    hasDerivAt_structureInChart (J' := fun q => J' q p) hw (by rwa [hq0]) hq
  have hT : ∀ᶠ s in 𝓝 0, w s p ∈ (extChartAt 𝓘(ℝ, E) (w 0 p)).source ∧ ∀ a,
      tangentCoordChange 𝓘(ℝ, E) (w s p) (w 0 p) (w s p) (curveDeriv (w s) p a) = D s a :=
    eventually_curveDeriv_inChart hw
  have hD0 : D 0 = curveDeriv (w 0) p := ContinuousLinearMap.ext fun a =>
    (hT.self_of_nhds.2 a).symm.trans (tangentCoordChange_self (mem_extChartAt_source (w 0 p)))
  have hN0 : N 0 = structureAt (J' q p) (w 0 p) := by
    simp only [N, hq0]
    exact structureInChart_self (w 0 p)
  have hA : DifferentiableAt ℝ (fun q => structureAt (J' q p) (w 0 p)) q := by
    have h1 := (hJ.differentiableAt (by simp)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (extChartAt 𝓘(ℝ, E) (w 0 p) (w 0 p)))
    exact h1.differentiableAt.congr_of_eventuallyEq
      (.of_forall fun q => (structureInChart_self (J := J' q p) (w 0 p)).symm)
  have hB : HasFDerivAt (fun q => curveDeriv (w 0) p (j q p v)) _ q :=
    (curveDeriv (E := E) (w 0) p).hasFDerivAt.comp q hj.hasFDerivAt
  have h1 : mapVariation J' j q (w 0) c (fun p => velocity E (fun s => w s p) 0) p v = _ :=
    congrArg (_ + ·) (congrArg (fun L : Q →L[ℝ] E => L c) (hA.hasFDerivAt.clm_apply hB).fderiv)
  refine (((hD.clm_apply (hasDerivAt_const 0 v)).add (hN.clm_apply (hD.clm_apply
    (hj.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hq hq0.symm)))).congr_deriv
      ?_).congr_of_eventuallyEq ?_
  · rw [h1, hD0, hN0]
    simp only [variation, Function.comp_apply, hq0, map_zero, map_add, add_zero, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel
  · filter_upwards [hT] with s hs
    have h2 := structureInChart_tangentCoordChange (J := J' (q + s • c) p)
      (mem_extChartAt_source (I := 𝓘(ℝ, E)) (w s p)) hs.1 (curveDeriv (w s) p (j (q + s • c) p v))
    rw [hs.2, structureInChart_self] at h2
    rw [map_add, hs.2, ← h2]
    rfl

variable {n : ℕ} {L : Set X} {u : S → X} {R : S → Set E} {a : S → E →L[ℝ] (Fin n → ℂ)}
  {b : S → (Fin n → ℂ) →L[ℝ] E} {F : S → (Fin n → ℂ) → X} {ρ r : ℝ} {J' : Q → S → EndoField E X}
  {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {τ : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}

/-- The structures are smooth in the charts at all points near the map `u`. -/
private theorem exists_forall_contDiffAt [CompactSpace S] (hF : IsAddition L u a b F ρ)
    (hJ : IsSheetFamily J' 0 u) : ∃ ε > 0, ∀ q p z, ‖q‖ < ε → ‖z‖ < ε →
      ContDiffAt ℝ ∞ (fun x : Q × E => structureInChart (J' x.1 p) (F p z) x.2)
        (q, extChartAt 𝓘(ℝ, E) (F p z) (F p z)) := by
  have h1 : ∀ᶠ x : Q × (Fin n → ℂ) in 𝓝 0, ∀ p ∈ (univ : Set S), ContDiffAt ℝ ∞
      (fun y : Q × E => structureInChart (J' y.1 p) (F p x.2) y.2)
        (x.1, extChartAt 𝓘(ℝ, E) (F p x.2) (F p x.2)) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    obtain ⟨O, hO, -, hO'⟩ := hJ.1 p
    have h2 : ContinuousAt (fun x : (Q × (Fin n → ℂ)) × S => (x.1.1, x.2, F x.2 x.1.2)) (0, p) :=
      (continuousAt_fst.comp continuousAt_fst).prodMk (continuousAt_snd.prodMk
        (ContinuousAt.comp (f := fun x : (Q × (Fin n → ℂ)) × S => (x.2, x.1.2)) (x := (0, p))
          (hF.contMDiffAt (p := p) (mem_ball_self hF.pos)).continuousAt (by fun_prop)))
    have h3 := h2.eventually (eventually_eventually_nhds.2 (hF.apply_zero p ▸ hJ.2 p))
    have h4 : ContinuousAt (fun x : (Q × (Fin n → ℂ)) × S => x.1.1) (0, p) := by fun_prop
    filter_upwards [h3, h4.eventually (eventually_mem_nhds_iff.2 hO)] with x h5 h6
    refine contDiffAt_structureInChart_family (J' := fun q => J' q x.2) ((hO'.contMDiffAt
      (prod_mem_nhds h6 univ_mem)).congr_of_eventuallyEq ?_)
    have h7 : ContinuousAt (fun y : Q × X => (y.1, x.2, y.2)) (x.1.1, F x.2 x.1.2) := by fun_prop
    filter_upwards [h7.eventually h5] with y hy
    rw [hy]
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_ball.eventually_iff.1 h1
  exact ⟨ε, hε, fun q p z hq hz => h (x := (q, z)) (mem_ball_zero_iff.2 (max_lt hq hz)) p
    (mem_univ p)⟩

/-- **The linearised equation of functions** is that of the maps which they give. -/
theorem IsAddition.exists_hasVariation [BorderedRiemannSurface S] [CompactSpace S]
    [FiniteDimensional ℝ E] (hF : IsAddition L u a b F ρ)
    (h : IsTangentSummand u (fun p => structureAt (J' 0 p) (u p)) R a b)
    (hJ : IsSheetFamily J' 0 u)
    (hC : IsCurveFamily r j (mapStructure J' a b F) (mapForm J' j a b F τ)) :
    ∃ ε > 0, ∀ q (z : S → Fin n → ℂ), ‖q‖ < ε → (∀ p, ‖z p‖ < ε) →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z →
      (∀ p v, familyTerm (j q) (mapStructure J' a b F q) (mapForm J' j a b F τ q) z p v = 0) →
      ∀ c (ζ : S → Fin n → ℂ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ ζ →
        ∃ f, HasVariation j (mapStructure J' a b F) (mapForm J' j a b F τ) q z c ζ f ∧
          (∀ p v, fibreDeriv F p (z p) (f p v) = mapVariation J' j q (fun p => F p (z p)) c
            (fun p => fibreDeriv F p (z p) (ζ p)) p v) ∧
          ((∀ p, a p (b p (z p)) = z p) → (∀ p, a p (b p (ζ p)) = ζ p) →
            (∀ s : ℝ, τ (q + s • c) = 0) → ∀ p v, a p (b p (f p v)) = f p v) := by
  obtain ⟨ε, hε, hε'⟩ := exists_forall_contDiffAt hF hJ
  refine ⟨min ε (min ρ r), lt_min hε (lt_min hF.pos hC.pos), fun q z hq hz hzs h0 c ζ hζ => ?_⟩
  obtain ⟨hqε, -, hqr⟩ := (lt_min_iff.1 hq).imp_right lt_min_iff.1
  have hzε (p) : ‖z p‖ < ε := (hz p).trans_le (min_le_left _ _)
  have hzρ (p) : z p ∈ ball (0 : Fin n → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hz p).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hzr (p) : z p ∈ ball (0 : Fin n → ℂ) r :=
    mem_ball_zero_iff.2 ((hz p).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hzm : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z := hzs.mdifferentiable (by simp)
  have hζm : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ζ := hζ.mdifferentiable (by simp)
  obtain ⟨f, hf⟩ := hC.exists_hasVariation (mem_ball_zero_iff.2 hqr) hzr hzm hζm c
  refine ⟨f, hf, fun p v => ?_, fun hz hζ hτ p v => ?_⟩
  · let w (s : ℝ) (p : S) : X := F p ((z + s • ζ) p)
    have hw0 : w 0 = fun p => F p (z p) := funext fun p => by simp [w]
    have hw : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun x : ℝ × S => w x.1 x.2) (0, p) := by
      refine ContMDiffAt.comp_of_eq (g := fun x : S × (Fin n → ℂ) => F x.1 x.2)
        (hF.contMDiffAt (p := p) (hzρ p)) (f := fun x : ℝ × S => (x.2, (z + x.1 • ζ) x.2))
        (contMDiffAt_snd.prodMk ?_) (by simp)
      exact ((hzs.comp contMDiff_snd).add (contMDiff_fst.smul (hζ.comp contMDiff_snd))) _
    have hv : (fun p => velocity E (fun s => w s p) 0) = fun p => fibreDeriv F p (z p) (ζ p) := by
      funext p
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) (fun s : ℝ => (z + s • ζ) p) 0
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (ζ p)) :=
        (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (ζ p)).const_add (z p)).hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (F p) ((z + (0 : ℝ) • ζ) p)
          (fibreDeriv F p (z p) : (Fin n → ℂ) →L[ℝ] E) := by
        rw [zero_smul, add_zero]
        exact ((hF.contMDiffAt (hzρ p)).comp (z p) (f := fun z => (p, z))
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp) |>.hasMFDerivAt
      refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) (h2.comp (0 : ℝ) h1).mfderiv).trans ?_
      exact congrArg (fibreDeriv F p (z p)) (one_smul ℝ (ζ p))
    have h1 := hasDerivAt_mapVariation hw (q := q) (J' := J') (j := j) (v := v)
      (by rw [hw0]; exact hε' q p (z p) hqε (hzε p))
      (differentiableAt_surface hC (mem_ball_zero_iff.2 hqr) p v) c
    let A (s : ℝ) : (Fin n → ℂ) →L[ℝ] E :=
      (tangentCoordChange 𝓘(ℝ, E) (w s p) (w 0 p) (w s p)).comp (fibreDeriv F p ((z + s • ζ) p))
    have hA : ContinuousAt A 0 := by
      have h2 : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, (Fin n → ℂ) →L[ℝ] E) ∞
          (fun x : S × (Fin n → ℂ) => (tangentCoordChange 𝓘(ℝ, E) (F x.1 x.2) (F p (z p))
            (F x.1 x.2)).comp (fibreDeriv F x.1 x.2)) (p, z p) := contMDiffAt_clm fun c =>
        (contMDiffAt_field_iff.1 (contMDiffAt_fibreDeriv (hF.contMDiffAt (p := p) (hzρ p)) c)).2
      have h3 := ContinuousAt.comp_of_eq (f := fun s : ℝ => (p, (z + s • ζ) p)) (x := 0)
        h2.continuousAt (by fun_prop) (by simp)
      simp only [A, hw0]
      exact h3
    have h2 := hasDerivAt_clm_apply_of_eq_zero hA (hf p v) (by simpa using h0 p v)
    have h3 := h2.unique (h1.congr_of_eventuallyEq ?_)
    · have h4 : A 0 = fibreDeriv F p (z p) := ContinuousLinearMap.ext fun e => by
        have h5 := tangentCoordChange_self (I := 𝓘(ℝ, E)) (v := (fibreDeriv F p (z p) e : E))
          (mem_extChartAt_source (w 0 p))
        simpa [A] using h5
      rwa [h4, hv, hw0] at h3
    · have h4 : ContinuousAt (fun s : ℝ => (z + s • ζ) p) 0 := by
        simp only [Pi.add_apply, Pi.smul_apply]
        fun_prop
      have h5 : (z + (0 : ℝ) • ζ) p ∈ ball (0 : Fin n → ℂ) ρ := by
        rw [zero_smul, add_zero]
        exact hzρ p
      filter_upwards [h4.eventually (isOpen_ball.mem_nhds h5)] with s hs
      exact congrArg (tangentCoordChange 𝓘(ℝ, E) (w s p) (w 0 p) (w s p))
        (hF.apply_familyTerm h hs ((hzm p).add ((hζm p).const_smul s)) v)
  · have h1 := ((a p).comp (b p)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf p v)
    refine h1.unique ((hf p v).congr_of_eventuallyEq (.of_forall fun s => ?_))
    refine h.proj_familyTerm (.of_forall fun p => ?_) ((hzm p).add ((hζm p).const_smul s))
      (congrFun (hτ s) p) v
    simp [hz, hζ]

end BareCurves
