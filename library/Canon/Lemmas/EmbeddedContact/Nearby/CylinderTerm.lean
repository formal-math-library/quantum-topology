/-
The equation of the surfaces near the cylinder over a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FramedCylinder
import Canon.Lemmas.EmbeddedContact.Nearby.TermOperator
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscFamily

/-!
# Graphs over cylinders

The translations of `ℝ × M` are symmetries of the cylinder over a closed orbit. So the equation of
the surfaces near the cylinder depends only on the time.

## Main results

* `EmbeddedContact.graphTerm_orbitCylinder_mul`: the equation is invariant.
* `EmbeddedContact.potential_orbitCylinder`: the potential depends only on the time.
* `EmbeddedContact.graphTurn_zero`: the complex structure of the normal planes of a curve.
* `EmbeddedContact.graphPart_zero`: the part of the linearised equation that is not complex linear.
-/

open Complex FarFloer.Taubes Filter Set
open Canon.Models.RiemannSphereOnePoint
open EmbeddedContact.StandardTube (hasMFDerivAt_of_coe)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

attribute [local instance] sphereChartedSpace

section Scale

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]

theorem hasMFDerivAt_coe (w : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => (w : OnePoint ℂ)) w (.id ℝ ℂ) := by
  refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
  have h1 : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w (fun w : ℂ => (w : OnePoint ℂ)) = id :=
    funext chartZero_coe
  rw [h1]
  exact hasFDerivWithinAt_id _ _

/-- Derivatives of maps of the sphere in a multiple of the coordinate. -/
theorem mfderiv_coe_mul (f : OnePoint ℂ → N) {l : ℂ} (hl : l ≠ 0) (w h : ℂ) :
    (show ℂ →L[ℝ] F from mfderiv 𝓘(ℝ, ℂ) I f ((l * w : ℂ) : OnePoint ℂ)) (l * h) =
      (show ℂ →L[ℝ] F from mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ => f ((l * w : ℂ) : OnePoint ℂ)) w) h := by
  have h1 (a b : ℂ) : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => a * w) b
      (show ℂ →L[ℝ] ℂ from a • .id ℝ ℂ) :=
    ((a • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt).hasMFDerivAt
  by_cases hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f ((l * w : ℂ) : OnePoint ℂ)
  · exact (DFunLike.congr_fun
      (hf.hasMFDerivAt.comp w ((hasMFDerivAt_coe (l * w)).comp w (h1 l w))).mfderiv h).symm
  · have h2 : ¬MDifferentiableAt 𝓘(ℝ, ℂ) I (fun w : ℂ => f ((l * w : ℂ) : OnePoint ℂ)) w := by
      intro h2
      have h3 : w = l⁻¹ * (l * w) := (inv_mul_cancel_left₀ hl w).symm
      rw [h3] at h2
      have h4 := h2.hasMFDerivAt.comp (l * w) (h1 l⁻¹ (l * w))
      refine hf (hasMFDerivAt_of_coe (h4.congr_of_eventuallyEq
        (.of_forall fun a => ?_))).mdifferentiableAt
      simp [mul_inv_cancel_left₀ hl]
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt h2]
    rfl

end Scale

variable {M : Type*} {γ : ℝ → M} {T : ℝ}

/-- Translations of the cylinder. -/
theorem orbitCylinder_map_mul {l : ℝ} (hl : 0 < l) {w : ℂ} (hw : w ≠ 0) :
    (orbitCylinder γ T).map ((l * w : ℂ) : OnePoint ℂ) =
      (((orbitCylinder γ T).map (w : OnePoint ℂ)).1 + T / (2 * Real.pi) * Real.log l,
        ((orbitCylinder γ T).map (w : OnePoint ℂ)).2) := by
  refine Prod.ext ?_ (congrArg (fun t => γ (T / (2 * Real.pi) * t)) (arg_real_mul w hl))
  change T / (2 * Real.pi) * Real.log ‖l * w‖ = T / (2 * Real.pi) * Real.log ‖w‖ + _
  rw [norm_mul, norm_real, Real.norm_of_nonneg hl.le, Real.log_mul hl.ne' (norm_ne_zero_iff.2 hw)]
  ring

theorem tendsto_mul_atTop_infty {w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun l : ℝ => ((l * w : ℂ) : OnePoint ℂ)) atTop (𝓝[≠] OnePoint.infty) := by
  rw [OnePoint.nhdsNE_infty_eq, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  refine tendsto_map.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
  simpa only [norm_mul, norm_real] using
    tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hw)

/-- The time is constant on half lines. -/
theorem endCoordinate_infty_mul_im {l : ℝ} (hl : 0 < l) {w : ℂ} (hw : w ≠ 0) :
    let p : (orbitCylinder γ T).Domain := (OnePoint.infty : OnePoint ℂ)
    (endCoordinate (orbitCylinder γ T) p 1 ((l * w : ℂ) : OnePoint ℂ)).im =
      (endCoordinate (orbitCylinder γ T) p 1 (w : OnePoint ℂ)).im := by
  intro p
  have h1 (y : ℂ) (hy : y ≠ 0) : (endCoordinate (orbitCylinder γ T) p 1 (y : OnePoint ℂ)).im =
      -(1 / (2 * Real.pi)) * (y⁻¹).arg := by
    have h1 : endCoordinate (orbitCylinder γ T) p 1 (y : OnePoint ℂ) =
        (-(1 / (2 * Real.pi)) : ℝ) * log y⁻¹ := by
      refine Eq.trans ?_ (congrArg (fun x => ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) * log x)
        (chartInfty_coe_sub hy))
      exact congrArg (· * _) (by simp)
    rw [h1, im_ofReal_mul, log_im]
  rw [h1 _ (mul_ne_zero (ofReal_ne_zero.2 hl.ne') hw), h1 w hw, mul_inv, ← ofReal_inv,
    arg_real_mul _ (inv_pos.2 hl)]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) M → M}
  {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **The equation is invariant** under translations. -/
theorem graphTerm_orbitCylinder_mul {l : ℝ} (hl : 0 < l) {w : ℂ} (hw : w ≠ 0) :
    let v := orbitCylinder γ T
    let e (z : v.Domain) : ℝ × Space := (0, ψ (v.map z).2)
    graphTerm α J X E v e cylinderField ((l * w : ℂ) : OnePoint ℂ) =
      graphTerm α J X E v e cylinderField (w : OnePoint ℂ) := by
  intro v e
  let c := T / (2 * Real.pi) * Real.log l
  let F (a : ℂ) (p : ℝ × M) : ℝ × M :=
    let ξ := complexLine α J p.2 (0, ψ p.2) a
    (p.1 + ξ.1, E ⟨p.2, ξ.2⟩)
  have h1 (a y : ℂ) (hy : y ≠ 0) :
      (constantMove α J E v e a).map ((l * y : ℂ) : OnePoint ℂ) =
        (((constantMove α J E v e a).map (y : OnePoint ℂ)).1 + c,
          ((constantMove α J E v e a).map (y : OnePoint ℂ)).2) :=
    (congrArg (F a) (orbitCylinder_map_mul hl hy)).trans (Prod.ext (add_right_comm _ _ _) rfl)
  have h2 (a h : ℂ) : curveDeriv (constantMove α J E v e a) ((l * w : ℂ) : OnePoint ℂ) (l * h) =
      curveDeriv (constantMove α J E v e a) (w : OnePoint ℂ) h := by
    let g (y : ℂ) : ℝ × M := (constantMove α J E v e a).map (y : OnePoint ℂ)
    have h3 (l : ℂ) (hl : l ≠ 0) : curveDeriv (constantMove α J E v e a)
        ((l * w : ℂ) : OnePoint ℂ) (l * h) = pairDeriv (fun y => g (l * y)) w h :=
      Prod.ext (mfderiv_coe_mul (fun z => ((constantMove α J E v e a).map z).1) hl w h)
        (mfderiv_coe_mul (fun z => ((constantMove α J E v e a).map z).2) hl w h)
    have h4 := h3 1 one_ne_zero
    simp only [one_mul] at h4
    rw [h3 l (ofReal_ne_zero.2 hl.ne'), h4, ← pairDeriv_shift g c]
    refine congrFun (pairDeriv_congr ?_) h
    filter_upwards [isOpen_ne.mem_nhds hw] with y hy using h1 a y hy
  have h3 (a : ℂ) : normalDeriv α J E v e cylinderField ((l * w : ℂ) : OnePoint ℂ) a =
      normalDeriv α J E v e cylinderField (w : OnePoint ℂ) a := by
    refine ContinuousLinearMap.ext fun p => congrArg₂ (fun x y : ℝ × Space => x + y) ?_ ?_
    · refine Eq.trans ?_ (h2 a _)
      refine congrArg (curveDeriv (constantMove α J E v e a) ((l * w : ℂ) : OnePoint ℂ)) ?_
      change 2 * Real.pi * (l * w) * p.1 = l * (2 * Real.pi * w * p.1)
      ring
    · refine Eq.trans ?_ (congrFun (pairDeriv_shift
        (fun a => (constantMove α J E v e a).map (w : OnePoint ℂ)) c a) p.2)
      exact congrArg (fun g => pairDeriv g a p.2) (funext fun a => h1 a w hw)
  funext q
  simp only [graphTerm, normalStructure]
  rw [h3, h1 _ _ hw]

/-- **The potential** of the cylinder depends only on the time. -/
theorem potential_orbitCylinder [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hγ : Manifold3.IsReebOrbit α γ T)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (hψ1 : ∀ t, Manifold.extDeriv (𝓡 3) α (γ t) ![ψ (γ t), J (γ t) (ψ (γ t))] = 1) :
    let v := orbitCylinder γ T
    let p : v.Domain := (OnePoint.infty : OnePoint ℂ)
    ∀ {V A}, IsFramedCurve α J v cylinderSide 0 (fun z => (0, ψ (v.map z).2)) cylinderField V A →
      ∀ z ∈ v.interior, V z = A p (endCoordinate v p 1 z).im := by
  intro v p V A h z hz
  obtain ⟨Ψ, K, hK, hd⟩ := exists_isTube_frame hα hJ hψ hψα hγ.1 hγ.2.1 hγ.2.2.1 hψ1
  have h1 (w : ℂ) (hw : w ≠ 0) :
      V (w : OnePoint ℂ) = Ends.normalTerm K (w.arg / (2 * Real.pi)) := by
    ext1 c
    have hz : (w : OnePoint ℂ) ∈ v.interior := mem_interior_orbitCylinder.2 ⟨w, hw, rfl⟩
    obtain ⟨ψ', k, hψ', he⟩ := h.exists_isLineFrame
    obtain ⟨D, hD, h2⟩ := surfaceOperator_of_mem (X := cylinderField) (T := V) (f := fun _ => c) hz
    have h3 : D = 0 := hD.trans mfderiv_const
    have h4 := (normalOperator_orbitCylinder hα hγ hw hJ hψα hK hd (f := fun _ => c)
      (differentiableAt_const _)).symm.trans ((congrArg (fun q : FormAlong fun _ : Unit => v =>
        q () (w : OnePoint ℂ) (2 * Real.pi * w)) (h.normalOperator_eq (fun _ => c)
          contMDiffOn_const)).trans (frameForm_apply (h.isSurfaceField.ne_zero _ hz) _))
    have h5 := congrArg (quotientMap α J (v.map (w : OnePoint ℂ)).2
      (0, ψ (v.map (w : OnePoint ℂ)).2)) h4
    rw [quotientMap_complexLine hα hJ, quotientMap_complexLine hα hJ,
      quotientMap_self hα hJ _ (he.ne_zero _ hz), mul_one, mul_one, h2, h3] at h5
    simpa [cylinderOperator] using h5.symm
  obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
  have h2 := (h.isSurfacePotential.tendsto p (mem_punctures_orbitCylinder.2 (.inl rfl))).comp
    (tendsto_mul_atTop_infty hw)
  refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2)
  filter_upwards [eventually_gt_atTop 0] with l hl
  have h3 : endTurn v p (cylinderSide p) ((0 : v.Domain → ℤ) p) ((l * w : ℂ) : OnePoint ℂ) = 1 := by
    simp [endTurn]
  refine congrArg₂ (fun a b : ℂ →L[ℝ] ℂ => a - b) ?_ ?_
  · refine Eq.trans ?_ (congrArg (· • V ((l * w : ℂ) : OnePoint ℂ)) h3.symm)
    rw [one_smul, h1 _ hw, h1 _ (mul_ne_zero (ofReal_ne_zero.2 hl.ne') hw), arg_real_mul w hl]
  · exact congrArg (A p) (endCoordinate_infty_mul_im hl hw).symm

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The jets of constant functions. -/
theorem fieldJet_of_eventuallyEq {v : Parametrisation M} {Y g : v.Domain → ℂ} {z : v.Domain} {w : ℂ}
    (hg : g =ᶠ[𝓝 z] fun _ => w) : fieldJet Y g z = (w, 0, 0) := by
  have h : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) = 0 :=
    hg.mfderiv_eq.trans mfderiv_const
  exact Prod.ext hg.self_of_nhds (Prod.ext (DFunLike.congr_fun h _) (DFunLike.congr_fun h _))

/-- The complex structure of the normal planes of a curve, for a structure that agrees with the
given one along the curve. -/
theorem graphTurn_zero {o : Manifold.Orientation (𝓡 3) M} (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hE : Manifold.IsLocalAddition E) {v : Parametrisation M}
    {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {z : v.Domain}
    (hD : (normalDeriv α J E v e Y z 0).IsInvertible)
    (hX : X (v.map z).2 = complexStructure α J (v.map z).2) (w : ℂ) :
    graphTurn α J X E v e Y 0 z w = I * w := by
  have h1 (w : ℂ) : normalDeriv α J E v e Y z 0 (0, w) = complexLine α J (v.map z).2 (e z) w := by
    rw [normalDeriv_zero hE, mul_zero, map_zero, zero_add]
  have h2 : X ((constantMove α J E v e 0).map z).2 (normalDeriv α J E v e Y z 0 (0, w)) =
      normalDeriv α J E v e Y z 0 (0, I * w) := by
    rw [map_constantMove_zero hE, hX, h1, h1, complexStructure_complexLine hα hJ]
  have h3 : graphQuotient α J E v e Y 0 z (normalDeriv α J E v e Y z 0 (0, I * w)) = I * w := by
    have h4 (L : ℂ →L[ℝ] ℂ) : (ContinuousLinearMap.snd ℝ ℂ ℂ - L.comp (Y z • .fst ℝ ℂ ℂ))
        ((normalDeriv α J E v e Y z 0).inverse (normalDeriv α J E v e Y z 0 (0, I * w))) =
          I * w := by
      rw [hD.inverse_apply_self]
      simp
    exact h4 _
  exact (congrArg _ h2).trans h3

/-- The part of the linearised equation that is not complex linear, for such a structure. -/
theorem graphPart_zero {o : Manifold.Orientation (𝓡 3) M} (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hE : Manifold.IsLocalAddition E) {v : Parametrisation M}
    {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {z : v.Domain} (hz : z ∈ v.interior)
    (hD : ∀ᶠ z in 𝓝 z, (normalDeriv α J E v e Y z 0).IsInvertible ∧
      X (v.map z).2 = complexStructure α J (v.map z).2) {A : ℂ →L[ℝ] ℂ}
    (hA : ∀ w, fderiv ℝ (graphTerm α J X E v e Y z) 0 w = -A w.1) {c : ℝ}
    (hY : curveDeriv v z (Y z) = (c, 0)) (δ : ℝ) (w : ℂ) :
    graphPart α J X E v e Y 0 δ z w = 1 / 2 * (A w + I * A (I * w)) + δ * c * w := by
  have h1 {g : v.Domain → ℂ} {w : ℂ} (hg : g =ᶠ[𝓝 z] fun _ => w) :
      graphOperator α J X E v e Y 0 g z = A w := by
    obtain ⟨D, hD, h1⟩ := surfaceOperator_of_mem (X := Y) (T := 0) (f := g) hz
    have h2 : D = 0 := hD.trans (hg.mfderiv_eq.trans mfderiv_const)
    have h3 : fieldJet Y 0 z = 0 := fieldJet_of_eventuallyEq .rfl
    rw [graphOperator, h1, h2, fieldJet_of_eventuallyEq hg, h3, hA]
    simp
  have h2 : ∀ᶠ z in 𝓝 z, ∀ w, graphTurn α J X E v e Y 0 z w = I * w :=
    hD.mono fun z hz => graphTurn_zero hα hJ hE hz.1 hz.2
  have h3 : curveDeriv (moved E v (frameSection α J v e 0 ())) z (Y z) = (c, 0) := by
    refine Eq.trans ?_ hY
    exact congrArg (fun f : v.Domain → ℝ × M => curveDeriv { v with map := f } z (Y z))
      (map_constantMove_zero hE)
  have h4 : (X ((constantMove α J E v e 0).map z).2 (c, 0)).1 = 0 := by
    rw [map_constantMove_zero hE, hD.self_of_nhds.2]
    simp [complexStructure]
  set h := curveDeriv (moved E v (frameSection α J v e 0 ())) z (Y z)
  let Q (w : ℂ) : ℂ := (1 / 2 : ℝ) • (graphOperator α J X E v e Y 0 (fun _ => w) z -
    I * graphTurn α J X E v e Y 0 z
      (I * graphOperator α J X E v e Y 0 (fun z' => graphTurn α J X E v e Y 0 z' w) z)) +
    δ • (I * ((X ((constantMove α J E v e 0).map z).2 h).1 • w -
      h.1 • graphTurn α J X E v e Y 0 z w))
  have h5 (w : ℂ) : Q w = 1 / 2 * (A w + I * A (I * w)) + δ * c * w := by
    simp only [Q]
    rw [h1 (w := w) .rfl, h1 (h2.mono fun z hz => hz w), h2.self_of_nhds, h2.self_of_nhds, h3, h4]
    simp only [real_smul]
    push_cast
    linear_combination -(I * A (I * w) / 2 + δ * c * w) * I_mul_I
  have h6 (w : ℂ) : A w = w.re * A 1 + w.im * A I := by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • I by simp, map_add, map_smul, map_smul]
    simp
  change w.re • Q 1 + w.im • Q I = _
  rw [h5, h5, h6 w, h6 (I * w), I_mul_re, I_mul_im, mul_one, I_mul_I, map_neg]
  simp only [real_smul]
  push_cast
  linear_combination δ * c * re_add_im w

end EmbeddedContact
