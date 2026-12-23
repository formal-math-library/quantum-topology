/-
A point near a glued point with the same phase is that point.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySliceData
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingNearUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionComposite

/-!
# Uniqueness near glued points

The field of the flow on a window of a solution, times the density, is a test path orthogonal to
the orbits along the solution, and its product with the difference to a second solution is the
difference of their phases.  So a solution near a glued point with the same phase is that glued
point, where the adjoint equation along the glued points with this test path has solutions of
bounded integral and both move at a rate of bounded integral.

* `FarTopology.InstantonClosed.exists_radius_eq_of_neckPhase`: for time dependent data.
* `FarTopology.InstantonClosed.exists_eq_of_neckPhase_before`,
  `FarTopology.InstantonClosed.exists_eq_of_neckPhase_after`: near the glued points of a broken
  solution.
-/

open Set MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {K₂ : ℝ}

section

variable {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} (hD : IsSliceData e F G K₂)

include hD

omit [T2Space M] in
/-- The product with the term times the density is the product in the frame of the time. -/
theorem inner_diffField_densityMover (t : ℝ) {A A' : Form M} (hA : IsConnection A)
    (hA' : IsConnection A') :
    ⟪diffField e hA hA', scaleForms e (density hD t) (moverField hD t hA)⟫ =
      l2Inner (F t) (A' - A) (moverForm e F G t A) := by
  rw [Submodule.coe_inner, coe_scaleForms, inner_eq_integral_pairInner, l2Inner,
    Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame (F t).isFrame]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [toPair_scaleFields, moverField, toPair_toFormFields, toPair_diffField]
  simp [pairInner, density, Finset.mul_sum, Manifold.frameRatio, ← transition_eq_frameMatrix,
    abs_of_pos (det_transition_pos e (F t) x), real_inner_smul_right]

/-- The adjoint equation with gauge fixing along the connections `Z` has, for every forcing, a
decaying solution up to a multiple of the test path `w`, of integral at most `c` times that of the
forcing. -/
def HasTestAdjoint {Z : ℝ → Form M} (hZ : ∀ t, IsConnection (Z t)) (w : ℝ → formFields e)
    (c : ℝ) : Prop :=
  ∀ (ρ : ℝ → ℝ) (b : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
    (∀ t, t ∉ Icc l r → ρ t = 0) →
    ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ℝ),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ t) ψ⟫ =
        -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
      (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
            (frameGauge (F t) (hZ t) (funProj (hu.fieldPath t))) + ρ t • b - m • w t, x⟫ +
        ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hZ t) x⟫ = 0) ∧
      ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤
        c * ∫ t in l..r, ‖ρ t • b‖

variable {χ : ℝ → ℝ} {R k T : ℝ} {f : OrientedFrame o} {V : ℝ → ℝ → Form M}

omit [T2Space M] in
/-- On a window where `V T` is the term, the term times the window and the density is a continuous
path of fields. -/
theorem continuous_windowMover {Z : ℝ → Form M} (hZ : ∀ t, IsConnection (Z t)) (hχ : Continuous χ)
    (hχs : ∀ s, R < |s| → χ s = 0) (hV : ∀ a, Continuous fun q : ℝ × M => V T q.1 a q.2)
    (hVE : ∀ t, |t - k * T| ≤ R → V T t = moverForm e F G t (Z t)) :
    Continuous fun t =>
      χ (t - k * T) • scaleForms e (density hD t) (moverField hD t (hZ t)) := by
  refine (formFields e).subtypeₗᵢ.isometry.isEmbedding.isInducing.continuous_iff.2
    (continuous_fields ?_ fun a => ?_)
  · exact (continuous_const (y := (0 : ℍ[ℝ]))).congr fun p =>
      (congrFun (mem_formFields.1
        (χ (p.1 - k * T) • scaleForms e (density hD p.1) (moverField hD p.1 (hZ p.1))).2) p.2).symm
  · have hcc : Continuous fun p : ℝ × M =>
        χ (p.1 - k * T) • density hD p.1 p.2 • V T p.1 a p.2 :=
      (hχ.comp (continuous_fst.sub (continuous_const (y := k * T)))).smul
        ((continuous_density hD).smul (hV a))
    refine hcc.congr fun p => ?_
    rcases lt_or_ge R |p.1 - k * T| with h | h
    · simp [hχs _ h]
    · simp [hVE p.1 h, toPair_scaleFields, moverField]

omit [T2Space M] in
/-- The window times the term and the density is orthogonal to the orbits. -/
theorem inner_windowMover_frameGauge (t : ℝ) {A : Form M} (hA : IsConnection A) (s : ℝ)
    (ψ : functionFields e) :
    ⟪s • scaleForms e (density hD t) (moverField hD t hA), frameGauge (F t) hA ψ⟫ = 0 := by
  rw [real_inner_smul_left, mul_eq_zero]
  exact Or.inr ((inner_scaleFields _ _ _).trans (inner_moverField_densityGauge hD t hA ψ))

omit [T2Space M] in
/-- Equal phases make the pairings of the difference with the test path integrate to zero. -/
theorem eventually_integral_windowMover_eq_zero {Z B : C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hZ : ∀ t, IsConnection (pathForm Z t)) (hB : ∀ t, IsConnection (pathForm B t))
    (hχ : Continuous χ) (hχs : ∀ s, R < |s| → χ s = 0) (hk : k ≠ 0)
    (hV : ∀ S a, Continuous fun q : ℝ × M => V S q.1 a q.2)
    (hVE : ∀ t, |t - k * T| ≤ R → F t = f ∧ V T t = moverForm e F G t (pathForm Z t))
    (hph : neckPhase f χ k V T B = neckPhase f χ k V T Z) :
    ∀ᶠ R' in atTop, ∫ t in -R'..R', ⟪diffField e (hZ t) (hB t),
      χ (t - k * T) • scaleForms e (density hD t) (moverField hD t (hZ t))⟫ = 0 := by
  have hpair : ∀ t, ⟪diffField e (hZ t) (hB t),
      χ (t - k * T) • scaleForms e (density hD t) (moverField hD t (hZ t))⟫ =
        χ (t - k * T) * l2Inner f (pathForm (B - Z) t) (V T t) := fun t => by
    rw [real_inner_smul_right]
    rcases lt_or_ge R |t - k * T| with h | h
    · rw [hχs _ h, zero_mul, zero_mul]
    · rw [inner_diffField_densityMover hD, (hVE t h).1, ← (hVE t h).2]
      rfl
  have h0 : neckPhase f χ k V T (B - Z) = 0 := by rw [neckPhase_sub hχ hχs hV, hph, sub_self]
  rw [neckPhase_eq, mul_eq_zero, neg_eq_zero] at h0
  simp only [hpair]
  filter_upwards [eventually_gt_atTop (|k * T| + R)] with R' hR'
  rw [intervalIntegral.integral_eq_integral_of_support_subset, h0.resolve_left hk]
  intro t ht
  have hle : |t - k * T| ≤ R := not_lt.1 fun h => left_ne_zero_of_mul ht (hχs _ h)
  have : |t| < R' :=
    (sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub t (k * T)).trans hle)).trans_lt hR'
  exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2.le⟩

/-- **Near a solution, equal phases on a window give equality.**  On the window the field `V T` is
the term of the equation and the frames are one frame. -/
theorem exists_radius_eq_of_neckPhase (hK₂ : 0 ≤ K₂) {a κ₀ c K C lo hi : ℝ} (ha : 0 < a)
    (hκ₀ : 0 < κ₀) (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : ∀ t x, density hD t x ∈ Icc a C) (hlh : lo ≤ hi)
    (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0) : ∃ r > 0,
    ∀ {α β γ : Form M} {Z B : C(ℝ × M, Fin 3 → ℍ[ℝ])}
      (hZ : IsPathSolution e F G α β (pathForm Z)),
    IsPathSolution e F G α γ (pathForm B) →
    (∀ t (ψ : functionFields e), κ₀ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖) →
    ∀ {χ : ℝ → ℝ} {R k T : ℝ} {f : OrientedFrame o} {V : ℝ → ℝ → Form M},
    Continuous χ → (∀ s, R < |s| → χ s = 0) → k ≠ 0 →
    (∀ S i, Continuous fun q : ℝ × M => V S q.1 i q.2) →
    (∀ t, |t - k * T| ≤ R → F t = f ∧ V T t = moverForm e F G t (pathForm Z t)) →
    HasTestAdjoint hD hZ.1
      (fun t => χ (t - k * T) • scaleForms e (density hD t) (moverField hD t (hZ.1 t))) c →
    ∀ (ν n : ℝ → ℝ), Continuous ν → (∀ t, 0 ≤ ν t) → (∀ t, HasDerivAt n (ν t) t) →
    (∀ t, n t ∈ Icc 0 K) → (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) →
    (∀ t a x, ‖moverForm e F G t (pathForm Z t) a x‖ ≤ ν t ∧
      ‖moverForm e F G t (pathForm B t) a x‖ ≤ ν t) →
    (∀ z, ‖B z - Z z‖ ≤ r) → neckPhase f χ k V T B = neckPhase f χ k V T Z → B = Z := by
  obtain ⟨r, hr, h⟩ := exists_radius_eq_of_phases_path (K := K) hD hK₂ ha hκ₀ hc hC hw hlh hwin
  refine ⟨r, hr, fun {α β γ Z B} hZ hB hκd {χ R k T f V} hχ hχs hk hV hVE hadj ν n hν hν0 hn hnK
    hvel hrate hsup hph => ?_⟩
  have heq := h hZ hB hκd (ι := Unit)
    (fun _ t => χ (t - k * T) • scaleForms e (density hD t) (moverField hD t (hZ.1 t)))
    (fun _ => continuous_windowMover hD hZ.1 hχ hχs (hV T) fun t ht => (hVE t ht).2)
    (fun _ t ψ => inner_windowMover_frameGauge hD t (hZ.1 t) _ ψ)
    (fun ρ b l r' hlr hρ hρs => by
      obtain ⟨u, hu, m, h1, h2, h3, h4, h5⟩ := hadj ρ b l r' hlr hρ hρs
      exact ⟨u, hu, fun _ => m, h1, h2, h3, fun t x => by
        rw [Fintype.sum_unique]; exact h4 t x, h5⟩)
    ν n hν hν0 hn hnK hvel hrate
    (fun t a x => (norm_le_pi_norm ((B - Z) (t, x)) a).trans (hsup (t, x))) fun _ =>
      eventually_integral_windowMover_eq_zero hD hZ.1 hB.1 hχ hχs hk hV hVE hph
  exact ContinuousMap.ext fun z => funext fun a => congrFun (congrFun (congrFun heq z.1) a) z.2

end

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [T2Space M] [CompactSpace M] in
/-- Up to the time `0` the term of interpolating data is the field of the first perturbation. -/
theorem moverForm_homotopy_of_nonpos {t : ℝ} (ht : t ≤ 0) (A : Form M) :
    moverForm e H.frame H.baseGradient t A = vectorField P π A := by
  show starCurvature (H.frame t) A + H.gradient t A = _
  rw [H.frame_left t ht, gradient_of_nonpos H ht]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- From the time `1` on the term of interpolating data is the field of the second perturbation. -/
theorem moverForm_homotopy_of_one_le {t : ℝ} (ht : 1 ≤ t) (A : Form M) :
    moverForm e H.frame H.baseGradient t A = vectorField P' π' A := by
  show starCurvature (H.frame t) A + H.gradient t A = _
  rw [H.frame_right t ht, gradient_of_one_le H ht]
  rfl

variable {H} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
  (hD : IsSliceData e H.frame H.baseGradient K₂)

include hD

/-- Points near points of a family with bounded inverses, where both move at rates of bounded
integral, and with the same phases on windows, are these points. -/
theorem exists_eq_of_neckPhase (hK₂ : 0 ≤ K₂)
    {E : ℝ → moduliSpace H d d' a c} {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hgauge : ∃ κ₀ > 0, ∃ r > 0, ∀ᶠ T in atTop, ∀ t (B : Form M) (hB : IsConnection B),
      (∀ i x, ‖B i x - P₀ T (t, x) i‖ ≤ r) →
        ∀ ψ : functionFields e, κ₀ * ‖ψ‖ ≤ ‖frameGauge (H.frame t) hB ψ‖)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε)
    {f : OrientedFrame o} {χ : ℝ → ℝ} {R k : ℝ} {V : ℝ → ℝ → Form M} (hχ : Continuous χ)
    (hχs : ∀ s, R < |s| → χ s = 0) (hk : k ≠ 0)
    (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVE : ∀ᶠ T in atTop, ∀ t, |t - k * T| ≤ R → H.frame t = f ∧
      V T t = moverForm e H.frame H.baseGradient t (pathForm (E T).1 t))
    (hadj : ∃ c₀ ≥ 0, ∀ᶠ T in atTop, HasTestAdjoint hD
      (isConnection_pathForm_of_mem H d d' _ (E T).2)
      (fun t => χ (t - k * T) • scaleForms e (density hD t)
        (moverField hD t (isConnection_pathForm_of_mem H d d' _ (E T).2 t))) c₀)
    {K : ℝ} (hrateE : ∀ᶠ T in atTop, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      (∀ t x i j, |pathVelocity e H.frame t x i j| ≤ ν t) ∧
      ∀ t i x, ‖moverForm e H.frame H.baseGradient t (pathForm (E T).1 t) i x‖ ≤ ν t)
    {F : ℕ → moduliSpace H d d' a c} {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) {K' : ℝ}
    (hrateF : ∀ᶠ j in atTop, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K') ∧
      ∀ t i x, ‖moverForm e H.frame H.baseGradient t (pathForm (F j).1 t) i x‖ ≤ ν t) :
    ∃ ε₀ > 0, ∀ᶠ j in atTop, ∀ T, |T - S j| ≤ 1 → (∀ z, ‖(F j).1 z - (E T).1 z‖ ≤ ε₀) →
      neckPhase f χ k V T (F j).1 = neckPhase f χ k V T (E T).1 → F j = E T := by
  obtain ⟨κ₀, hκ₀, r₁, hr₁, hg⟩ := hgauge
  obtain ⟨c₀, hc₀, hadj⟩ := hadj
  obtain ⟨w₀, w₁, hw₀, hw₁, hw⟩ := exists_density_homotopy_mem_Icc H hD
  obtain ⟨r, hr, huniq⟩ := exists_radius_eq_of_neckPhase (K := K + K') hD hK₂ hw₀ hκ₀ hc₀ hw₁ hw
    zero_le_one fun t ht => frameVelocity_eq_zero_of_notMem H ht
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    ((((hg.and (hEP r₁ hr₁)).and hVE).and hadj).and hrateE)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hrateF, hS.eventually_ge_atTop (T₀ + 1)] with j hνF hSj T hT hd hph
  obtain ⟨⟨⟨⟨hgT, hP⟩, hVT⟩, hadjT⟩, ν, n, hν, hν0, hn, hnK, hvel, hνE⟩ :=
    hT₀ T (by linarith [(abs_le.1 hT).1])
  obtain ⟨ν', n', hν', hν0', hn', hnK', hνB⟩ := hνF
  obtain ⟨B, g, -, hB, hBF⟩ := (F j).2
  obtain ⟨Z, g', -, hZ, hZE⟩ := (E T).2
  have hF' : pathForm (F j).1 = B := funext fun t => funext fun i => funext fun x => hBF t x i
  have hE' : pathForm (E T).1 = Z := funext fun t => funext fun i => funext fun x => hZE t x i
  refine Subtype.ext (huniq (Z := (E T).1) (B := (F j).1) (hE'.symm ▸ hZ.1) (hF'.symm ▸ hB.1)
    (fun t ψ => hgT t _ _ (fun i x => (norm_le_pi_norm ((E T).1 (t, x) - P₀ T (t, x)) i).trans
      (hP (t, x))) ψ)
    hχ hχs hk hV hVT hadjT (fun t => ν t + ν' t) (fun t => n t + n' t) (hν.add hν')
    (fun t => add_nonneg (hν0 t) (hν0' t)) (fun t => (hn t).add (hn' t))
    (fun t => ⟨add_nonneg (hnK t).1 (hnK' t).1, add_le_add (hnK t).2 (hnK' t).2⟩)
    (fun t x i i' => (hvel t x i i').trans (le_add_of_nonneg_right (hν0' t)))
    (fun t i x => ⟨(hνE t i x).trans (le_add_of_nonneg_right (hν0' t)),
      (hνB t i x).trans (le_add_of_nonneg_left (hν0 t))⟩) hd hph)

variable [ConnectedSpace M]

/-- **Uniqueness near the glued points before**: near the spliced paths of a trajectory and a
solution a point with the phase of a glued point is that point. -/
theorem exists_eq_of_neckPhase_before (hK₂ : 0 ≤ K₂) (p : brokenBefore H d d' a c)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1)
    {E : ℝ → moduliSpace H d d' a c} {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) i x)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε)
    {χ : ℝ → ℝ} {R T₂ : ℝ} {V : ℝ → ℝ → Form M} (hχ : Continuous χ)
    (hχs : ∀ s, R < |s| → χ s = 0) (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVE : ∀ T, T₂ ≤ T → ∀ t ≤ 0, V T t = vectorField P π (pathForm (E T).1 t))
    (hadj : ∃ c₀ ≥ 0, ∀ᶠ T in atTop, HasTestAdjoint hD
      (isConnection_pathForm_of_mem H d d' _ (E T).2)
      (fun t => χ (t - -2 * T) • scaleForms e (density hD t)
        (moverField hD t (isConnection_pathForm_of_mem H d d' _ (E T).2 t))) c₀)
    {K : ℝ} (hrateE : ∀ᶠ T in atTop, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      (∀ t x i j, |pathVelocity e H.frame t x i j| ≤ ν t) ∧
      ∀ t i x, ‖moverForm e H.frame H.baseGradient t (pathForm (E T).1 t) i x‖ ≤ ν t)
    {F : ℕ → moduliSpace H d d' a c} {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) {K' : ℝ}
    (hrateF : ∀ᶠ j in atTop, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K') ∧
      ∀ t i x, ‖moverForm e H.frame H.baseGradient t (pathForm (F j).1 t) i x‖ ≤ ν t) :
    ∃ ε₀ > 0, ∀ᶠ j in atTop, ∀ T, T₂ ≤ T → |T - S j| ≤ 1 →
      (∀ z, ‖(F j).1 z - (E T).1 z‖ ≤ ε₀) →
      neckPhase e χ (-2) V T (F j).1 = neckPhase e χ (-2) V T (E T).1 → F j = E T := by
  obtain ⟨κ₀, hκ₀, r, hr, T₁, hg⟩ := exists_mul_norm_le_frameGauge_before p hA
  obtain ⟨ε₀, hε₀, h⟩ := exists_eq_of_neckPhase hD hK₂
    ⟨κ₀, hκ₀, r, hr, (eventually_ge_atTop T₁).mono fun T hT t B hB hd =>
      hg T hT t B hB fun i x => hP T t i x ▸ hd i x⟩
    hEP (f := e) hχ hχs (by norm_num : (-2 : ℝ) ≠ 0) hV
    (by
      filter_upwards [eventually_ge_atTop T₂, eventually_ge_atTop R, eventually_ge_atTop 0]
        with T hT hTR hT0 t ht
      have ht0 : t ≤ 0 := by linarith [(abs_le.1 ht).2]
      exact ⟨H.frame_left t ht0,
        (hVE T hT t ht0).trans (moverForm_homotopy_of_nonpos H ht0 _).symm⟩)
    hadj hrateE hS hrateF
  exact ⟨ε₀, hε₀, h.mono fun j hj T _ => hj T⟩

/-- **Uniqueness near the glued points after**: near the spliced paths of a solution and a
trajectory a point with the phase of a glued point is that point. -/
theorem exists_eq_of_neckPhase_after (hK₂ : 0 ≤ K₂) (p : brokenAfter H d d' a c)
    {A : ℝ → Form M} {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1)
    {E : ℝ → moduliSpace H d d' a c} {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T) i x)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε)
    {χ : ℝ → ℝ} {R T₂ : ℝ} {V : ℝ → ℝ → Form M} (hχ : Continuous χ)
    (hχs : ∀ s, R < |s| → χ s = 0) (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVE : ∀ T, T₂ ≤ T → ∀ t, 1 ≤ t → V T t = vectorField P' π' (pathForm (E T).1 t))
    (hadj : ∃ c₀ ≥ 0, ∀ᶠ T in atTop, HasTestAdjoint hD
      (isConnection_pathForm_of_mem H d d' _ (E T).2)
      (fun t => χ (t - 2 * T) • scaleForms e (density hD t)
        (moverField hD t (isConnection_pathForm_of_mem H d d' _ (E T).2 t))) c₀)
    {K : ℝ} (hrateE : ∀ᶠ T in atTop, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      (∀ t x i j, |pathVelocity e H.frame t x i j| ≤ ν t) ∧
      ∀ t i x, ‖moverForm e H.frame H.baseGradient t (pathForm (E T).1 t) i x‖ ≤ ν t)
    {F : ℕ → moduliSpace H d d' a c} {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) {K' : ℝ}
    (hrateF : ∀ᶠ j in atTop, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K') ∧
      ∀ t i x, ‖moverForm e H.frame H.baseGradient t (pathForm (F j).1 t) i x‖ ≤ ν t) :
    ∃ ε₀ > 0, ∀ᶠ j in atTop, ∀ T, T₂ ≤ T → |T - S j| ≤ 1 →
      (∀ z, ‖(F j).1 z - (E T).1 z‖ ≤ ε₀) →
      neckPhase e' χ 2 V T (F j).1 = neckPhase e' χ 2 V T (E T).1 → F j = E T := by
  obtain ⟨κ₀, hκ₀, r, hr, T₁, hg⟩ := exists_mul_norm_le_frameGauge_after p hA hk₀
  obtain ⟨ε₀, hε₀, h⟩ := exists_eq_of_neckPhase hD hK₂
    ⟨κ₀, hκ₀, r, hr, (eventually_ge_atTop T₁).mono fun T hT t B hB hd =>
      hg T hT t B hB fun i x => hP T t i x ▸ hd i x⟩
    hEP (f := e') hχ hχs (two_ne_zero : (2 : ℝ) ≠ 0) hV
    (by
      filter_upwards [eventually_ge_atTop T₂, eventually_ge_atTop R, eventually_ge_atTop 1]
        with T hT hTR hT1 t ht
      have ht1 : 1 ≤ t := by linarith [(abs_le.1 ht).1]
      exact ⟨H.frame_right t ht1,
        (hVE T hT t ht1).trans (moverForm_homotopy_of_one_le H ht1 _).symm⟩)
    hadj hrateE hS hrateF
  exact ⟨ε₀, hε₀, h.mono fun j hj T _ => hj T⟩

end FarTopology.InstantonClosed

end
