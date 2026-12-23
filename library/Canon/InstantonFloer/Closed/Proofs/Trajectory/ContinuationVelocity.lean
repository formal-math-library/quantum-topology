/-
The velocity of a solution along a path of frames and gradients in the lowest order.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.BootstrapBase
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationFlowField

/-!
# The velocity along a path of frames and gradients

In the components of a fixed frame the equation is `B' = S (*F_B + G B)` with `S = frameStar`.  So
`W = S⁻¹ B'` is closed for the coderivative of the connection and moves by the rotation of `S W`,
brackets and the derivatives of the gradients.  A bound of the velocity gives one derivative of
`W` in square mean, and a slice with two derivatives bounded in one gauge.

* `FarTopology.InstantonClosed.IsGaugeGradientPath`: gradients orthogonal to the gauge orbits.
* `FarTopology.InstantonClosed.unmovedVelocity`: the path `W`.
* `FarTopology.InstantonClosed.exists_integral_unmoved_le`: one derivative of it.
* `FarTopology.InstantonClosed.exists_gauge_slice_two_le`: the bounded slice.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The inverse of `frameStar`. -/
def frameStarInv (e f : OrientedFrame o) (x : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  cofactorField f e x * e.transition f x

/-- Moving by `frameStar` and its inverse in either order. -/
theorem matForm_frameStar_symm (e f : OrientedFrame o) (b : Form M) :
    matForm (frameStarInv e f) (matForm (frameStar e f) b) = b ∧
      matForm (frameStar e f) (matForm (frameStarInv e f) b) = b := by
  have h1 : ∀ x, frameStarInv e f x * frameStar e f x = 1 := fun x => by
    rw [frameStarInv, frameStar, Matrix.mul_assoc, ← Matrix.mul_assoc (e.transition f x),
      transition_mul_transition_eq_one f e x, Matrix.one_mul, cofactorField_mul]
  have h2 : ∀ x, frameStar e f x * frameStarInv e f x = 1 := fun x => by
    rw [frameStarInv, frameStar, Matrix.mul_assoc, ← Matrix.mul_assoc (cofactorField e f x),
      cofactorField_mul, Matrix.one_mul, transition_mul_transition_eq_one e f x]
  constructor <;> simp only [matForm_matForm, h1, h2, matForm_one]

/-- The path `W = S⁻¹ B'` of a path `B` in the components of the fixed frame `e`. -/
def unmovedVelocity (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (B : ℝ → Form M) (t : ℝ) :
    Form M :=
  matForm (frameStarInv e (F t)) (formVelocity B t)

/-- The velocity is `S W`. -/
theorem matForm_unmovedVelocity (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (B : ℝ → Form M)
    (t : ℝ) : matForm (frameStar e (F t)) (unmovedVelocity e F B t) = formVelocity B t :=
  (matForm_frameStar_symm e (F t) _).2

/-- A path of gradients orthogonal with the curvature to the gauge orbits and covariant. -/
structure IsGaugeGradientPath [MeasurableSpace M] [BorelSpace M] (e : OrientedFrame o)
    (G G' : ℝ → Form M → Form M) (D : ℝ → Form M → Form M → Form M) (K : ℕ → ℝ) : Prop
    extends IsGradientPath e G G' D K where
  /-- The field is orthogonal to the gauge orbits. -/
  orth : ∀ t A, IsConnection A → IsGaugeOrthogonal e A (starCurvature e A + G t A)
  /-- The gradients are covariant. -/
  covariant : ∀ g ∈ gaugeGroup M, ∀ t A, IsConnection A →
    G t (gaugeTransform e g A) = fun a x => star (g x) * G t A a x * g x

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **Moving gradients are such paths**, with constants depending on their bounds alone. -/
theorem exists_isGaugeGradientPath_moving {e e' : OrientedFrame o} (P : PerturbationFamily e)
    (P' : PerturbationFamily e') (N : ℕ → ℝ) : ∃ K, ∀ G, IsMovingGradient P P' N G →
      ∃ G' D, IsGaugeGradientPath e G G' D K := by
  obtain ⟨K, hK⟩ := exists_isGradientPath_moving P P' N
  refine ⟨K, fun G hG => ?_⟩
  obtain ⟨G', D, h⟩ := hK G hG
  obtain ⟨η, η', -, -, -, hG⟩ := hG
  refine ⟨G', D, h, fun t A hA => ?_, fun g hg t A hA => ?_⟩
  · have hA' := isConnection_matForm e e' hA
    have h₂ := (isGaugeOrthogonal_gradient P' (η' t) hA').matForm_cofactor e' e
    rw [matForm_transition_symm] at h₂
    have hc : ∀ {V : Form M}, IsConnection V → ∀ a, Continuous (V a) := fun hV a =>
      (hV a).1.continuous
    have h1 := P.isConnection_gradient (η t) hA
    have h2 := isConnection_matForm_cofactor e' e (P'.isConnection_gradient (η' t) hA')
    have hs := IsGaugeOrthogonal.add_smul hA (isGaugeOrthogonal_starCurvature P hA)
      (isGaugeOrthogonal_gradient P (η t) hA) (hc (isConnection_starCurvature hA)) (hc h1) 1
    rw [one_smul] at hs
    have ht := IsGaugeOrthogonal.add_smul hA hs h₂
      (hc ((isConnection_starCurvature hA).add h1)) (hc h2) 1
    rw [one_smul] at ht
    rwa [hG t A hA, ← add_assoc]
  · funext a x
    simp only [hG t _ (isConnection_gaugeTransform e hg hA), hG t A hA,
      ← gaugeTransform_matForm, P.gradient_gaugeTransform (η t) hg hA,
      P'.gradient_gaugeTransform (η' t) hg (isConnection_matForm e e' hA), matForm_conj,
      Pi.add_apply, mul_add, add_mul]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The entries of the inverse along a family of frames vary smoothly. -/
theorem contMDiff_frameStarInv_family {e : OrientedFrame o} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : W → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : W × M => e.transition (F p.1) p.2 a b) (a b : Fin 3) :
    ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : W × M => frameStarInv e (F p.1) p.2 a b := by
  simp only [frameStarInv, Matrix.mul_apply, cofactorField_apply]
  exact contMDiff_finsetSum fun c _ =>
    (((contMDiff_transition_symm hF _ _).mul (contMDiff_transition_symm hF _ _)).sub
      ((contMDiff_transition_symm hF _ _).mul (contMDiff_transition_symm hF _ _))).mul (hF c b)

variable {e : OrientedFrame o}

section Member

variable {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
include hF in
/-- The entries of the inverse along a path of frames vary smoothly. -/
theorem isSmoothFamily_frameStarInv (a b : Fin 3) :
    IsSmoothFamily fun t x => frameStarInv e (F t) x a b :=
  contMDiff_frameStarInv_family hF.smooth a b

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
include hF in
/-- The path `W` is smooth with connections as values. -/
theorem isSmoothPath_unmovedVelocity {B : ℝ → Form M} (hB : IsSmoothPath B)
    (hB' : ∀ t, IsConnection (B t)) :
    IsSmoothPath (unmovedVelocity e F B) ∧ ∀ t, IsConnection (unmovedVelocity e F B t) :=
  ⟨fun a => (contMDiff_finsetSum (t := Finset.univ) fun b _ =>
      (isSmoothFamily_frameStarInv hF a b).smul
        (isSmoothPath_formVelocity hB b)).congr fun _ => rfl,
    fun t => isConnection_matForm_of_smooth
      (fun a b => contMDiff_slice (isSmoothFamily_frameStarInv hF a b) t)
      (isConnection_formVelocity hB hB' t)⟩

include hF

variable {G G' : ℝ → Form M → Form M} {D : ℝ → Form M → Form M → Form M} {K : ℕ → ℝ}
  (hG : IsGaugeGradientPath e G G' D K) {B : ℝ → Form M} (hB : IsSmoothPath B)
  (hB' : ∀ t, IsConnection (B t)) {a b : ℝ}
  (hflow : ∀ t ∈ Icc a b,
    formVelocity B t = matForm (frameStar e (F t)) (starCurvature e (B t) + G t (B t)))

include hG hB hB' hflow

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] hF hG hB hB' in
/-- On the interval `W` is the curvature plus the gradient. -/
theorem unmovedVelocity_eq {t : ℝ} (ht : t ∈ Icc a b) :
    unmovedVelocity e F B t = starCurvature e (B t) + G t (B t) := by
  rw [unmovedVelocity, hflow t ht]
  exact (matForm_frameStar_symm e (F t) _).1

omit hF hB in
/-- **`W` is closed for the coderivative of the connection.** -/
theorem covAdjoint_zero_unmoved {t : ℝ} (ht : t ∈ Icc a b) (x : M) :
    covAdjoint e 0 (unmovedVelocity e F B t) x =
      ∑ i, ⁅B t i x, unmovedVelocity e F B t i x⁆ := by
  have hW := unmovedVelocity_eq hflow ht
  have h := congrFun ((hG.orth t _ (hB' t)).covAdjoint_eq_zero (hB' t)
    ((isConnection_starCurvature (hB' t)).add (hG.isConnection t _ (hB' t)).1)) x
  rw [← hW, Pi.zero_apply] at h
  simp only [covAdjoint, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero,
    Fin.sum_univ_three] at h ⊢
  rw [← sub_eq_zero, ← h]
  abel

omit [T2Space M] [CompactSpace M] in
/-- **`W` moves by the rotation of the velocity and the derivatives of the gradient.** -/
theorem formVelocity_unmoved (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) (i : Fin 3) (x : M) :
    formVelocity (unmovedVelocity e F B) t i x - starCovCurl e 0 (formVelocity B t) i x =
      ⁅B t (i + 1) x, formVelocity B t (i + 2) x⁆ - ⁅B t (i + 2) x, formVelocity B t (i + 1) x⁆ +
        (G' t (B t) i x + D t (B t) (formVelocity B t) i x) := by
  have h1 := (hasDerivAt_formVelocity (isSmoothPath_unmovedVelocity hF hB hB').1 t i x
    ).hasDerivWithinAt (s := Icc a b)
  have h2 := ((hasDerivAt_starCurvature hB t i x (e := e)).fun_add
    (hG.hasDerivAt B hB hB' t i x)).hasDerivWithinAt (s := Icc a b)
  have h3 := h1.congr_of_mem (fun s hs =>
    (congrFun (congrFun (unmovedVelocity_eq hflow hs) i) x).symm) ht
  rw [(uniqueDiffOn_Icc hab t ht).eq_deriv _ h3 h2]
  simp only [starCovCurl, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero,
    sub_zero]
  abel

/-- The brackets with the connection bound the coderivative of `W`. -/
theorem jetNorm_covAdjoint_unmoved_le {k : ℕ} {Q t : ℝ} (ht : t ∈ Icc a b)
    (hQ : ∀ i j, jetNorm e.toFun k (fun x => ⁅B t i x, unmovedVelocity e F B t j x⁆) ≤ Q) :
    jetNorm e.toFun k (covAdjoint e 0 (unmovedVelocity e F B t)) ≤ 3 * Q := by
  have hs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x => ⁅B t i x, unmovedVelocity e F B t i x⁆ := fun i => by
    simp only [← bracketMul_apply]
    exact Manifold.contMDiff_bilin bracketMul (hB' t i).1
      ((isSmoothPath_unmovedVelocity hF hB hB').2 t i).1
  rw [show covAdjoint e 0 (unmovedVelocity e F B t) =
      ∑ i, fun x => ⁅B t i x, unmovedVelocity e F B t i x⁆ from
    funext fun x => by rw [covAdjoint_zero_unmoved hG hB' hflow ht, Finset.sum_apply]]
  refine (jetNorm_sum_le e.isFrame k _ hs).trans ((Finset.sum_le_sum fun i _ => hQ i i).trans_eq ?_)
  simp

omit [T2Space M] in
/-- The brackets and the derivatives of the gradient bound the defect of `W`. -/
theorem formJet_unmovedDefect_le {k : ℕ} {Q t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hQ : ∀ i j, jetNorm e.toFun k (fun x => ⁅B t i x, formVelocity B t j x⁆) ≤ Q) :
    formJet e k (formVelocity (unmovedVelocity e F B) t -
        starCovCurl e 0 (matForm (frameStar e (F t)) (unmovedVelocity e F B t))) ≤
      6 * Q + (formJet e k (G' t (B t)) + formJet e k (D t (B t) (formVelocity B t))) := by
  have hv := isConnection_formVelocity hB hB' t
  have hp : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅B t i x, formVelocity B t j x⁆ :=
    fun i j => by
      simp only [← bracketMul_apply]
      exact Manifold.contMDiff_bilin bracketMul (hB' t i).1 (hv j).1
  set T : Form M := fun i => (fun x => ⁅B t (i + 1) x, formVelocity B t (i + 2) x⁆) -
    fun x => ⁅B t (i + 2) x, formVelocity B t (i + 1) x⁆
  have hT : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (T i) := fun i => (hp _ _).sub (hp _ _)
  rw [matForm_unmovedVelocity, show formVelocity (unmovedVelocity e F B) t -
      starCovCurl e 0 (formVelocity B t) = T + (G' t (B t) + D t (B t) (formVelocity B t)) from
    funext fun i => funext fun x => by
      simp only [Pi.sub_apply, Pi.add_apply, T]
      exact formVelocity_unmoved hF hG hB hB' hflow hab ht i x]
  have h1 := (hG.isConnection t _ (hB' t)).2
  have h2 := hG.isConnection_deriv t _ _ (hB' t) hv
  refine (formJet_add_le k hT fun i => ((h1.add h2) i).1).trans (add_le_add ?_
    (formJet_add_le k (fun i => (h1 i).1) fun i => (h2 i).1))
  refine (Finset.sum_le_sum (g := fun _ => 2 * Q) fun i _ => ?_).trans_eq (by simp; ring)
  exact (jetNorm_sub_le e.isFrame k (hp _ _) (hp _ _)).trans
    (by linarith [hQ (i + 1) (i + 2), hQ (i + 2) (i + 1)])

omit [T2Space M] [CompactSpace M] hF in
/-- A solution on the interval stays one in a fixed gauge, with the velocity conjugated. -/
theorem formVelocity_gaugeTransform_unmoved {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {t : ℝ}
    (ht : t ∈ Icc a b) : formVelocity (fun t => gaugeTransform e g (B t)) t =
      matForm (frameStar e (F t))
        (starCurvature e (gaugeTransform e g (B t)) + G t (gaugeTransform e g (B t))) := by
  rw [show starCurvature e (gaugeTransform e g (B t)) + G t (gaugeTransform e g (B t)) =
      fun i x => star (g x) * (starCurvature e (B t) + G t (B t)) i x * g x from
    funext fun i => funext fun x => by
      simp only [Pi.add_apply, starCurvature_gaugeTransform e hg (hB' t),
        hG.covariant g hg t _ (hB' t), mul_add, add_mul],
    matForm_conj, ← hflow t ht]
  exact funext fun i => funext fun x => (isSmoothPath_gaugeTransform (e := e) hB hg).2 t i x

end Member

section Family

variable {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {J : Set ℝ} (hJ : IsCompact J) {R : ℝ} (hR : 0 ≤ R)
  (hFR : ∀ s ∈ J, ∀ t, F s t = F s (max (-R) (min R t)))

include hF hJ hR hFR

omit [T2Space M] in
/-- The path `W` and the velocity bound each other in every order. -/
theorem exists_formJet_unmoved_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ J, ∀ t (b : Form M),
    IsConnection b →
    formJet e k (matForm (frameStar e (F σ t)) b) ≤ C * formJet e k b ∧
      formJet e k (matForm (frameStarInv e (F σ t)) b) ≤ C * formJet e k b := by
  obtain ⟨C, hC, hC'⟩ := exists_formJet_matForm_le e (hJ.prod (isCompact_Icc (a := -R) (b := R)))
    (T := fun q : ℝ × ℝ => frameStar e (F q.1 q.2))
    (contMDiff_frameStar_family e (F := fun q : ℝ × ℝ => F q.1 q.2) hF) k
  obtain ⟨D, hD, hD'⟩ := exists_formJet_matForm_le e (hJ.prod (isCompact_Icc (a := -R) (b := R)))
    (T := fun q : ℝ × ℝ => frameStarInv e (F q.1 q.2))
    (contMDiff_frameStarInv_family (F := fun q : ℝ × ℝ => F q.1 q.2) hF) k
  refine ⟨C + D, add_nonneg hC hD, fun σ hσ t b hb => ?_⟩
  have hmem : (σ, max (-R) (min R t)) ∈ J ×ˢ Icc (-R) R :=
    ⟨hσ, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  rw [hFR σ hσ t]
  exact ⟨(hC' _ hmem b hb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (formJet_nonneg _ _)),
    (hD' _ hmem b hb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (formJet_nonneg _ _))⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A bound of the velocity in the supremum is one of the path `W`. -/
theorem exists_norm_unmovedVelocity_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ J, ∀ (B : ℝ → Form M) (t V : ℝ),
    (∀ i x, ‖formVelocity B t i x‖ ≤ V) → ∀ i x, ‖unmovedVelocity e (F σ) B t i x‖ ≤ C * V := by
  choose w hw using fun a b =>
    ((hJ.prod (isCompact_Icc (a := -R) (b := R))).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (f := fun p : (ℝ × ℝ) × M => frameStarInv e (F p.1.1 p.1.2) p.2 a b)
      (contMDiff_frameStarInv_family (F := fun q : ℝ × ℝ => F q.1 q.2) hF a b
        ).continuous.continuousOn
  refine ⟨∑ a, ∑ b, |w a b|, by positivity, fun σ hσ B t V hV i x => ?_⟩
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0 x)
  have hmem : (σ, max (-R) (min R t)) ∈ J ×ˢ Icc (-R) R :=
    ⟨hσ, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  calc ‖unmovedVelocity e (F σ) B t i x‖ ≤ ∑ b, |w i b| * V := by
        show ‖∑ b, frameStarInv e (F σ t) x i b • formVelocity B t b x‖ ≤ _
        refine norm_sum_le_of_le _ fun b _ => ?_
        rw [norm_smul, hFR σ hσ t]
        exact mul_le_mul ((hw i b (_, x) ⟨hmem, trivial⟩).trans (le_abs_self _)) (hV b x)
          (norm_nonneg _) (abs_nonneg _)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a => ∑ b, |w a b|)
          (fun a _ => by positivity) (Finset.mem_univ i)) hV0

variable (K : ℕ → ℝ)

/-- **One derivative of `W` in square mean** from a bound of the velocity and one slice of the
connection. -/
theorem exists_integral_unmoved_le (V S : ℝ) (hV : 0 ≤ V) {δ L : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ J, ∀ G G' D, IsGaugeGradientPath e G G' D K → ∀ B : ℝ → Form M,
      IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
      (∀ t ∈ Icc a b,
        formVelocity B t = matForm (frameStar e (F σ t)) (starCurvature e (B t) + G t (B t))) →
      (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity B t i x‖ ≤ V) →
      ∀ s ∈ Icc a b, formJet e 0 (B s) ≤ S →
      ∫ t in (a + δ)..(b - δ), (formJet e 1 (unmovedVelocity e (F σ) B t) ^ 2 +
        formJet e 0 (formVelocity (unmovedVelocity e (F σ) B) t) ^ 2) ≤ C := by
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_integral_formJet_frameStar_le e hF hJ hR hFR 0 L hδ
  obtain ⟨c, hc0, hc⟩ := exists_formJet_zero_le_of_norm_le (e := e)
  obtain ⟨w, hw0, hw⟩ := exists_norm_unmovedVelocity_le hF hJ hR hFR
  obtain ⟨Y, hY0, hY⟩ := exists_formJet_growth (e := e) 0 L
  set T := √(Y * (S ^ 2 + |L| * (c * V) ^ 2))
  set Q := 2 * ((1 + w) * V) * T
  refine ⟨Γ * (|L| * ((3 * Q) ^ 2 + (6 * Q + (c * |K 0| + |K 0| * (c * V))) ^ 2 +
    (c * (w * V)) ^ 2)), by positivity,
    fun σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb s hs hS => ?_⟩
  have hFσ := isSmoothFramePath_member hF σ
  obtain ⟨hW, hW'⟩ := isSmoothPath_unmovedVelocity hFσ hB hB'
  have hv := isSmoothPath_formVelocity hB
  have hv0 : ∀ t ∈ Icc a b, formJet e 0 (formVelocity B t) ≤ c * V := fun t ht =>
    hc _ V hV (hVb t ht)
  have hT : ∀ t ∈ Icc a b, formJet e 0 (B t) ≤ T := fun t ht => by
    refine Real.le_sqrt_of_sq_le ((hY B hB s t (abs_le.2
      ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)).trans ?_)
    refine mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (formJet_nonneg _ _) hS 2) ?_) hY0
    refine (abs_integral_le_of_mem_Icc ((continuous_formJet hv 0).pow 2) (fun r => sq_nonneg _)
      hs ht).trans ?_
    refine (intervalIntegral.integral_mono_on (by linarith)
      (((continuous_formJet hv 0).pow 2).intervalIntegrable _ _)
      ((continuous_const (y := (c * V) ^ 2)).intervalIntegrable _ _)
      fun r hr => pow_le_pow_left₀ (formJet_nonneg _ _) (hv0 r hr) 2).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((by linarith : b - a ≤ L).trans (le_abs_self L)) (sq_nonneg _)
  refine (hΓ σ hσ _ hW hW' a b hab hbL).trans (mul_le_mul_of_nonneg_left ?_ hΓ0)
  refine (intervalIntegral.integral_mono_on (g := fun _ =>
      (3 * Q) ^ 2 + (6 * Q + (c * |K 0| + |K 0| * (c * V))) ^ 2 + (c * (w * V)) ^ 2) (by linarith)
    ?_ (continuous_const.intervalIntegrable _ _) fun t ht => ?_).trans ?_
  · exact ((((continuous_jetNorm e (isSmoothFamily_covAdjoint_starCovCurl (e := e) hW).1 0).pow
      2).add ((continuous_formJet (fun i => (isSmoothPath_formVelocity hW i).sub
        ((isSmoothFamily_covAdjoint_starCovCurl (e := e)
          (isSmoothPath_matForm_frameStar e hFσ.smooth hW)).2 i)) 0).pow 2)).add
            ((continuous_formJet hW 0).pow 2)).intervalIntegrable _ _
  · have hbr : ∀ {u : Form M}, (∀ i x, ‖u i x‖ ≤ (1 + w) * V) → ∀ i j,
        jetNorm e.toFun 0 (fun x => ⁅B t i x, u j x⁆) ≤ Q := fun hu i j =>
      (meanNorm_bracket_velocity_le (hB' t) (by positivity) hu i j).trans
        (mul_le_mul_of_nonneg_left (hT t ht) (by positivity))
    refine add_le_add (add_le_add
      (pow_le_pow_left₀ (jetNorm_nonneg _ _) (jetNorm_covAdjoint_unmoved_le hFσ hG hB
        hB' hflow ht
        (hbr fun i x => (hw σ hσ B t V (hVb t ht) i x).trans
          (mul_le_mul_of_nonneg_right (by linarith) hV))) 2)
      (pow_le_pow_left₀ (formJet_nonneg _ _) ?_ 2))
      (pow_le_pow_left₀ (formJet_nonneg _ _)
        (hc _ _ (by positivity) (hw σ hσ B t V (hVb t ht))) 2)
    refine (formJet_unmovedDefect_le hFσ hG hB hB' hflow (by linarith) ht
      (hbr fun i x => (hVb t ht i x).trans (le_mul_of_one_le_left hV (by linarith)))).trans
        (add_le_add le_rfl (add_le_add ?_ ?_))
    · exact hc _ _ (abs_nonneg _) fun i x => (hG.bound t _ (hB' t) i x).2.trans (le_abs_self _)
    · exact (hG.deriv_zero t _ _ (hB' t) (isConnection_formVelocity hB hB' t)).trans
        (mul_le_mul (le_abs_self _) (hv0 t ht) (formJet_nonneg _ _) (abs_nonneg _))
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((by linarith : b - a ≤ L).trans (le_abs_self L))
      (by positivity)

/-- **A bounded slice.**  In one gauge a slice in the middle has two derivatives bounded, and in
this gauge the slice gains each order linearly in the curvature. -/
theorem exists_gauge_slice_two_le [ConnectedSpace M] (V : ℝ) (hV : 0 ≤ V) {δ L : ℝ} (hδ : 0 < δ) :
    ∃ (C : ℝ) (Φ : ℕ → ℝ → ℝ), ∀ σ ∈ J, ∀ G G' D, IsGaugeGradientPath e G G' D K → ∀ B : ℝ → Form M,
      IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
      (∀ t ∈ Icc a b,
        formVelocity B t = matForm (frameStar e (F σ t)) (starCurvature e (B t) + G t (B t))) →
      (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity B t i x‖ ≤ V) →
      ∃ g ∈ gaugeGroup M, ∃ s ∈ Icc (a + δ / 2) (b - δ / 2),
        formJet e 2 (gaugeTransform e g (B s)) ≤ C ∧
        ∀ k, 1 ≤ k → ∀ R, (∀ i, jetNorm e.toFun k (gaugeTransform e g (B s) i) ≤ R) →
          ∀ i, jetNorm e.toFun (k + 1) (gaugeTransform e g (B s) i) ≤ Φ k R *
            (1 + ∑ j, jetNorm e.toFun k (starCurvature e (gaugeTransform e g (B s)) j)) := by
  obtain ⟨w, hw0, hw⟩ := exists_norm_unmovedVelocity_le hF hJ hR hFR
  obtain ⟨A₁, Φ, hAΦ⟩ := exists_gauge_jetNorm_bounds e (w * V + |K 0|)
  obtain ⟨U, hU0, hU⟩ := exists_integral_unmoved_le hF hJ hR hFR K V (3 * |A₁|) hV (L := L)
    (half_pos hδ)
  obtain ⟨Y, hY0, hY⟩ := exists_formJet_growth (e := e) 0 L
  obtain ⟨c, hc0, hc⟩ := exists_formJet_zero_le_of_norm_le (e := e)
  set K' := 3 * |A₁|
  set T := √(Y * (K' ^ 2 + |L| * (c * V) ^ 2))
  set v₁ := √(U / δ) + 6 * (w * V) * (T + K')
  set Φ₁ := 3 * |Φ 1 A₁|
  set α := Φ₁ * (1 + v₁ + |K 1|)
  set β := Φ₁ * (|K 1| * √K')
  refine ⟨2 * α + β ^ 2, Φ, fun σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb => ?_⟩
  have hab' : a ≤ b := by linarith
  have hwV : 0 ≤ w * V := mul_nonneg hw0 hV
  have hcurv : ∀ {C : ℝ → Form M}, (∀ t, IsConnection (C t)) → (∀ t ∈ Icc a b,
      formVelocity C t = matForm (frameStar e (F σ t)) (starCurvature e (C t) + G t (C t))) →
      (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity C t i x‖ ≤ V) → ∀ {t}, t ∈ Icc a b → ∀ i x,
        ‖starCurvature e (C t) i x‖ ≤ w * V + |K 0| := fun {C} hC hfl hVC {t} ht i x => by
    rw [eq_sub_of_add_eq (unmovedVelocity_eq hfl ht).symm]
    exact (norm_sub_le _ _).trans (add_le_add (hw σ hσ C t V (hVC t ht) i x)
      ((hG.bound t _ (hC t) i x).1.trans (le_abs_self _)))
  obtain ⟨g₀, hg₀, hg₀1, -⟩ :=
    hAΦ (hB' a) (hcurv hB' hflow hVb (left_mem_Icc.2 hab'))
  -- the path in the first gauge
  set B₀ := fun t => gaugeTransform e g₀ (B t)
  obtain ⟨hB₀, hv₀⟩ := isSmoothPath_gaugeTransform (e := e) hB hg₀
  have hB₀' : ∀ t, IsConnection (B₀ t) := fun t => isConnection_gaugeTransform e hg₀ (hB' t)
  have hflow₀ : ∀ t ∈ Icc a b,
      formVelocity B₀ t = matForm (frameStar e (F σ t)) (starCurvature e (B₀ t) + G t (B₀ t)) :=
    fun t ht => formVelocity_gaugeTransform_unmoved hG hB hB' hflow hg₀ ht
  have hV₀ : ∀ t ∈ Icc a b, ∀ i x, ‖formVelocity B₀ t i x‖ ≤ V := fun t ht i x => by
    rw [hv₀, norm_star_mul_mul hg₀]; exact hVb t ht i x
  have hK₁ : ∀ {A : Form M}, (∀ i, jetNorm e.toFun 1 (A i) ≤ A₁) → formJet e 1 A ≤ K' :=
    fun {A} h => (Finset.sum_le_sum fun i _ => (h i).trans (le_abs_self A₁)).trans_eq
      (by simp [K'])
  have ha0 : formJet e 0 (B₀ a) ≤ K' := (formJet_mono zero_le_one _).trans (hK₁ hg₀1)
  obtain ⟨hW, hW'⟩ := isSmoothPath_unmovedVelocity (isSmoothFramePath_member hF σ) hB₀ hB₀'
  have hv := isSmoothPath_formVelocity hB₀
  have hT : ∀ t ∈ Icc a b, formJet e 0 (B₀ t) ≤ T := fun t ht => by
    refine Real.le_sqrt_of_sq_le ((hY B₀ hB₀ a t (abs_le.2
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans ?_)
    refine mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (formJet_nonneg _ _) ha0 2) ?_) hY0
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun r _ => sq_nonneg _)]
    refine (intervalIntegral.integral_mono_on ht.1
      (((continuous_formJet hv 0).pow 2).intervalIntegrable _ _)
      ((continuous_const (y := (c * V) ^ 2)).intervalIntegrable _ _) fun r hr =>
        pow_le_pow_left₀ (formJet_nonneg _ _)
          (hc _ V hV (hV₀ r ⟨hr.1, hr.2.trans ht.2⟩)) 2).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((by linarith [ht.2] : t - a ≤ L).trans (le_abs_self L)) (sq_nonneg _)
  have hint := hU σ hσ G G' D hG B₀ hB₀ hB₀' a b (by linarith) hbL hflow₀ hV₀ a
    (left_mem_Icc.2 hab') ha0
  -- a time with one derivative of `W` bounded
  have hq : Continuous fun t => formJet e 1 (unmovedVelocity e (F σ) B₀ t) ^ 2 :=
    (continuous_formJet hW 1).pow 2
  have hhalf : a + δ / 2 ≤ b - δ / 2 := by linarith
  obtain ⟨s, hs, hsI⟩ := exists_mem_mul_le_integral hq hhalf
  have hs' : s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hv1 : formJet e 1 (unmovedVelocity e (F σ) B₀ s) ≤ √(U / δ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hδ]
    refine (mul_le_mul_of_nonneg_left (by linarith : δ ≤ b - δ / 2 - (a + δ / 2))
      (sq_nonneg _)).trans (hsI.trans (le_trans ?_ hint))
    exact intervalIntegral.integral_mono_on hhalf (hq.intervalIntegrable _ _)
      ((hq.add ((continuous_formJet (isSmoothPath_formVelocity hW) 0).pow 2)).intervalIntegrable
        _ _) fun t _ => le_add_of_nonneg_right (sq_nonneg _)
  -- the second gauge
  obtain ⟨g, hg, hg1, hgk⟩ := hAΦ (hB₀' s) (hcurv hB₀' hflow₀ hV₀ hs')
  set A := gaugeTransform e g (B₀ s) with hAdef
  have hA : IsConnection A := isConnection_gaugeTransform e hg (hB₀' s)
  refine ⟨fun x => g₀ x * g x, mul_mem hg₀ hg, s, hs, ?_⟩
  rw [gaugeTransform_mul e hg₀ hg]
  refine ⟨?_, hgk⟩
  set X := formJet e 2 A
  have hX : 0 ≤ X := formJet_nonneg _ _
  have hsplit : starCurvature e A =
      (fun i x => star (g x) * unmovedVelocity e (F σ) B₀ s i x * g x) - G s A := by
    rw [unmovedVelocity_eq hflow₀ hs', hAdef, hG.covariant g hg s _ (hB₀' s)]
    funext i x
    simp only [Pi.sub_apply, Pi.add_apply, starCurvature_gaugeTransform e hg (hB₀' s), mul_add,
      add_mul, add_sub_cancel_right]
  have hF₁ : formJet e 1 (starCurvature e A) ≤ v₁ + |K 1| * (1 + √K' * √X) := by
    rw [hsplit]
    refine (formJet_sub_le 1
      (fun i => (contMDiff_mul_quaternion (contMDiff_mul_quaternion (star_mem_gaugeGroup hg).1
        ((hW' s) i).1) hg.1))
      fun i => ((hG.isConnection s _ hA).1 i).1).trans (add_le_add ?_ ?_)
    · exact (formJet_one_conj_le hg (hB₀' s) (hW' s) hwV (hw σ hσ B₀ s V (hV₀ s hs'))).trans
        (add_le_add hv1 (mul_le_mul_of_nonneg_left
          (add_le_add (hT s hs') ((formJet_mono zero_le_one _).trans (hK₁ hg1))) (by positivity)))
    · refine (hG.jet_one s A hA).1.trans (mul_le_mul (le_abs_self _) (add_le_add le_rfl ?_)
        (by positivity) (abs_nonneg _))
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hK₁ hg1) hX)
  have hmain : X ≤ α + β * √X := by
    have h : ∀ i, jetNorm e.toFun 2 (A i) ≤ |Φ 1 A₁| * (1 + formJet e 1 (starCurvature e A)) :=
      fun i => (hgk 1 le_rfl A₁ hg1 i).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (add_nonneg zero_le_one (formJet_nonneg _ _)))
    refine (Finset.sum_le_sum fun i _ => h i).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hF₁) (by positivity)).trans_eq ?_
    simp only [α, β, Φ₁]
    ring
  nlinarith [Real.sq_sqrt hX, sq_nonneg (√X - β)]

end Family

end FarTopology.InstantonClosed
