import Canon.Lemmas.FurtherTheory.ChernSimons.Transgression
import Canon.Lemmas.ChernSimons.CircleLevel.ConnectionPeriod
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# Connections from equivariant maps to the three-sphere

A smooth map from the total space of a circle bundle to the unit sphere of the complex plane that
commutes with the circle pulls the one-form `v ↦ Im ⟨x, v⟩` back to a connection. Its Chern–Weil
forms of degree at least four vanish, since they come from the three-sphere. Hence the integral of a
Chern–Weil form of degree at least four of every connection on such a bundle over a smooth cycle is
zero.
-/

open Set Manifold MulOpposite CircleLevel
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- The one-form `v ↦ Im ⟨x, v⟩` on the complex plane, with values in the Lie algebra of the
circle. -/
def phaseForm (x : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
  (Complex.imCLM ∘L (innerSL ℂ x).restrictScalars ℝ).smulRight expVector

/-- The values of the one-form. -/
theorem phaseForm_apply (x v : EuclideanSpace ℂ (Fin 2)) :
    phaseForm x v = (⟪x, v⟫_ℂ).im • expVector :=
  rfl

/-- The derivative of the inclusion of the circle at the derivative of the exponential. -/
theorem mfderiv_coe_expVector :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun a : Circle => (a : ℂ)) 1 expVector = Complex.I := by
  have h := mfderiv_comp_apply_of_eq (g := fun a : Circle => (a : ℂ)) (f := Circle.exp)
    (y := (1 : Circle)) (0 : ℝ) (contMDiff_circle_coe.mdifferentiableAt one_ne_zero)
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero) Circle.exp_zero (1 : ℝ)
  refine h.symm.trans ?_
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    simpa using h1.cexp
  rw [show (fun a : Circle => (a : ℂ)) ∘ Circle.exp = fun t : ℝ => Complex.exp (t * Complex.I) from
    funext fun t => Circle.coe_exp t, mfderiv_eq_fderiv]
  exact hd.deriv

section

variable {X : Type} [TopologicalSpace X] {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] [IsManifold IX ∞ X]
  {ψ : X → EuclideanSpace ℂ (Fin 2)}

/-- The one-form pulled back along a smooth map is smooth. -/
theorem contMDiff_phaseForm (hψ : ContMDiff IX 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ ψ) :
    ContMDiff IX.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ fun v : TangentBundle IX X =>
      @id (EuclideanSpace ℝ (Fin 1))
        (phaseForm (ψ v.1) (mfderiv IX 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ψ v.1 v.2)) := by
  have h1 := (contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℂ (Fin 2))
    𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) (n := ∞)).comp (hψ.contMDiff_tangentMap (m := ∞) le_rfl)
  have hp : ContMDiff IX.tangent IX ∞ fun v : TangentBundle IX X => v.1 :=
    Bundle.contMDiff_proj (TangentSpace IX)
  have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) =>
      (⟪x.1, x.2⟫_ℂ).im • @id (EuclideanSpace ℝ (Fin 1)) expVector :=
    (Complex.imCLM.contDiff.comp (contDiff_fst.inner ℂ contDiff_snd)).smul contDiff_const
  exact h2.contMDiff.comp ((hψ.comp hp).prodMk_space h1)

/-- A Chern–Weil form of degree at least four of the pulled back one-form vanishes. -/
theorem chernWeilForm_phaseForm (hψ : ContMDiff IX 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ ψ)
    (hn : ∀ x, ‖ψ x‖ = 1) {k : ℕ} (hk : 1 < k) (pol : LieGroup.invariantForms (𝓡 1) Circle k) :
    LieGroup.invariantForms.chernWeilForm (𝓡 1) IX pol
      (fun x => phaseForm (ψ x) ∘L mfderiv IX 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ψ x) = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1) := ⟨by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]⟩
  let i : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → EuclideanSpace ℂ (Fin 2) := (↑)
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ i := contMDiff_coe_sphere
  have hm (x : X) : ψ x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by simpa using hn x
  have hc := hψ.codRestrict_sphere (n := 3) hm
  have h := LieGroup.chernWeilForm_comp_mfderiv hc pol
    (Θ := fun x => phaseForm (i x) ∘L mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) i x)
    (fun x => LieGroup.differentiableWithinAt_formInChart (contMDiff_phaseForm hi) x)
  rw [eq_zero_of_finrank_lt (I := 𝓡 3) (by rw [finrank_euclideanSpace_fin]; omega)
    (LieGroup.invariantForms.chernWeilForm (𝓡 1) (𝓡 3) pol _)] at h
  refine Eq.trans (congrArg _ (funext fun x => ContinuousLinearMap.ext fun v => ?_)) h
  exact congrArg (phaseForm (ψ x)) (mfderiv_comp_apply x (hi.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) v)

end

variable {N : Type} [TopologicalSpace N] {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [ChartedSpace HN N] [IsManifold IN ∞ N]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} Circle N} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]

/-- **The connection of an equivariant map.** A smooth map from the total space of a circle bundle
to the unit sphere of the complex plane that commutes with the circle pulls the one-form back to a
connection. -/
theorem isConnection_phaseForm (hP : P.IsSmooth IN (𝓡 1) IP) {ψ : P.E → EuclideanSpace ℂ (Fin 2)}
    (hψ : ContMDiff IP 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ ψ)
    (hmul : ∀ (g : Circle) p, ψ (op g • p) = (g : ℂ) • ψ p) (hn : ∀ p, ‖ψ p‖ = 1) :
    P.IsConnection (𝓡 1) IP hP fun p =>
      phaseForm (ψ p) ∘L mfderiv IP 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ψ p := by
  have hd (p : P.E) : MDifferentiableAt IP 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ψ p :=
    hψ.mdifferentiableAt (by simp)
  refine ⟨contMDiff_phaseForm hψ, fun g p v => ?_, fun p ξ => ?_⟩
  · have hR : MDifferentiableAt IP IP (fun q : P.E => op g • q) p :=
      (hP.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    let L : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
      (g : ℂ) • ContinuousLinearMap.id ℝ _
    have h1 : mfderiv IP 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ψ (op g • p)
        (mfderiv IP IP (fun q : P.E => op g • q) p v) =
          L (mfderiv IP 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ψ p v) := by
      refine (mfderiv_comp_apply p (hd (op g • p)) hR v).symm.trans ?_
      rw [show ψ ∘ (fun q : P.E => op g • q) = L ∘ ψ from funext fun q => hmul g q]
      refine (mfderiv_comp_apply p L.mdifferentiableAt (hd p) v).trans ?_
      rw [mfderiv_eq_fderiv, L.fderiv]
      rfl
    rw [ChernSimons.CircleTorus.adjoint_circle]
    refine (congrArg (phaseForm (ψ (op g • p))) h1).trans ?_
    have h2 (x w : EuclideanSpace ℂ (Fin 2)) : phaseForm ((g : ℂ) • x) (L w) = phaseForm x w := by
      show (⟪(g : ℂ) • x, (g : ℂ) • w⟫_ℂ).im • expVector = _
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
        Circle.normSq_coe, Complex.ofReal_one, one_mul, phaseForm_apply]
    exact (congrArg (fun x => phaseForm x _) (hmul g p)).trans (h2 _ _)
  · have hR : MDifferentiableAt (𝓡 1) IP (fun a : Circle => op a • p) 1 :=
      (hP.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    let L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) := (ContinuousLinearMap.id ℝ ℂ).smulRight (ψ p)
    have h1 : mfderiv IP 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ψ p
        (mfderiv (𝓡 1) IP (fun a : Circle => op a • p) 1 ξ) =
          L (levelCoord ξ • Complex.I) := by
      refine (mfderiv_comp_apply_of_eq 1 (hd p) hR (by simp) ξ).symm.trans ?_
      rw [show ψ ∘ (fun a : Circle => op a • p) = L ∘ fun a : Circle => (a : ℂ) from
        funext fun a => hmul a p]
      refine (mfderiv_comp_apply (1 : Circle) L.mdifferentiableAt
        (contMDiff_circle_coe.mdifferentiableAt one_ne_zero) ξ).trans ?_
      rw [mfderiv_eq_fderiv, L.fderiv]
      refine congrArg L ?_
      conv_lhs => rw [eq_levelCoord_smul ξ]
      exact (map_smul _ _ _).trans (congrArg (levelCoord ξ • ·) mfderiv_coe_expVector)
    refine (congrArg (phaseForm (ψ p)) h1).trans ?_
    show (⟪ψ p, (levelCoord ξ • Complex.I) • ψ p⟫_ℂ).im • expVector = ξ
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    conv_rhs => rw [eq_levelCoord_smul ξ]
    simp

/-- **Vanishing of the higher characteristic numbers.** On a circle bundle with an equivariant map
to the three-sphere the integral of a Chern–Weil form of degree at least four over a smooth cycle
is zero, for every connection. -/
theorem chainIntegral_eq_zero {hP : P.IsSmooth IN (𝓡 1) IP} {ψ : P.E → EuclideanSpace ℂ (Fin 2)}
    (hψ : ContMDiff IP 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ ψ)
    (hmul : ∀ (g : Circle) p, ψ (op g • p) = (g : ℂ) • ψ p) (hn : ∀ p, ‖ψ p‖ = 1)
    {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle}
    (hΘ : P.IsConnection (𝓡 1) IP hP Θ) {k : ℕ} (hk : 0 < k)
    (pol : LieGroup.invariantForms (𝓡 1) Circle (k + 1))
    {χ : (x : N) → TangentSpace IN x [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hχ : pullback IP IN P.proj χ = LieGroup.invariantForms.chernWeilForm (𝓡 1) IP pol Θ)
    {z : SmoothSimplex IN N (2 * k + 1 + 1) →₀ ℤ} (hz : chainBoundary (2 * k + 1) z = 0) :
    chainIntegral IN χ z = 0 := by
  have h1 := isConnection_phaseForm hP hψ hmul hn
  obtain ⟨η, hη⟩ := FurtherTheory.Transgression.exists_form h1 hΘ pol
  have h := FurtherTheory.Transgression.chainIntegral_chainBoundary h1 hΘ pol hη (Ω₀ := 0)
    (chernWeilForm_phaseForm hψ hn (by omega) pol).symm hχ z
  rwa [hz, map_zero, chainIntegral_zero, sub_zero, eq_comm] at h

end ComplementaryLemmas.Clutching
