/-
The field of the moving equation of a family of frames and a path of coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.GradientTermPath
import Canon.InstantonFloer.Closed.Proofs.Gluing.FamilyFieldMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingGradient
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense

/-!
# Fields along a family of frames with a path of coefficients

Where the gradients are those of a path of perturbations bounded smooth in the time, as of one
perturbation plus smooth coefficients of compact support, they are on each order a smooth map of
the time and the field.  So along a family of paths of frames the field of the moving equation and
the brackets of the gauge fixing depend uniformly continuously on the parameter, and linearised at
the fields of a connection they are minus the term of the linearised operator.

## Main results

* `FarTopology.InstantonClosed.isBddSmooth_add_coefficient`: the perturbations are bounded smooth.
* `FarTopology.InstantonClosed.exists_coefficientMaps`: the gradients on an order.
* `FarTopology.InstantonClosed.exists_coefficientFamilyMaps`: the fields of a family.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}

/-- A perturbation plus smooth coefficients of compact support is a bounded smooth path. -/
theorem isBddSmooth_add_coefficient (π : P.Element) {ρ : ℝ → P.Element} {R : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hout : ∀ t, R ≤ |t| → ρ t = 0) (j : ℕ) :
    IsBddSmooth j fun t => π + ρ t :=
  (isBddSmooth_const π j).add (isBddSmooth_of_hasCompactSupport hρ
    (HasCompactSupport.intro' (isCompact_Icc (a := -|R|) (b := |R|)) isClosed_Icc fun t ht =>
      hout t (le_of_lt (lt_of_le_of_lt (le_abs_self R) (not_le.1 fun h => ht (abs_le.1 h))))) j)

variable [CompactSpace M] [T2Space M]

/-- **The gradients of a path of perturbations on an order**: a smooth map of the time and the
field with derivatives bounded on balls uniformly in the time. -/
theorem exists_coefficientMaps {η : ℝ → P.Element} (hη : ∀ j, IsBddSmooth j η) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ Ψ : ℝ → Completion (PairFields e) → Completion (PairFields e),
      ContDiff ℝ ∞ (Function.uncurry Ψ) ∧
      (∀ (k : ℕ) (r : ℝ), ∃ C, ∀ t x, ‖x‖ ≤ r →
        ‖iteratedFDeriv ℝ k (Function.uncurry Ψ) (t, x)‖ ≤ C) ∧
      (∀ t (u : PairFields e),
        Ψ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (formField e (P.gradient (η t) (toPair u).2)
              (P.isConnection_gradient (η t) (isSmoothPair_toPair u).2.2))) ∧
      ∀ t (u v : PairFields e),
        fderiv ℝ (Ψ t) ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (gradientDerivEnd P (η t) (isSmoothPair_toPair u).2.2 v) := by
  obtain ⟨G, hGc, hGb, hG0, hGd⟩ := exists_contDiff_gradientMap P
    (isConnection_trivial (M := M)) hn
  obtain ⟨hc, hb⟩ := exists_bound_iteratedFDeriv_along hGc hGb hη
  refine ⟨fun t x => G (η t, x), hc, hb, fun t u => ?_, fun t u v => ?_⟩
  · show G (η t, _) = _
    have h := hG0 (η t) u
    simp only [formField_gradient_zero, zero_add] at h
    exact h
  · have hd : HasFDerivAt (fun x => G (η t, x))
        ((fderiv ℝ G
            (η t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)).comp
          (ContinuousLinearMap.inr ℝ P.Element (Completion (PairFields e))))
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) :=
      ((hGc.differentiable (by simp)).differentiableAt.hasFDerivAt).comp _
        (hasFDerivAt_prodMk_right _ _)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hGd,
      formField_gradient_zero, zero_add]
    refine congrArg _ (toPair_injective ?_)
    simp only [gradientDerivEnd, toPair_liftPairMap, zero_add]

variable [ConnectedSpace M] (P) (F : ℝ → ℝ → OrientedFrame o)
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {η : ℝ → P.Element} (hη : ∀ j, IsBddSmooth j η)

include hF hη in
-- the fields and terms on the completion unfold slowly
set_option maxHeartbeats 1600000 in
/-- **The fields of a family with a path of perturbations**: uniformly Lipschitz and convergent
near a parameter, and linearised at the fields of a connection minus the term of the linearised
operator. -/
theorem exists_coefficientFamilyMaps {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ s t, t ≤ -R → F s t = F s (-R)) (hr : ∀ s t, R ≤ t → F s t = F s R) (s₀ : ℝ) :
    ∃ (Φ : ℝ → ℝ → Completion (PairFields e) → Completion (PairFields e))
      (Λ : ℝ → ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ s t, Differentiable ℝ (Φ s t)) ∧ (∀ s, Continuous (Function.uncurry (Φ s))) ∧
      (∀ s, Continuous (Function.uncurry fun t => fderiv ℝ (Φ s t))) ∧ (∀ s, Continuous (Λ s)) ∧
      (∀ r, ∃ k, 0 ≤ k ∧ ∀ᶠ s in 𝓝 s₀, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ s t x - Φ s t y‖ ≤ k * ‖x - y‖ ∧
          ‖fderiv ℝ (Φ s t) x - fderiv ℝ (Φ s t) y‖ ≤ k * ‖x - y‖ ∧
          ‖Λ s t x - Λ s t y‖ ≤ k * ‖x - y‖) ∧
      (∀ r, ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t x, ‖x‖ ≤ r →
        ‖Φ s t x - Φ s₀ t x‖ ≤ ε ∧ ‖fderiv ℝ (Φ s t) x - fderiv ℝ (Φ s₀ t) x‖ ≤ ε ∧
          ‖Λ s t x - Λ s₀ t x‖ ≤ ε) ∧
      (∀ s t u, Φ s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (movingTerm e (F s) (fun a b => isSmoothFamily_transition_family F hF s a b)
            (fun r _ h => P.isConnection_gradient (η r) h) t u)) ∧
      (∀ s t u v, Λ s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s)
              fun a b => isSmoothFamily_transition_family F hF s a b).2.1 t)
            (bracketMap u v - formPart (bracketMap u v)))) ∧
      ∀ s t {A : Form M} (hA : IsConnection A) (v : PairFields e),
        fderiv ℝ (Φ s t) ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (frameFields e (F s t) (formField (F s t) A hA)))
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) +
          Λ s t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (frameFields e (F s t) (formField (F s t) A hA)))
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (-movingPathTerm P P (F s) (fun a b => isSmoothFamily_transition_family F hF s a b) η
            (fun _ => 0) t hA v) := by
  obtain ⟨Ψ, hΨc, hΨb, hΨv, hΨd⟩ := exists_coefficientMaps hη hn
  have hlip := exists_lipschitz_of_bound_uncurry hΨc hΨb
  obtain ⟨Φ, Λ, h1, h2, h3, h4, h5, h6, hΦv, hΛv, hder⟩ := exists_familyFieldMap F hF
    (fun r _ h => P.isConnection_gradient (η r) h) hn hl hr
    (differentiable_of_uncurry hΨc).1 hΨc.continuous (differentiable_of_uncurry hΨc).2 hlip
    ((hΨb 0 0).imp fun C hC t => by simpa using hC t 0 (by simp)) hΨv s₀
  refine ⟨Φ, Λ, h1, h2, h3, h4, h5, h6, hΦv, hΛv, fun s t A hA v => ?_⟩
  have hFs : ∀ a b, IsSmoothFamily fun t x => e.transition (F s t) x a b :=
    fun a b => isSmoothFamily_transition_family F hF s a b
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set A₁ := matForm ((F s t).transition e) A
  have hA₁ : IsConnection A₁ := isConnection_matForm (F s t) e hA
  set u := mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s) hFs).2.2.1 t)
    (frameFields e (F s t) (formField (F s t) A hA))
  have hu : (toPair u).2 = A₁ := by
    show (toPair u).2 = matForm ((F s t).transition e) A
    rw [toPair_intoGradient (F s) hFs, toPair_formField, inv_transition]
  have hw : fderiv ℝ (Ψ t) (hT.embed n u)
      (hT.embed n (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s) hFs).2.2.1 t) v)) =
      hT.embed n (twoGradientTerm P P (η t) 0 hA₁
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s) hFs).2.2.1 t) v)) := by
    rw [hΨd]
    refine congrArg _ (toPair_injective ?_)
    rw [toPair_twoGradientTerm]
    simp only [gradientDerivEnd, toPair_liftPairMap, hu]
    have h0 : ∀ B : Form M, P.gradient (0 : P.Element) B = 0 := fun B => by
      funext a x
      show ∑' i, (0 : ℝ) • P.grad i B a x = 0
      simp
    have hd0 : ∀ X Y : Form M, P.gradientDeriv (0 : P.Element) X Y = 0 := fun X Y => by
      funext a x
      simp [PerturbationFamily.gradientDeriv, h0]
    have hm : ∀ T : M → Matrix (Fin 3) (Fin 3) ℝ, matForm T (0 : Form M) = 0 := fun T => by
      funext a x
      simp [matForm]
    simp [hd0, hm]
  have h := hder s t _ (isConnection_rootDensity_smul (e := e) (F s t) hA) v
    (twoGradientTerm P P (η t) 0 hA₁
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s) hFs).2.2.1 t) v))
    (by rw [← frameFields_formField (F s t) hA]; exact hw)
  rw [← frameFields_formField (F s t) hA] at h
  rw [h]
  refine congrArg _ ?_
  have hbr : mulField _ (contMDiff_slice (isSmoothFamily_multipliers (F s) hFs).2.1 t)
      (bracketMap (frameFields e (F s t) (formField (F s t) A hA)) v) =
      bracketMap (formField e A hA) v := FrameFields.ext' <| funext fun x => by
    have hv : formField (F s t) A hA x = formField e A hA x := Subtype.ext <| by
      rw [← pairVec_toPair, ← pairVec_toPair, toPair_formField, toPair_formField]
    simp [inverseRoot, hv, smul_smul, (rootDensity_pos e (F s t) x).ne']
  rw [hbr]
  simp only [movingPathTerm, LinearMap.neg_apply, LinearMap.add_apply, Module.End.mul_apply,
    neg_neg]

end FarTopology.InstantonClosed

end
