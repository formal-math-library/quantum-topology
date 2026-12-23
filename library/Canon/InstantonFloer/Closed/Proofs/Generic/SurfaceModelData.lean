/-
The data of the moving model of contractions with surfaces of coefficients along a solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.DampedPath
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionAnnihilator
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionPieces
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingModelRows
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientSliceData
import Canon.InstantonFloer.Closed.Proofs.Grading.PathReducibleValue

/-!
# The data of the model of a contraction with surfaces

Along a solution of a contraction with surfaces on a fixed path of frames the derivative of the
model's field in the position is given by the term of the linearised operator of two moving
perturbations, and that in the parameter and the sequence by sections in the window: for the
parameter the column of the parametrised linearisation, for the sequences the gradients of their
surfaces.  These separate at irreducible solutions, and the damped term has gaps at the ends.

## Main results

* `FarTopology.InstantonClosed.exists_surfaceModelData`: the two derivatives.
* `FarTopology.InstantonClosed.eq_zero_of_orthogonal_surfaceDirections`: separation.
* `FarTopology.InstantonClosed.exists_twoGradientDampedData`: the damped term.
-/

open Set Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

section Surface

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ}
  {c₀ : ℝ → ℝ → ℕ → ℝ} {ρ₀ : ℝ → ℝ → P.Element} (hT : 1 ≤ T)
  (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2) (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1)
  (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0)

include hT hρ₀ hc₀ hout in
omit [T2Space M] [ConnectedSpace M] in
/-- The gradients of a contraction with surfaces at connections are connections, and outside
`[-(T + 1), T + 1]` they do not move. -/
theorem isConnection_surfaceGradient :
    (∀ q t b, IsConnection b → IsConnection (surfaceGradient H K T c₀ q t b)) ∧
      ∀ q t, T + 1 < |t| → surfaceGradient H K T c₀ q t = P.gradient π := by
  obtain ⟨c, c', -, -, -, -, hG⟩ := exists_surfaceElements H K hT hρ₀ hc₀ hout
  exact ⟨fun q t b hb => hG q t b hb ▸ isConnection_twoGradient P P' _ _ hb,
    (isGradientFamily_surfaceGradient (H := H) (K := K) (by linarith) hρ₀.continuous hc₀
      hout).outside⟩

variable {F : ℝ → OrientedFrame o}
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {hGc : ∀ q t b, IsConnection b → IsConnection (surfaceGradient H K T c₀ q t b)} {α₀ : Form M}
  {hα₀ : IsConnection α₀} {w : ℝ}

include hT hρ₀ hc₀ hout in
-- the fields on the completions unfold slowly
set_option maxHeartbeats 400000 in
/-- **The derivatives of the model's field along a solution**: in the position the term of two
moving perturbations, in the parameter and the sequence sections in the window. -/
theorem exists_surfaceModelData
    (m : MovingVelocityModel e F hF (surfaceGradient H K T c₀) hGc hα₀ w (T + 1))
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {r : ℝ} {a : lp (fun _ : ℕ => P.Element) 1} {α β : Form M}
    (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M}
    (hA : IsPathSolution e F (surfaceGradient H K T c₀ (r, a)) α β A) :
    ∃ (η : ℝ → P.Element) (η' : ℝ → P'.Element)
      (σ : ℝ × lp (fun _ : ℕ => P.Element) 1 →ₗ[ℝ] smoothPaths M),
      (∀ j, IsBddSmooth j η) ∧ (∀ j, IsBddSmooth j η') ∧
      (∀ t, T + 1 < |t| → η t = π) ∧ (∀ t, T + 1 < |t| → η' t = 0) ∧
      (∀ t B, IsConnection B → surfaceGradient H K T c₀ (r, a) t B = P.gradient (η t) B +
        matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') B))) ∧
      (∀ t (h : IsConnection (densityComponents e F A t)) (v : PairFields e),
        orderForms e (le_refl 2) (fderiv ℝ m.field (t, ((r, a), (trivialScale e).embed 2
            (formField e (densityComponents e F A t) h))) (0, (0, (trivialScale e).embed 2 v))) =
          (trivialScale e).embed 2
            (-formPart (movingPathTerm P P' F hF η η' t (hA.1 t) v))) ∧
      (∀ dq, (σ dq : PairPath M) ∈ sections e) ∧
      (∀ dq t, ((σ dq : PairPath M) t).1 = 0) ∧
      (∀ dq t, T + 1 < |t| → (σ dq : PairPath M) t = 0) ∧
      (∀ dq t (h : IsConnection (densityComponents e F A t)),
        orderForms e (le_refl 2) (fderiv ℝ m.field (t, ((r, a), (trivialScale e).embed 2
            (formField e (densityComponents e F A t) h))) (0, (dq, 0))) =
          -(trivialScale e).embed 2 (formPart (pathPairFields e F (σ dq) t))) ∧
      (∀ τ t, ((σ (τ, 0) : PairPath M) t).2 = -(τ • fun i x => deriv (fun s =>
        pathField e F (surfaceGradient H K T c₀ (s, a)) t (A t) i x) r)) ∧
      ∀ b t, ((σ (0, b) : PairPath M) t).2 = -matForm (cofactorField e (F t))
        (P.gradient (coefficientSurface P T b (2 * r - 1 / 2, t))
          (matForm ((F t).transition e) (A t))) := by
  obtain ⟨c, c', hc, hc', hrest, haff, hG⟩ := exists_surfaceElements H K hT hρ₀ hc₀ hout
  obtain ⟨σ, hσ, hσs, hσ0, -, hσd⟩ := m.exists_parameterDirections hG hc hc' hrest
    (by linarith) hFe (r, a) hα hβ ⟨hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
  obtain ⟨hl, hr⟩ := constant_rays (by linarith : 0 ≤ T + 1) hFe
  have hp : ∀ j, IsBddSmooth j fun _ : ℝ => (r, a) := fun j => isBddSmooth_const _ j
  have hη : ∀ j, IsBddSmooth j fun t => c (t, (r, a)) := fun j =>
    (hp j).comp_time hc.contDiff hc.bound
  have hη' : ∀ j, IsBddSmooth j fun t => c' (t, (r, a)) := fun j =>
    (hp j).comp_time hc'.contDiff hc'.bound
  have hd : ∀ t, HasFDerivAt (fun p => c (t, p)) (fderiv ℝ (fun p => c (t, p)) (r, a)) (r, a) :=
    fun t => ((hc.contDiff.comp (contDiff_prodMk_right t)).differentiable (by simp) _).hasFDerivAt
  have hd' : ∀ t,
      HasFDerivAt (fun p => c' (t, p)) (fderiv ℝ (fun p => c' (t, p)) (r, a)) (r, a) :=
    fun t => ((hc'.contDiff.comp (contDiff_prodMk_right t)).differentiable (by simp) _).hasFDerivAt
  refine ⟨_, _, σ, hη, hη', fun t ht => (hrest t _ ht).1, fun t ht => (hrest t _ ht).2,
    hG (r, a), fun t h v => m.orderForms_fderiv_field_of_moving hG hl hr (r, a) t (hA.1 t) h v,
    hσs,
    fun dq t => by rw [hσ], hσ0, hσd, fun τ t => ?_, fun b t => ?_⟩
  · -- the column of the parameter
    have hA₁ := isConnection_matForm (F t) e (hA.1 t)
    have hA₂ := isConnection_matForm e e' hA₁
    have hline : HasDerivAt (fun s : ℝ => (s, a))
        ((1 : ℝ), (0 : lp (fun _ : ℕ => P.Element) 1)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r a)
    have h1 := fun i x => hasDerivAt_gradient_element
      ((hd t).comp_hasDerivAt r hline) hA₁ i x
    have h2 := fun i x => hasDerivAt_gradient_element
      ((hd' t).comp_hasDerivAt r hline) hA₂ i x
    rw [show ((τ, 0) : ℝ × lp (fun _ : ℕ => P.Element) 1) = τ • (1, 0) by simp, map_smul,
      Submodule.coe_smul, Pi.smul_apply, Prod.smul_snd, hσ, smul_neg]
    refine congrArg (fun Y => -(τ • Y)) (funext fun i => funext fun x => ?_)
    symm
    refine HasDerivAt.deriv ?_
    simp only [pathField, pathGradient_eq, Pi.add_apply, hG (_, a) t _ hA₁]
    refine ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun l _ =>
      ((h1 l x).fun_add (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
        (h2 k x).const_smul (cofactorField e' e x l k))).const_smul
          (cofactorField e (F t) x i l)).const_add _).congr_deriv ?_
    rfl
  · -- the sequences
    have hline : HasDerivAt (fun s : ℝ => (r, a + s • b)) ((0 : ℝ), b) 0 :=
      (hasDerivAt_const 0 r).prodMk
        ((((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a).congr_deriv (one_smul _ _))
    have hv : fderiv ℝ (fun p => c (t, p)) (r, a) (0, b) =
        coefficientSurface P T b (2 * r - 1 / 2, t) := by
      refine ((hd t).comp_hasDerivAt_of_eq 0 hline (by simp)).unique ?_
      exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_of_eventuallyEq
        (.of_forall fun s => (haff t r a b s).1) |>.congr_deriv (one_smul _ _)
    have hv' : fderiv ℝ (fun p => c' (t, p)) (r, a) (0, b) = 0 :=
      ((hd' t).comp_hasDerivAt_of_eq 0 hline (by simp)).unique
        ((hasDerivAt_const 0 (c' (t, (r, a)))).congr_of_eventuallyEq
          (.of_forall fun s => (haff t r a b s).2))
    have h0 : ∀ Z : Form M, P'.gradient (0 : P'.Element) Z = 0 := fun Z => by
      funext i x
      show ∑' k, (0 : ℝ) • P'.grad k Z i x = 0
      simp
    rw [hσ, hv, hv', h0, matForm_zero_right, add_zero]

end Surface

section Separation

variable {P : PerturbationSpace e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P.toPerturbationFamily π P' π')
  (K : Homotopy P' π' P.toPerturbationFamily π) {T : ℝ} {c₀ : ℝ → ℝ → ℕ → ℝ}
  {ρ₀ : ℝ → ℝ → P.Element} {F : ℝ → OrientedFrame o}

omit [T2Space M] [ConnectedSpace M] [CompactSpace M] in
/-- A path of forms pairs with a path as its forms do. -/
theorem integral_pairInner_of_fst_eq_zero {u v : Pair M} (hu : u.1 = 0) :
    ∫ z, pairInner u v z ∂Manifold.frameVolume e.toFun = l2Inner e u.2 v.2 :=
  integral_congr_ae (ae_of_all _ fun z => by simp [pairInner, hu])

/-- **Separation by the sequences**: a decaying section orthogonal to the range at a solution
irreducible at one time and to the directions of sequences with one unit entry vanishes. -/
theorem eq_zero_of_orthogonal_surfaceDirections (hT : 1 ≤ T)
    (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2) (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1)
    (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0)
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {r : ℝ} (hr : r ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    {a : lp (fun _ : ℕ => P.Element) 1} {α β : Form M} (hα : IsConnection α)
    (hβ : IsConnection β) {A : ℝ → Form M}
    (hA : IsPathSolution e F (surfaceGradient H K T c₀ (r, a)) α β A)
    (hirr : ∃ t, IsIrreducible (F t) (A t))
    {σ : ℝ × lp (fun _ : ℕ => P.Element) 1 →ₗ[ℝ] smoothPaths M}
    (hσ₁ : ∀ dq t, ((σ dq : PairPath M) t).1 = 0)
    (hσ : ∀ b t, ((σ (0, b) : PairPath M) t).2 = -matForm (cofactorField e (F t))
      (P.gradient (coefficientSurface P.toPerturbationFamily T b (2 * r - 1 / 2, t))
        (matForm ((F t).transition e) (A t))))
    {dirs : Set (lp (fun _ : ℕ => P.Element) 1)}
    (hdirs : ∀ (k i : ℕ) (ρ : P.Element), ρ.1 = Pi.single i 1 →
      lp.single 1 k ρ ∈ Submodule.span ℝ dirs) :
    ∀ v ∈ sections e, (∀ t x, (v t).1 x = 0) →
      (∀ u ∈ sections e, ∫ t, ∫ z,
        pairInner (pathLinearization e F (surfaceGradient H K T c₀ (r, a)) A u t) (v t) z
          ∂Manifold.frameVolume e.toFun = 0) →
      (∀ s ∈ (Submodule.span ℝ dirs).map (σ ∘ₗ LinearMap.inr ℝ ℝ _),
        ∫ t, ∫ z, pairInner ((s : PairPath M) t) (v t) z ∂Manifold.frameVolume e.toFun = 0) →
      v = 0 := by
  intro v hv _ horth hdir
  have hzero : ∀ s t, T + 1 ≤ |t| →
      coefficientSurface P.toPerturbationFamily T a (2 * s - 1 / 2, t) = 0 := fun s t ht =>
    coefficientSurface_eq_zero _ T _ fun h => by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T + 1)] at h
      exact absurd (abs_lt.2 h.2) (not_lt.2 ht)
  have hc : ∀ s t, T + 1 ≤ |t| → (c₀ + surfaceCoeff P.toPerturbationFamily T a) s t = 0 :=
    fun s t ht => funext fun i => by
      show c₀ s t i + _ = (0 : ℝ)
      rw [surfaceCoeff, hc₀, hout s t ht, hzero s t ht]
      exact add_zero 0
  set ρ : ℝ → P.Element := fun t =>
    ρ₀ r t + coefficientSurface P.toPerturbationFamily T a (2 * r - 1 / 2, t)
  have hρ : ∀ t, (c₀ + surfaceCoeff P.toPerturbationFamily T a) r t = (ρ t).1 := fun t => by
    simp only [Pi.add_apply, hc₀]
    rfl
  obtain ⟨N, hN⟩ : ∃ N, ∀ t, ‖ρ t‖ ≤ N := by
    have := P.completeSpace_element
    have hcont : Continuous ρ := (hρ₀.continuous.comp (continuous_const.prodMk continuous_id)).add
      (((contDiff_coefficientSurface P.toPerturbationFamily T).1 a).continuous.comp
        (continuous_const.prodMk continuous_id))
    refine hcont.bounded_above_of_compact_support (HasCompactSupport.intro'
      (isCompact_Icc (a := -(T + 1)) (b := T + 1)) isClosed_Icc fun t ht => ?_)
    have ht' : T + 1 ≤ |t| := le_of_lt (not_le.1 fun h => ht (abs_le.1 h))
    show ρ₀ r t + _ = 0
    rw [hout r t ht', hzero r t ht', add_zero]
  refine contraction_eq_zero_of_orthogonal_gradients (F := fun _ => F) (r := r) H K
    (c := c₀ + surfaceCoeff P.toPerturbationFamily T a) (by linarith) hF (fun _ => hFe) hc hρ hN
    hα hβ hA hirr hv horth fun i χ _ _ hsupp => ?_
  obtain ⟨-, hb, -⟩ := id hv
  have hsum : Summable fun k => P.weight k * |(Pi.single i 1 : ℕ → ℝ) k| :=
    summable_of_ne_finset_zero (s := {i}) fun k hk => by simp [Finset.notMem_singleton.1 hk]
  obtain ⟨el, hel⟩ : ∃ el : P.Element, el.1 = Pi.single i 1 := ⟨⟨Pi.single i 1, hsum⟩, rfl⟩
  have hgrad : ∀ Z : Form M, P.gradient el Z = P.grad i Z :=
    fun Z => funext fun j => funext fun x =>
      (tsum_eq_single i fun k hk => by simp [hel, hk]).trans (by simp [hel])
  set f : ℝ → ℝ := fun t => l2Inner e (matForm (cofactorField e (F t))
    (P.grad i (matForm (fun x => (e.transition (F t) x)⁻¹) (A t)))) (v t).2 with hf
  have hint : ∀ q, ∫ t, surfaceBump T q (2 * r - 1 / 2, t) * f t = 0 := fun q => by
    obtain ⟨k, rfl⟩ := surjective_surfaceInterval q
    have h := hdir _ ⟨_, hdirs k i el hel, rfl⟩
    have hpt : ∀ t, ∫ z, pairInner
        ((σ (0, lp.single 1 k el) : PairPath M) t) (v t) z
          ∂Manifold.frameVolume e.toFun =
        -surfaceWeight T k * (surfaceBump T (surfaceInterval k) (2 * r - 1 / 2, t) * f t) :=
      fun t => by
        rw [integral_pairInner_of_fst_eq_zero (hσ₁ _ t), hσ, coefficientSurface_single,
          gradient_smul_element _ _ _ (isConnection_matForm (F t) e (hA.1 t)), hgrad, matForm_smul,
          hf]
        simp only [inv_transition, l2Inner, Pi.neg_apply, Pi.smul_apply, inner_neg_left,
          real_inner_smul_left, ← Finset.mul_sum, Finset.sum_neg_distrib, integral_neg,
          integral_const_mul]
        ring
    rw [LinearMap.comp_apply, LinearMap.inr_apply] at h
    simp only [hpt, integral_const_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 ((surfaceWeight_spec T).1 k).ne')
  have hz := eqOn_zero_of_integral_surfaceBump_slice (T := T) (by linarith)
    (r := 2 * r - 1 / 2) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    (continuous_coefficientPairing (P := P) (A := A) hF hA.2.1 hA.1 hb i).continuousOn hint
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  by_cases ht : χ t = 0
  · simp [ht]
  · simp [show l2Inner e _ (v t).2 = 0 from hz (hsupp (subset_tsupport χ ht))]

end Separation

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {η : ℝ → P.Element} {η' : ℝ → P'.Element} {G : ℝ → Form M → Form M} {F : ℝ → OrientedFrame o}

-- the terms on the completion unfold slowly
set_option maxHeartbeats 400000 in
/-- **The damped term of two moving perturbations along a solution** between non-degenerate ends:
a damping, the equation, the adjoint, symmetric ends with rates and gaps. -/
theorem exists_twoGradientDampedData
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    (hηπ : ∀ t, a < |t| → η t = π) (hη0 : ∀ t, a < |t| → η' t = 0) {α β : Form M}
    (hα : IsConnection α) (hβ : IsConnection β) (hαn : IsNondegenerate P π α)
    (hβn : IsNondegenerate P π β) {A : ℝ → Form M} (hA : IsPathSolution e F G α β A) :
    ∃ (d d' : ℝ → ℝ) (K : ℝ → Module.End ℝ (PairFields e))
      (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C κ μp μm : ℝ),
      0 < κ ∧ IsEndGap toCompletion (Cylinder.movingHessian e F a) Bp μp ∧
      IsEndGap toCompletion (Cylinder.movingHessian e F (-a)) Bm μm ∧
      IsZeroOrderPath isConnection_trivial K B ∧
      (∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t)) ∧
      (∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ j, IsBddSmooth j d) ∧ (∀ t, HasDerivAt d (d' t) t) ∧ Continuous d' ∧
      (∀ t x, d' t ≤ d t * (pathVelocity e F t x).trace) ∧ (∃ Q, ∀ t, |d t| ≤ Q) ∧
      IsMovingOperator e F K (fun u t => pathLinearization e F G A u t - (d t • (u t).1, 0)) ∧
      (∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫) ∧ (∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫) ∧
      ∃ (K' : ℝ → Module.End ℝ (PairFields e))
        (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
        IsZeroOrderPath isConnection_trivial K' B' ∧ ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫ := by
  obtain ⟨μ, hμ, hi⟩ := exists_injective_shiftedHessianEnd hα hαn
  obtain ⟨ν, hν, hi'⟩ := exists_injective_shiftedHessianEnd hβ hβn
  set s := min μ ν / 3 with hs
  have hm : 0 < min μ ν := lt_min hμ hν
  have hs0 : 0 < s := div_pos hm (by norm_num)
  obtain ⟨hl, hr⟩ := constant_rays ha hFe
  obtain ⟨d, d', hd, hdd, hd'c, hrate, hdb, hdm, hdp, -⟩ := exists_restingDamping ha hl hr hs0.le
  obtain ⟨K, B, C, κ, hκ, hB, hBm, hBp, -, -, hD, hadj⟩ := exists_dampedPathTerm hF ha hFe hG hη
    hη' hηπ hη0 hα hβ hA hd hdm hdp
  have hla : a ≤ |(-a)| := by rw [abs_neg, abs_of_nonneg ha]
  obtain ⟨⟨μm, hgm⟩, -⟩ := exists_isEndGap_shiftedEndTerm_of_rest hα hαn (p := 2 * s)
    (hi _ 0 (by linarith) (by rw [abs_of_pos (by linarith)]; linarith [min_le_left μ ν])
      (by simpa using hμ)) (hFe (-a) hla)
  obtain ⟨⟨μp, hgp⟩, -⟩ := exists_isEndGap_shiftedEndTerm_of_rest hβ hβn (p := -2 * s)
    (hi' _ 0 (by linarith) (by rw [abs_of_neg (by linarith)]; linarith [min_le_right μ ν])
      (by simpa using hν)) (hFe a (le_abs_self a))
  have hsym : ∀ {γ : Form M} (hγ : IsConnection γ) (x : ℝ) (p q : Completion (PairFields e)),
      ⟪shiftedEndTerm P π hγ x p, q⟫ = ⟪p, shiftedEndTerm P π hγ x q⟫ := fun hγ x p q =>
    (congrArg (fun f : Completion (PairFields e) →L[ℝ] Completion (PairFields e) => ⟪f p, q⟫)
      (adjoint_shiftedEndTerm hγ x).symm).trans (ContinuousLinearMap.adjoint_inner_left _ q p)
  exact ⟨d, d', K, B, _, _, C, κ, μp, μm, hκ, hgp, hgm, hB, hBp, hBm, hd, hdd, hd'c, hrate,
    ⟨_, hdb⟩, hD, hsym hβ _, hsym hα _, hadj⟩

end FarTopology.InstantonClosed

end
