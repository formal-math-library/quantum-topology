/-
The linearised equations along the two solutions of a composite, on the orders of the first frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeData
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameTrajectoryPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.PieceMaps

/-!
# The inverses along the pieces of a composite

Along a solution without kernel of regular data the linearised equation of the maps of a piece is
uniquely solvable on every order.  For reversed data, seen from the first frame, the isometry of
the fields of the two frames carries the equation and its term of order zero to those of the piece,
so the same holds on the orders of the first frame.

* `FarTopology.InstantonClosed.exists_pieceInverse`: along a solution of interpolating data.
* `FarTopology.InstantonClosed.exists_reversedPieceInverse`: along a solution of reversed data.
-/

open Set UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- Unique solvability of a moving equation passes through an isometry. -/
theorem existsUnique_isWeakPath_isometry {S S' H H' : Type*} [AddCommGroup S] [Module ℝ S]
    [AddCommGroup S'] [Module ℝ S'] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}
    {i' : S' →ₗ[ℝ] H'} {A' : ℝ → S' →ₗ[ℝ] H'} (U : H ≃ₗᵢ[ℝ] H') {J : S' → S}
    (hJ : Function.Surjective J) (hi : ∀ φ, i' φ = U (i (J φ)))
    (hA : ∀ t φ, A' t φ = U (A t (J φ))) {B : ℝ →ᵇ (H →L[ℝ] H)} {B' : ℝ →ᵇ (H' →L[ℝ] H')}
    (hB : ∀ t x, B' t (U x) = U (B t x))
    (h : ∀ f : ℝ →ᵇ H, ∃! v : ℝ →ᵇ H, IsWeakPath i A B f v) (f : ℝ →ᵇ H') :
    ∃! v : ℝ →ᵇ H', IsWeakPath i' A' B' f v := by
  let W : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H') :=
    (U.toContinuousLinearEquiv : H →L[ℝ] H').compLeftContinuousBounded ℝ
  let V : (ℝ →ᵇ H') →L[ℝ] (ℝ →ᵇ H) :=
    (U.symm.toContinuousLinearEquiv : H' →L[ℝ] H).compLeftContinuousBounded ℝ
  have hW : ∀ v, W (V v) = v := fun v =>
    BoundedContinuousFunction.ext fun t => U.apply_symm_apply _
  have hiff : ∀ g w : ℝ →ᵇ H, IsWeakPath i' A' B' (W g) (W w) ↔ IsWeakPath i A B g w :=
    fun g w => ⟨fun hw φ t => by
      obtain ⟨ψ, rfl⟩ := hJ φ
      simpa [W, hi, hA, hB, U.inner_map_map] using hw ψ t,
      fun hw φ t => by simpa [W, hi, hA, hB, U.inner_map_map] using hw (J φ) t⟩
  obtain ⟨v, hv, hu⟩ := h (V f)
  refine ⟨W v, hW f ▸ (hiff _ _).2 hv, fun w hw => ?_⟩
  rw [← hW w, hu (V w) ((hiff _ _).1 (by rwa [hW f, hW w]))]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [T2Space M] in
/-- The fields of a form in another frame are those of a form. -/
theorem formPart_frameFields_formField (f : OrientedFrame o) {A : Form M} (hA : IsConnection A) :
    formPart (frameFields e f (formField f A hA)) = frameFields e f (formField f A hA) :=
  toPair_injective <| by
    rw [toPair_formPart, toPair_frameFields, toPair_formField]
    exact Prod.ext (funext fun x => by simp) rfl

omit [T2Space M] in
/-- The moving Hessian of frames read through the fields of another frame. -/
theorem movingHessian_frameFields (F : ℝ → OrientedFrame o) (t : ℝ) (φ : PairFields e') :
    Cylinder.movingHessian e F t (frameFields e e' φ) =
      completionCongr (frameFields e e') (Cylinder.movingHessian e' F t φ) := by
  simp [Cylinder.movingHessian, frameHessian_frameFields]

omit [T2Space M] in
/-- Unique solvability in order zero passes to the fields of another frame. -/
theorem existsUnique_isWeakPath_movingCongr (F : ℝ → OrientedFrame o)
    (B : ℝ →ᵇ (Completion (PairFields e') →L[ℝ] Completion (PairFields e')))
    (h : ∀ f : ℝ →ᵇ Completion (PairFields e'), ∃! v : ℝ →ᵇ Completion (PairFields e'),
      IsWeakPath toCompletion (Cylinder.movingHessian e' F) B f v)
    (f : ℝ →ᵇ Completion (PairFields e)) : ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e F)
        (B.comp _ (completionConj e e').lipschitz) f v :=
  existsUnique_isWeakPath_isometry (completionCongr (frameFields e e'))
    (frameFields e e').symm.surjective (fun φ => by simp)
    (fun t φ => by
      conv_lhs => rw [← (frameFields e e').apply_symm_apply φ, movingHessian_frameFields])
    (fun t x => by
      show completionConj e e' (B t) _ = _
      rw [completionConj_apply, LinearIsometryEquiv.symm_apply_apply])
    h f

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} {δ δ' : ℝ} {n : ℕ}

/-- **The inverse along a solution without kernel** of regular data, in an order, for the maps of
the piece. -/
theorem exists_pieceInverse (H : Homotopy P π P' π')
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hreg : H.IsRegular) {α β : Form M} {A : ℝ → Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hflow : H.IsFlowLine α β A)
    (hker : ∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0)
    {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (H.frame t) x a b}
    {hG : ∀ t b, IsConnection b → IsConnection (H.baseGradient t b)}
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ Z : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hP : IsPieceMaps H.frame H.baseGradient hF hG n Φ Λ Z) {p : ℝ → Completion (PairFields e)}
    (hp : ∀ t, p t = (trivialScale e).embed n
      (frameFields e (H.frame t) (formField (H.frame t) (A t) (hflow.1 t))))
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (hB : ∀ t, B t = -(fderiv ℝ (Φ t) (p t) + (Λ t + Z t) (p t))) :
    ∃ R : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
      ∀ f v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingOrderHessian e H.frame n) B f v ↔ v = R f := by
  obtain ⟨B₀, hB₀, h0⟩ := exists_orderZeroInverse H hM hα hβ hδ hδ' hreg hflow hker
  refine exists_solutionOperator_homotopy H (inclusion_pow_apply_of_embed hB₀ fun t v => ?_) h0
  have hz : Z t (p t) = 0 := by
    rw [hp]
    exact hP.functions_formPart t (formPart_frameFields_formField _ _)
  rw [hB, add_apply, hz, add_zero, hp, neg_apply, add_apply,
    fderiv_add_eq_neg_homotopyTerm H (Φ := Φ) (Λ := Λ) hP.linearised, map_neg, neg_neg]

/-- **The inverse along a solution of reversed data without kernel**, on an order of the first
frame. -/
theorem exists_reversedPieceInverse (K : Homotopy P' π' P π)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hreg : K.IsRegular) {α β : Form M} {A : ℝ → Form M}
    (hα : α ∈ criticalSet P' π' ∧ IsIrreducible e' α)
    (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β) (hflow : K.IsFlowLine α β A)
    (hker : ∀ u ∈ sections e', K.linearizedOperator A u = 0 → u = 0)
    {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (K.frame t) x a b}
    {hG : ∀ t b, IsConnection b → IsConnection (reversedGradient K t b)}
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ Z : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hP : IsPieceMaps K.frame (reversedGradient K) hF hG n Φ Λ Z)
    {p : ℝ → Completion (PairFields e)}
    (hp : ∀ t, p t = (trivialScale e).embed n
      (frameFields e (K.frame t) (formField (K.frame t) (A t) (hflow.1 t))))
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (hB : ∀ t, B t = -(fderiv ℝ (Φ t) (p t) + (Λ t + Z t) (p t))) :
    ∃ R : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
      ∀ f v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingOrderHessian e K.frame n) B f v ↔ v = R f := by
  obtain ⟨B₀, hB₀, h0⟩ := exists_orderZeroInverse K hM hα hβ hδ' hδ hreg hflow hker
  have hincl := inclusion_pow_apply_of_embed (n := n)
    (B := B₀.comp _ (completionConj e e').lipschitz)
    (B' := B) (K := fun t => (frameFields e e').toLinearEquiv.conj (homotopyTerm K t (hflow.1 t)))
    (fun t u => ?_) fun t v => ?_
  · have hFc : ∀ t, K.frame t = K.frame (max (-1) (min 1 t)) := frame_eq_clamp K
    exact exists_solutionOperator_movingOrderHessian K.frame hF hincl
      (existsUnique_isWeakPath_movingCongr K.frame B₀ h0)
      fun f' v hv => exists_lift_of_constant_ends K.frame hF zero_le_one hFc hincl hv
  · show completionConj e e' (B₀ t) _ = _
    obtain ⟨w, rfl⟩ := (frameFields e e').surjective u
    rw [completionConj_apply, ← completionCongr_coe, LinearIsometryEquiv.symm_apply_apply, hB₀,
      completionCongr_coe, LinearEquiv.conj_apply_apply]
    simp
  · have hz : Z t (p t) = 0 := by
      rw [hp]
      exact hP.functions_formPart t (formPart_frameFields_formField _ _)
    obtain ⟨w, rfl⟩ := (frameFields e (K.frame t)).surjective v
    obtain ⟨X, hX, hXp⟩ := hP.linearised t (A t) (hflow.1 t) w
    rw [hB, add_apply, hz, add_zero, hp, neg_apply, add_apply, hX, ← map_neg]
    refine congrArg _ (neg_eq_iff_eq_neg.2 ?_)
    refine (add_right_inj (frameHessian e (K.frame t) (frameFields e (K.frame t) w))).1
      (toPair_injective (hXp.trans ?_))
    have hd : ∀ x, deriv (fun s => rootDensity e (K.frame s) x) t =
        rootDensity e e' x * deriv (fun s => rootDensity e' (K.frame s) x) t := fun x => by
      rw [← deriv_const_mul_field]
      exact congrArg (fun f => deriv f t) (funext fun s => (rootDensity_mul e e' _ x).symm)
    have hconj : (frameFields e e').toLinearEquiv.conj (homotopyTerm K t (hflow.1 t))
        (frameFields e (K.frame t) w) = frameFields e e'
          (homotopyTerm K t (hflow.1 t) (frameFields e' (K.frame t) w)) := by
      rw [← frameFields_frameFields e e' (K.frame t), LinearEquiv.conj_apply_apply]
      simp
    rw [hconj, ← sub_eq_add_neg, ← frameFields_frameFields e e' (K.frame t),
      frameHessian_frameFields, ← map_sub, toPair_frameFields,
      toPair_frameHessian_sub_homotopyTerm]
    simp only [pathOperatorAt_reversed, hd, ← rootDensity_mul e e' (K.frame t), smul_add,
      smul_smul]

end FarTopology.InstantonClosed

end
