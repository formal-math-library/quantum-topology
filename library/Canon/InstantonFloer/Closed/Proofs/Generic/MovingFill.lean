/-
The targets fill the moving model between non-degenerate ends in the first frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.GradientTermPath
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingRegularityModel
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityFredholm
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityTargets
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityNear
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingWeightedSolution
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityGradients
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedRegularity

/-!
# The fill between non-degenerate ends

Let the frames be the first one on both rays, let the perturbations rest there at one whose ends
along a reading are non-degenerate, and let the linearised equation with the directions have
weighted solutions for every weighted path of pairs.  Then a closed subspace with the derivative
of the model in these directions and in the unknown and with the free rows is everything.

## Main results

* `FarTopology.InstantonClosed.isBddPairPath_exp_smul_of_rest`: directions of compact support
  carry every weight.
* `FarTopology.InstantonClosed.formPart_eq_of_isMovingOperator`: a damping is not seen in the
  forms.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.eq_top_of_weighted_solutions`: the fill.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A larger weight swallows a smaller one up to the power of the hyperbolic cosine. -/
theorem norm_le_of_weightLog {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y}
    {δ r t E : ℝ} (h : Real.exp (weightLog δ t) * ‖x‖ ≤ E) :
    ‖Real.exp (weightLog r t) • x‖ ≤ E * Real.exp (-(δ - r) * Real.log (Real.cosh t)) := by
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp,
    show weightLog r t = weightLog δ t + -(δ - r) * Real.log (Real.cosh t) by
      simp only [weightLog]; ring, Real.exp_add, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- A negative power of the hyperbolic cosine vanishes at both ends. -/
theorem tendsto_exp_neg_log_cosh {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => Real.exp (-a * Real.log (Real.cosh t))) (atTop ⊔ atBot) (𝓝 0) := by
  have hle : ∀ t : ℝ, |t| + -Real.log 2 ≤ Real.log (Real.cosh t) := fun t => by
    rw [← sub_eq_add_neg, sub_le_iff_le_add, ← Real.log_mul (Real.cosh_pos t).ne' two_ne_zero,
      Real.le_log_iff_exp_le (mul_pos (Real.cosh_pos t) two_pos), Real.cosh_eq,
      div_mul_cancel₀ _ (two_ne_zero' ℝ)]
    rcases abs_choice t with ht | ht <;> rw [ht]
    · linarith [Real.exp_pos (-t)]
    · linarith [Real.exp_pos t]
  have hlog : Tendsto (fun t => Real.log (Real.cosh t)) (atTop ⊔ atBot) atTop :=
    tendsto_atTop_mono hle (tendsto_atTop_add_const_right _ _
      (tendsto_sup.2 ⟨tendsto_abs_atTop_atTop, tendsto_abs_atBot_atTop⟩))
  exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 ha)).2 hlog)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

/-- **A section of compact support in time carries every weight.** -/
theorem isBddPairPath_exp_smul_of_rest
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {u : smoothPaths M}
    (hu : (u : PairPath M) ∈ sections e) (h0 : ∀ t, R < |t| → (u : PairPath M) t = 0) (s : ℝ) :
    IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t := by
  obtain ⟨δ, -, hb⟩ := mem_sections_iff.1 hu
  rw [isBddPairPath_iff_pathPairFields hF hl hr] at hb ⊢
  intro n j
  have hd : ∀ x t, HasDerivAt (weightExponent (-x) x) (deriv (weightExponent (-x) x) t) t :=
    fun x t => ((contDiff_weightExponent (-x) x).differentiable (by simp) t).hasDerivAt
  refine (congrArg (IsBddSmooth j) (funext fun t => ?_)).mp
    (isBddSmooth_exp_smul_of_support (fun t => (hd s t).fun_sub (hd δ t))
      (fun i => (isBddSmooth_deriv_weightExponent (-s) s i).sub
        (isBddSmooth_deriv_weightExponent (-δ) δ i))
      (fun i => hb n i) (r := R + 1) (fun t ht => ?_) j)
  · simp only [map_smul, smul_smul, ← Real.exp_add, sub_add_cancel]
  · show (trivialScale e).embed n (_ • pathPairFields e F u t) = 0
    rw [pathPairFields_eq_zero (h0 t (by linarith)), smul_zero, map_zero]

omit [T2Space M] [ConnectedSpace M] in
/-- **Two moving operators with the same forms have terms with the same forms.** -/
theorem formPart_eq_of_isMovingOperator {K K' : ℝ → End ℝ (PairFields e)}
    {D D' : PairPath M → PairPath M} (hD : IsMovingOperator e F K D)
    (hD' : IsMovingOperator e F K' D') (h : ∀ u t, (D u t).2 = (D' u t).2) {u : smoothPaths M}
    {t : ℝ} {v : PairFields e} (hv : pathPairFields e F u t = v) :
    formPart (K t v) = formPart (K' t v) := by
  obtain ⟨z, hz, hzd⟩ := hD u t
  obtain ⟨z', hz', hzd'⟩ := hD' u t
  have heq : frameFields e (F t) z + (frameHessian e (F t) v - K t v) =
      frameFields e (F t) z' + (frameHessian e (F t) v - K' t v) :=
    ext_inner_right ℝ fun φ => by simpa only [hv] using (hzd φ).unique (hzd' φ)
  have hz₂ : (toPair z).2 = (toPair z').2 := by rw [← hz, ← hz', h]
  have hform : formPart (frameFields e (F t) z) = formPart (frameFields e (F t) z') := by
    refine toPair_injective ?_
    simp only [toPair_formPart, toPair_frameFields, hz₂]
  have h' := congrArg formPart heq
  simp only [map_add, map_sub, hform] at h'
  simpa using h'

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}

namespace MovingVelocityModel

omit [ConnectedSpace M] in
/-- **The velocity of a reading vanishes at both ends**, for the small weights. -/
theorem exists_tendsto_pairVelocity {α' β' : Form M} {C : ℝ → Form M}
    (h : IsEndPath e α' β' C) (hα' : IsConnection α') (hβ' : IsConnection β') :
    ∃ δ > 0, ∀ r, 0 < r → r < δ → ∀ (m : MovingVelocityModel e F hF G hG hα r R) w,
      m.Reads C h.1 w → Tendsto (pairVelocity e F m.primitive w.2) atTop (𝓝 0) ∧
        Tendsto (pairVelocity e F m.primitive w.2) atBot (𝓝 0) := by
  refine (exists_weighted_jetNorm_velocity_le h).elim fun δ hδ => ?_
  refine (hδ.2 δ hδ.1.le le_rfl).elim fun U hU => ?_
  refine (exists_mul_norm_embed_le e).elim fun Q hQ => ?_
  refine ⟨δ, hδ.1, fun r _ hrδ m w hw => tendsto_sup.1 (squeeze_zero_norm (fun t => ?_)
    ((tendsto_exp_neg_log_cosh (sub_pos.2 hrδ)).const_mul
      (‖(trivialScale e).inclusion‖ * (Q * U)) |>.trans (by rw [mul_zero])))⟩
  rw [hw.velocity_eq h hα' hβ' t, ← (trivialScale e).inclusion_embed 2]
  refine norm_le_of_weightLog (δ := δ) ?_
  refine (mul_le_mul_of_nonneg_left ((trivialScale e).inclusion.le_opNorm _)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hQ.2 _ (Real.exp_pos _).le fun i => hU.2 0 two_pos t i) (norm_nonneg _)

namespace Reads

variable {m : MovingVelocityModel e F hF G hG hα r R} {q : X} {e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {η : ℝ → P.Element}
  {η' : ℝ → P'.Element} {A : ℝ → Form M} {β : Form M}
  {w : Completion (PairFields e) × velocityPairs e F m.primitive}

/-- **The fill**: where the linearised equation with the directions of `S` has weighted solutions,
a closed subspace with the derivative in these directions and in the unknown and with the free
rows is everything. -/
theorem eq_top_of_weighted_solutions (hR : 0 ≤ R) (hr0 : 0 < r) (hFe : ∀ t, R ≤ |t| → F t = e)
    (hη : ∀ t b, IsConnection b → G q t b = P.gradient (η t) b + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') b)))
    (hηs : ∀ j, IsBddSmooth j η) (hη's : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, R < |t| → η t = π) (hπ' : ∀ t, R < |t| → η' t = 0)
    (hGe : ∀ t, R < |t| → G q t = P.gradient π) (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)
    (h : IsEndPath e α β A) (hC : IsEndPath e α β (densityComponents e F A))
    (hvel : Tendsto (pairVelocity e F m.primitive w.2) atTop (𝓝 0) ∧
      Tendsto (pairVelocity e F m.primitive w.2) atBot (𝓝 0))
    (h₂ : Function.Injective (shiftedHessianEnd P π hα (2 * r) 0))
    (hinjm : Function.Injective (shiftedHessianEnd P π hα r (-r)))
    (hinjp : Function.Injective (shiftedHessianEnd P π hβ (-r) r))
    {p : ℝ} (hsurj : Function.Surjective (shiftedHessianEnd P π hβ p 0))
    (hw : m.Reads (densityComponents e F A) hC.1 w)
    (hlin : ∀ t v, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (formField e (densityComponents e F A t) (hC.1 t))))
        (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart (movingPathTerm P P' F hF η η' t (h.1 t) v)))
    (hlate : ∀ v, orderForms e (le_refl 2) (fderiv ℝ m.field
        (R + 1, (q, (trivialScale e).embed 2 (formField e β hβ)))
        (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2
        (-formPart (extendedHessianEnd isConnection_trivial v - hessianEnd P π hβ v)))
    {σ : X →ₗ[ℝ] smoothPaths M}
    (hdir : ∀ dq t, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (formField e (densityComponents e F A t) (hC.1 t))))
        (0, (dq, 0))) = -(trivialScale e).embed 2 (formPart (pathPairFields e F (σ dq) t)))
    (hσ : ∀ dq t, R < |t| → (σ dq : PairPath M) t = 0) {S : Submodule ℝ X} {s : ℝ} (hrs : r ≤ s)
    (hsol : ∀ g : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (g : PairPath M) t) →
      ∃ v ∈ S.map σ, ∃ u : smoothPaths M,
        IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) ∧
          ∀ t, (pathLinearization e F (G q) A u t).2 + ((v : PairPath M) t).2 =
            ((g : PairPath M) t).2)
    {W : Submodule ℝ (FieldPaths e × Completion (PairFields e))}
    (hW : IsClosed (W : Set (FieldPaths e × Completion (PairFields e))))
    (hrange : ∀ dq ∈ S, ∀ d, fderiv ℝ m.map (q, w) (dq, d) ∈ W) (hfree : freeRows e ≤ W) :
    W = ⊤ := by
  obtain ⟨hl, hr⟩ := constant_rays hR hFe
  have hFm : F (-R) = e := hFe _ (by rw [abs_neg, abs_of_nonneg hR])
  have hFp : F R = e := hFe _ (le_abs_self R)
  have hfun : ∀ f : FieldPaths e, (∀ t, orderForms e (le_refl 2) (f t) = 0) → (f, 0) ∈ W :=
    fun f hf => hfree ⟨hf, rfl⟩
  -- the limits of the term of the velocity
  obtain ⟨B, C₀, κ, -, hB, -, -, hBm, hBp⟩ :=
    exists_movingPath_of_ends P P' F hF η η' hR hFe hηs hη's hπ hπ' hα hβ h.1 h.2.1 h.2.2.1
      h.2.2.2
  have hm' := exists_isEndOperator_shiftedRest e (F := F) (t := -R) hFm hα hαn (s := -r)
    (by simpa using hinjm)
  rw [neg_neg] at hm'
  obtain ⟨Gm, hGm⟩ := hm'
  obtain ⟨Gp, hGp⟩ := exists_isEndOperator_shiftedRest e (F := F) (t := R) hFp hβ hβn (s := r)
    hinjp
  obtain ⟨D₂, hD₂, hsnd⟩ := bijective_earlyRow
    (fun t ht => hFe t (by rw [abs_of_nonpos (by linarith)]; linarith)) hr
    (fun t ht => hGe t (lt_abs.2 (.inr (by linarith)))) hαn h₂ hC hβ hw
  obtain ⟨N, K, hN, -⟩ := exists_rowTerms m.isTimeMap_forcing q
    (BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2)
    (pairVelocity e F m.primitive w.2)
  obtain ⟨Nm, Np, hNm, hNp, hsm, hsp⟩ := exists_velocityLimits hl hr hη hw hB hBm hBp hGm hGp hα
    hβ hC (fun s t hs ht => (hGe s (lt_abs.2 (.inr (by linarith)))).trans
      (hGe t (lt_abs.2 (.inr (by linarith)))).symm)
    (fun s t hs ht => (hGe s (lt_abs.2 (.inl hs))).trans (hGe t (lt_abs.2 (.inl ht))).symm) hN
  refine m.eq_top_of_targets hR hl hr hr0 q w hvel.1 hvel.2 hN hNp hNm hsp hsm
    (fun y => (hD₂.2 y).imp fun x hx => (hsnd x 0).trans hx) hW
    (by rintro _ ⟨d, rfl⟩; exact hrange 0 S.zero_mem d) hfun fun χ hχ hc u₀ hu₀ => ?_
  -- the bumps of forms
  refine m.exists_formTarget_mem q w hw hl hr hFm hr0 hrs hvel.1 hvel.2 hlin hdir
    (fun dq => (eventually_lt_atBot (-R)).mono fun t ht =>
      hσ dq t (lt_abs.2 (.inr (by linarith))))
    (isMovingOperator_pathLinearization P P' F hF η η' hη h.1)
    (fun g hg => ?_) ((tendsto_point hC hα hβ hw).2.congr fun t => ?_) (fun u hu => ?_) hW hrange
    hfun hχ hc hu₀
  · obtain ⟨v, ⟨dq, hdq, rfl⟩, hv⟩ := hsol g hg
    exact ⟨dq, hdq, hv⟩
  · exact m.inclusion_point_eq w hw t
  · obtain ⟨pp, hpp⟩ := hsurj u
    refine ⟨pp, ?_⟩
    rw [map_add, hlate, orderHessian_embed, hFp, frameHessian_self, orderForms_embed, ← map_add]
    refine congrArg _ ?_
    rw [← hu, ← hpp, shiftedHessianEnd]
    refine toPair_injective ?_
    simp [toPair_formPart]

end Reads

end MovingVelocityModel

end FarTopology.InstantonClosed

end
