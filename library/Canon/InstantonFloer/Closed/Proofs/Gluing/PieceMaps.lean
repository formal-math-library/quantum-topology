/-
The field, the brackets and the linearised equation of one path of frames and gradients, together.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BracketKernel
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopyFieldData
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingGradient
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingRays

/-!
# The maps of a piece

For gluing, a path of frames and gradients acts on an order of the scale by its field `Φ`, the
brackets `Λ` of the moving gauge fixing and the brackets `Z` of the functions, which vanish on forms
and complete the derivative at a field with a function part.  They are fixed by their values on
smooth fields, so two paths give the same maps at two times with one drift, frame and gradient.

* `FarTopology.InstantonClosed.IsPieceMaps`: the maps of a piece.
* `FarTopology.InstantonClosed.IsPieceMaps.congr`: equal data give equal maps.
* `FarTopology.InstantonClosed.exists_pieceMaps`: the maps exist.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M)
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hG : ∀ t b, IsConnection b → IsConnection (G t b))

/-- The maps of a piece on an order: the field, the brackets of the gauge fixing and those of the
functions, with the derivative of the linearised equation at forms. -/
structure IsPieceMaps (n : ℕ) (Φ : ℝ → Completion (PairFields e) → Completion (PairFields e))
    (Λ Z : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)) : Prop where
  /-- The field is differentiable in the fields. -/
  differentiable : ∀ t, Differentiable ℝ (Φ t)
  /-- The field is continuous. -/
  continuous : Continuous (Function.uncurry Φ)
  /-- Its derivative is continuous. -/
  continuous_fderiv : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))
  /-- The brackets of the gauge fixing are continuous. -/
  continuous_brackets : Continuous Λ
  /-- The brackets of the functions are continuous. -/
  continuous_functions : Continuous Z
  /-- All are Lipschitz on balls, uniformly in the time. -/
  lipschitz : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
    ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
      ‖(Λ t + Z t) x - (Λ t + Z t) y‖ ≤ k * ‖x - y‖
  /-- The values of the field. -/
  value : ∀ t u,
    Φ t ((trivialScale e).embed n u) = (trivialScale e).embed n (movingTerm e F hF hG t u)
  /-- The values of the brackets of the gauge fixing. -/
  brackets : ∀ t u v,
    Λ t ((trivialScale e).embed n u) ((trivialScale e).embed n v) = (trivialScale e).embed n
    (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
      (bracketMap u v - formPart (bracketMap u v)))
  /-- The values of the brackets of the functions. -/
  functions : ∀ t u v,
    Z t ((trivialScale e).embed n u) ((trivialScale e).embed n v) = (trivialScale e).embed n
    (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
      (bracketMap (mulField (fun _ => functionSlot) contMDiff_const u)
        (mulField (fun _ => functionSlot) contMDiff_const v)))
  /-- The linearised equation at forms. -/
  linearised : ∀ t (A : Form M) (hA : IsConnection A) (w : PairFields (F t)), ∃ X : PairFields e,
    fderiv ℝ (Φ t) ((trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA)))
          ((trivialScale e).embed n (frameFields e (F t) w)) +
        Λ t ((trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA)))
          ((trivialScale e).embed n (frameFields e (F t) w)) =
      (trivialScale e).embed n X ∧
    toPair (frameHessian e (F t) (frameFields e (F t) w) + X) =
      ((fun x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).1 x +
          rootDensity e (F t) x • (pathOperatorAt e F G t A (toPair w)).1 x),
        fun a x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).2 a x +
          rootDensity e (F t) x • (pathOperatorAt e F G t A (toPair w)).2 a x)

variable {F G hF hG}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The gauge row of the brackets depends on the forms of the first field alone. -/
theorem bracketMap_sub_formPart (u v : PairFields e) :
    bracketMap u v - formPart (bracketMap u v) =
      bracketMap (formPart u) v - formPart (bracketMap (formPart u) v) := by
  refine FrameFields.ext' (funext fun x => Subtype.ext (PiLp.ext fun k =>
    Fin.cases ?_ (fun a => ?_) k)) <;>
  simp [bracketValue]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A form has no function. -/
theorem mulField_functionSlot_formPart (u : PairFields e) :
    mulField (fun _ => functionSlot) contMDiff_const (formPart u) = 0 := by
  refine FrameFields.ext' (funext fun x => Subtype.ext (PiLp.ext fun k =>
    Fin.cases ?_ (fun a => ?_) k)) <;>
  simp

namespace IsPieceMaps

variable {n : ℕ} {Φ Φ' : ℝ → Completion (PairFields e) → Completion (PairFields e)}
  {Λ Z Λ' Z' : ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  {F' : ℝ → OrientedFrame o} {G' : ℝ → Form M → Form M}
  {hF' : ∀ a b, IsSmoothFamily fun t x => e.transition (F' t) x a b}
  {hG' : ∀ t b, IsConnection b → IsConnection (G' t b)}

/-- **Equal data give equal maps.** -/
theorem congr (h : IsPieceMaps F G hF hG n Φ Λ Z) (h' : IsPieceMaps F' G' hF' hG' n Φ' Λ' Z')
    {s t : ℝ} (hd : driftTerm e F s = driftTerm e F' t) (hf : F s = F' t) (hg : G s = G' t) :
    Φ s = Φ' t ∧ Λ s = Λ' t ∧ Z s = Z' t := by
  have hm : inverseRoot e F s = inverseRoot e F' t := funext fun x => by
    simp only [inverseRoot, hf]
  refine ⟨DenseRange.equalizer ((trivialScale e).denseRange_embed n) (h.differentiable s).continuous
      (h'.differentiable t).continuous (funext fun u => ?_),
    SolvableOperator.ext_embed (hT := (trivialScale e)) (m := n) fun u =>
      SolvableOperator.ext_embed (hT := (trivialScale e)) (m := n) fun v => ?_,
    SolvableOperator.ext_embed (hT := (trivialScale e)) (m := n) fun u =>
      SolvableOperator.ext_embed (hT := (trivialScale e)) (m := n) fun v => ?_⟩
  · simp only [Function.comp_apply, h.value, h'.value]
    rw [movingTerm_congr hF hF' hG hG' hd hf hg]
  · rw [h.brackets, h'.brackets]
    simp only [hm]
  · rw [h.functions, h'.functions]
    simp only [hm]

/-- The brackets of the functions vanish on forms. -/
theorem functions_formPart (h : IsPieceMaps F G hF hG n Φ Λ Z) (t : ℝ) {u : PairFields e}
    (hu : formPart u = u) : Z t ((trivialScale e).embed n u) = 0 :=
  SolvableOperator.ext_embed (hT := (trivialScale e)) (m := n) fun v => by
    rw [h.functions, ← hu, mulField_functionSlot_formPart, map_zero, LinearMap.zero_apply,
      map_zero, map_zero, zero_apply]

end IsPieceMaps

variable [ConnectedSpace M]

/-- **The maps of a piece exist**, from gradient maps with bounded derivatives. -/
theorem exists_pieceMaps {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hl : ∀ t, t ≤ -R → F t = F (-R))
    (hr : ∀ t, R ≤ t → F t = F R)
    {Ψ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    (hΨc : ContDiff ℝ ∞ (Function.uncurry Ψ))
    (hΨb : ∀ (k : ℕ) (r : ℝ), ∃ C, ∀ t x, ‖x‖ ≤ r →
      ‖iteratedFDeriv ℝ k (Function.uncurry Ψ) (t, x)‖ ≤ C)
    (hΨ : ∀ t (u : PairFields e) (h : IsConnection (G t (toPair u).2)),
      Ψ t ((trivialScale e).embed n u) =
        (trivialScale e).embed n (formField e (G t (toPair u).2) h))
    (hΨd : ∀ t (u v : PairFields e), ∃ (W : Form M) (hW : IsConnection W),
      (∀ a x, HasDerivAt (fun s : ℝ => G t ((toPair u).2 + s • (toPair v).2) a x) (W a x) 0) ∧
      fderiv ℝ (Ψ t) ((trivialScale e).embed n u) ((trivialScale e).embed n v) =
        (trivialScale e).embed n (formField e W hW)) :
    ∃ Φ Λ Z, IsPieceMaps F G hF hG n Φ Λ Z := by
  obtain ⟨Φ, Λ, hΦc, hΦb, hΦ, hΛs, hΛ⟩ := exists_smooth_movingFieldMap_order F hF hG hn hl hr
    (Ψ := Function.uncurry Ψ) hΨc
    (fun l r => (hΨb l r).imp fun C hC z hz => hC z.1 z.2 hz) fun t u => hΨ t u _
  obtain ⟨Pf, Z, C, -, hZc, hZb, hZ⟩ := exists_functionBracket (e := e) F hF hn hl hr
  have hu : ContDiff ℝ ∞ (Function.uncurry fun t x => Φ (t, x)) := hΦc
  obtain ⟨D, hD⟩ := (hΛs 0).exists_bound
  refine ⟨fun t x => Φ (t, x), Λ, Z, (differentiable_of_uncurry hu).1, hΦc.continuous,
    (differentiable_of_uncurry hu).2, (hΛs 0).continuous, hZc, fun r => ?_, hΦ, hΛ, hZ,
    fun t A hA w => exists_linearised_term F hF t (G := G) (Ψ := Ψ t)
      (Φ := fun x => Φ (t, x)) (Λ := Λ t) (hΨd t)
      (fun b hb v w' hw => fderiv_add_eq_of_values F hF hG hn hl hr
        (differentiable_of_uncurry hΨc).1 hΦc.continuous (fun t u => hΨ t u _) hΦ hΛ t b hb v w'
        hw) hA w⟩
  obtain ⟨k, hk⟩ := exists_lipschitz_of_bound_uncurry hu
    (fun l r => (hΦb l r).imp fun C hC t x hx => hC (t, x) hx) r
  refine ⟨|k| + |D| + |C|, by positivity, fun t x y hx hy => ?_⟩
  have hk' : k * ‖x - y‖ ≤ (|k| + |D| + |C|) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self k, abs_nonneg D, abs_nonneg C])
      (norm_nonneg _)
  refine ⟨(hk t x y hx hy).1.trans hk', (hk t x y hx hy).2.trans hk', ?_⟩
  rw [← map_sub]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_add_le _ _).trans (by
    linarith [hD t, hZb t, le_abs_self D, le_abs_self C, abs_nonneg k])

end FarTopology.InstantonClosed

end
