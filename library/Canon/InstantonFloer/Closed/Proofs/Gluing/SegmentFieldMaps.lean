/-
The fields of the moving equation along a segment of coefficients as time maps of the parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingGradientMaps
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientFieldMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentIsolation
import Canon.InstantonFloer.Closed.Proofs.Gluing.TwoGradientFields
import Canon.InstantonFloer.Closed.Proofs.Grading.PathValue

/-!
# Fields along a segment of coefficients

Along fixed frames let the gradient at the parameter `r` and the time `t` be, on connections, that
of `σ (r, t)` and a moved one of `σ' (r, t)` in a second frame, smooth and equal to `π` and `0` far
out.  In every order from the second the fields of the moving equation are a time map of the
parameter and the field, compatible with the inclusions, at rest far out.  Linearised at the
fields of a connection they are minus the term of the linearised operator, and their derivative in
the parameter there is the field of the derivative of the equation.

## Main results

* `FarTopology.InstantonClosed.fderiv_parameter_twoSegment_of_values`: the column.
* `FarTopology.InstantonClosed.exists_twoSegmentFieldData`: the fields and the brackets with both.
* `FarTopology.InstantonClosed.exists_segmentFieldData`: those of one gradient.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field of the moving equation reads the gradient on connections alone. -/
theorem movingTerm_congr_of_isConnection {F : ℝ → OrientedFrame o}
    {G G' : ℝ → Form M → Form M} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hG : ∀ t b, IsConnection b → IsConnection (G t b))
    (hG' : ∀ t b, IsConnection b → IsConnection (G' t b)) {t : ℝ}
    (h : ∀ b, IsConnection b → G t b = G' t b) (u : PairFields e) :
    movingTerm e F hF hG t u = movingTerm e F hF hG' t u := by
  have hu := (isSmoothPair_toPair (e := e)
    (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) u)).2.2
  refine congrArg₂ (· + ·) rfl (congrArg _ (toPair_injective ?_))
  rw [toPair_formField, toPair_formField, h _ hu]

variable [CompactSpace M] [T2Space M] [ConnectedSpace M] {P : PerturbationFamily e}
  {P' : PerturbationFamily e'} {π : P.Element} {F : ℝ → OrientedFrame o} {R : ℝ}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) {σ' : ℝ × ℝ → P'.Element}
  (hσ' : ContDiff ℝ ∞ σ') {G : ℝ → ℝ → Form M → Form M}
  (hG : ∀ r t B, IsConnection B → G r t B = P.gradient (σ (r, t)) B +
    matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') B)))

omit [ConnectedSpace M] in
include hσ hσ' hG in
/-- The gradients along a segment of two coefficients at rest far out are given by time maps. -/
theorem hasGradientMaps_segment (hout : ∀ r t, R ≤ |t| → σ (r, t) = π)
    (hout' : ∀ r t, R ≤ |t| → σ' (r, t) = 0) : HasGradientMaps e G :=
  hasGradientMaps_of_moving (P := P) (P' := P') (c := fun z : ℝ × ℝ => σ (z.2, z.1))
    (c' := fun z : ℝ × ℝ => σ' (z.2, z.1))
    (isTimeMap_of_eq_far (hσ.comp (contDiff_snd.prodMk contDiff_fst))
      fun t r ht => hout r t ht.le)
    (isTimeMap_of_eq_far (hσ'.comp (contDiff_snd.prodMk contDiff_fst))
      fun t r ht => hout' r t ht.le)
    fun r t A hA => hG r t A hA

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
include hσ hσ' hG in
/-- **The derivative of the field in the parameter**: the gradients of the derivatives of the
elements, in the moving frame. -/
theorem deriv_pathField_twoSegment (t r : ℝ) {A : Form M} (hA : IsConnection A) :
    (fun a x => deriv (fun q => pathField e F (G q) t A a x) r) =
      matForm (cofactorField e (F t))
        (P.gradient (deriv (fun q => σ (q, t)) r) (matForm ((F t).transition e) A) +
          matForm (cofactorField e' e) (P'.gradient (deriv (fun q => σ' (q, t)) r)
            (matForm (e.transition e') (matForm ((F t).transition e) A)))) := by
  funext a x
  have hB := isConnection_matForm (F t) e hA
  have hd : ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : ℝ × ℝ → Q},
      ContDiff ℝ ∞ f → HasDerivAt (fun q => f (q, t)) (deriv (fun q => f (q, t)) r) r :=
    fun hf => ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) r).hasDerivAt
  have h := fun k => hasDerivAt_gradient_element (hd hσ) hB k x
  have h' := fun l => hasDerivAt_gradient_element (hd hσ') (isConnection_matForm e e' hB) l x
  refine HasDerivAt.deriv ?_
  simp only [pathField, pathGradient_eq, hG _ _ _ hB, Pi.add_apply]
  refine ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
    ((h k).fun_add (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun l _ =>
      (h' l).const_smul (cofactorField e' e x k l))).const_smul
      (cofactorField e (F t) x a k)).const_add _).congr_deriv ?_
  simp [matForm]

include hF hσ hσ' hG in
/-- **The column of the parameter along a segment**: the derivative in the parameter of maps with
the values of the field, at the fields of a connection, is the field of the derivative of the
equation. -/
theorem fderiv_parameter_twoSegment_of_values
    (hGc : ∀ r t b, IsConnection b → IsConnection (G r t b))
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {k : ℕ} (hk : 2 ≤ k)
    {Φ : ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e)}
    (hΦ : Differentiable ℝ Φ)
    (hΦv : ∀ t r u, Φ (t, (r, (trivialScale e).embed k u)) = (trivialScale e).embed k
      (movingTerm e F hF (hGc r) t u))
    (t r : ℝ) {A : Form M} (hA : IsConnection A) :
    ∃ hY : IsConnection (fun a x => deriv (fun q => pathField e F (G q) t A a x) r),
      fderiv ℝ Φ (t, (r, (trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA))))
          (0, (1, 0)) =
        (trivialScale e).embed k (frameFields e (F t) (formField (F t) _ hY)) := by
  have h : ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : ℝ × ℝ → Q},
      ContDiff ℝ ∞ f → DifferentiableAt ℝ (fun q => f (q, t)) r := fun hf =>
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) r)
  have hY : (fun a x => deriv (fun q => pathField e F (G q) t A a x) r) =
      matForm (cofactorField e (F t))
        (P.gradient (fderiv ℝ (fun q => σ (q, t)) r 1) (matForm ((F t).transition e) A) +
          matForm (cofactorField e' e) (P'.gradient (fderiv ℝ (fun q => σ' (q, t)) r 1)
            (matForm (e.transition e') (matForm ((F t).transition e) A)))) :=
    deriv_pathField_twoSegment hσ hσ' hG t r hA
  have hYc : IsConnection (fun a x => deriv (fun q => pathField e F (G q) t A a x) r) := by
    rw [hY]
    exact isConnection_matForm_cofactor e _
      (isConnection_twoGradient P P' _ _ (isConnection_matForm (F t) e hA))
  refine ⟨hYc, (fderiv_parameter_twoGradient_of_values hF hGc (fun q b hb => hG q t b hb) hl hr hk
    hΦ (fun q u => hΦv t q u) (h hσ) (h hσ') hA 1).trans ?_⟩
  congr! 3
  exact hY.symm

include hF hσ hσ' hG in
-- the fields on the completions unfold slowly
set_option maxHeartbeats 800000 in
/-- **The fields along a segment of two coefficients**: one family of time maps in every order,
with the brackets, the linearised operator and the column of the parameter. -/
theorem exists_twoSegmentFieldData (hGc : ∀ r t b, IsConnection b → IsConnection (G r t b))
    (hFe : ∀ t, R ≤ |t| → F t = e) (hout : ∀ r t, R ≤ |t| → σ (r, t) = π)
    (hout' : ∀ r t, R ≤ |t| → σ' (r, t) = 0) :
    ∃ (Φ : ℕ → ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e))
      (Λ : ℕ → ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ k, 2 ≤ k → IsTimeMap (Φ k) ∧
        (∀ t r u, Φ k (t, (r, (trivialScale e).embed k u)) = (trivialScale e).embed k
          (movingTerm e F hF (hGc r) t u)) ∧
        (∀ j, IsBddSmooth j (Λ k)) ∧
        (∀ t u v, Λ k t ((trivialScale e).embed k u) ((trivialScale e).embed k v) =
          (trivialScale e).embed k
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
              (bracketMap u v - formPart (bracketMap u v)))) ∧
        (∀ t r x, (trivialScale e).inclusion (Φ (k + 1) (t, (r, x))) =
          Φ k (t, (r, (trivialScale e).inclusion x))) ∧
        (∀ t x y, (trivialScale e).inclusion (Λ (k + 1) t x y) =
          Λ k t ((trivialScale e).inclusion x) ((trivialScale e).inclusion y)) ∧
        (∀ t p, R < |t| → fderiv ℝ (Φ k) (t, p) (1, 0) = 0) ∧
        (∀ t p, R < |t| → fderiv ℝ (Φ k) (t, p) (0, (1, 0)) = 0) ∧
        (∀ t r {A : Form M} (hA : IsConnection A) (v : PairFields e),
          fderiv ℝ (fun x => Φ k (t, (r, x)))
              ((trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA)))
              ((trivialScale e).embed k v) +
            Λ k t ((trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA)))
              ((trivialScale e).embed k v) =
          (trivialScale e).embed k (-movingPathTerm P P' F hF (fun s => σ (r, s))
            (fun s => σ' (r, s)) t hA v)) ∧
        ∀ t r {A : Form M} (hA : IsConnection A), ∃ hY : IsConnection (fun a x =>
            deriv (fun q => pathField e F (G q) t A a x) r),
          fderiv ℝ (Φ k)
              (t, (r, (trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA))))
              (0, (1, 0)) =
            (trivialScale e).embed k (frameFields e (F t) (formField (F t) _ hY)) := by
  have hneg : R ≤ |-R| := (le_abs_self R).trans (abs_neg R).ge
  have hl : ∀ t, t ≤ -R → F t = F (-R) := fun t ht => by
    rw [hFe t ((le_neg.2 ht).trans (neg_le_abs t)), hFe (-R) hneg]
  have hr : ∀ t, R ≤ t → F t = F R := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe R (le_abs_self R)]
  -- the gradients with their values on all forms
  set G₀ : ℝ → ℝ → Form M → Form M := fun r t B => P.gradient (σ (r, t)) B +
    matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') B))
  have hG₀ : ∀ (r t : ℝ) b, IsConnection b → IsConnection (G₀ r t b) := fun r t b hb => by
    rw [show G₀ r t b = G r t b from (hG r t b hb).symm]
    exact hGc r t b hb
  have hrest : ∀ r s t, R < |s| → R < |t| → G₀ r s = G₀ r t := fun r s t hs ht => by
    simp only [G₀, hout r s hs.le, hout r t ht.le, hout' r s hs.le, hout' r t ht.le]
  choose Φ Λ L hΦ hΦv hΦt hΛ hΛv hL hLv using fun k (hk : 2 ≤ k) =>
    exists_movingFields (G := G₀) hF hG₀ hl hr
      (fun q s t hs ht => hrest q s t (lt_abs.2 (.inr (by linarith))) (lt_abs.2 (.inr (by linarith))))
      (fun q s t hs ht => hrest q s t (lt_abs.2 (.inl hs)) (lt_abs.2 (.inl ht)))
      (hasGradientMaps_segment hσ hσ' (fun _ _ _ _ => rfl) hout hout') hk
  have hv : ∀ k (hk : 2 ≤ k) t r u, Φ k hk (t, (r, (trivialScale e).embed k u)) =
      (trivialScale e).embed k (movingTerm e F hF (hGc r) t u) := fun k hk t r u =>
    (hΦv k hk t r u).trans (congrArg _ (movingTerm_congr_of_isConnection hF (hG₀ r) (hGc r)
      (fun b hb => (hG r t b hb).symm) u))
  refine ⟨fun k => if hk : 2 ≤ k then Φ k hk else 0, fun k => if hk : 2 ≤ k then Λ k hk else 0,
    fun k hk => ?_⟩
  have hk1 : 2 ≤ k + 1 := hk.trans k.le_succ
  simp only [dif_pos hk, dif_pos hk1]
  set hT := trivialScale e
  have hΦc : ∀ (t r : ℝ), Differentiable ℝ fun x => Φ k hk (t, (r, x)) := fun t r =>
    ((hΦ k hk).contDiff.differentiable (by simp)).comp (by fun_prop)
  refine ⟨hΦ k hk, hv k hk, hΛ k hk, hΛv k hk, fun t r x => ?_,
    fun t x y => ?_, hΦt k hk, fun t p ht => ?_,
    fun t r A hA v => fderiv_add_twoGradient_of_values hF (hGc r) (η := fun s => σ (r, s))
      (η' := fun s => σ' (r, s)) (hG r t) hl hr hk (hΦc t r).continuous (hv k hk t r)
      (hΛv k hk t) hA v,
    fun t r A hA => fderiv_parameter_twoSegment_of_values hF hσ hσ' hG hGc hl hr hk
      ((hΦ k hk).contDiff.differentiable (by simp)) (hv k hk) t r hA⟩
  · induction x using (hT.denseRange_embed (k + 1)).induction_on with
    | hp =>
      exact isClosed_eq (hT.inclusion.continuous.comp
          ((hΦ (k + 1) hk1).contDiff.continuous.comp (by fun_prop)))
        ((hΦ k hk).contDiff.continuous.comp (by fun_prop))
    | ih u => rw [hv, hT.inclusion_embed, hT.inclusion_embed, hv]
  · induction x using (hT.denseRange_embed (k + 1)).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      induction y using (hT.denseRange_embed (k + 1)).induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih v =>
        rw [hΛv, hT.inclusion_embed, hT.inclusion_embed, hT.inclusion_embed, hΛv]
  · -- outside the window the field does not depend on the parameter
    obtain ⟨r, x⟩ := p
    have hc : ∀ q, Φ k hk (t, (q, x)) = Φ k hk (t, (r, x)) := fun q => by
      induction x using (hT.denseRange_embed k).induction_on with
      | hp => exact isClosed_eq (hΦc t q).continuous (hΦc t r).continuous
      | ih u => rw [hΦv, hΦv, movingTerm_congr hF hF (hG₀ q) (hG₀ r) rfl rfl
          (by simp only [G₀, hout q t ht.le, hout r t ht.le, hout' q t ht.le, hout' r t ht.le])]
    exact (((hΦ k hk).contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r t).prodMk ((hasDerivAt_id r).prodMk (hasDerivAt_const r x)))).unique
        ((hasDerivAt_const r (Φ k hk (t, (r, x)))).congr_of_eventuallyEq (.of_forall hc))

include hF hσ in
/-- **The fields along a segment of coefficients**: one family of time maps in every order, with
the brackets, the linearised operator and the column of the parameter. -/
theorem exists_segmentFieldData (hFe : ∀ t, R ≤ |t| → F t = e)
    (hout : ∀ r t, R ≤ |t| → σ (r, t) = π) :
    ∃ (Φ : ℕ → ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e))
      (Λ : ℕ → ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ k, 2 ≤ k → IsTimeMap (Φ k) ∧
        (∀ t r u, Φ k (t, (r, (trivialScale e).embed k u)) = (trivialScale e).embed k
          (movingTerm e F hF (fun s _ h => P.isConnection_gradient (σ (r, s)) h) t u)) ∧
        (∀ j, IsBddSmooth j (Λ k)) ∧
        (∀ t u v, Λ k t ((trivialScale e).embed k u) ((trivialScale e).embed k v) =
          (trivialScale e).embed k
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
              (bracketMap u v - formPart (bracketMap u v)))) ∧
        (∀ t r x, (trivialScale e).inclusion (Φ (k + 1) (t, (r, x))) =
          Φ k (t, (r, (trivialScale e).inclusion x))) ∧
        (∀ t x y, (trivialScale e).inclusion (Λ (k + 1) t x y) =
          Λ k t ((trivialScale e).inclusion x) ((trivialScale e).inclusion y)) ∧
        (∀ t p, R < |t| → fderiv ℝ (Φ k) (t, p) (1, 0) = 0) ∧
        (∀ t p, R < |t| → fderiv ℝ (Φ k) (t, p) (0, (1, 0)) = 0) ∧
        (∀ t r {A : Form M} (hA : IsConnection A) (v : PairFields e),
          fderiv ℝ (fun x => Φ k (t, (r, x)))
              ((trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA)))
              ((trivialScale e).embed k v) +
            Λ k t ((trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA)))
              ((trivialScale e).embed k v) =
          (trivialScale e).embed k
            (-movingPathTerm P P F hF (fun s => σ (r, s)) (fun _ => 0) t hA v)) ∧
        ∀ t r {A : Form M} (hA : IsConnection A), ∃ hY : IsConnection (fun a x =>
            deriv (fun q => pathField e F (fun s => P.gradient (σ (q, s))) t A a x) r),
          fderiv ℝ (Φ k)
              (t, (r, (trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA))))
              (0, (1, 0)) =
            (trivialScale e).embed k (frameFields e (F t) (formField (F t) _ hY)) :=
  exists_twoSegmentFieldData hF hσ (σ' := fun _ => (0 : P.Element)) contDiff_const
    (G := fun r t => P.gradient (σ (r, t))) (fun r t B _ => gradient_eq_twoGradient (σ (r, t)) B)
    (fun r t _ h => P.isConnection_gradient (σ (r, t)) h) hFe hout fun _ _ _ => rfl

end FarTopology.InstantonClosed

end
