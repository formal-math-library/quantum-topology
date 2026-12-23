/-
The functions and the forms among the fields of smooth pairs.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.FieldMap
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianEnd
import Canon.InstantonFloer.Closed.Proofs.Cylinder.BracketTerm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FieldPathExists
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalUniqueness
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Functions and forms among the fields

The fields of pairs split into functions and forms.  The infinitesimal gauge action of a
connection maps functions to forms and moves with the connection by the pointwise bracket, and
the Hessian acts on forms.  Fields whose components are continuous in a parameter and on the
manifold depend continuously on the parameter in square mean, and a smooth bounded path of pairs
is differentiable in square mean.

## Main definitions

* `FarTopology.InstantonClosed.functionFields`, `FarTopology.InstantonClosed.formFields`: the two
  parts.
* `FarTopology.InstantonClosed.gaugeEnd`: the gauge action.
* `FarTopology.InstantonClosed.formHessian`: the Hessian on forms.

## Main results

* `FarTopology.InstantonClosed.gaugeEnd_sub`: the gauge actions of two connections.
* `FarTopology.InstantonClosed.inner_bracketMap_comm`: the bracket with a function is skew.
* `FarTopology.InstantonClosed.continuous_fields`: continuity in square mean.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The fields whose forms vanish. -/
def functionFields : Submodule ℝ (PairFields e) :=
  LinearMap.ker (LinearMap.snd ℝ (M → ℍ[ℝ]) (Form M) ∘ₗ toPair)

variable (e) in
/-- The fields whose function vanishes. -/
def formFields : Submodule ℝ (PairFields e) :=
  LinearMap.ker (LinearMap.fst ℝ (M → ℍ[ℝ]) (Form M) ∘ₗ toPair)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A function has no form. -/
theorem mem_functionFields {u : PairFields e} :
    u ∈ functionFields e ↔ (toPair u).2 = 0 := LinearMap.mem_ker

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A form has no function. -/
theorem mem_formFields {u : PairFields e} : u ∈ formFields e ↔ (toPair u).1 = 0 :=
  LinearMap.mem_ker

/-- The projection to the forms. -/
def formProj : PairFields e →ₗ[ℝ] formFields e :=
  formPart.codRestrict (formFields e) fun u => mem_formFields.2 (congrArg Prod.fst (toPair_formPart u))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pair of the projection to the forms. -/
@[simp]
theorem toPair_formProj (u : PairFields e) :
    toPair (formProj u : PairFields e) = (0, (toPair u).2) :=
  toPair_formPart u

variable (e) in
/-- The form field of a connection form. -/
def toFormFields (b : Form M) (hb : IsConnection b) : formFields e :=
  ⟨formField e b hb, mem_formFields.2 (congrArg Prod.fst (toPair_formField hb))⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pair of the form field. -/
@[simp]
theorem toPair_toFormFields (b : Form M) (hb : IsConnection b) :
    toPair (toFormFields e b hb : PairFields e) = (0, b) :=
  toPair_formField hb

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A form field is determined by its form. -/
theorem formFields_ext {x y : formFields e} (h : (toPair x.1).2 = (toPair y.1).2) : x = y :=
  Subtype.ext (toPair_injective (Prod.ext
    ((mem_formFields.1 x.2).trans (mem_formFields.1 y.2).symm) h))

/-- Against a form a field pairs by its form part. -/
theorem inner_formProj (v : PairFields e) (x : formFields e) :
    ⟪formProj v, x⟫ = ⟪v, (x : PairFields e)⟫ := by
  rw [Submodule.coe_inner, inner_eq_integral_pairInner, inner_eq_integral_pairInner]
  simp [pairInner, mem_formFields.1 x.2]

variable {A A' : Form M}

/-- The gauge action `ψ ↦ d_A ψ` on the fields. -/
def gaugeEnd (hA : IsConnection A) : functionFields e →ₗ[ℝ] formFields e :=
  (extendedHessianEnd hA ∘ₗ (functionFields e).subtype).codRestrict (formFields e) fun ψ => by
    rw [mem_formFields, LinearMap.comp_apply, toPair_extendedHessianEnd]
    funext x
    simp [extendedHessian, covAdjoint, mem_functionFields.1 ψ.2, OrientedFrame.deriv,
      Manifold.frameDeriv, Pi.zero_def, mfderiv_const, Ring.lie_def]
    exact Or.inr (add_zero 0)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The gauge action is the covariant derivative. -/
theorem toPair_gaugeEnd (hA : IsConnection A) (ψ : functionFields e) :
    (toPair (gaugeEnd hA ψ : PairFields e)).2 = covDeriv e A (toPair ψ.1).1 := by
  show (toPair (extendedHessianEnd hA ψ.1)).2 = _
  rw [toPair_extendedHessianEnd,
    show toPair ψ.1 = ((toPair ψ.1).1, (0 : Form M)) from Prod.ext rfl (mem_functionFields.1 ψ.2)]
  funext a x
  simp [extendedHessian, starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def,
    mfderiv_const, Ring.lie_def]
  exact sub_self _

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The extended Hessians of two connections differ by the bracket with the difference. -/
theorem extendedHessianEnd_sub (hA : IsConnection A) (hA' : IsConnection A')
    (hd : IsConnection (A' - A)) (u : PairFields e) :
    extendedHessianEnd hA' u = extendedHessianEnd hA u + bracketMap (formField e _ hd) u := by
  rw [← extendedHessianEnd_add hA hd]
  apply toPair_injective
  rw [toPair_extendedHessianEnd, toPair_extendedHessianEnd, add_sub_cancel]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The gauge actions of two connections differ by the bracket with the difference. -/
theorem gaugeEnd_sub (hA : IsConnection A) (hA' : IsConnection A')
    (hd : IsConnection (A' - A)) (ψ : functionFields e) :
    (gaugeEnd hA' ψ : PairFields e) =
      (gaugeEnd hA ψ : PairFields e) + bracketMap (formField e _ hd) ψ.1 :=
  extendedHessianEnd_sub hA hA' hd ψ.1

/-- The bracket by a field that is bounded pointwise is bounded in square mean. -/
theorem norm_bracketMap_le {f : PairFields e} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C)
    (u : PairFields e) : ‖bracketMap f u‖ ≤ ‖hessianBracket‖ * C * ‖u‖ := by
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  refine meanNorm_le_mul e.isFrame u.contMDiff.continuous (by positivity) fun x => ?_
  rw [bracketMap_apply]
  exact (hessianBracket.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)) (norm_nonneg _))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The value of a field is small when its components are. -/
theorem norm_apply_le (u : PairFields e) (x : M) {C : ℝ} (hC : 0 ≤ C)
    (h : ‖(toPair u).1 x‖ ≤ C ∧ ∀ a, ‖(toPair u).2 a x‖ ≤ C) : ‖u x‖ ≤ 2 * C := by
  rw [Submodule.coe_norm]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  have e0 : ‖(u x).1 0‖ ≤ C := h.1
  have e1 : ‖(u x).1 1‖ ≤ C := h.2 0
  have e2 : ‖(u x).1 2‖ ≤ C := h.2 1
  have e3 : ‖(u x).1 3‖ ≤ C := h.2 2
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) e0 2, pow_le_pow_left₀ (norm_nonneg _) e1 2,
    pow_le_pow_left₀ (norm_nonneg _) e2 2, pow_le_pow_left₀ (norm_nonneg _) e3 2]

/-- A field with small components is small in square mean. -/
theorem norm_fields_le (u : PairFields e) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖(toPair u).1 x‖ ≤ C ∧ ∀ a, ‖(toPair u).2 a x‖ ≤ C) :
    ‖u‖ ≤ 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * C := by
  rw [FrameFields.norm_eq, mul_right_comm]
  refine meanNorm_le_mul e.isFrame continuous_const (by positivity) fun x => ?_
  rw [norm_one, mul_one]
  exact norm_apply_le u x hC (h x)

variable [T2Space M]

omit [T2Space M] in
/-- **The bracket with a function is skew** in the two forms. -/
theorem inner_bracketMap_comm (v w : formFields e) (ψ : functionFields e) :
    ⟪(v : PairFields e), bracketMap w.1 ψ.1⟫ = -⟪(w : PairFields e), bracketMap v.1 ψ.1⟫ := by
  rw [FrameFields.inner_def, FrameFields.inner_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hv : (v.1 x).1 0 = 0 := congrFun (mem_formFields.1 v.2) x
  have hw : (w.1 x).1 0 = 0 := congrFun (mem_formFields.1 w.2) x
  have hψ : ∀ a : Fin 3, (ψ.1 x).1 a.succ = 0 := fun a =>
    congrFun (congrFun (mem_functionFields.1 ψ.2) a) x
  simp only [bracketMap_apply, Submodule.coe_inner, coe_hessianBracket, bracketValue,
    PiLp.inner_apply, Fin.sum_univ_four]
  simp only [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl, show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    Fin.cons_zero, Fin.cons_succ, hv, hw, hψ]
  simp [Quaternion.inner_def, Ring.lie_def, -Fin.succ_zero_eq_one, -Fin.succ_one_eq_two]
  ring

variable (P : PerturbationFamily e) (π : P.Element)

/-- The Hessian on forms, `x ↦ * d_A x + D (grad π)_A x`. -/
def formHessian (hA : IsConnection A) : formFields e →ₗ[ℝ] formFields e :=
  formProj ∘ₗ hessianEnd P π hA ∘ₗ (formFields e).subtype

omit [T2Space M] in
/-- The form of the Hessian on forms. -/
theorem toPair_formHessian (hA : IsConnection A) (x : formFields e) :
    (toPair (formHessian P π hA x : PairFields e)).2 = (hessian P π A (toPair x.1)).2 := by
  simp [formHessian, toPair_hessianEnd]

/-- The Hessian on forms is symmetric. -/
theorem inner_formHessian (hA : IsConnection A) (x y : formFields e) :
    ⟪formHessian P π hA x, y⟫ = ⟪x, formHessian P π hA y⟫ := by
  rw [formHessian, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, inner_formProj, real_inner_comm (formProj _) x, inner_formProj,
    real_inner_comm _ (hessianEnd P π hA _), hessianEnd, LinearMap.add_apply, LinearMap.add_apply,
    Submodule.subtype_apply, Submodule.subtype_apply, inner_add_left, inner_add_right,
    isSymmetric_extendedHessianEnd hA, isSymmetric_gradientDerivEnd P π hA]

omit [T2Space M] in
/-- **Continuity in square mean**: fields with components continuous in the parameter and the
point depend continuously on the parameter. -/
theorem continuous_fields {X : Type*} [TopologicalSpace X] {F : X → PairFields e}
    (h0 : Continuous fun p : X × M => (toPair (F p.1)).1 p.2)
    (h : ∀ a, Continuous fun p : X × M => (toPair (F p.1)).2 a p.2) : Continuous F := by
  have hc : Continuous fun p : X × M => F p.1 p.2 := by
    refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => ?_) |>.congr fun p => rfl)
    refine Fin.cases h0 (fun a => h a) k
  set g : X → C(M, imaginaryValues) := fun t =>
    ⟨fun x => F t x, (F t).contMDiff.continuous⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ hc
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) (g := fun s =>
    dist (g s) (g t) * meanNorm e.toFun (fun _ : M => (1 : ℝ))) ?_
  · rw [FrameFields.norm_eq]
    refine meanNorm_le_mul e.isFrame continuous_const dist_nonneg fun x => ?_
    rw [norm_one, mul_one, FrameFields.coe_sub, Pi.sub_apply, ← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := g s) (g := g t) x
  · simpa using ((tendsto_iff_dist_tendsto_zero.1 (hg.tendsto t)).mul_const
      (meanNorm e.toFun (fun _ : M => (1 : ℝ))))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A derivative which exists after a linear isometry exists before it. -/
theorem hasDerivAt_of_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗᵢ[ℝ] F) {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasDerivAt (fun s => L (f s)) (L f') t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  refine L.isometry.isEmbedding.isInducing.tendsto_nhds_iff.2 (h.congr fun s => ?_)
  simp [slope_def_module]

/-- A bounded smooth path of pairs is differentiable in square mean. -/
theorem hasDerivAt_fields {u : PairPath M} (hu : IsBddPairPath e u) (t : ℝ) :
    HasDerivAt hu.fieldPath (hu.timeDeriv.fieldPath t) t := by
  have h0 : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => by simp⟩
  refine hasDerivAt_of_isometry (Completion.toComplₗᵢ : PairFields e →ₗᵢ[ℝ] _) ?_
  simpa only [SpectralFlow.SolvableOperator.embed_zero, Completion.coe_toComplₗᵢ] using
    hu.hasDerivAt_fieldPath (hA := h0) 0 t

end FarTopology.InstantonClosed

end
