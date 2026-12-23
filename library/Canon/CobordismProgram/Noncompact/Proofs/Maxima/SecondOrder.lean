import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FibreCalculus
import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold

/-!
# The operator of finitely many tangent fields

For finitely many vector fields `V i` on the fibres of `E × P → P` the sum of their second
derivatives `V i (V i f)` is linear in `f`, obeys a chain rule with the square of the first
derivatives, and, when the fields are tangent to the members of a family, sees only the values
of `f` on these members.

## Main definitions

* `CobordismProgram.Maxima.fieldDeriv`: the derivative along a field.
* `CobordismProgram.Maxima.secondDeriv`: the sum of the second derivatives along fields.
* `CobordismProgram.Maxima.fieldSquare`: the sum of the squares of the derivatives along fields.
* `CobordismProgram.Maxima.IsTangentField`: fields tangent to the members.

## Main results

* `CobordismProgram.Maxima.secondDeriv_comp`: the chain rule.
* `CobordismProgram.Maxima.secondDeriv_eq_of_eventuallyEq`: it depends on the values near a
  point on its member only.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Maxima

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type} [TopologicalSpace P]
  {ι : Type} [Fintype ι] {V : ι → E × P → E} {f g : E × P → ℝ} {U : Set (E × P)} {q : E × P}

/-- The derivative of a function along a field. -/
def fieldDeriv (X : E × P → E) (f : E × P → ℝ) (q : E × P) : ℝ :=
  fibreDeriv f q (X q)

/-- The sum of the second derivatives along the fields. -/
def secondDeriv (V : ι → E × P → E) (f : E × P → ℝ) (q : E × P) : ℝ :=
  ∑ i, fieldDeriv (V i) (fieldDeriv (V i) f) q

/-- The sum of the squares of the first derivatives along the fields. -/
def fieldSquare (V : ι → E × P → E) (f : E × P → ℝ) (q : E × P) : ℝ :=
  ∑ i, fieldDeriv (V i) f q ^ 2

omit [TopologicalSpace P] in
/-- The sum of the squares is nonnegative. -/
theorem fieldSquare_nonneg (V : ι → E × P → E) (f : E × P → ℝ) (q : E × P) :
    0 ≤ fieldSquare V f q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The derivative along a field of a function smooth along fibres is smooth along fibres. -/
theorem isSmoothAlongFibres_fieldDeriv {X : E × P → E} (hU : IsOpen U)
    (hX : IsSmoothAlongFibres X U) (hf : IsSmoothAlongFibres f U) :
    IsSmoothAlongFibres (fieldDeriv X f) U :=
  IsSmoothAlongFibres.comp_contDiff (g := fun x : (E →L[ℝ] ℝ) × E ↦ x.1 x.2)
    (isBoundedBilinearMap_apply.contDiff) ((hf.fibreDeriv hU).prodMk hX) hU

/-- The sum of the second derivatives is continuous. -/
theorem continuousOn_secondDeriv (hU : IsOpen U) (hV : ∀ i, IsSmoothAlongFibres (V i) U)
    (hf : IsSmoothAlongFibres f U) : ContinuousOn (secondDeriv V f) U :=
  continuousOn_finsetSum _ fun i _ ↦ (isSmoothAlongFibres_fieldDeriv hU (hV i)
    (isSmoothAlongFibres_fieldDeriv hU (hV i) hf)).continuousOn

/-- The sum of the squares is continuous. -/
theorem continuousOn_fieldSquare (hU : IsOpen U) (hV : ∀ i, IsSmoothAlongFibres (V i) U)
    (hf : IsSmoothAlongFibres f U) : ContinuousOn (fieldSquare V f) U :=
  continuousOn_finsetSum _ fun i _ ↦
    (isSmoothAlongFibres_fieldDeriv hU (hV i) hf).continuousOn.pow 2

omit [TopologicalSpace P] in
/-- The derivative along a field depends on the values of a slice near the point only. -/
theorem fieldDeriv_congr (X : E × P → E) (h : ∀ᶠ e in 𝓝 q.1, f (e, q.2) = g (e, q.2)) :
    ∀ᶠ e in 𝓝 q.1, fieldDeriv X f (e, q.2) = fieldDeriv X g (e, q.2) := by
  filter_upwards [eventually_eventually_nhds.2 h] with e he
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (X (e, q.2))) (EventuallyEq.fderiv_eq he)

omit [TopologicalSpace P] in
/-- So does the sum of the second derivatives. -/
theorem secondDeriv_congr (V : ι → E × P → E) (h : ∀ᶠ e in 𝓝 q.1, f (e, q.2) = g (e, q.2)) :
    secondDeriv V f q = secondDeriv V g q :=
  Finset.sum_congr rfl fun i _ ↦
    congrArg (fun L : E →L[ℝ] ℝ ↦ L (V i q))
      (EventuallyEq.fderiv_eq (fieldDeriv_congr (V i) h))

/-- A sum has the sum of the derivatives. -/
theorem fieldDeriv_add {X : E × P → E} (hf : IsSmoothAlongFibres f U)
    (hg : IsSmoothAlongFibres g U) (hq : q ∈ U) :
    fieldDeriv X (f + g) q = fieldDeriv X f q + fieldDeriv X g q := by
  have h : fibreDeriv (f + g) q = fibreDeriv f q + fibreDeriv g q :=
    ((hf.hasFDerivAt hq).add (hg.hasFDerivAt hq)).fderiv
  simp [fieldDeriv, h]

/-- A sum has the sum of the second derivatives. -/
theorem secondDeriv_add (hU : IsOpen U) (hV : ∀ i, IsSmoothAlongFibres (V i) U)
    (hf : IsSmoothAlongFibres f U) (hg : IsSmoothAlongFibres g U) (hq : q ∈ U) :
    secondDeriv V (f + g) q = secondDeriv V f q + secondDeriv V g q := by
  rw [secondDeriv, secondDeriv, secondDeriv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (fun e ↦ fieldDeriv (V i) (f + g) (e, q.2)) =ᶠ[𝓝 q.1]
      fun e ↦ (fieldDeriv (V i) f + fieldDeriv (V i) g) (e, q.2) :=
    eventually_of_mem ((hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
      fun e he ↦ fieldDeriv_add hf hg he
  rw [← fieldDeriv_add (isSmoothAlongFibres_fieldDeriv hU (hV i) hf)
    (isSmoothAlongFibres_fieldDeriv hU (hV i) hg) hq]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (V i q)) h.fderiv_eq

/-- A multiple by a function of the parameter has the multiple derivative. -/
theorem fieldDeriv_param_mul {X : E × P → E} (c : P → ℝ) (hf : IsSmoothAlongFibres f U)
    (hq : q ∈ U) : fieldDeriv X (fun p ↦ c p.2 * f p) q = c q.2 * fieldDeriv X f q := by
  have h : fibreDeriv (fun p ↦ c p.2 * f p) q = c q.2 • fibreDeriv f q :=
    ((hf.hasFDerivAt hq).const_mul (c q.2)).fderiv
  simp [fieldDeriv, h]

/-- A multiple by a function of the parameter has the multiple second derivative. -/
theorem secondDeriv_param_mul (c : P → ℝ) (hU : IsOpen U)
    (hV : ∀ i, IsSmoothAlongFibres (V i) U) (hf : IsSmoothAlongFibres f U) (hq : q ∈ U) :
    secondDeriv V (fun p ↦ c p.2 * f p) q = c q.2 * secondDeriv V f q := by
  rw [secondDeriv, secondDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (fun e ↦ fieldDeriv (V i) (fun p ↦ c p.2 * f p) (e, q.2)) =ᶠ[𝓝 q.1]
      fun e ↦ c q.2 * fieldDeriv (V i) f (e, q.2) :=
    eventually_of_mem ((hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
      fun e he ↦ fieldDeriv_param_mul c hf he
  rw [← fieldDeriv_param_mul c (isSmoothAlongFibres_fieldDeriv hU (hV i) hf) hq]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (V i q)) h.fderiv_eq

/-- The derivative of a composite along a field. -/
theorem fieldDeriv_comp {X : E × P → E} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hf : IsSmoothAlongFibres f U) (hq : q ∈ U) :
    fieldDeriv X (fun p ↦ ψ (f p)) q = deriv ψ (f q) * fieldDeriv X f q := by
  have h : fibreDeriv (fun p ↦ ψ (f p)) q = deriv ψ (f q) • fibreDeriv f q :=
    (((hψ.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt q.1
      (hf.hasFDerivAt hq)).fderiv
  simp [fieldDeriv, h]

/-- The derivative along a field of a product. -/
theorem fieldDeriv_mul {X : E × P → E} (hf : IsSmoothAlongFibres f U)
    (hg : IsSmoothAlongFibres g U) (hq : q ∈ U) :
    fieldDeriv X (fun p ↦ f p * g p) q = fieldDeriv X f q * g q + f q * fieldDeriv X g q := by
  have h : fibreDeriv (fun p ↦ f p * g p) q = f q • fibreDeriv g q + g q • fibreDeriv f q :=
    ((hf.hasFDerivAt hq).mul (hg.hasFDerivAt hq)).fderiv
  simp [fieldDeriv, h]
  ring

/-- **The chain rule.** -/
theorem secondDeriv_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hU : IsOpen U)
    (hV : ∀ i, IsSmoothAlongFibres (V i) U) (hf : IsSmoothAlongFibres f U) (hq : q ∈ U) :
    secondDeriv V (fun p ↦ ψ (f p)) q =
      deriv ψ (f q) * secondDeriv V f q + deriv (deriv ψ) (f q) * fieldSquare V f q := by
  rw [secondDeriv, secondDeriv, fieldSquare, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hψ' : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.1 hψ).2
  have h : (fun e ↦ fieldDeriv (V i) (fun p ↦ ψ (f p)) (e, q.2)) =ᶠ[𝓝 q.1]
      fun e ↦ (fun p ↦ deriv ψ (f p) * fieldDeriv (V i) f p) (e, q.2) :=
    eventually_of_mem ((hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
      fun e he ↦ fieldDeriv_comp hψ hf he
  have h' : fieldDeriv (V i) (fieldDeriv (V i) fun p ↦ ψ (f p)) q =
      fieldDeriv (V i) (fun p ↦ deriv ψ (f p) * fieldDeriv (V i) f p) q :=
    congrArg (fun L : E →L[ℝ] ℝ ↦ L (V i q)) h.fderiv_eq
  rw [h', fieldDeriv_mul (hf.comp_contDiff hψ' hU) (isSmoothAlongFibres_fieldDeriv hU (hV i) hf) hq,
    fieldDeriv_comp hψ' hf hq]
  ring

section Tangent

variable {S : Set (E × P)}

/-- A field tangent to the members. -/
def IsTangentField (X : E × P → E) (S : Set (E × P)) : Prop :=
  ∀ p ∈ S, X p ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1)

/-- Functions equal on a member near a point have equal derivatives along its tangents there. -/
theorem fibreDeriv_apply_eq (hf : IsSmoothAlongFibres f U) (hg : IsSmoothAlongFibres g U)
    (hq : q ∈ U) (hqS : q ∈ S) (h : ∀ᶠ e in 𝓝 q.1, (e, q.2) ∈ S → f (e, q.2) = g (e, q.2))
    {v : E} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) :
    fibreDeriv f q v = fibreDeriv g q v := by
  let A : Set E := {e | (e, q.2) ∈ S} ∩ {e | (e, q.2) ∈ S → f (e, q.2) = g (e, q.2)}
  have hA : tangentConeAt ℝ A q.1 = tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1 :=
    tangentConeAt_inter_nhds h
  have hd : HasFDerivWithinAt (fun e ↦ f (e, q.2) - g (e, q.2))
      (fibreDeriv f q - fibreDeriv g q) A q.1 :=
    ((hf.hasFDerivAt hq).sub (hg.hasFDerivAt hq)).hasFDerivWithinAt
  have h0 : HasFDerivWithinAt (fun e ↦ f (e, q.2) - g (e, q.2)) (0 : E →L[ℝ] ℝ) A q.1 :=
    (hasFDerivWithinAt_const (0 : ℝ) q.1 A).congr
      (fun e he ↦ sub_eq_zero.2 (he.2 he.1)) (sub_eq_zero.2 (h.self_of_nhds hqS))
  have hker : Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) ≤
      LinearMap.ker (fibreDeriv f q - fibreDeriv g q).toLinearMap :=
    Submodule.span_le.2 fun w hw ↦ by
      have := hd.unique_on h0 (hA.symm ▸ hw)
      simpa using this
  simpa [sub_eq_zero] using hker hv

/-- **Dependence on the member alone.** Functions equal on a member near a point have the same
second derivatives along tangent fields there. -/
theorem secondDeriv_eq_of_eventuallyEq (hU : IsOpen U) (hV : ∀ i, IsSmoothAlongFibres (V i) U)
    (hT : ∀ i, IsTangentField (V i) S) (hf : IsSmoothAlongFibres f U)
    (hg : IsSmoothAlongFibres g U) (hq : q ∈ U) (hqS : q ∈ S)
    (h : ∀ᶠ e in 𝓝 q.1, (e, q.2) ∈ S → f (e, q.2) = g (e, q.2)) :
    secondDeriv V f q = secondDeriv V g q := by
  refine Finset.sum_congr rfl fun i _ ↦ fibreDeriv_apply_eq
    (isSmoothAlongFibres_fieldDeriv hU (hV i) hf) (isSmoothAlongFibres_fieldDeriv hU (hV i) hg)
    hq hqS ?_ (hT i q hqS)
  filter_upwards [eventually_eventually_nhds.2 h,
    (hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq] with e he heU heS
  exact fibreDeriv_apply_eq (q := (e, q.2)) hf hg heU heS he (hT i _ heS)

omit [TopologicalSpace P] in
/-- For fields spanning the tangents the squares vanish exactly where the derivative vanishes on
the tangents. -/
theorem fieldSquare_eq_zero_iff (hqS : q ∈ S) (hT : ∀ i, IsTangentField (V i) S)
    (hspan : Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) ≤
      Submodule.span ℝ (range fun i ↦ V i q)) :
    fieldSquare V f q = 0 ↔
      ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1), fibreDeriv f q v = 0 := by
  rw [fieldSquare, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h v hv ↦ ?_, fun h i _ ↦ by simp [fieldDeriv, h _ (hT i q hqS)]⟩
  exact (Submodule.span_le (p := LinearMap.ker (fibreDeriv f q).toLinearMap)).2
    (range_subset_iff.2 fun i ↦ by simpa [fieldDeriv] using h i (Finset.mem_univ i)) (hspan hv)

end Tangent

end CobordismProgram.Maxima
