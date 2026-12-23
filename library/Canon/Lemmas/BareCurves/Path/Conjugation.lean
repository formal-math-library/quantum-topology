/-
Almost complex structures along a path are conjugate.
-/
import Canon.Lemmas.BareCurves.Path.ComplexConjugation
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Equation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LinearSolution

/-!
# Conjugate almost complex structures

The almost complex structures on a smooth path are conjugate, by fields of endomorphisms that solve
a linear differential equation along the path.  An antilinear field tells which vectors are fixed.

## Main result

* `BareCurves.exists_conjugation`: the fields of endomorphisms.
-/

open Bundle Manifold Set
open scoped ContDiff

noncomputable section

namespace BareCurves

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The solution `H` of `H' = - H β` conjugates the endomorphisms `k t` to the first, if
`k' + k β = β k`. -/
private theorem conj_of_solution [FiniteDimensional ℝ E] {k k' β H : ℝ → E →L[ℝ] E}
    (hk : ∀ t, HasDerivAt k (k' t) t) (hβ : ∀ t, k' t + k t * β t = β t * k t)
    (hβc : Continuous β) (h0 : H 0 = 1) (hH : ∀ t, HasDerivAt H (-(H t * β t)) t) (t : ℝ) :
    Function.Surjective (H t) ∧ H t * k t = k 0 * H t ∧ ∀ v, (∀ s, β s v = 0) → H t v = v := by
  obtain ⟨G, hG0, hG⟩ := LinearEquationLine.exists_solution hβc
  have hconst {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
      (hf : ∀ t, HasDerivAt f 0 t) : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) t 0
  have hHG : H t * G t = 1 := by
    refine (hconst (f := fun t => H t * G t) fun t => ((hH t).mul (hG t)).congr_deriv ?_).trans ?_
    · rw [neg_mul, mul_assoc, neg_add_cancel]
    · simp only [h0, hG0, mul_one]
  have hGH : G t * H t = 1 := ContinuousLinearMap.coe_injective
    ((mul_eq_one_comm (M := Module.End ℝ E)).1 (congrArg ContinuousLinearMap.toLinearMap hHG))
  refine ⟨fun v => ⟨G t v, DFunLike.congr_fun hHG v⟩, ?_, fun v hv => ?_⟩
  · have h3 : H t * k t * G t = k 0 := by
      refine (hconst (f := fun t => H t * k t * G t) fun t =>
        (((hH t).mul (hk t)).mul (hG t)).congr_deriv ?_).trans ?_
      · calc (-(H t * β t) * k t + H t * k' t) * G t + H t * k t * (β t * G t)
            = H t * (k' t + k t * β t - β t * k t) * G t := by noncomm_ring
          _ = 0 := by rw [hβ, sub_self, mul_zero, zero_mul]
      · simp only [h0, hG0, mul_one, one_mul]
    rw [← h3, mul_assoc _ (G t), hGH, mul_one]
  · have h5 : H t v = H 0 v := hconst (f := fun s => H s v) fun s =>
      ((hH s).clm_apply (hasDerivAt_const s v)).congr_deriv (by simp [hv])
    rw [h5, h0]
    rfl

/-- The equation for complex structures `k t` and an antilinear map. -/
private theorem add_mul_eq_mul {k k' c : E →L[ℝ] E} (h1 : k * k = -1) (h2 : k' * k = -(k * k'))
    (hc : c * k = -(k * c)) : k' + k * ((1 / 2 : ℝ) • (k * k' * (1 - c))) =
      (1 / 2 : ℝ) • (k * k' * (1 - c)) * k := by
  have h3 : k * (k * k' * (1 - c)) = -(k' * (1 - c)) := by
    rw [← mul_assoc, ← mul_assoc, h1, neg_one_mul, neg_mul]
  have h4 : k * k' * (1 - c) * k = k' * (1 + c) := by
    have h5 : (1 - c) * k = k * (1 + c) := by
      rw [sub_mul, hc, sub_neg_eq_add, one_mul, mul_add, mul_one]
    rw [mul_assoc, h5, ← mul_assoc, mul_assoc k, h2, mul_neg, ← mul_assoc, h1, neg_one_mul, neg_neg]
  rw [mul_smul_comm, smul_mul_assoc, h3, h4, mul_sub, mul_add, mul_one]
  module

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The time derivative of a smooth family of functions on an open set is smooth. -/
private theorem contMDiffOn_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × X → W} {U : Set X} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, W) ∞ F (univ ×ˢ U)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, W) ∞
      (fun q => deriv (fun s => F (s, q.2)) q.1) (univ ×ˢ U) := by
  intro q hq
  have h1 := ContMDiffAt.mfderiv (m := ∞) (fun (q : ℝ × X) (s : ℝ) => F (s, q.2)) Prod.fst
    (x₀ := q) (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, W)) (J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (n := ∞)
    (((hF.contMDiffAt ((isOpen_univ.prod hU).mem_nhds hq)).comp_of_eq
      (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst)) rfl)) contMDiffAt_fst le_rfl
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ →L[ℝ] W) ∞
      (fun q : ℝ × X => fderiv ℝ (fun s => F (s, q.2)) q.1) q := by
    simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using! h1
  refine ((h2.clm_apply (contMDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => ?_)).contMDiffWithinAt
  exact fderiv_apply_one_eq_deriv.symm

end Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Almost complex structures along a path are conjugate**, by endomorphisms that fix the vectors
fixed by given antilinear maps. -/
theorem exists_conjugation {K C : ℝ → EndoField E X} (h2 : ∀ t x v, K t x (K t x v) = -v)
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : ℝ × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (K q.1 q.2))
    (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : ℝ × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (C q.1 q.2)) (hCK : ∀ t x v, C t x (K t x v) = -K t x (C t x v)) :
    ∃ T : ℝ → EndoField E X,
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        fun q : ℝ × X => TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (T q.1 q.2)) ∧ (∀ x v, T 0 x v = v) ∧
      ∀ t x, Function.Surjective (T t x) ∧ (∀ v, T t x (K t x v) = K 0 x (T t x v)) ∧
        ∀ v, (∀ s, C s x v = v) → T t x v = v := by
  let k (x : X) (t : ℝ) : E →L[ℝ] E := K t x
  let c (x : X) (t : ℝ) : E →L[ℝ] E := C t x
  have key {A : ℝ → EndoField E X} (hA : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun q : ℝ × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) (x : X) : ContDiff ℝ ∞ fun t => (show E →L[ℝ] E from A t x) := by
    obtain ⟨φ, -, hφ⟩ := exists_endoField_coordinates (E := E) x
    have hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' _
    have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E →L[ℝ] E) ∞
        fun t => (φ x).conjContinuousAlgEquiv (A t x) :=
      ((hφ A _ subset_rfl).1 hA.contMDiffOn).comp_contMDiff (contMDiff_id.prodMk contMDiff_const)
        fun t => ⟨trivial, hx⟩
    have h4 := (φ x).conjContinuousAlgEquiv.symm.toContinuousLinearEquiv.contDiff.comp h3.contDiff
    exact (funext fun t => (φ x).conjContinuousAlgEquiv.symm_apply_apply (A t x) :) ▸ h4
  have hk (x : X) : ContDiff ℝ ∞ (k x) := key hK x
  have hc (x : X) : ContDiff ℝ ∞ (c x) := key hC x
  let β (x : X) (t : ℝ) : E →L[ℝ] E := (1 / 2 : ℝ) • (k x t * deriv (k x) t * (1 - c x t))
  have hβ (x : X) : Continuous (β x) :=
    Continuous.const_smul (g := fun t => k x t * deriv (k x) t * (1 - c x t))
      (((hk x).continuous.mul ((hk x).continuous_deriv (by simp))).mul
        (continuous_const.sub (hc x).continuous)) (1 / 2 : ℝ)
  choose H G h0 hH hG using fun x => FurtherTheory.Faithful.exists_adjoint_solution (hβ x)
  refine ⟨fun t x => H x t, ?_, fun x => DFunLike.congr_fun (h0 x), fun t x => ?_⟩
  · rintro ⟨t₀, x₀⟩
    obtain ⟨φ, -, hφ⟩ := exists_endoField_coordinates (E := E) x₀
    set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    refine ((hφ (fun t x => H x t) _ subset_rfl).2 ?_).contMDiffAt
      ((isOpen_univ.prod e.open_baseSet).mem_nhds
        ⟨trivial, FiberBundle.mem_baseSet_trivializationAt' x₀⟩)
    have h3 := (hφ K _ subset_rfl).1 hK.contMDiffOn
    have h4 := contMDiffOn_deriv e.open_baseSet h3
    have h5 := (hφ C _ subset_rfl).1 hC.contMDiffOn
    have h6 (x : X) (t : ℝ) : deriv (fun s => (φ x).conjContinuousAlgEquiv (K s x)) t =
        (φ x).conjContinuousAlgEquiv (deriv (k x) t) :=
      ((φ x).conjContinuousAlgEquiv.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
        ((hk x).differentiable (by simp) t).hasDerivAt).deriv
    let op := MulOpposite.opContinuousLinearEquiv ℝ (M := E →L[ℝ] E)
    have h7 := FurtherProofs.InstantonKnot.contMDiffOn_linearSolution (𝔸 := (E →L[ℝ] E)ᵐᵒᵖ)
      (I := 𝓘(ℝ, E)) e.open_baseSet
      (c := fun q => op (-(φ q.2).conjContinuousAlgEquiv (β q.2 q.1)))
      (u := fun q => op ((φ q.2).conjContinuousAlgEquiv (H q.2 q.1))) ?_
      (fun y _ => ?_) fun t y _ => ?_
    · exact op.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn h7
    · refine op.toContinuousLinearMap.contMDiff.comp_contMDiffOn ?_
      refine ((contMDiffOn_const (I' := 𝓘(ℝ, ℝ)) (c := -(1 / 2 : ℝ))).smul
        ((h3.clm_comp h4).clm_comp ((contMDiffOn_const (c := 1)).sub h5))).congr fun q hq => ?_
      simp only [h6, β, map_smul, map_mul, map_sub, map_one]
      exact (neg_smul _ _).symm
    · exact congrArg op ((congrArg (φ y).conjContinuousAlgEquiv (h0 y)).trans (map_one _))
    · refine (((φ y).conjContinuousAlgEquiv.toContinuousLinearEquiv.trans
        op).hasFDerivAt.comp_hasDerivAt t (hH y t)).congr_deriv ?_
      refine congrArg op ((congrArg (φ y).conjContinuousAlgEquiv (mul_neg _ _).symm).trans
        (map_mul (φ y).conjContinuousAlgEquiv _ _)) |>.trans ?_
      rw [map_neg]
      rfl
  · have h3 (t : ℝ) : k x t * k x t = -1 := ContinuousLinearMap.ext (h2 t x)
    have h4 (t : ℝ) : HasDerivAt (k x) (deriv (k x) t) t :=
      ((hk x).differentiable (by simp) t).hasDerivAt
    have h5 (t : ℝ) : deriv (k x) t * k x t = -(k x t * deriv (k x) t) :=
      eq_neg_of_add_eq_zero_left <| ((h4 t).mul (h4 t)).unique
        ((hasDerivAt_const t (-1 : E →L[ℝ] E)).congr_of_eventuallyEq (.of_forall h3))
    obtain ⟨h6, h7, h8⟩ := conj_of_solution h4 (fun t => add_mul_eq_mul (h3 t) (h5 t)
      (ContinuousLinearMap.ext (hCK t x))) (hβ x) (h0 x) (hH x) t
    refine ⟨h6, DFunLike.congr_fun h7, fun v hv => h8 v fun s => ?_⟩
    have h9 : (1 - c x s) v = 0 := sub_eq_zero.2 (hv s).symm
    exact (congrArg (fun w => (1 / 2 : ℝ) • k x s (deriv (k x) s w)) h9).trans
      (by rw [map_zero, map_zero, smul_zero])

end BareCurves
