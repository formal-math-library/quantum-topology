/-
The restriction of a connection along a map over which the bundle is trivial.
-/
import Canon.Gauge.MatrixBundle
import Canon.Lemmas.Gauge.Holonomy.FromPrimitives
import Canon.Lemmas.Gauge.MatrixBundle.SpecialUnitaryCurve
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The restriction of a connection along a map

Let `P` be an `SU(2)`-bundle over `M`, given by transition functions, and `f : N → M` a smooth map.
A trivialisation of the pull-back of `P` is given by smooth functions `τ i` with values in `SU(2)`
on the preimages of the members of the cover.  The forms `τ⁻¹ f^*A τ + τ⁻¹ dτ` for the local forms
`A` of a connection on `P` are one connection form on `N`.

## Main results

* `ComplementaryLemmas.SurfaceRestriction.localForm_eq`: two local forms agree on the overlap.
* `ComplementaryLemmas.SurfaceRestriction.contDiffWithinAt_localForm`: the local forms are smooth.
* `ComplementaryLemmas.SurfaceRestriction.exists_connection`: they give a connection on `N`.
-/

open Set Filter Gauge Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ComplementaryLemmas.SurfaceRestriction

/-- The complex two-by-two matrices. -/
abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

variable (I I') in
/-- The form `τ⁻¹ f^*A τ + τ⁻¹ dτ` of a form `A` and a function `τ` with values in `SU(2)`. -/
def localForm (f : N → M) (τ : N → Mat2)
    (A : (x : M) → TangentSpace I' x [⋀^Fin 1]→L[ℝ] Mat2) (p : N) :
    TangentSpace I p [⋀^Fin 1]→L[ℝ] Mat2 :=
  (ContinuousLinearMap.mul ℝ _ (star (τ p)) ∘L
      (ContinuousLinearMap.mul ℝ _).flip (τ p)).compContinuousAlternatingMap
    (Manifold.pullback I I' f A p) +
  ContinuousAlternatingMap.ofSubsingleton ℝ _ Mat2 (0 : Fin 1)
    ((ContinuousLinearMap.mul ℝ Mat2 (star (τ p))).comp (mfderiv I 𝓘(ℝ, Mat2) τ p))

omit [IsManifold I ∞ N] [IsManifold I' ∞ M] in
/-- The value of the form on a tangent vector. -/
theorem localForm_apply (f : N → M) (τ : N → Mat2)
    (A : (x : M) → TangentSpace I' x [⋀^Fin 1]→L[ℝ] Mat2) (p : N)
    (v : Fin 1 → TangentSpace I p) :
    localForm I I' f τ A p v =
      star (τ p) * (A (f p) (fun i => mfderiv I I' f p (v i)) * τ p) +
        star (τ p) * NormedSpace.fromTangentSpace (τ p) (mfderiv I 𝓘(ℝ, Mat2) τ p (v 0)) :=
  rfl

/-- The identity of the space of matrices, as a one-form. -/
def identityForm (x : Mat2) : TangentSpace 𝓘(ℝ, Mat2) x [⋀^Fin 1]→L[ℝ] Mat2 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Mat2 Mat2 (0 : Fin 1) (ContinuousLinearMap.id ℝ Mat2)

omit [IsManifold I ∞ N] [IsManifold I' ∞ M] in
/-- The form in terms of pull-backs. -/
theorem localForm_eq_add (f : N → M) (τ : N → Mat2)
    (A : (x : M) → TangentSpace I' x [⋀^Fin 1]→L[ℝ] Mat2) (p : N) :
    localForm I I' f τ A p =
      (ContinuousLinearMap.mul ℝ _ (star (τ p)) ∘L
          (ContinuousLinearMap.mul ℝ _).flip (τ p)).compContinuousAlternatingMap
        (Manifold.pullback I I' f A p) +
      (ContinuousLinearMap.mul ℝ Mat2 (star (τ p))).compContinuousAlternatingMap
        (Manifold.pullback I 𝓘(ℝ, Mat2) τ identityForm p) :=
  rfl

/-- **The local form is smooth** where the function and the form are. -/
theorem contDiffWithinAt_localForm {f : N → M} (hf : ContMDiff I I' ∞ f) {τ : N → Mat2} {p : N}
    (hτ : ∀ᶠ q in 𝓝 p, ContMDiffAt I 𝓘(ℝ, Mat2) ∞ τ q)
    {A : (x : M) → TangentSpace I' x [⋀^Fin 1]→L[ℝ] Mat2}
    (hA : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I' (f p) A) (range I')
      (extChartAt I' (f p) (f p))) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I p (localForm I I' f τ A)) (range I)
      (extChartAt I p p) := by
  have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := I) (I' := I')
    (Eventually.of_forall fun q => hf q) hA
  have h2 : ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB I p (Manifold.pullback I 𝓘(ℝ, Mat2) τ identityForm)) (range I)
      (extChartAt I p p) :=
    Manifold.contDiffWithinAt_formInChart_pullback hτ
      (((Manifold.isSmoothForm_self_iff (E := Mat2) (k := 1) (V := Mat2) identityForm).2
        contDiff_const).contDiffWithinAt (τ p))
  have ht : ContDiffWithinAt ℝ ∞ (fun z => τ ((extChartAt I p).symm z)) (range I)
      (extChartAt I p p) := by
    have := (contMDiffAt_iff.1 hτ.self_of_nhds).2
    exact this
  have hs : ContDiffWithinAt ℝ ∞ (fun z => star (τ ((extChartAt I p).symm z))) (range I)
      (extChartAt I p p) :=
    ((starL' ℝ : Mat2 ≃L[ℝ] Mat2).contDiff.contDiffAt).comp_contDiffWithinAt _ ht
  have hm : ContDiffWithinAt ℝ ∞ (fun z => ContinuousLinearMap.mul ℝ Mat2
      (star (τ ((extChartAt I p).symm z)))) (range I) (extChartAt I p p) :=
    (ContinuousLinearMap.mul ℝ Mat2).contDiff.contDiffAt.comp_contDiffWithinAt _ hs
  have hm' : ContDiffWithinAt ℝ ∞ (fun z => (ContinuousLinearMap.mul ℝ Mat2).flip
      (τ ((extChartAt I p).symm z))) (range I) (extChartAt I p p) :=
    (ContinuousLinearMap.mul ℝ Mat2).flip.contDiff.contDiffAt.comp_contDiffWithinAt _ ht
  exact (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E Mat2 Mat2
      (Fin 1)).contDiff.contDiffAt.comp_contDiffWithinAt _ (hm.clm_comp hm')).clm_apply h1).add
    (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E Mat2 Mat2
      (Fin 1)).contDiff.contDiffAt.comp_contDiffWithinAt _ hm).clm_apply h2)

variable {P : MatrixBundle.{w} I' M (specialUnitaryGroup (Fin 2) ℂ)} {f : N → M}
  {τ : P.ι → N → Mat2}

omit [IsManifold I ∞ N] in
/-- **Two local forms agree on the overlap.** -/
theorem localForm_eq (hf : ContMDiff I I' ∞ f)
    (hτ : ∀ i, ContMDiffOn I 𝓘(ℝ, Mat2) ∞ (τ i) (f ⁻¹' P.baseSet i))
    (hc : ∀ i j, ∀ p ∈ f ⁻¹' (P.baseSet i ∩ P.baseSet j),
      τ i p = P.transition i j (f p) * τ j p)
    (A : P.Connection) {i j : P.ι} {p : N} (hi : f p ∈ P.baseSet i) (hj : f p ∈ P.baseSet j) :
    localForm I I' f (τ j) (A.form j) p = localForm I I' f (τ i) (A.form i) p := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [localForm_apply, localForm_apply]
  have e : (fun k => mfderiv I I' f p (w k)) = ![mfderiv I I' f p (w 0)] :=
    funext fun k => by fin_cases k; rfl
  rw [e]
  set v := w 0
  have hU (k : P.ι) : IsOpen (f ⁻¹' P.baseSet k) := (P.isOpen_baseSet k).preimage hf.continuous
  have hτi : MDifferentiableAt I 𝓘(ℝ, Mat2) (τ i) p :=
    ((hτ i).contMDiffAt ((hU i).mem_nhds hi)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I' 𝓘(ℝ, Mat2) (P.transition j i) (f p) :=
    ((P.contMDiffOn_transition j i).contMDiffAt (((P.isOpen_baseSet j).inter
      (P.isOpen_baseSet i)).mem_nhds ⟨hj, hi⟩)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt I I' f p := hf.mdifferentiableAt (by simp)
  have h2 : τ j =ᶠ[𝓝 p] (P.transition j i ∘ f) * τ i :=
    Filter.eventually_of_mem (((hU j).inter (hU i)).mem_nhds ⟨hj, hi⟩) fun q hq => hc j i q hq
  have d1 := ((hg.comp p hf').hasMFDerivAt.mul' hτi.hasMFDerivAt).mfderiv
  have d2 : mfderiv I 𝓘(ℝ, Mat2) (P.transition j i ∘ f) p v =
      mfderiv I' 𝓘(ℝ, Mat2) (P.transition j i) (f p) (mfderiv I I' f p v) :=
    congrArg (fun L => L v) (mfderiv_comp p hg hf')
  have h3 : NormedSpace.fromTangentSpace (τ j p) (mfderiv I 𝓘(ℝ, Mat2) (τ j) p v) =
      P.transition j i (f p) * NormedSpace.fromTangentSpace (τ i p)
          (mfderiv I 𝓘(ℝ, Mat2) (τ i) p v) +
        NormedSpace.fromTangentSpace (P.transition j i (f p))
          (mfderiv I' 𝓘(ℝ, Mat2) (P.transition j i) (f p) (mfderiv I I' f p v)) * τ i p := by
    refine (congrArg (fun L : TangentSpace I p →L[ℝ] Mat2 => L v)
      (h2.mfderiv_eq (I := I) (I' := 𝓘(ℝ, Mat2)))).trans ?_
    refine (congrArg (fun L : TangentSpace I p →L[ℝ] Mat2 => L v) d1).trans ?_
    rw [← d2]
    rfl
  have h4 : τ j p = P.transition j i (f p) * τ i p := hc j i p ⟨hj, hi⟩
  have h5 := A.compatible j i (f p) ⟨hj, hi⟩ (mfderiv I I' f p v)
  have h7 : P.transition i j (f p) * P.transition j i (f p) = 1 :=
    (P.transition_mul i j i (f p) ⟨⟨hi, hj⟩, hi⟩).trans (P.transition_self i (f p) hi)
  have h6 : star (P.transition j i (f p)) = P.transition i j (f p) := by
    have h8 := (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1
      (P.transition_mem j i (f p) ⟨hj, hi⟩)).1)
    calc star (P.transition j i (f p)) =
        P.transition i j (f p) * P.transition j i (f p) * star (P.transition j i (f p)) := by
          rw [h7, one_mul]
      _ = P.transition i j (f p) := by rw [mul_assoc, h8, mul_one]
  rw [h3, h4, h5, star_mul, h6]
  simp only [mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (P.transition i j (f p)) (P.transition j i (f p)), h7, one_mul]
  abel

omit [IsManifold I ∞ N] in
/-- The values of a local form lie in the Lie algebra. -/
theorem localForm_mem_lieAlgebra (hf : Continuous f)
    (hτ : ∀ i, ContMDiffOn I 𝓘(ℝ, Mat2) ∞ (τ i) (f ⁻¹' P.baseSet i))
    (hm : ∀ i, ∀ p ∈ f ⁻¹' P.baseSet i, τ i p ∈ specialUnitaryGroup (Fin 2) ℂ)
    (A : P.Connection) {i : P.ι} {p : N} (hi : f p ∈ P.baseSet i)
    (v : Fin 1 → TangentSpace I p) :
    localForm I I' f (τ i) (A.form i) p v ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  classical
  rw [localForm_apply]
  refine add_mem_lieAlgebra ?_ ?_
  · rw [← mul_assoc]
    exact conj_mem_lieAlgebra (hm i p hi) (A.mem_lieAlgebra i _ hi _)
  · have hU : IsOpen (f ⁻¹' P.baseSet i) := (P.isOpen_baseSet i).preimage hf
    let h : N → specialUnitaryGroup (Fin 2) ℂ := fun q =>
      if hq : q ∈ f ⁻¹' P.baseSet i then ⟨τ i q, hm i q hq⟩ else 1
    have he : ∀ q ∈ f ⁻¹' P.baseSet i, (fun y => (h y : Mat2)) =ᶠ[𝓝 q] τ i := fun q hq =>
      Filter.eventually_of_mem (hU.mem_nhds hq) fun y hy => by
        simp only [h, dif_pos hy]
    have h1 := star_mul_mfderiv_mem_lieAlgebra (I := I) (h := h) (U := f ⁻¹' P.baseSet i)
      (fun q hq => ((hτ i).contMDiffAt (hU.mem_nhds hq)).congr_of_eventuallyEq (he q hq)) hi (v 0)
    have h2 : (h p : Mat2) = τ i p := (he p hi).eq_of_nhds
    have h3 : NormedSpace.fromTangentSpace (h p : Mat2)
        (mfderiv I 𝓘(ℝ, Mat2) (fun y => (h y : Mat2)) p (v 0)) =
        NormedSpace.fromTangentSpace (τ i p) (mfderiv I 𝓘(ℝ, Mat2) (τ i) p (v 0)) :=
      congrArg (fun L : TangentSpace I p →L[ℝ] Mat2 => L (v 0))
        ((he p hi).mfderiv_eq (I := I) (I' := 𝓘(ℝ, Mat2)))
    rwa [h3, h2] at h1

/-- **The restriction of a connection**: the local forms `τ⁻¹ f^*A τ + τ⁻¹ dτ` are one connection
on the trivial bundle over `N`. -/
theorem exists_connection (hf : ContMDiff I I' ∞ f)
    (hτ : ∀ i, ContMDiffOn I 𝓘(ℝ, Mat2) ∞ (τ i) (f ⁻¹' P.baseSet i))
    (hm : ∀ i, ∀ p ∈ f ⁻¹' P.baseSet i, τ i p ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hc : ∀ i j, ∀ p ∈ f ⁻¹' (P.baseSet i ∩ P.baseSet j),
      τ i p = P.transition i j (f p) * τ j p)
    (A : P.Connection) : ∃ a : Connection I N (specialUnitaryGroup (Fin 2) ℂ),
      ∀ i p, f p ∈ P.baseSet i → a.toFun p = localForm I I' f (τ i) (A.form i) p := by
  choose i hi using fun p => P.exists_mem (f p)
  have h0 : ∀ j p, f p ∈ P.baseSet j →
      localForm I I' f (τ (i p)) (A.form (i p)) p = localForm I I' f (τ j) (A.form j) p :=
    fun j p hj => localForm_eq hf hτ hc A hj (hi p)
  refine ⟨⟨fun p => localForm I I' f (τ (i p)) (A.form (i p)) p,
    Manifold.isSmoothForm_of_forall_contDiffWithinAt fun p => ?_,
    fun p v => localForm_mem_lieAlgebra hf.continuous hτ hm A (hi p) v⟩, h0⟩
  have hU : IsOpen (f ⁻¹' P.baseSet (i p)) := (P.isOpen_baseSet _).preimage hf.continuous
  have hτ' : ∀ᶠ q in 𝓝 p, ContMDiffAt I 𝓘(ℝ, Mat2) ∞ (τ (i p)) q :=
    Filter.eventually_of_mem (hU.mem_nhds (hi p)) fun q hq => (hτ _).contMDiffAt (hU.mem_nhds hq)
  have hA : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I' (f p) (A.form (i p))) (range I')
      (extChartAt I' (f p) (f p)) := by
    refine (A.smoothOn (i p) (f p) _ ⟨mem_extChartAt_target _, ?_⟩).mono_of_mem_nhdsWithin ?_
    · rw [mem_preimage, extChartAt_to_inv]
      exact hi p
    · refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin _) (mem_nhdsWithin_of_mem_nhds ?_)
      refine (continuousAt_extChartAt_symm (I := I') (f p)).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact (P.isOpen_baseSet _).mem_nhds (hi p)
  refine (contDiffWithinAt_localForm hf hτ' hA).congr_of_eventuallyEq ?_ ?_
  · have hs : Tendsto (extChartAt I p).symm (𝓝[range I] (extChartAt I p p)) (𝓝 p) := by
      have := (continuousAt_extChartAt_symm (I := I) p).tendsto
      rw [extChartAt_to_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hs.eventually (hU.mem_nhds (hi p))] with z hz
    simp only [Manifold.formInChartB]
    rw [h0 (i p) _ hz]
  · simp only [Manifold.formInChartB]
    rw [h0 (i p) _ (by rw [extChartAt_to_inv]; exact hi p)]

end ComplementaryLemmas.SurfaceRestriction
