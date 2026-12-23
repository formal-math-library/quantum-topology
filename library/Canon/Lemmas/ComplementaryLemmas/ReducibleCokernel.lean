/-
At a reducible connection the adjoint of the covariant derivative misses a direction.
-/
import Canon.Lemmas.ComplementaryLemmas.AdjointStar
import Canon.Lemmas.Gauge.ChernSimons.MulForm
import Canon.Lemmas.Gauge.MatrixBundle.ChernWeilTransgression
import Canon.Lemmas.Gauge.MatrixBundle.CovariantComplex
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner

/-!
# Reducible connections and the codifferential

A section `ξ` of the adjoint bundle pairs with a form `b` with values in it to a real form
`tr (ξ b)`.  If `ξ` is parallel for a connection `A` then the derivative of `tr (ξ b)` is
`tr (ξ d_A b)`.  Therefore `ξ` is not in the image of the adjoint of `d_A` unless it is zero.

## Main results

* `ComplementaryLemmas.Donaldson.extDeriv_pairing`: the derivative of the pairing.
* `ComplementaryLemmas.Donaldson.eq_zero_of_codiff_eq`: a parallel section in the image of the adjoint of
  `d_A` is zero.
-/

open Gauge Module Set Filter
open scoped Manifold ContDiff Topology Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComplementaryLemmas.Donaldson

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {P : MatrixBundle I M G}
  {k : ℕ} (τ : 𝔸 →L[ℝ] ℝ)

/-- The pairing of a section of the adjoint bundle with a form with values in it. -/
def pairing (ξ : P.ι → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸)
    (b : P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) (x : M) :
    TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
  (mulForm τ (ξ (P.exists_mem x).choose x ![])).compContinuousAlternatingMap
    (b (P.exists_mem x).choose x)

variable {τ} {ξ : P.ι → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸}
  {b : P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸}

/-- The pairing in a trivialisation. -/
theorem pairing_eq (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (hξ : ξ ∈ P.adjointForms 0)
    (hb : b ∈ P.adjointForms k) {i : P.ι} {x : M} (hx : x ∈ P.baseSet i) :
    pairing τ ξ b x = (mulForm τ (ξ i x ![])).compContinuousAlternatingMap (b i x) := by
  ext v
  have hj := (P.exists_mem x).choose_spec
  set j := (P.exists_mem x).choose
  show τ (ξ j x ![] * b j x v) = τ (ξ i x ![] * b i x v)
  have h1 : P.transition j i x * P.transition i j x = 1 := by
    rw [P.transition_mul j i j x ⟨⟨hj, hx⟩, hj⟩, P.transition_self j x hj]
  rw [hξ.2.2.2 j i x ⟨hj, hx⟩ ![], hb.2.2.2 j i x ⟨hj, hx⟩ v]
  have h2 : P.transition i j x * ξ j x ![] * P.transition j i x *
      (P.transition i j x * b j x v * P.transition j i x) =
        P.transition i j x * (ξ j x ![] * b j x v * P.transition j i x) := by
    calc _ = P.transition i j x * ξ j x ![] * (P.transition j i x * P.transition i j x) *
          b j x v * P.transition j i x := by noncomm_ring
      _ = _ := by rw [h1]; noncomm_ring
  rw [h2, hτ (P.transition i j x), mul_assoc, h1, mul_one]

/-- A section of the adjoint bundle is a smooth function in a trivialisation. -/
theorem contMDiffAt_section (hξ : ξ ∈ P.adjointForms 0) {i : P.ι} {x : M} (hx : x ∈ P.baseSet i) :
    ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (fun y => ξ i y ![]) x := by
  have h1 : ContDiffOn ℝ ∞ (fun z => ξ i ((extChartAt I x).symm z) ![]) (P.chartDomain i x) := by
    refine (((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E 𝔸 (Fin 0)).symm.contDiff
      (n := ∞)).comp_contDiffOn (hξ.1 i x)).congr fun z _ => ?_
    exact congrArg (ξ i ((extChartAt I x).symm z)) (Subsingleton.elim _ _)
  have h2 : ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (fun y => ξ i y ![])
      ((extChartAt I x).source ∩ P.baseSet i) := by
    refine ((contMDiffOn_iff_contDiffOn.2 h1).comp ((contMDiffOn_extChartAt (n := ∞)).mono
      fun y hy => by simpa using hy.1) fun y hy => ⟨(extChartAt I x).map_source hy.1, ?_⟩).congr
        fun y hy => ?_
    · rw [mem_preimage, (extChartAt I x).left_inv hy.1]
      exact hy.2
    · rw [Function.comp_apply, (extChartAt I x).left_inv hy.1]
  exact h2.contMDiffAt
    (inter_mem (extChartAt_source_mem_nhds x) ((P.isOpen_baseSet i).mem_nhds hx))

/-- The pairing near a point, in a trivialisation. -/
theorem pairing_eventuallyEq (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (hξ : ξ ∈ P.adjointForms 0)
    (hb : b ∈ P.adjointForms k) {i : P.ι} {x : M} (hx : x ∈ P.baseSet i) :
    ∀ᶠ y in 𝓝 x, pairing τ ξ b y =
      (mulForm τ (ξ i y ![])).compContinuousAlternatingMap (b i y) := by
  filter_upwards [(P.isOpen_baseSet i).mem_nhds hx] with y hy
  exact pairing_eq hτ hξ hb hy

/-- The pairing is smooth. -/
theorem isSmoothForm_pairing (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (hξ : ξ ∈ P.adjointForms 0)
    (hb : b ∈ P.adjointForms k) : Manifold.IsSmoothForm I (pairing τ ξ b) := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  obtain ⟨i, hi⟩ := P.exists_mem x
  have h1 := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := I) x
    (mem_extChartAt_target x) (η := pairing τ ξ b)
    (η' := fun y => (mulForm τ (ξ i y ![])).compContinuousAlternatingMap (b i y)) (by
      rw [extChartAt_to_inv]
      exact pairing_eventuallyEq hτ hξ hb hi)
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ h1 (h1.self_of_nhdsWithin (mem_range_self _))
  rw [Manifold.formInChart_clm_comp]
  have h2 : ContDiffWithinAt ℝ ∞ (fun z => ξ i ((extChartAt I x).symm z) ![]) (range I)
      (extChartAt I x x) := (contMDiffAt_iff.1 (contMDiffAt_section hξ hi)).2
  have h3 := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E 𝔸 ℝ
    (Fin k)).contDiff.comp_contDiffWithinAt ((mulForm τ).contDiff.comp_contDiffWithinAt h2)
  exact h3.clm_apply (MatrixBundle.contDiffOn_chartDomain_iff.1 (hb.1 i) x hi)

/-- **The derivative of the pairing** with a parallel section. -/
theorem extDeriv_pairing (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) {A : P.Connection}
    (hξ : ξ ∈ P.adjointForms 0) (h : A.covariantExtDeriv ξ = 0) (hb : b ∈ P.adjointForms k)
    [FiniteDimensional ℝ 𝔸] :
    Manifold.extDeriv I (pairing τ ξ b) = pairing τ ξ (A.covariantExtDeriv b) := by
  funext x
  obtain ⟨i, hi⟩ := P.exists_mem x
  have hs := contMDiffAt_section hξ hi
  have hb' := MatrixBundle.contDiffOn_chartDomain_iff.1 (hb.1 i) x hi
  rw [Manifold.extDeriv_congr_of_eventuallyEq (pairing_eventuallyEq hτ hξ hb hi),
    pairing_eq hτ hξ (A.covariantExtDeriv_mem_adjointForms hb) hi]
  ext v
  refine (Manifold.extDeriv_bilinear_comp_apply (mulForm τ) (hs.mdifferentiableAt (by simp))
    (hb'.differentiableWithinAt (by simp)) v).trans ?_
  have hd : ∀ w : TangentSpace I x, NormedSpace.fromTangentSpace (ξ i x ![])
      (mfderiv I 𝓘(ℝ, 𝔸) (fun y => ξ i y ![]) x w) =
        ξ i x ![] * A.form i x ![w] - A.form i x ![w] * ξ i x ![] := fun w => by
    have h1 := congrArg (fun η : TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 => η ![w])
      ((A.covariantExtDeriv_apply ξ hi).symm.trans (congrFun (congrFun h i) x))
    have h2 := Manifold.extDeriv_constOfIsEmpty_apply (fun y => ξ i y ![]) x
      (hs.mdifferentiableAt (by simp)) w
    rw [← Manifold.eq_constOfIsEmpty (ξ i)] at h2
    have h3 : Manifold.extDeriv I (ξ i) x ![w] +
        Manifold.wedgeOne I (commutator 𝔸) (A.form i) (ξ i) x ![w] = 0 := h1
    rw [Manifold.wedgeOne_apply_zero, commutator_apply_apply] at h3
    have h4 := h2.symm.trans (eq_neg_of_add_eq_zero_left h3)
    exact h4.trans (neg_sub _ _)
  have hc : A.covariantExtDeriv b i x v = Manifold.extDeriv I (b i) x v +
      ∑ l : Fin (k + 1), (-1 : ℤ) ^ (l : ℕ) • (A.form i x ![v l] * b i x (Fin.removeNth l v) -
        b i x (Fin.removeNth l v) * A.form i x ![v l]) := by
    rw [A.covariantExtDeriv_apply b hi]
    exact congrArg (Manifold.extDeriv I (b i) x v + ·)
      (Manifold.wedgeOne_apply (commutator 𝔸) (A.form i) (b i) x v)
  show _ = τ (ξ i x ![] * A.covariantExtDeriv b i x v)
  rw [hc, mul_add, map_add, add_comm, Finset.mul_sum, map_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun l _ => ?_)
  rw [hd, mulForm_apply, mul_smul_comm, map_zsmul, sub_mul, mul_sub, map_sub, map_sub, mul_assoc,
    mul_assoc (A.form i x ![v l]), hτ (A.form i x ![v l]), mul_assoc]

end General

section Main

open MatrixBundle
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open scoped ComplexOrder in
/-- The trace form on the Lie algebra of `SU(N)` is definite. -/
theorem eq_zero_of_traceRe_mul_self {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin N) ℂ)))
    (h : traceRe N (X * X) = 0) : X = 0 := by
  have h1 : X.conjTranspose = -X := by
    refine Submodule.span_induction (p := fun Y _ => Y.conjTranspose = -Y)
      (fun Y hY => ((mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY).1) (by simp)
      (fun Y Z _ _ hY hZ => by rw [Matrix.conjTranspose_add, hY, hZ, neg_add])
      (fun c Y _ hY => by rw [Matrix.conjTranspose_smul, hY, star_trivial, smul_neg]) hX
  refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext ?_ ?_)
  · rw [h1, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    exact neg_eq_zero.2 h
  · have h2 := Matrix.trace_conjTranspose (X.conjTranspose * X)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    exact Complex.conj_eq_iff_im.1 h2.symm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}
  {P : MatrixBundle (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} {A : P.Connection}

omit [T2Space M] [CompactSpace M] in
/-- The star of the pairing. -/
theorem hodgeStar_pairing
    {ξ : P.ι → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] Matrix (Fin N) (Fin N) ℂ} {k : ℕ}
    (b : P.ι → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (l : ℕ)
    (x : M) : Manifold.hodgeStar g o l (pairing (traceRe N) ξ b) x =
      pairing (traceRe N) ξ (fun j => Manifold.hodgeStar g o l (b j)) x :=
  (hodgeStar_congr_point g o l (ζ := fun y => (mulForm (traceRe N)
    (ξ (P.exists_mem x).choose x ![])).compContinuousAlternatingMap
      (b (P.exists_mem x).choose y)) rfl).trans (Manifold.hodgeStar_comp_apply _ _ l x)

/-- **A parallel section in the image of the adjoint of `d_A` is zero.** -/
theorem eq_zero_of_codiff_eq
    {ξ : P.ι → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hξ : ξ ∈ P.adjointForms 0) (h : A.covariantExtDeriv ξ = 0)
    {a : P.ι → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (ha : a ∈ P.adjointForms 1)
    (hs : (fun i => -Manifold.hodgeStar g o 0
      (A.covariantExtDeriv (fun j => Manifold.hodgeStar g o 3 (a j)) i)) = ξ) : ξ = 0 := by
  have hτ : ∀ X Y, traceRe N (X * Y) = traceRe N (Y * X) := traceRe_mul_comm
  have hd : Manifold.extDeriv (𝓡 4) (pairing (traceRe N) ξ ξ) = 0 := by
    rw [extDeriv_pairing hτ hξ h hξ, h]
    exact funext fun x => ContinuousAlternatingMap.ext fun v => by simp [pairing]
  have hc : Manifold.codiff g o 0 (pairing (traceRe N) ξ a) = pairing (traceRe N) ξ ξ := by
    have h1 : Manifold.hodgeStar g o 3 (pairing (traceRe N) ξ a) =
        pairing (traceRe N) ξ fun j => Manifold.hodgeStar g o 3 (a j) :=
      funext fun x => hodgeStar_pairing a 3 x
    show (-1 : ℝ) ^ (4 * 0 + 1) • Manifold.hodgeStar g o 0 (Manifold.extDeriv (𝓡 4)
      (Manifold.hodgeStar g o 3 (pairing (traceRe N) ξ a))) = _
    have h2 : ∀ j, Manifold.hodgeStar g o 0
        (A.covariantExtDeriv (fun j => Manifold.hodgeStar g o 3 (a j)) j) = -ξ j := fun j => by
      rw [← congrFun hs j, neg_neg]
    rw [h1, extDeriv_pairing hτ hξ h (hodgeStar_mem_adjointForms g o ha 3)]
    funext x
    rw [Pi.smul_apply, hodgeStar_pairing]
    simp only [h2]
    ext v
    simp [pairing, mulForm_apply]
  have h0 : pairing (traceRe N) ξ ξ = 0 := by
    refine Manifold.eq_zero_of_formInner_self (g := g) (o := o) (isSmoothForm_pairing hτ hξ hξ) ?_
    have h1 := Manifold.formInner_extDeriv_left (g := g) (o := o) (isSmoothForm_pairing hτ hξ hξ)
      (isSmoothForm_pairing hτ hξ ha)
    rw [hd, hc, Manifold.formInner_zero_left] at h1
    exact h1.symm
  funext i x
  by_cases hx : x ∈ P.baseSet i
  · have h1 := congrArg (fun η : TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ => η ![])
      ((pairing_eq hτ hξ hξ hx).symm.trans (congrFun h0 x))
    have h2 : ξ i x ![] = 0 := eq_zero_of_traceRe_mul_self (hξ.2.1 i x ![]) h1
    ext1 v
    rw [Subsingleton.elim v ![], h2]
    rfl
  · exact hξ.2.2.1 i x hx

end Main

end ComplementaryLemmas.Donaldson

end
