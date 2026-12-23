/-
Tests of Hermitian line bundles with unitary connection.
-/
import Canon.Geometry.Manifold.HermitianLineConnection
import Canon.Lemmas.Analysis.AbsPow
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.HermitianLineConnection.TorusBundle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests of Hermitian line bundles with connection

* On the line the form `c dt` has the parallel section `exp (-i c t)`, and the constant section is
  not parallel for `c ≠ 0`; the frames `1` and `exp (i t)` have the forms `0` and `dt`.
* On the plane the form `2π x dy` has curvature `2πi` times the area form, and not zero; a
  connection has at most one curvature form.
* Transition functions are unimodular, the zero section is parallel, and parallel sections have
  constant norm; they are closed under sums and multiples and fixed by one value, so transport is
  one linear isometry between the lines at the ends, and it is the identity on a constant curve.
* Parallel sections stay parallel under reparametrisation of the curve, reversal included.
* The four-torus carries a bundle whose curvature has value one on a coordinate torus.
* Frames with equal forms differ by a constant.
* Frames are read on their open sets alone.
* Frames with constant transition function have equal forms, and `t ^ n |t| dt` is no connection
  form.
-/

namespace Manifold.HermitianLineConnectionSanity

noncomputable section

open Set
open scoped Manifold ContDiff

section General

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (B : HermitianLineConnection I M)

/-- Transition functions have modulus one. -/
theorem norm_transition (i j : B.Index) {x : M} (hi : x ∈ B.domain i) (hj : x ∈ B.domain j) :
    ‖inner ℂ (B.frame i x) (B.frame j x)‖ = 1 := by
  have h0 : B.frame i x ≠ 0 := fun h => by simpa [h] using B.norm_frame i x hi
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (B.frame i x) h0).1 (B.finrank_line x)
    (B.frame j x)
  have hc1 : ‖c‖ = 1 := by
    simpa [← hc, norm_smul, B.norm_frame i x hi] using B.norm_frame j x hj
  rw [← hc, inner_smul_right, norm_mul, inner_self_eq_norm_sq_to_K, B.norm_frame i x hi]
  simp [hc1]

/-- The connection is unitary: along a continuous curve a parallel section has constant norm. -/
theorem norm_eq_of_isParallel {γ : ℝ → M} (hγ : Continuous γ) {u : ∀ t, B.Line (γ t)}
    (hu : B.IsParallel γ u) (s t : ℝ) : ‖u s‖ = ‖u t‖ := by
  have hn : ∀ i x, x ∈ B.domain i → ∀ v : B.Line x, ‖inner ℂ (B.frame i x) v‖ = ‖v‖ := by
    intro i x hx v
    have h0 : B.frame i x ≠ 0 := fun h => by simpa [h] using B.norm_frame i x hx
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (B.frame i x) h0).1 (B.finrank_line x) v
    simp [inner_smul_right, norm_smul, B.norm_frame i x hx]
  have hd : ∀ r : ℝ, HasDerivAt (fun r => ‖u r‖ ^ 2) 0 r := by
    intro r
    obtain ⟨i, hi⟩ := B.exists_mem_domain (γ r)
    refine ((hu r i hi).norm_sq.congr_deriv ?_).congr_of_eventuallyEq ?_
    · generalize inner ℂ (B.frame i (γ r)) (u r) = c
      rw [Complex.inner]
      simp
      ring
    · filter_upwards [hγ.continuousAt.preimage_mem_nhds
        ((B.isOpen_domain i).mem_nhds hi)] with q hq
      rw [hn i (γ q) hq]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t)

/-- The zero section is parallel. -/
theorem isParallel_zero (γ : ℝ → M) : B.IsParallel γ fun _ => 0 := fun t i _ => by
  simpa using hasDerivAt_const t (0 : ℂ)

/-- Sums of parallel sections are parallel. -/
theorem isParallel_add {γ : ℝ → M} {u u' : ∀ t, B.Line (γ t)} (hu : B.IsParallel γ u)
    (hu' : B.IsParallel γ u') : B.IsParallel γ fun t => u t + u' t := fun t i hi => by
  simpa only [inner_add_right, mul_add, Pi.add_def] using (hu t i hi).add (hu' t i hi)

/-- Complex multiples of parallel sections are parallel. -/
theorem isParallel_smul {γ : ℝ → M} {u : ∀ t, B.Line (γ t)} (hu : B.IsParallel γ u) (c : ℂ) :
    B.IsParallel γ fun t => c • u t := fun t i hi => by
  simpa only [inner_smul_right, mul_left_comm c] using (hu t i hi).const_mul c

/-- A parallel section is fixed by its value at one time. -/
theorem eq_of_isParallel {γ : ℝ → M} (hγ : Continuous γ) {u u' : ∀ t, B.Line (γ t)}
    (hu : B.IsParallel γ u) (hu' : B.IsParallel γ u') {a : ℝ} (h : u a = u' a) : u = u' := by
  have hd := isParallel_add B hu (isParallel_smul B hu' (-1 : ℂ))
  funext t
  have ht := norm_eq_of_isParallel B hγ hd t a
  simpa [h, ← sub_eq_add_neg, sub_eq_zero] using ht

/-- Transport along a curve with a parallel section that is not zero is one linear isometry from
the line over `γ a` onto the line over `γ b`, which carries every parallel section at `a` to its
value at `b`, and it is the only linear map with this property. -/
theorem exists_transport {γ : ℝ → M} (hγ : Continuous γ) {u : ∀ t, B.Line (γ t)}
    (hu : B.IsParallel γ u) {a : ℝ} (ha : u a ≠ 0) (b : ℝ) :
    ∃ T : B.Line (γ a) →ₗ[ℂ] B.Line (γ b), (∀ v, ‖T v‖ = ‖v‖) ∧ Function.Bijective T ∧
      (∀ u', B.IsParallel γ u' → T (u' a) = u' b) ∧
      ∀ T' : B.Line (γ a) →ₗ[ℂ] B.Line (γ b),
        (∀ u', B.IsParallel γ u' → T' (u' a) = u' b) → T' = T := by
  have hb : u b ≠ 0 := fun h => ha (norm_eq_zero.1 (by
    rw [norm_eq_of_isParallel B hγ hu a b, h, norm_zero]))
  have hspan := (finrank_eq_one_iff_of_nonzero' (u a) ha).1 (B.finrank_line _)
  let φ : ℂ →ₗ[ℂ] B.Line (γ a) := LinearMap.toSpanSingleton ℂ _ (u a)
  have hinj : Function.Injective φ := smul_left_injective ℂ ha
  let e := LinearEquiv.ofBijective φ ⟨hinj, hspan⟩
  refine ⟨(LinearMap.toSpanSingleton ℂ _ (u b)).comp e.symm.toLinearMap, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨c, rfl⟩ := e.surjective v
    show ‖e.symm (e c) • u b‖ = ‖c • u a‖
    rw [LinearEquiv.symm_apply_apply, norm_smul, norm_smul, norm_eq_of_isParallel B hγ hu b a]
  · exact Function.Bijective.comp (f := e.symm)
      ⟨smul_left_injective ℂ hb, (finrank_eq_one_iff_of_nonzero' (u b) hb).1 (B.finrank_line _)⟩
      e.symm.bijective
  · intro u' hu'
    obtain ⟨c, hc⟩ := e.surjective (u' a)
    have := eq_of_isParallel B hγ (isParallel_smul B hu c) hu' (a := a) hc
    simp only [LinearMap.comp_apply, ← hc, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.toSpanSingleton_apply]
    exact congrFun this b
  · intro T' hT'
    refine LinearMap.ext fun v => ?_
    obtain ⟨c, rfl⟩ := e.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.toSpanSingleton_apply]
    exact hT' _ (isParallel_smul B hu c)

/-- Transport along a constant curve is the identity. -/
theorem eq_of_isParallel_const {x : M} {u : ℝ → B.Line x} (hu : B.IsParallel (fun _ => x) u)
    (s t : ℝ) : u s = u t := by
  obtain ⟨i, hi⟩ := B.exists_mem_domain x
  have h0 : ∀ r, HasDerivAt (fun q => inner ℂ (B.frame i x) (u q)) 0 r := fun r => by
    refine (hu r i hi).congr_deriv ?_
    rw [mfderiv_const]
    erw [_root_.zero_apply]
    have hz : B.form i x ![(0 : TangentSpace I x)] = 0 :=
      (B.form i x).map_coord_zero 0 rfl
    erw [hz]
    simp
  have hc := is_const_of_deriv_eq_zero (fun r => (h0 r).differentiableAt)
    (fun r => (h0 r).deriv) s t
  have h1 : B.frame i x ≠ 0 := fun h => by simpa [h] using B.norm_frame i x hi
  have hu' := (finrank_eq_one_iff_of_nonzero' (B.frame i x) h1).1 (B.finrank_line x)
  obtain ⟨c, hcs⟩ := hu' (u s)
  obtain ⟨d, hdt⟩ := hu' (u t)
  rw [← hcs, ← hdt, inner_smul_right, inner_smul_right] at hc
  rw [← hcs, ← hdt, mul_right_cancel₀ (inner_self_ne_zero.2 h1) hc]

/-- Every vector is a parallel section along a constant curve. -/
theorem isParallel_const (x : M) (v : B.Line x) : B.IsParallel (fun _ => x) fun _ => v :=
  fun t i _ => by
    refine (hasDerivAt_const t _).congr_deriv ?_
    rw [mfderiv_const]
    erw [_root_.zero_apply]
    have hz : B.form i x ![(0 : TangentSpace I x)] = 0 :=
      (B.form i x).map_coord_zero 0 rfl
    erw [hz]
    simp

/-- Parallel sections stay parallel when the curve is reparametrised, backwards included. -/
theorem isParallel_comp {γ : ℝ → M} (hγ : MDifferentiable 𝓘(ℝ, ℝ) I γ) {u : ∀ t, B.Line (γ t)}
    (hu : B.IsParallel γ u) {r : ℝ → ℝ} (hr : Differentiable ℝ r) :
    B.IsParallel (fun t => γ (r t)) fun t => u (r t) := fun t i hi => by
  refine ((hu (r t) i hi).scomp t (hr t).hasDerivAt).congr_deriv ?_
  have hv : mfderiv 𝓘(ℝ, ℝ) I (fun s => γ (r s)) t (1 : ℝ) =
      deriv r t • mfderiv 𝓘(ℝ, ℝ) I γ (r t) (1 : ℝ) := by
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r t (1 : ℝ) = (deriv r t • (1 : ℝ) : ℝ) := by
      rw [mfderiv_eq_fderiv]
      simp only [smul_eq_mul, mul_one]
      rfl
    refine (mfderiv_comp_apply (g := γ) (f := r) t (hγ _) (hr t).mdifferentiableAt (1 : ℝ)).trans ?_
    erw [hd, map_smul]
  rw [hv]
  have hlin : B.form i (γ (r t)) ![deriv r t • mfderiv 𝓘(ℝ, ℝ) I γ (r t) (1 : ℝ)] =
      deriv r t * B.form i (γ (r t)) ![mfderiv 𝓘(ℝ, ℝ) I γ (r t) (1 : ℝ)] := by
    have h := (B.form i (γ (r t))).toContinuousMultilinearMap.map_smul_univ (fun _ => deriv r t)
      ![mfderiv 𝓘(ℝ, ℝ) I γ (r t) (1 : ℝ)]
    rw [show ![deriv r t • mfderiv 𝓘(ℝ, ℝ) I γ (r t) (1 : ℝ)] = fun j : Fin 1 =>
      deriv r t • ![mfderiv 𝓘(ℝ, ℝ) I γ (r t) (1 : ℝ)] j from funext fun j => by fin_cases j; rfl]
    simpa using h
  rw [hlin, Complex.real_smul]
  push_cast
  ring

end General

/-- The bundle `ℝ^n × ℂ` with the frame `1` and a connection form. -/
abbrev product {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (θ : (x : V) → TangentSpace 𝓘(ℝ, V) x [⋀^Fin 1]→L[ℝ] ℝ) (hθ : IsSmoothForm 𝓘(ℝ, V) θ) :
    HermitianLineConnection 𝓘(ℝ, V) V where
  Line _ := ℂ
  finrank_line _ := Module.finrank_self ℂ
  Index := Unit
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  exists_mem_domain x := ⟨(), mem_univ x⟩
  frame _ _ := 1
  norm_frame _ _ _ := norm_one
  contMDiffOn_transition _ _ := contMDiffOn_const
  form _ := θ
  contDiffOn_form _ x₀ := (hθ x₀).mono inter_subset_left
  mfderiv_transition _ _ x _ v := by
    rw [mfderiv_const]
    simp
    rfl

/-- The form `c dt` on the line. -/
abbrev lineForm (c : ℝ) : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (c • ContinuousLinearMap.id ℝ ℝ)

/-- The form `c dt` is smooth. -/
theorem isSmoothForm_lineForm (c : ℝ) : IsSmoothForm 𝓘(ℝ, ℝ) (lineForm c) :=
  (isSmoothForm_self_iff _).2 contDiff_const

/-- The value of `c dt`. -/
theorem lineForm_apply (c x v : ℝ) : lineForm c x ![v] = c * v := rfl

/-- The derivative of the identity curve. -/
theorem mfderiv_curve (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) t (1 : ℝ) = (1 : ℝ) := by
  rw [show (fun s : ℝ => s) = id from rfl, mfderiv_id]
  rfl

/-- For `c dt` the parallel section with value one at `0` is `exp (-i c t)`. -/
theorem isParallel_exp (c : ℝ) :
    (product (lineForm c) (isSmoothForm_lineForm c)).IsParallel (fun t : ℝ => t)
      fun t => Complex.exp (-Complex.I * c * t) := by
  intro t i _
  have h : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * c * s))
      (-Complex.I * c * Complex.exp (-Complex.I * c * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => -Complex.I * c * (s : ℂ)) (-Complex.I * c) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (c : ℂ))
    simpa [mul_comm] using h1.cexp
  erw [mfderiv_curve, lineForm_apply]
  simpa using h

/-- For `(π / 2) dt` parallel transport over the unit interval multiplies by `-i`, not `i`. -/
theorem exp_quarter : Complex.exp (-Complex.I * (Real.pi / 2 : ℝ) * (1 : ℝ)) = -Complex.I := by
  rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- For `c ≠ 0` the constant section is not parallel. -/
theorem not_isParallel_one {c : ℝ} (hc : c ≠ 0) :
    ¬ (product (lineForm c) (isSmoothForm_lineForm c)).IsParallel (fun t : ℝ => t)
      (fun _ => (1 : ℂ)) := fun h => by
  have h0 := h 0 () (mem_univ _)
  erw [mfderiv_curve, lineForm_apply] at h0
  have h1 : HasDerivAt (fun _ : ℝ => (1 : ℂ)) (-Complex.I * c) 0 := by simpa using h0
  have := h1.unique (hasDerivAt_const (0 : ℝ) _)
  simp [hc] at this

/-- Frames with the constant transition function `1` over the line do not have the forms `0` and
`dt`. -/
theorem not_exists_constant_transition :
    ¬ ∃ B : HermitianLineConnection 𝓘(ℝ, ℝ) ℝ, ∃ i j : B.Index,
      B.domain i = univ ∧ B.domain j = univ ∧
        (∀ t, inner ℂ (B.frame i t) (B.frame j t) = (1 : ℂ)) ∧
        B.form i = lineForm 0 ∧ B.form j = lineForm 1 := by
  rintro ⟨B, i, j, hi, hj, hc, hfi, hfj⟩
  have h := B.mfderiv_transition i j 0 (by simp [hi, hj]) (1 : ℝ)
  rw [funext hc, mfderiv_const, hc, hfi, hfj] at h
  erw [lineForm_apply, lineForm_apply] at h
  norm_num at h
  exact Complex.I_ne_zero h.symm

/-- Two frames over the whole line with the same form differ by a constant. -/
theorem transition_eq_of_form_eq (B : HermitianLineConnection 𝓘(ℝ, ℝ) ℝ) (i j : B.Index)
    (hi : B.domain i = univ) (hj : B.domain j = univ) (hf : B.form i = B.form j) (s t : ℝ) :
    inner ℂ (B.frame i s) (B.frame j s) = inner ℂ (B.frame i t) (B.frame j t) := by
  have hsmooth := B.contMDiffOn_transition i j
  rw [hi, hj, inter_self, contMDiffOn_univ, contMDiff_iff_contDiff] at hsmooth
  refine is_const_of_deriv_eq_zero (hsmooth.differentiable (by simp)) (fun x => ?_) s t
  have h := B.mfderiv_transition i j x (by simp [hi, hj]) (1 : ℝ)
  erw [mfderiv_eq_fderiv, hf, sub_self] at h
  rw [← fderiv_apply_one_eq_deriv]
  exact h.trans (by simp; rfl)

/-- The forms `t ^ n |t| dt`, which have only `n` continuous derivatives, are no connection
forms. -/
theorem not_exists_form_pow_mul_abs (n : ℕ) :
    ¬ ∃ B : HermitianLineConnection 𝓘(ℝ, ℝ) ℝ, ∃ i : B.Index,
      B.domain i = univ ∧ B.form i = fun t => lineForm (t ^ n * |t|) t := by
  rintro ⟨B, i, hi, hf⟩
  have h : IsSmoothForm 𝓘(ℝ, ℝ) (B.form i) := fun x₀ => by
    simpa [hi] using B.contDiffOn_form i x₀
  rw [hf] at h
  refine Real.not_contDiffAt_pow_mul_abs_pow n 0 ((((ContinuousAlternatingMap.apply ℝ ℝ ℝ
    ![(1 : ℝ)]).contDiff.comp ((isSmoothForm_self_iff _).1 h)).contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
  change t ^ n * |t| ^ 1 = t ^ n * |t| * 1
  rw [pow_one, mul_one]

/-- The frames `1` and `exp (i t)` of the product bundle over the line have the forms `0` and
`dt`. -/
theorem exists_two_frames : ∃ B : HermitianLineConnection 𝓘(ℝ, ℝ) ℝ, ∃ i j : B.Index,
    B.domain i = univ ∧ B.domain j = univ ∧
      inner ℂ (B.frame i 0) (B.frame j 0) = (1 : ℂ) ∧
      inner ℂ (B.frame i (Real.pi / 2)) (B.frame j (Real.pi / 2)) = Complex.I ∧
      B.form i = lineForm 0 ∧ B.form j = lineForm 1 := by
  have hd : ∀ r s : ℝ, ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => Complex.exp (((s - r : ℝ) : ℂ) * t * Complex.I))
        (Complex.I * ((s - r : ℝ) : ℂ) * Complex.exp (((s - r : ℝ) : ℂ) * x * Complex.I)) x := by
    intro r s x
    have h1 : HasDerivAt (fun t : ℝ => ((s - r : ℝ) : ℂ) * t * Complex.I)
        (((s - r : ℝ) : ℂ) * Complex.I) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
        ((s - r : ℝ) : ℂ)).mul_const Complex.I
    convert h1.cexp using 1
    ring
  let val : Fin 2 → ℝ := fun i => (i : ℕ)
  have hi : ∀ (i j : Fin 2) (t : ℝ),
      inner ℂ (Complex.exp ((val i : ℂ) * t * Complex.I))
        (Complex.exp ((val j : ℂ) * t * Complex.I)) =
      Complex.exp (((val j - val i : ℝ) : ℂ) * t * Complex.I) := by
    intro i j t
    rw [RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp
    ring
  refine ⟨{
    Line := fun _ => ℂ
    finrank_line := fun _ => Module.finrank_self ℂ
    Index := Fin 2
    domain := fun _ => univ
    isOpen_domain := fun _ => isOpen_univ
    exists_mem_domain := fun x => ⟨0, mem_univ x⟩
    frame := fun i t => Complex.exp ((val i : ℂ) * t * Complex.I)
    norm_frame := fun i t _ => by simp [Complex.norm_exp]
    contMDiffOn_transition := fun i j => ?_
    form := fun i => lineForm (val i)
    contDiffOn_form := fun i x₀ => ((isSmoothForm_lineForm _) x₀).mono inter_subset_left
    mfderiv_transition := fun i j x _ v => ?_ }, (0 : Fin 2), (1 : Fin 2), rfl, rfl, ?_, ?_,
    by simp [val], by simp [val]⟩
  · simp only [hi]
    exact (contMDiff_iff_contDiff.2
      (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp)).contMDiffOn
  · simp only [hi]
    erw [mfderiv_eq_fderiv, lineForm_apply, lineForm_apply]
    simp only [hi]
    erw [(hd (val i) (val j) x).hasFDerivAt.fderiv]
    show (@id ℝ v) • (Complex.I * ((val j - val i : ℝ) : ℂ) * _) =
      Complex.I * ((val j * @id ℝ v - val i * @id ℝ v : ℝ) : ℂ) * _
    generalize (@id ℝ v) = r
    rw [Complex.real_smul]
    push_cast
    ring
  · rw [hi]
    simp
  · rw [hi]
    simp only [val]
    norm_num [Complex.exp_pi_div_two_mul_I]

/-- A frame is read on its open set alone: over the line a constant section is parallel although it
has a frame over the unit interval that jumps to zero at the ends. -/
theorem exists_isParallel_frame_eq_zero :
    ∃ (B : HermitianLineConnection 𝓘(ℝ, ℝ) ℝ) (i : B.Index) (u : ∀ t, B.Line t),
      B.domain i = Ioo 0 1 ∧ B.frame i 2 = 0 ∧ (∀ t, u t ≠ 0) ∧ B.IsParallel (fun t => t) u := by
  let F : Bool → ℝ → ℂ := fun i t => if i ∧ t ∉ Ioo (0 : ℝ) 1 then 0 else 1
  let U : Bool → Set ℝ := fun i => if i then Ioo 0 1 else univ
  have hU : ∀ i, IsOpen (U i) := fun i => by cases i <;> simp [U, isOpen_Ioo]
  have hF : ∀ i, ∀ t ∈ U i, F i t = 1 := fun i t ht => by
    cases i <;> simp_all [F, U]
  have hFi : ∀ i j, ∀ t ∈ U i ∩ U j, inner ℂ (F i t) (F j t) = (1 : ℂ) := fun i j t ht => by
    rw [hF i t ht.1, hF j t ht.2]
    simp
  refine ⟨{
    Line := fun _ => ℂ
    finrank_line := fun _ => Module.finrank_self ℂ
    Index := Bool
    domain := U
    isOpen_domain := hU
    exists_mem_domain := fun t => ⟨false, by simp [U]⟩
    frame := F
    norm_frame := fun i t ht => by rw [hF i t ht, norm_one]
    contMDiffOn_transition := fun i j => contMDiffOn_const.congr (hFi i j)
    form := fun _ => lineForm 0
    contDiffOn_form := fun i x₀ => ((isSmoothForm_lineForm _) x₀).mono inter_subset_left
    mfderiv_transition := fun i j t ht v => ?_ }, true, fun _ => (1 : ℂ), by simp [U],
    by norm_num [F], fun _ => one_ne_zero, fun t i ht => ?_⟩
  · have h : (fun t => inner ℂ (F i t) (F j t)) =ᶠ[nhds t] fun _ => (1 : ℂ) :=
      Filter.eventuallyEq_of_mem (((hU i).inter (hU j)).mem_nhds ht) (hFi i j)
    rw [h.mfderiv_eq, mfderiv_const]
    simp
    rfl
  · have h : (fun s => inner ℂ (F i s) (1 : ℂ)) =ᶠ[nhds t] fun _ => (1 : ℂ) :=
      Filter.eventuallyEq_of_mem ((hU i).mem_nhds ht) fun s hs => by
        rw [hF i s hs]
        simp
    refine ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq h).congr_deriv ?_
    erw [lineForm_apply, zero_mul]
    simp

/-- The form `2π x dy` on the plane. -/
abbrev planeForm : (x : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    ((2 * Real.pi * x.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The form `2π x dy` is smooth. -/
theorem isSmoothForm_planeForm : IsSmoothForm 𝓘(ℝ, ℝ × ℝ) planeForm := by
  refine (isSmoothForm_self_iff _).2 ?_
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp
    ((contDiff_const.mul contDiff_fst).smul contDiff_const)

/-- The curvature of `2π x dy` times `i/2π` is a form of value minus one on the unit square. -/
theorem hasCurvature_planeForm :
    ∃ w, (product planeForm isSmoothForm_planeForm).HasCurvature w ∧
      w (0, 0) ![((1, 0) : ℝ × ℝ), (0, 1)] = -1 := by
  refine ⟨fun x => -((2 * Real.pi)⁻¹ • extDeriv 𝓘(ℝ, ℝ × ℝ) planeForm x),
    fun _ x _ => by
      rw [smul_neg, neg_neg, smul_inv_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)], ?_⟩
  have h := extDeriv_apply_of_forall_apply_eq_add (η := planeForm) (L := 0)
    (T := ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun x v => by
      show 2 * Real.pi * x.1 * v.2 = _
      simp) (0, 0) (1, 0) (0, 1)
  show -((2 * Real.pi)⁻¹ * extDeriv 𝓘(ℝ, ℝ × ℝ) planeForm (0, 0) ![((1, 0) : ℝ × ℝ), (0, 1)]) = -1
  rw [h]
  simp
  field_simp

/-- The curvature is one form: the domains cover. -/
theorem hasCurvature_unique {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {B : HermitianLineConnection I M}
    {w w' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (h : B.HasCurvature w)
    (h' : B.HasCurvature w') : w = w' := funext fun x => by
  obtain ⟨i, hi⟩ := B.exists_mem_domain x
  exact smul_right_injective _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (neg_injective ((h i x hi).symm.trans (h' i x hi)))

/-- The plane with this connection is not flat. -/
theorem not_hasCurvature_zero : ¬ (product planeForm isSmoothForm_planeForm).HasCurvature 0 := by
  intro h0
  obtain ⟨w, hw, hw1⟩ := hasCurvature_planeForm
  have h : (2 * Real.pi) • w (0, 0) =
      (2 * Real.pi) • (0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0, 0) : ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) :=
    neg_injective ((hw () _ (mem_univ _)).symm.trans (h0 () _ (mem_univ _)))
  have := congrArg (fun f => f ![((1, 0) : ℝ × ℝ), (0, 1)]) h
  simp [hw1, Real.pi_ne_zero] at this

/-- Over the four-torus there is a bundle with connection whose curvature times `i/2π` has value
one on the first two coordinate vectors, so that it is not flat. -/
theorem exists_torus_curvature :
    ∃ B : HermitianLineConnection (𝓡 4) (FlatTorus 4), ¬ B.HasCurvature 0 ∧
      ∃ w, B.HasCurvature w ∧ ∀ q,
        w q ![FlatTorus.coordBasis q 0, FlatTorus.coordBasis q 1] = 1 := by
  have hw := FlatTorus.hasCurvature_lineBundle 1 0
  have h1 : ∀ q, FlatTorus.lineCurvature ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) q
      ![FlatTorus.coordBasis q 0, FlatTorus.coordBasis q 1] = 1 := fun q => by
    rw [FlatTorus.lineCurvature_coordBasis]
    simp [FlatTorus.coordValue]
  refine ⟨_, fun h0 => ?_, _, hw, h1⟩
  have := h1 (FlatTorus.proj 0)
  rw [hasCurvature_unique hw h0] at this
  simp at this

end

end Manifold.HermitianLineConnectionSanity
