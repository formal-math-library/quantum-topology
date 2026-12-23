import Canon.Geometry.Conifold.CotangentSphere
import Canon.Geometry.Manifold.CotangentBundle
import Canon.Knot.ConormalTorus
import Canon.Knot.Sphere
import Canon.KnotContact.Conormal
import Canon.Lemmas.Geometry.Conifold.LiouvilleSkeleton
import Canon.Lemmas.Geometry.Conifold.NormalFrame
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for the cotangent bundle of the three-sphere
-/

namespace ConifoldTransition.CotangentSphereTest

noncomputable section

open scoped RealInnerProductSpace Manifold
open Real

/-- The great circle `(cos t, sin t, 0, 0)`. -/
def great (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  cos t • EuclideanSpace.single 0 1 + sin t • EuclideanSpace.single 1 1

theorem great_apply (t : ℝ) (k : Fin 4) : great t k = ![cos t, sin t, 0, 0] k := by
  fin_cases k <;> simp [great]

theorem norm_great (t : ℝ) : ‖great t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sqrt_eq_one]
  simp [Fin.sum_univ_four, great_apply, cos_sq_add_sin_sq]

theorem deriv_great (t : ℝ) :
    deriv great t = -sin t • EuclideanSpace.single 0 1 + cos t • EuclideanSpace.single 1 1 :=
  (((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)).deriv

theorem inner_deriv_great (t : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    ⟪p, deriv great t⟫ = -sin t * p 0 + cos t * p 1 := by
  rw [deriv_great]
  simp [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]

theorem inner_great (t : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    ⟪great t, p⟫ = cos t * p 0 + sin t * p 1 := by
  simp [great, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]

/-- The point `(1, 0, 0, 0)` with any covector in the last three coordinates is in `T^*S³`. -/
theorem single_mem_cotangentSphere (a b c : ℝ) :
    (EuclideanSpace.single 0 1, !₂[0, a, b, c]) ∈ cotangentSphere := by
  constructor
  · simp
  · simp [EuclideanSpace.inner_single_left]

/-- A covector must be orthogonal to its base point. -/
theorem parallel_not_mem_cotangentSphere (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1) :
    (q, q) ∉ cotangentSphere := by
  intro h
  have h2 : ⟪q, q⟫ = 0 := h.2
  rw [real_inner_self_eq_norm_sq, hq] at h2
  norm_num at h2

/-- A base point must be a unit vector. -/
theorem norm_eq_one_of_mem_cotangentSphere :
    ((2 : ℝ) • EuclideanSpace.single 0 1, 0) ∉ cotangentSphere := by
  intro h
  have h1 : ‖(2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := h.1
  simp [norm_smul] at h1

/-- Velocities of curves in `T^*S³` are tangent vectors. -/
theorem velocity_mem_tangent (c : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hc : ∀ᶠ t in nhds 0, c t ∈ cotangentSphere) (hv : HasDerivAt c v 0) :
    v ∈ cotangentSphereTangent (c 0) := by
  have h₁ : HasDerivAt (fun t => (c t).1) v.1 0 := hv.fst
  have h₂ : HasDerivAt (fun t => (c t).2) v.2 0 := hv.snd
  constructor
  · have h := h₁.inner ℝ h₁
    have hconst : (fun _ => (1 : ℝ)) =ᶠ[nhds 0] fun t => ⟪(c t).1, (c t).1⟫ := by
      filter_upwards [hc] with t ht
      rw [real_inner_self_eq_norm_sq, ht.1, one_pow]
    have := (h.congr_of_eventuallyEq hconst).unique (hasDerivAt_const 0 1)
    have := real_inner_comm v.1 (c 0).1
    linarith
  · have h := h₁.inner ℝ h₂
    have hconst : (fun _ => (0 : ℝ)) =ᶠ[nhds 0] fun t => ⟪(c t).1, (c t).2⟫ := by
      filter_upwards [hc] with t ht
      exact ht.2.symm
    have := (h.congr_of_eventuallyEq hconst).unique (hasDerivAt_const 0 0)
    linarith

/-- The six coordinate directions at `((1, 0, 0, 0), r e₁)` and the two normal ones. -/
theorem tangent_at_single (r : ℝ) (u w : EuclideanSpace ℝ (Fin 4)) :
    (u, w) ∈ cotangentSphereTangent (EuclideanSpace.single 0 1, r • EuclideanSpace.single 1 1) ↔
      u 0 = 0 ∧ w 0 = -(r * u 1) := by
  simp [cotangentSphereTangent, EuclideanSpace.inner_single_left, inner_smul_right,
    EuclideanSpace.inner_single_right]
  intro _
  constructor <;> intro h <;> linarith

/-- The Liouville form is `p dq`. -/
theorem liouvilleOneForm_apply (x v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    liouvilleOneForm x ![v] = ⟪x.2, v.1⟫ := by
  simp [liouvilleOneForm]

/-- The canonical form is `dp ∧ dq`. -/
theorem canonicalForm_apply (x u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    canonicalForm x ![u, v] = ⟪u.2, v.1⟫ - ⟪v.2, u.1⟫ := by
  have hd : DifferentiableAt ℝ (liouvilleOneForm) x := by
    unfold liouvilleOneForm
    let e : ((EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ) →L[ℝ]
        ((EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.ofSubsingletonLIE
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := innerSL ℝ
    exact e.differentiableAt.comp x
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) ℝ).flip (ContinuousLinearMap.fst ℝ _ _)).differentiableAt.comp x
        (L.differentiableAt.comp x differentiableAt_snd))
  have key : ∀ w z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      fderiv ℝ (fun y => liouvilleOneForm y ![z]) x w = ⟪w.2, z.1⟫ := by
    intro w z
    simp only [liouvilleOneForm_apply]
    rw [fderiv_inner_apply ℝ differentiableAt_snd (differentiableAt_const _)]
    simp [fderiv_snd, real_inner_comm]
  rw [canonicalForm, extDeriv_apply hd]
  rw [show (Finset.univ : Finset (Fin (1 + 1))) = {0, 1} by rfl, Finset.sum_pair (by decide)]
  have e0 : Fin.removeNth 0 ![u, v] = ![v] := by
    funext i; fin_cases i; rfl
  have e1 : Fin.removeNth 1 ![u, v] = ![u] := by
    funext i; fin_cases i; rfl
  simp [e0, e1, key, sub_eq_add_neg]

/-- On `((1, 0, 0, 0), 0)` the pair `∂p₁, ∂q₁` has value one and the reversed pair minus one. -/
theorem canonicalForm_value :
    canonicalForm (EuclideanSpace.single 0 1, 0)
      ![(0, EuclideanSpace.single 1 1), (EuclideanSpace.single 1 1, 0)] = 1 := by
  rw [canonicalForm_apply]
  simp

/-- The canonical form is not degenerate on the tangent spaces of `T^*S³`. -/
theorem canonicalForm_nondegenerate (x v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ cotangentSphere) (hv : v ∈ cotangentSphereTangent x)
    (h : ∀ w ∈ cotangentSphereTangent x, canonicalForm x ![v, w] = 0) : v = 0 := by
  have hq : ⟪x.1, x.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx.1, one_pow]
  have hw : ((0, v.1) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∈
      cotangentSphereTangent x := by simp [cotangentSphereTangent, hv.1]
  have h1 := h _ hw
  rw [canonicalForm_apply] at h1
  have hu : v.1 = 0 := by simpa using h1
  have h2 : ⟪x.1, v.2⟫ = 0 := by
    have := hv.2
    rw [hu, inner_zero_left, zero_add] at this
    exact this
  have hw' : ((v.2, -(⟪v.2, x.2⟫) • x.1) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∈
      cotangentSphereTangent x := by
    refine ⟨h2, ?_⟩
    simp [inner_smul_right, hx.1, real_inner_comm]
  have h3 := h _ hw'
  rw [canonicalForm_apply, hu] at h3
  have hw2 : v.2 = 0 := by simpa using h3
  exact Prod.ext hu hw2

/-- The Liouville flow preserves `T^*S³` and multiplies the Liouville form by `e^s`. -/
theorem liouvilleFlow_scales (s : ℝ) (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ cotangentSphere) (u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    liouvilleFlow s x ∈ cotangentSphere ∧
      liouvilleOneForm (liouvilleFlow s x) ![(u.1, exp s • u.2)] =
        exp s * liouvilleOneForm x ![u] := by
  refine ⟨⟨hx.1, ?_⟩, ?_⟩
  · simp [liouvilleFlow, inner_smul_right, hx.2]
  · rw [liouvilleOneForm_apply, liouvilleOneForm_apply]
    simp [liouvilleFlow, inner_smul_left]

/-- The flow is a one-parameter group. -/
theorem liouvilleFlow_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    liouvilleFlow 0 x = x ∧ liouvilleFlow (s + t) x = liouvilleFlow s (liouvilleFlow t x) := by
  simp [liouvilleFlow, exp_add, smul_smul]

/-- The differential of the flow at any point. -/
theorem fderiv_liouvilleFlow (s : ℝ) (x u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (liouvilleFlow s) x u = (u.1, exp s • u.2) := by
  let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (exp s • ContinuousLinearMap.snd ℝ _ _)
  rw [show liouvilleFlow s = L from rfl, L.fderiv]
  rfl

/-- The flow pulls the Liouville form back to `e^s` times itself. -/
theorem pullback_liouvilleOneForm (s : ℝ)
    (x u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    liouvilleOneForm (liouvilleFlow s x) ![fderiv ℝ (liouvilleFlow s) x u] =
      exp s * liouvilleOneForm x ![u] := by
  rw [fderiv_liouvilleFlow, liouvilleOneForm_apply, liouvilleOneForm_apply]
  simp [liouvilleFlow, inner_smul_left]

/-- The flow pulls the canonical form back to `e^s` times itself. -/
theorem pullback_canonicalForm (s : ℝ)
    (x u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    canonicalForm (liouvilleFlow s x)
        ![fderiv ℝ (liouvilleFlow s) x u, fderiv ℝ (liouvilleFlow s) x v] =
      exp s * canonicalForm x ![u, v] := by
  rw [fderiv_liouvilleFlow, fderiv_liouvilleFlow, canonicalForm_apply, canonicalForm_apply]
  simp [inner_smul_left]
  ring

/-- The generator of the flow is the Liouville vector field `Z`: it is determined by
`ω₀(Z, ·) = λ`. -/
theorem liouvilleFlow_generator (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    ∃ Z, HasDerivAt (fun s => liouvilleFlow s x) Z 0 ∧
      ∀ v, canonicalForm x ![Z, v] = liouvilleOneForm x ![v] := by
  refine ⟨(0, x.2), ?_, fun v => ?_⟩
  · exact (hasDerivAt_const (0 : ℝ) x.1).prodMk
      (((Real.hasDerivAt_exp 0).smul_const x.2).congr_deriv (by simp))
  · rw [canonicalForm_apply, liouvilleOneForm_apply]
    simp

/-- The skeleton is the zero section: every orbit tends to it backwards in time, and it is where
the flow stands still. -/
theorem liouvilleFlow_skeleton (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    Filter.Tendsto (fun s => liouvilleFlow s x) Filter.atBot (nhds (x.1, 0)) ∧
      ((∀ s, liouvilleFlow s x = x) ↔ x.2 = 0) :=
  ⟨tendsto_liouvilleFlow_atBot x, fun h => (liouvilleFlow_eq_self_iff one_ne_zero x).1 (h 1),
    fun h s => by simp [liouvilleFlow, Prod.ext_iff, h]⟩

/-- The symplectisation: `(s, a) ↦ ψ_s a` takes the line times the unit covectors bijectively to
the covectors off the zero section. -/
theorem liouvilleFlow_symplectisation :
    Set.BijOn (fun y : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) =>
        liouvilleFlow y.1 y.2)
      (Set.univ ×ˢ {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1})
      {x | x ∈ cotangentSphere ∧ x.2 ≠ 0} := by
  refine ⟨fun y hy => ⟨(liouvilleFlow_scales _ _ hy.2.1 0).1, ?_⟩, fun y hy z hz h => ?_,
    fun x hx => ?_⟩
  · intro h
    have := hy.2.2
    simp [liouvilleFlow] at h
    simp [h] at this
  · have h1 := congrArg (fun w => ‖w.2‖) h
    simp [liouvilleFlow, norm_smul, hy.2.2, hz.2.2] at h1
    obtain ⟨hq, hp⟩ := Prod.mk.inj h
    refine Prod.ext h1 (Prod.ext hq ?_)
    rw [h1] at hp
    exact smul_right_injective _ (exp_pos z.1).ne' hp
  · obtain ⟨s, ⟨a, ha, han, hax⟩, -⟩ := existsUnique_unit_liouvilleFlow hx.1 hx.2
    exact ⟨(s, a), ⟨Set.mem_univ _, ha, han⟩, hax⟩

/-- In the coordinates of the symplectisation the Liouville form is `e^s` times the contact form
`p dq` of the unit covectors, with no part along `s`. -/
theorem liouvilleOneForm_symplectisation
    (y v : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :
    liouvilleOneForm (liouvilleFlow y.1 y.2)
        ![fderiv ℝ (fun z : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) =>
          liouvilleFlow z.1 z.2) y v] =
      exp y.1 * liouvilleOneForm y.2 ![v.2] := by
  have h : HasFDerivAt (fun z : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) =>
      liouvilleFlow z.1 z.2) _ y :=
    (hasFDerivAt_fst.comp y hasFDerivAt_snd).prodMk
      (hasFDerivAt_fst.exp.smul (hasFDerivAt_snd.comp y hasFDerivAt_snd))
  rw [h.fderiv, liouvilleOneForm_apply, liouvilleOneForm_apply]
  simp [liouvilleFlow, inner_smul_left]

/-- The conormal of the great circle consists of the covectors in the last two coordinates. -/
theorem conormal_great (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    x ∈ conormal great ↔ ∃ t, x.1 = great t ∧ x.2 0 = 0 ∧ x.2 1 = 0 := by
  constructor
  · rintro ⟨⟨_, h0⟩, t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [ht, inner_great] at h0
    rw [inner_deriv_great] at h
    have := sin_sq_add_cos_sq t
    exact ⟨by linear_combination (cos t) * h0 - (sin t) * h - (x.2 0) * this,
      by linear_combination (sin t) * h0 + (cos t) * h - (x.2 1) * this⟩
  · rintro ⟨t, ht, h0, h1⟩
    exact ⟨⟨by rw [ht, norm_great], by rw [ht, inner_great, h0, h1]; ring⟩, t, ht,
      by rw [inner_deriv_great, h0, h1]; ring⟩

/-- The covector along the velocity of the great circle is not conormal. -/
theorem tangent_covector_not_mem_conormal :
    (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1) ∉ conormal great := by
  rw [conormal_great]
  rintro ⟨t, _, _, h⟩
  simp at h

/-- The conormal contains the knot in the zero section. -/
theorem zero_mem_conormal (t : ℝ) : (great t, 0) ∈ conormal great := by
  rw [conormal_great]
  exact ⟨t, rfl, rfl, rfl⟩

/-- A covector in a transverse coordinate of length one is in the unit conormal. -/
theorem mem_unitConormal_great :
    (EuclideanSpace.single 0 1, EuclideanSpace.single 2 1) ∈ unitConormal great := by
  refine ⟨(conormal_great _).2 ⟨0, ?_, by simp, by simp⟩, by simp⟩
  simp [great]

/-- The unit conormal lies in the conormal, off the zero section. -/
theorem unitConormal_off_zero (γ : ℝ → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (hx : x ∈ unitConormal γ) :
    x ∈ conormal γ ∧ x.2 ≠ 0 ∧ liouvilleFlow 1 x ∉ unitConormal γ := by
  refine ⟨hx.1, fun h => by simpa [h] using hx.2, fun h => ?_⟩
  have h1 := h.2
  simp [liouvilleFlow, norm_smul, hx.2] at h1

/-- Shifting by the zero form gives the conormal. -/
theorem displacedConormal_zero (γ : ℝ → EuclideanSpace ℝ (Fin 4)) :
    displacedConormal γ (fun _ => 0) = conormal γ := rfl

/-- The great circle shifted by `c dt` carries the covectors `c γ'` plus transverse ones. -/
theorem displacedConormal_great (c a b t : ℝ) :
    (great t, !₂[-(c * sin t), c * cos t, a, b]) ∈ displacedConormal great fun _ => c := by
  refine ⟨⟨norm_great t, ?_⟩, t, rfl, ?_⟩
  · rw [inner_great]; simp; ring
  · rw [inner_deriv_great]
    have := sin_sq_add_cos_sq t
    simp
    linear_combination c * this

/-- A shift by a non-zero constant form misses the zero section. -/
theorem displacedConormal_ne_zero (c : ℝ) (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ displacedConormal great fun _ => c) : x.2 ≠ 0 := by
  obtain ⟨_, t, _, h⟩ := hx
  intro h0
  rw [h0, inner_zero_left] at h
  exact hc h.symm

/-- The shift by `f dt` at the point with parameter zero is by `f 0`. -/
theorem displacedConormal_value :
    (EuclideanSpace.single 0 1, (3 : ℝ) • EuclideanSpace.single 1 1) ∈
      displacedConormal great fun _ => 3 := by
  refine ⟨⟨by simp, by simp [inner_smul_right, EuclideanSpace.inner_single_left]⟩, 0, ?_, ?_⟩
  · simp [great]
  · rw [inner_deriv_great]; simp

/-- A line through `(1, 0, 0, 0)`: its conormal there contains the zero covector, and so does the
conormal displaced by the zero form. -/
theorem mem_conormal_line :
    (EuclideanSpace.single 0 1, 0) ∈
        conormal (fun t : ℝ => EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1) ∧
      (EuclideanSpace.single 0 1, 0) ∈ displacedConormal
        (fun t : ℝ => EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1) (fun _ => 0) := by
  refine ⟨⟨⟨by simp, by simp⟩, 0, by simp, by simp⟩, ⟨⟨by simp, by simp⟩, 0, by simp, by simp⟩⟩

/-- At `((1, 0, 0, 0), e₁)` the Liouville form takes the value one on `∂q₁`. -/
theorem liouvilleOneForm_value :
    liouvilleOneForm (EuclideanSpace.single 0 1, EuclideanSpace.single 1 1)
      ![(EuclideanSpace.single 1 1, 0)] = 1 := by
  rw [liouvilleOneForm_apply]
  simp

/-- The displacement does not depend on where the parameter of the knot starts: the form moves
with the parametrisation. -/
theorem displacedConormal_shift :
    ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (f : ℝ → ℝ) (a : ℝ),
      displacedConormal (fun t => γ (t + a)) (fun t => f (t + a)) = displacedConormal γ f := by
  intro γ f a
  ext x
  simp only [displacedConormal, Set.mem_ofPred_eq, deriv_comp_add_const]
  refine and_congr_right fun _ => ⟨fun ⟨t, h⟩ => ⟨t + a, h⟩, fun ⟨t, h⟩ => ⟨t - a, ?_⟩⟩
  simpa using h

/-- Every vector of the tangent space is the velocity of a curve in `T^*S³`, so the two linear
equations cut out exactly the tangent space. -/
theorem exists_curve_of_mem_tangent (x v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ cotangentSphere) (hv : v ∈ cotangentSphereTangent x) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      (∀ᶠ t in nhds 0, c t ∈ cotangentSphere) ∧ c 0 = x ∧ HasDerivAt c v 0 := by
  obtain ⟨q, p⟩ := x
  obtain ⟨u, w⟩ := v
  obtain ⟨hq, hqp⟩ := hx
  obtain ⟨hqu, huw⟩ := hv
  simp only at hq hqp hqu huw
  have hq2 : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hN : ∀ t : ℝ, ‖q + t • u‖ = √(1 + t ^ 2 * ⟪u, u⟫) := fun t => by
    rw [← Real.sqrt_sq (norm_nonneg (q + t • u)), norm_add_sq_real, real_inner_smul_right, hqu,
      hq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
    simp
  let qc : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (√(1 + t ^ 2 * ⟪u, u⟫))⁻¹ • (q + t • u)
  let pc : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (p + t • w) - ⟪qc t, p + t • w⟫ • qc t
  have h1 : ∀ t : ℝ, (0 : ℝ) < √(1 + t ^ 2 * ⟪u, u⟫) := fun t =>
    Real.sqrt_pos.2 (by nlinarith [real_inner_self_nonneg (x := u), sq_nonneg t])
  refine ⟨fun t => (qc t, pc t), .of_forall fun t => ?_, ?_, ?_⟩
  · have hn : ‖qc t‖ = 1 := by
      show ‖(√(1 + t ^ 2 * ⟪u, u⟫))⁻¹ • (q + t • u)‖ = 1
      rw [norm_smul, hN, norm_inv, norm_of_nonneg (h1 t).le, inv_mul_cancel₀ (h1 t).ne']
    refine ⟨hn, ?_⟩
    simp [pc, inner_sub_right, real_inner_smul_right, hn]
  · simp [qc, pc, hqp]
  · have hs : HasDerivAt (fun t : ℝ => (√(1 + t ^ 2 * ⟪u, u⟫))⁻¹) 0 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const ⟪u, u⟫).const_add 1).sqrt (by simp)
      simpa using h.fun_inv (by simp)
    have hl : ∀ a b : EuclideanSpace ℝ (Fin 4), HasDerivAt (fun t : ℝ => a + t • b) b 0 :=
      fun a b => by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
    have hqc : HasDerivAt qc u 0 := by simpa [qc] using hs.fun_smul (hl q u)
    have hpc := (hl p w).fun_sub ((hqc.inner ℝ (hl p w)).fun_smul hqc)
    refine hqc.prodMk (hpc.congr_deriv ?_)
    simp [qc, hqp] at huw ⊢
    exact Or.inl (by linarith)

/-- Velocities of curves in the conormal of the great circle: the base moves along the circle and
the covector in the last two coordinates. -/
theorem velocity_conormal_great (c : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hc : ∀ᶠ t in nhds 0, c t ∈ conormal great) (hv : HasDerivAt c v 0) :
    v.1 2 = 0 ∧ v.1 3 = 0 ∧ v.2 0 = 0 ∧ v.2 1 = 0 := by
  have hcoord : ∀ k, HasDerivAt (fun t => (c t).1 k) (v.1 k) 0 ∧
      HasDerivAt (fun t => (c t).2 k) (v.2 k) 0 := fun k =>
    ⟨(EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      hv.fst,
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      hv.snd⟩
  have hzero : ∀ {f : ℝ → ℝ} {a : ℝ}, HasDerivAt f a 0 → (∀ᶠ t in nhds 0, f t = 0) → a = 0 :=
    fun h he => h.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq he)
  refine ⟨hzero (hcoord 2).1 ?_, hzero (hcoord 3).1 ?_, hzero (hcoord 0).2 ?_,
    hzero (hcoord 1).2 ?_⟩ <;>
  · filter_upwards [hc] with t ht
    obtain ⟨s, hs, h0, h1⟩ := (conormal_great _).1 ht
    simp [hs, great_apply, h0, h1]

/-- The conormal of the great circle is exact Lagrangian: on the velocities of its curves the
Liouville form vanishes, and so does the canonical form on two of them at one point. -/
theorem forms_vanish_on_conormal_great
    (c c' : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (v v' : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hc : ∀ᶠ t in nhds 0, c t ∈ conormal great) (hv : HasDerivAt c v 0)
    (hc' : ∀ᶠ t in nhds 0, c' t ∈ conormal great) (hv' : HasDerivAt c' v' 0) :
    liouvilleOneForm (c 0) ![v] = 0 ∧ canonicalForm (c 0) ![v, v'] = 0 := by
  obtain ⟨h2, h3, g0, g1⟩ := velocity_conormal_great c v hc hv
  obtain ⟨h2', h3', g0', g1'⟩ := velocity_conormal_great c' v' hc' hv'
  obtain ⟨s, -, p0, p1⟩ := (conormal_great _).1 hc.self_of_nhds
  rw [liouvilleOneForm_apply, canonicalForm_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_four, h2, h3, g0, g1, h2', h3', g0', g1', p0, p1]

/-- The unit conormal is Legendrian: the contact form vanishes on the velocities of its curves. -/
theorem unitConormal_great_legendrian
    (c : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hc : ∀ᶠ t in nhds 0, c t ∈ unitConormal great) (hv : HasDerivAt c v 0) :
    liouvilleOneForm (c 0) ![v] = 0 :=
  (forms_vanish_on_conormal_great c c v v (hc.mono fun _ h => h.1) hv (hc.mono fun _ h => h.1)
    hv).1

/-- The unit conormal of the great circle is the torus of its unit normals. -/
theorem unitConormal_great :
    unitConormal great = Set.range fun x : ℝ × ℝ =>
      (great x.1, cos x.2 • EuclideanSpace.single 2 1 + sin x.2 • EuclideanSpace.single 3 1) := by
  ext ⟨q, p⟩
  constructor
  · rintro ⟨hm, hp⟩
    obtain ⟨t, ht, h0, h1⟩ := (conormal_great _).1 hm
    simp only at ht hp h0 h1
    have hsq : p 2 ^ 2 + p 3 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq p
      simpa [Fin.sum_univ_four, hp, h0, h1] using this.symm
    let z : ℂ := ⟨p 2, p 3⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, show Complex.normSq z = p 2 * p 2 + p 3 * p 3 from rfl, ← sq, ← sq,
        hsq, Real.sqrt_one]
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    refine ⟨(t, Complex.arg z), Prod.ext ht.symm ?_⟩
    ext k
    fin_cases k <;> simp [h0, h1, Complex.cos_arg hz0, Complex.sin_arg, hz, z]
  · rintro ⟨⟨t, φ⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨(conormal_great _).2 ⟨t, rfl, by simp, by simp⟩, ?_⟩
    rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [Fin.sum_univ_four, cos_sq_add_sin_sq]

/-- On a knot the unit conormal is its unit conormal torus. -/
theorem unitConormal_eq_unitConormalTorus
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    unitConormal (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) = Knot.unitConormalTorus K := by
  ext x
  constructor
  · rintro ⟨⟨⟨-, h⟩, t, ht, hv⟩, hn⟩
    exact ⟨t, ht, hn, h, hv⟩
  · rintro ⟨t, ht, hn, h, hv⟩
    exact ⟨⟨⟨by rw [ht]; exact norm_eq_of_mem_sphere _, h⟩, t, ht, hv⟩, hn⟩

/-- **Knots in three-space**: for the image in the sphere of a knot of three-space, a unit covector
`p` at the point `y` of the inverse stereographic projection is in the unit conormal exactly if its
pullback `ξ`, scaled to length one, is in the unit conormal lift of the knot. -/
theorem mem_unitConormal_toSphere_iff (K : KnotContact.SpaceKnot) {x ξ : EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1)
    (hy : ⟪(Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)), p⟫ = 0)
    (hξ : ∀ v, ⟪ξ, v⟫ =
      ⟪p, fderiv ℝ (fun z => (Knot.stereoInv z : EuclideanSpace ℝ (Fin 4))) x v⟫) :
    ((Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)), p) ∈
        unitConormal (fun t => (K.toSphere 0 t : EuclideanSpace ℝ (Fin 4))) ↔
      (x, ‖ξ‖⁻¹ • ξ) ∈ KnotContact.unitConormal K := by
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun z => Knot.stereoInv z
  have hφ (z) : HasFDerivAt φ (fderiv ℝ φ z) z :=
    (Knot.contDiff_coe_stereoInv.differentiable (by simp) z).hasFDerivAt
  have hd (t : ℝ) : deriv (fun s => (K.toSphere 0 s : EuclideanSpace ℝ (Fin 4))) t =
      fderiv ℝ φ (K 0 t) (deriv (K 0) t) :=
    ((hφ _).comp_hasDerivAt t ((K.contDiff 0).differentiable (by simp) t).hasDerivAt).deriv
  -- the tangent space of the sphere is the image of the differential, so the pullback is not zero
  have h0 : ξ ≠ 0 := by
    rintro rfl
    have hle : LinearMap.range (fderiv ℝ φ x).toLinearMap ≤ (ℝ ∙ φ x)ᗮ := by
      rintro _ ⟨a, rfl⟩
      have h := ((hφ x).inner ℝ (hφ x)).unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => by
          change ⟪φ z, φ z⟫ = 1
          rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]))
      have h' := congrArg (fun T => T a) h
      simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, real_inner_comm (φ x), zero_apply] at h'
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (show ⟪φ x, fderiv ℝ φ x a⟫ = 0 by linarith)
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    obtain ⟨a, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.finrank_range_of_inj (Knot.fderiv_coe_stereoInv_injective x),
        Submodule.finrank_orthogonal_span_singleton (n := 3) (ne_zero_of_mem_unit_sphere _),
        finrank_euclideanSpace_fin])).ge
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hy)
    have h := hξ a
    rw [inner_zero_left] at h
    exact norm_ne_zero_iff.1 (hp ▸ one_ne_zero) (inner_self_eq_zero.1 h.symm)
  constructor
  · rintro ⟨⟨-, t, ht, h⟩, -⟩
    obtain rfl : x = K 0 t := Knot.stereoInv_injective (Subtype.ext ht)
    refine ⟨t, rfl, norm_smul_inv_norm h0, ?_⟩
    rw [real_inner_smul_left, hξ, ← hd, h, mul_zero]
  · rintro ⟨t, rfl, -, h⟩
    refine ⟨⟨⟨norm_eq_of_mem_sphere _, hy⟩, t, rfl, ?_⟩, hp⟩
    rw [hd]
    exact (hξ _).symm.trans
      ((mul_eq_zero.1 ((real_inner_smul_left _ _ _).symm.trans h)).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.2 h0)))

/-- The displaced conormal is the conormal shifted by any field of covectors that restricts to
the form. -/
theorem displacedConormal_eq_shift (γ σ : ℝ → EuclideanSpace ℝ (Fin 4)) (f : ℝ → ℝ)
    (hσ : ∀ t, ⟪γ t, σ t⟫ = 0 ∧ ⟪σ t, deriv γ t⟫ = f t) :
    displacedConormal γ f = {x | ∃ t p, x = (γ t, p + σ t) ∧
      (γ t, p) ∈ cotangentSphere ∧ ⟪p, deriv γ t⟫ = 0} := by
  ext ⟨q, r⟩
  constructor
  · rintro ⟨⟨hq, hr⟩, t, rfl, ht⟩
    refine ⟨t, r - σ t, by simp, ⟨hq, ?_⟩, ?_⟩
    · simp only [inner_sub_right, hr, (hσ t).1, sub_zero]
    · simp only at ht
      rw [inner_sub_left, ht, (hσ t).2, sub_self]
  · rintro ⟨t, p, h, ⟨hq, hp⟩, hv⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨⟨hq, ?_⟩, t, rfl, ?_⟩
    · simp only at hp
      simp [inner_add_right, hp, (hσ t).1]
    · simp [inner_add_left, hv, (hσ t).2]

/-- On a knot with a periodic form the fibre over a point is one shifted fibre. -/
theorem displacedConormal_fibre
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * π)) (t : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => (K 0 s : EuclideanSpace ℝ (Fin 4))
    (γ t, p) ∈ displacedConormal γ f ↔
      (γ t, p) ∈ cotangentSphere ∧ ⟪p, deriv γ t⟫ = f t := by
  intro γ
  refine ⟨fun ⟨hm, s, hs, hv⟩ => ⟨hm, ?_⟩, fun ⟨hm, hv⟩ => ⟨hm, t, rfl, hv⟩⟩
  simp only at hs hv
  obtain ⟨-, k, hk⟩ := K.injective' 0 0 t s (Subtype.ext hs)
  obtain rfl : t = s + k * (2 * π) := by linarith
  have hper : (fun r => γ (r + k * (2 * π))) = γ :=
    funext fun r => congrArg Subtype.val ((K.periodic' 0).int_mul k r)
  rw [← deriv_comp_add_const, hper, hf.int_mul k s, hv]

/-- **The cotangent bundle of the sphere as a manifold**: every covector `ξ` of the sphere is given
by exactly one pair `(q, p)`, as `v ↦ ⟪p, v⟫`, and the Liouville form at `ξ` is the value of `ξ` on
the velocity of the base point. -/
theorem exists_bijOn_cotangentBundle :
    ∃ Φ : Manifold.CotangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Set.BijOn Φ Set.univ cotangentSphere ∧ ∀ ξ, (Φ ξ).1 = ξ.proj ∧ ∀ v w,
        liouvilleOneForm (Φ ξ) ![(mvfderiv (𝓡 3) (Subtype.val : Metric.sphere
          (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ξ.proj v, w)] = ξ.2 v := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let D (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) x
  have hD (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      (D x).range = (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ := range_mvfderiv_subtypeVal x
  have h (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ξ : TangentSpace (𝓡 3) x →L[ℝ] ℝ) : ∃ p ∈ (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ,
        ∀ v, ⟪p, D x v⟫ = ξ v := by
    let e := (LinearEquiv.ofInjective (D x).toLinearMap
      (injective_mvfderiv_subtypeVal_sphere x)).trans (LinearEquiv.ofEq _ _ (hD x))
    let p := (InnerProductSpace.toDual ℝ _).symm
      (LinearMap.toContinuousLinearMap (ξ.toLinearMap ∘ₗ e.symm.toLinearMap))
    refine ⟨p, p.2, fun v => ?_⟩
    have : ⟪p, e v⟫ = ξ (e.symm (e v)) := InnerProductSpace.toDual_symm_apply
    rwa [e.symm_apply_apply] at this
  choose φ hφ hφ' using h
  have hu {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {p p' : EuclideanSpace ℝ (Fin 4)}
      (hp : p ∈ (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ)
      (hp' : p' ∈ (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ) (h : ∀ v, ⟪p, D x v⟫ = ⟪p', D x v⟫) :
      p = p' := by
    obtain ⟨v, hv⟩ := (hD x).ge (sub_mem hp hp')
    refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    have := h v
    change D x v = _ at hv
    rw [hv] at this
    rw [inner_sub_left, this, sub_self]
  refine ⟨fun ξ => (ξ.proj, φ ξ.proj ξ.2), ⟨fun ξ _ => ⟨norm_eq_of_mem_sphere _,
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hφ _ _)⟩, fun ⟨x, ξ⟩ _ ⟨y, η⟩ _ h => ?_,
    fun ⟨q, p⟩ hx => ?_⟩, fun ξ => ⟨rfl, fun v _ => (liouvilleOneForm_apply _ _).trans (hφ' _ _ v)⟩⟩
  · obtain rfl : x = y := Subtype.ext (congrArg Prod.fst h)
    refine congrArg _ (ContinuousLinearMap.ext fun v => ?_)
    rw [← hφ' x ξ v, ← hφ' x η v]
    exact congrArg (inner ℝ · _) (congrArg Prod.snd h)
  · let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨q, by simpa using hx.1⟩
    let ξ : TangentSpace (𝓡 3) x →L[ℝ] ℝ := (innerSL ℝ p).comp (D x)
    refine ⟨⟨x, ξ⟩, Set.mem_univ _, Prod.ext rfl (hu (x := x) (hφ x ξ)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx.2) fun v => hφ' x ξ v)⟩

/-- A curve on a knot that has a velocity moves along the knot with a speed. -/
theorem exists_parameter
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {q : ℝ → EuclideanSpace ℝ (Fin 4)} {u : EuclideanSpace ℝ (Fin 4)} {r : ℝ}
    (hq : ∀ᶠ t in nhds 0, ∃ s, q t = K 0 s) (hu : HasDerivAt q u 0) (hr : q 0 = K 0 r) :
    ∃ (s : ℝ → ℝ) (a : ℝ), s 0 = r ∧ HasDerivAt s a 0 ∧ ∀ᶠ t in nhds 0, q t = K 0 (s t) := by
  obtain ⟨hγ, hne⟩ := contDiff_knot K
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => K 0 t
  have hper : Function.Periodic γ (2 * π) := fun t => congrArg Subtype.val (K.periodic 0 t)
  have h (t) : ∃ s ∈ Set.Icc (r - π) (r + π), (∃ s, q t = γ s) → q t = γ s := by
    by_cases ht : ∃ s, q t = γ s
    · obtain ⟨s, hs⟩ := ht
      obtain ⟨s', hs', hss'⟩ := hper.exists_mem_Ico (mul_pos two_pos pi_pos) s (r - π)
      exact ⟨s', ⟨hs'.1, by linarith [hs'.2]⟩, fun _ => hs.trans hss'⟩
    · exact ⟨r, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, fun h => absurd h ht⟩
  choose s hs hqs using h
  have hqs' : ∀ᶠ t in nhds 0, q t = γ (s t) := hq.mono fun t ht => hqs t ht
  -- the parameter is continuous, since the knot does not meet itself
  have hlim : Filter.Tendsto s (nhds 0) (nhds r) := by
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (.of_forall hs) fun s' hs' hcl => ?_
    have h₁ : γ s' = q 0 := eq_of_nhds_neBot (ClusterPt.mono
      (hcl.tendsto_comp (hγ.continuous.tendsto s')) (hu.continuousAt.tendsto.congr' hqs'))
    obtain ⟨-, n, hn⟩ := K.injective' 0 0 s' r (Subtype.ext (h₁.trans hr))
    have : n = 0 := by
      rcases Int.lt_trichotomy n 0 with h | h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [hs'.1, pi_pos]
      · exact h
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith [hs'.2, pi_pos]
    simpa [this, sub_eq_zero] using hn
  -- the component along the velocity is a local coordinate on the knot
  let g := deriv γ r
  have hg : HasStrictDerivAt (fun s => ⟪g, γ s⟫) ⟪g, g⟫ r :=
    (innerSL ℝ g).hasStrictFDerivAt.comp_hasStrictDerivAt r
      (hγ.contDiffAt.hasStrictDerivAt (by simp))
  have hg₀ : ⟪g, g⟫ ≠ 0 := inner_self_ne_zero.2 (hne r)
  have hq₀ : HasDerivAt (fun t => ⟪g, q t⟫) ⟪g, u⟫ 0 :=
    (innerSL ℝ g).hasFDerivAt.comp_hasDerivAt 0 hu
  have hi : HasDerivAt (hg.localInverse _ _ _ hg₀) ⟪g, g⟫⁻¹ ⟪g, q 0⟫ := by
    rw [hr]
    exact (hg.to_localInverse hg₀).hasDerivAt
  refine ⟨s, _, tendsto_nhds_unique (tendsto_pure_nhds s 0) (hlim.mono_left (pure_le_nhds 0)),
    (hi.comp (0 : ℝ) hq₀).congr_of_eventuallyEq ?_, hqs'⟩
  filter_upwards [hlim.eventually (hg.eventually_left_inverse hg₀), hqs'] with t ht ht'
  rw [Function.comp, ht', ht]

section Lagrangian

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {f : ℝ → ℝ}
  {c c' : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {v v' : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- The velocities of curves in the shifted conormal of a knot `γ` over the point `γ r`. -/
theorem velocity_displacedConormal (hf : Differentiable ℝ f) (hp : Function.Periodic f (2 * π))
    (hc : ∀ᶠ t in nhds 0, c t ∈ displacedConormal (fun t => K 0 t) f) (hv : HasDerivAt c v 0)
    {r : ℝ} (hr : (c 0).1 = K 0 r) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => K 0 t
    ∃ a : ℝ, v.1 = a • deriv γ r ∧ ⟪(c 0).2, v.1⟫ = a * f r ∧
      ⟪v.2, deriv γ r⟫ = a * (deriv f r - ⟪(c 0).2, deriv (deriv γ) r⟫) := by
  intro γ
  have hγ := (contDiff_knot K).1
  have h₁ : HasDerivAt (fun t => (c t).1) v.1 0 := hv.fst
  have h₂ : HasDerivAt (fun t => (c t).2) v.2 0 := hv.snd
  obtain ⟨s, a, rfl, hs, hcs⟩ :=
    exists_parameter K (hc.mono fun t ht => ht.2.imp fun _ h => h.1) h₁ hr
  have h₃ : ∀ᶠ t in nhds 0, ⟪(c t).2, deriv γ (s t)⟫ = f (s t) := by
    filter_upwards [hc, hcs] with t ht ht'
    have h : c t = (γ (s t), (c t).2) := Prod.ext ht' rfl
    exact ((displacedConormal_fibre K f hp (s t) (c t).2).1 (h ▸ ht)).2
  have h₄ : HasDerivAt (γ ∘ s) (a • deriv γ (s 0)) 0 :=
    HasDerivAt.scomp (0 : ℝ) ((hγ.differentiable (by simp)) (s 0)).hasDerivAt hs
  have h₅ : HasDerivAt (deriv γ ∘ s) (a • deriv (deriv γ) (s 0)) 0 :=
    HasDerivAt.scomp (0 : ℝ) (((contDiff_infty_iff_deriv.1 hγ).2.differentiable (by simp))
      (s 0)).hasDerivAt hs
  have h₆ := h₁.unique (h₄.congr_of_eventuallyEq hcs)
  have h₇ := (h₂.inner ℝ h₅).unique
    (((hf (s 0)).hasDerivAt.comp 0 hs).congr_of_eventuallyEq h₃)
  refine ⟨a, h₆, ?_, ?_⟩
  · rw [h₆, real_inner_smul_right, h₃.self_of_nhds]
  · simp only [Function.comp, real_inner_smul_right] at h₇
    linarith

/-- **The shifted conormal of a knot is Lagrangian**: the canonical form vanishes on the velocities
of its curves. -/
theorem canonicalForm_displacedConormal (hf : Differentiable ℝ f)
    (hp : Function.Periodic f (2 * π))
    (hc : ∀ᶠ t in nhds 0, c t ∈ displacedConormal (fun t => K 0 t) f) (hv : HasDerivAt c v 0)
    (hc' : ∀ᶠ t in nhds 0, c' t ∈ displacedConormal (fun t => K 0 t) f) (hv' : HasDerivAt c' v' 0)
    (h : c 0 = c' 0) : canonicalForm (c 0) ![v, v'] = 0 := by
  obtain ⟨-, r, hr, -⟩ := hc.self_of_nhds
  obtain ⟨a, h₁, -, h₂⟩ := velocity_displacedConormal K hf hp hc hv hr
  obtain ⟨a', h₁', -, h₂'⟩ := velocity_displacedConormal K hf hp hc' hv' (h ▸ hr)
  rw [canonicalForm_apply, h₁, h₁', real_inner_smul_right, real_inner_smul_right, h₂, h₂', h]
  ring

/-- **The conormal of a knot is exact**: the Liouville form vanishes on the velocities of its
curves.  So the unit conormal of a knot is Legendrian. -/
theorem liouvilleOneForm_conormal (hc : ∀ᶠ t in nhds 0, c t ∈ conormal fun t => K 0 t)
    (hv : HasDerivAt c v 0) : liouvilleOneForm (c 0) ![v] = 0 := by
  obtain ⟨-, r, hr, -⟩ := hc.self_of_nhds
  obtain ⟨a, -, h, -⟩ := velocity_displacedConormal K (f := fun _ => 0)
    (differentiable_const 0) (fun _ => rfl) hc hv hr
  rw [liouvilleOneForm_apply, h, mul_zero]

/-- **The conormal of a knot shifted by a constant form is not exact**: the Liouville form has no
primitive on it. -/
theorem displacedConormal_not_exact {ε : ℝ} (hε : ε ≠ 0) :
    ¬ ∃ F : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ, ∀ c v (t : ℝ),
      (∀ r, c r ∈ displacedConormal (fun t => K 0 t) fun _ => ε) → HasDerivAt c v t →
        HasDerivAt (F ∘ c) (liouvilleOneForm (c t) ![v]) t := by
  rintro ⟨F, hF⟩
  obtain ⟨T, _, _, h⟩ := exists_isKnotFrame K
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => K 0 t
  let c (t : ℝ) := (γ t, (ε / ‖deriv γ t‖) • T t)
  have hn (t) : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 (h.deriv_ne_zero t)
  have hT (t) : ⟪(ε / ‖deriv γ t‖) • T t, deriv γ t⟫ = ε := by
    have h₁ : ‖T t‖ = 1 := (h.orthonormal t).1 1
    have h₂ : ⟪T t, deriv γ t⟫ = ‖deriv γ t‖ := (congrArg (inner ℝ (T t)) (h.deriv_eq t)).trans
      (by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, h₁, one_pow, mul_one])
    rw [real_inner_smul_left, h₂, div_mul_cancel₀ _ (hn t)]
  have hc (t) : c t ∈ displacedConormal γ fun _ => ε := by
    have h₁ : ⟪γ t, T t⟫ = 0 := (h.orthonormal t).2 (i := 0) (j := 1) (by decide)
    refine ⟨⟨norm_eq_of_mem_sphere _, ?_⟩, t, rfl, hT t⟩
    rw [real_inner_smul_right, h₁, mul_zero]
  have hγ' : Differentiable ℝ (deriv γ) :=
    (contDiff_infty_iff_deriv.1 h.contDiff_curve).2.differentiable (by simp)
  have hd : Differentiable ℝ c := (h.contDiff_curve.differentiable (by simp)).prodMk
    (((differentiable_const ε).div (hγ'.norm ℝ h.deriv_ne_zero) hn).smul
      (h.contDiff_tangent.differentiable (by simp)))
  have hF' (t) : HasDerivAt (F ∘ c) ε t := by
    have h₁ : HasDerivAt γ (deriv c t).1 t := (hd t).hasDerivAt.fst
    have h₂ := hF c _ t hc (hd t).hasDerivAt
    rwa [liouvilleOneForm_apply, ← h₁.deriv, hT] at h₂
  have hp : c (2 * π) = c 0 := by
    have h₁ : γ (2 * π) = γ 0 := h.periodic_curve.eq
    have h₂ : T (2 * π) = T 0 := h.periodic_tangent.eq
    have h₃ : deriv γ (2 * π) = deriv γ 0 := by
      have := deriv_comp_add_const γ (2 * π) 0
      rw [zero_add] at this
      exact this.symm.trans (congrArg (deriv · 0) (funext h.periodic_curve))
    simp only [c, h₁, h₂, h₃]
  obtain ⟨_, -, h₀⟩ := exists_hasDerivAt_eq_zero (mul_pos two_pos pi_pos)
    (fun t _ => (hF' t).continuousAt.continuousWithinAt) (congrArg F hp).symm fun t _ => hF' t
  exact hε h₀

end Lagrangian

end

end ConifoldTransition.CotangentSphereTest
