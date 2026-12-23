/-
A contact form on the three-torus whose closed Reeb orbits come in families.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Lemmas.Manifold3.ReebVector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A degenerate contact form on the three-torus

The form `cos (2 π z) dx - sin (2 π z) dy` on the torus `ℝ³ / ℤ³` is a positive contact form with
Reeb vector `(cos (2 π z), - sin (2 π z), 0)`.  All trajectories at the height zero are closed, so
the Reeb dynamics is degenerate.  No orbit winds in the direction of `z`.

## Main definitions

* `EmbeddedContact.TorusForm.torusForm`: the form.

## Main results

* `EmbeddedContact.TorusForm.not_isNondegenerateReeb`
* `EmbeddedContact.TorusForm.exists_forall_not_hasOrbitSetClass`: a class without orbit sets.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Module Manifold3

noncomputable section

namespace EmbeddedContact.TorusForm

open Manifold (FlatTorus)
open Manifold3.RadialForm (Space3 dx form dx_apply form_apply)

/-- The three-torus. -/
abbrev T3 : Type := FlatTorus 3

/-- The coefficients of the form upstairs. -/
def coeff : Fin 3 → Space3 → ℝ :=
  ![fun p => Real.cos (2 * π * p 2), fun p => -Real.sin (2 * π * p 2), fun _ => 0]

/-- The form on the torus. -/
def torusForm : (q : T3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℝ := fun q =>
  show Space3 [⋀^Fin 1]→L[ℝ] ℝ from form coeff (FlatTorus.lift q)

/-- The angle of the height of the chosen representative, modulo a full turn. -/
theorem exists_two_pi_mul_eq (p : Space3) :
    ∃ n : ℤ, 2 * π * p 2 = 2 * π * FlatTorus.lift (FlatTorus.proj p) 2 + n * (2 * π) := by
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 (FlatTorus.proj_lift (FlatTorus.proj p)) 2
  exact ⟨n, by rw [← hn]; ring⟩

/-- The form upstairs. -/
theorem pullback_torusForm : FlatTorus.pullback torusForm = form coeff := by
  funext p
  obtain ⟨n, e⟩ := exists_two_pi_mul_eq p
  have h : ∀ i, coeff i (FlatTorus.lift (FlatTorus.proj p)) = coeff i p := fun i => by
    fin_cases i <;> simp [coeff, e]
  show form coeff (FlatTorus.lift (FlatTorus.proj p)) = form coeff p
  simp only [form, h]

/-- The value of the form. -/
theorem torusForm_proj (p v : Space3) : torusForm (FlatTorus.proj p) (fun _ => v) =
    Real.cos (2 * π * p 2) * v 0 - Real.sin (2 * π * p 2) * v 1 := by
  have e : (fun _ => v) = (![v] : Fin 1 → Space3) := by
    funext i
    fin_cases i
    rfl
  refine (congrArg (fun θ : Space3 [⋀^Fin 1]→L[ℝ] ℝ => θ fun _ => v)
    (congrFun pullback_torusForm p)).trans ?_
  rw [e, form_apply]
  simp [coeff]
  ring

/-- The form is smooth. -/
theorem isSmoothForm_torusForm : Manifold.IsSmoothForm (𝓡 3) torusForm := by
  rw [FlatTorus.isSmoothForm_iff, pullback_torusForm]
  show ContDiff ℝ ∞ fun p : Space3 => ∑ i, coeff i p • dx i
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.smul (f := fun p : Space3 => coeff i p) (g := fun _ : Space3 => dx i) ?_
    contDiff_const
  fin_cases i <;> simp [coeff] <;> fun_prop

/-- The exterior derivative of the form. -/
theorem extDeriv_torusForm (p u v : Space3) :
    Manifold.extDeriv (𝓡 3) torusForm (FlatTorus.proj p) ![u, v] =
      2 * π * (Real.sin (2 * π * p 2) * (u 0 * v 2 - u 2 * v 0) +
        Real.cos (2 * π * p 2) * (u 1 * v 2 - u 2 * v 1)) := by
  have h2 : HasFDerivAt (fun p : Space3 => 2 * π * p 2)
      ((2 * π) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ)) p :=
    ((EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt).const_mul (2 * π)
  have hc0 := h2.cos.smul_const (dx 0)
  have hc1 := h2.sin.fun_neg.smul_const (dx 1)
  have h : HasFDerivAt (form coeff) _ p := (hc0.fun_add hc1).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by
      simp only [form, coeff, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_smul, add_zero])
  refine (congrArg (fun θ : Space3 [⋀^Fin 2]→L[ℝ] ℝ => θ ![u, v])
    ((congrFun (FlatTorus.pullback_extDeriv torusForm) p).trans
      (congrArg (fun θ => _root_.extDeriv θ p) pullback_torusForm))).trans ?_
  rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, h.fderiv]
  simp [dx_apply]
  ring

/-- The form is a positive contact form. -/
theorem isContactForm_torusForm : IsContactForm (FlatTorus.orientation 3) torusForm := by
  refine ⟨isSmoothForm_torusForm, fun q b hb => ?_⟩
  obtain ⟨p, rfl⟩ := FlatTorus.proj_surjective q
  have hdet := (Manifold.orientation_eq_euclidean_iff (show Basis _ ℝ Space3 from b)
    (0 : Space3)).1 hb
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply] at hdet
  set i : Fin 3 → Fin (finrank ℝ Space3) := fun j => finCongr finrank_euclideanSpace_fin.symm j
  have hv : (fun j => b (i j)) = ![b (i 0), b (i 1), b (i 2)] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  have h1 : ∀ d : Space3, (![d] : Fin 1 → Space3) = fun _ => d := fun d => by
    funext j
    fin_cases j
    rfl
  have hw := Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := T3) (ContinuousLinearMap.mul ℝ ℝ)
    torusForm (Manifold.extDeriv (𝓡 3) torusForm) (FlatTorus.proj p) (b (i 0)) (b (i 1)) (b (i 2))
  simp only [ContinuousLinearMap.mul_apply'] at hw
  rw [hw]
  have pos : ∀ u v w : Space3,
      0 < u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 + v 0 * w 1 * u 2 +
        w 0 * u 1 * v 2 - w 0 * v 1 * u 2 →
      0 < torusForm (FlatTorus.proj p) (![u] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) torusForm (FlatTorus.proj p) ![v, w] -
        torusForm (FlatTorus.proj p) (![v] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) torusForm (FlatTorus.proj p) ![u, w] +
        torusForm (FlatTorus.proj p) (![w] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) torusForm (FlatTorus.proj p) ![u, v] := by
    intro u v w h
    rw [h1 u, h1 v, h1 w, torusForm_proj, torusForm_proj, torusForm_proj, extDeriv_torusForm,
      extDeriv_torusForm, extDeriv_torusForm]
    refine lt_of_lt_of_eq (mul_pos Real.two_pi_pos h) ?_
    linear_combination (-(2 * π) * (u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 +
      v 0 * w 1 * u 2 + w 0 * u 1 * v 2 - w 0 * v 1 * u 2)) * Real.sin_sq_add_cos_sq (2 * π * p 2)
  exact pos _ _ _ hdet

/-- The Reeb vector upstairs. -/
def reebVector (p : Space3) : Space3 := !₂[Real.cos (2 * π * p 2), -Real.sin (2 * π * p 2), 0]

/-- The Reeb vector of the form. -/
theorem isReebVector_iff (p v : Space3) :
    IsReebVector torusForm (FlatTorus.proj p) v ↔ v = reebVector p := by
  have hc := Real.sin_sq_add_cos_sq (2 * π * p 2)
  constructor
  · intro hv
    have h0 := (torusForm_proj p v).symm.trans hv.1
    have h := fun w : Space3 => (extDeriv_torusForm p v w).symm.trans (hv.2 w)
    have h1 : Real.sin (2 * π * p 2) * v 0 + Real.cos (2 * π * p 2) * v 1 = 0 := by
      simpa [Real.pi_ne_zero] using h (EuclideanSpace.single 2 1)
    have h2 : v 2 = 0 := by
      have := h !₂[Real.sin (2 * π * p 2), Real.cos (2 * π * p 2), 0]
      simp [Real.pi_ne_zero] at this
      linear_combination -this - v 2 * hc
    ext i
    fin_cases i <;> simp [reebVector]
    · linear_combination Real.cos (2 * π * p 2) * h0 + Real.sin (2 * π * p 2) * h1 - v 0 * hc
    · linear_combination (-Real.sin (2 * π * p 2)) * h0 + Real.cos (2 * π * p 2) * h1 - v 1 * hc
    · exact h2
  · rintro rfl
    refine ⟨(torusForm_proj p _).trans ?_, fun w => (extDeriv_torusForm p _ w).trans ?_⟩
    · simp [reebVector]
      linear_combination hc
    · simp [reebVector]
      ring

/-! ### A compatible structure -/

/-- The structure upstairs: a quarter turn of the contact plane. -/
def structureUpstairs (p : Space3) : Space3 →L[ℝ] Space3 :=
  (Real.sin (2 * π * p 2) • EuclideanSpace.proj (0 : Fin 3) +
      Real.cos (2 * π * p 2) • EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single 2 1 : Space3) -
  (Real.sin (2 * π * p 2) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 0 1 : Space3) +
    Real.cos (2 * π * p 2) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 1 1 : Space3))

/-- The structure on the torus. -/
def structureMap (q : T3) : TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q :=
  show Space3 →L[ℝ] Space3 from structureUpstairs (FlatTorus.lift q)

/-- The structure at a projected point is the structure upstairs. -/
theorem structureMap_proj (p : Space3) :
    (structureMap (FlatTorus.proj p) : Space3 →L[ℝ] Space3) = structureUpstairs p := by
  obtain ⟨n, e⟩ := exists_two_pi_mul_eq p
  show structureUpstairs (FlatTorus.lift (FlatTorus.proj p)) = structureUpstairs p
  simp only [structureUpstairs, e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- The structure on a vector. -/
theorem structureMap_apply (p v : Space3) :
    (structureMap (FlatTorus.proj p) v : Space3) =
      !₂[-(Real.sin (2 * π * p 2) * v 2), -(Real.cos (2 * π * p 2) * v 2),
        Real.sin (2 * π * p 2) * v 0 + Real.cos (2 * π * p 2) * v 1] := by
  refine (congrArg (fun L : Space3 →L[ℝ] Space3 => L v) (structureMap_proj p)).trans ?_
  ext i
  fin_cases i <;> simp [structureUpstairs]

/-- The structure kills the Reeb vector. -/
theorem structureMap_eq_zero (p v : Space3) (hv : IsReebVector torusForm (FlatTorus.proj p) v) :
    (structureMap (FlatTorus.proj p) v : Space3) = 0 := by
  have h0 : (!₂[-(Real.sin (2 * π * p 2) * v 2), -(Real.cos (2 * π * p 2) * v 2),
      Real.sin (2 * π * p 2) * v 0 + Real.cos (2 * π * p 2) * v 1] : Space3) = 0 := by
    rw [(isReebVector_iff p v).1 hv]
    ext i
    fin_cases i <;> simp [reebVector]
    ring
  exact (structureMap_apply p v).trans h0

/-- The structure has values in the contact planes. -/
theorem torusForm_structureMap (p v : Space3) :
    torusForm (FlatTorus.proj p) (fun _ => structureMap (FlatTorus.proj p) v) = 0 := by
  refine (torusForm_proj p _).trans ?_
  have e := fun i => congrArg (fun u : Space3 => u i) (structureMap_apply p v)
  simp only at e
  erw [e 0, e 1]
  simp
  ring

/-- The structure squares to minus one on the contact planes. -/
theorem structureMap_structureMap (p v : Space3)
    (hv : torusForm (FlatTorus.proj p) (fun _ => v) = 0) :
    (structureMap (FlatTorus.proj p) (structureMap (FlatTorus.proj p) v) : Space3) = -v := by
  have h := (torusForm_proj p v).symm.trans hv
  have hc := Real.sin_sq_add_cos_sq (2 * π * p 2)
  have key : ∀ u : Space3, (structureMap (FlatTorus.proj p) v : Space3) = u →
      (!₂[-(Real.sin (2 * π * p 2) * u 2), -(Real.cos (2 * π * p 2) * u 2),
        Real.sin (2 * π * p 2) * u 0 + Real.cos (2 * π * p 2) * u 1] : Space3) = -v := by
    intro u hu
    obtain rfl := hu.symm.trans (structureMap_apply p v)
    ext i
    fin_cases i <;> simp
    · linear_combination (-Real.cos (2 * π * p 2)) * h + v 0 * hc
    · linear_combination Real.sin (2 * π * p 2) * h + v 1 * hc
    · linear_combination -v 2 * hc
  exact (structureMap_apply p _).trans (key _ rfl)

/-- The structure is positive on the contact planes. -/
theorem extDeriv_structureMap_pos (p v : Space3)
    (hv : torusForm (FlatTorus.proj p) (fun _ => v) = 0) (hne : v ≠ 0) :
    0 < Manifold.extDeriv (𝓡 3) torusForm (FlatTorus.proj p)
      ![v, structureMap (FlatTorus.proj p) v] := by
  have h := (torusForm_proj p v).symm.trans hv
  have hc := Real.sin_sq_add_cos_sq (2 * π * p 2)
  refine lt_of_lt_of_eq ?_ (extDeriv_torusForm p v _).symm
  have e := fun i => congrArg (fun u : Space3 => u i) (structureMap_apply p v)
  simp only at e
  erw [e 0, e 1, e 2]
  refine mul_pos Real.two_pi_pos ?_
  simp
  set a := Real.sin (2 * π * p 2) * v 0 + Real.cos (2 * π * p 2) * v 1
  by_contra hle
  have hle' : a ^ 2 + v 2 ^ 2 ≤ 0 := by
    linear_combination (not_lt.1 hle) - v 2 ^ 2 * hc
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg (v 2)]
  refine hne ?_
  ext i
  fin_cases i
  · show v 0 = 0
    linear_combination Real.sin (2 * π * p 2) * ha + Real.cos (2 * π * p 2) * h - v 0 * hc
  · show v 1 = 0
    linear_combination Real.cos (2 * π * p 2) * ha - Real.sin (2 * π * p 2) * h - v 1 * hc
  · exact h2

/-- The structure is compatible with the form. -/
theorem isCompatibleStructure_structureMap : IsCompatibleStructure torusForm structureMap := by
  refine ⟨fun x₀ => ?_, fun x v hv => ?_, fun x v => ?_, fun x v hv => ?_⟩
  · have hsm : ContDiff ℝ ∞ structureUpstairs := by
      unfold structureUpstairs
      fun_prop
    refine hsm.contDiffOn.congr fun z hz => ?_
    have key : ∀ w : T3, w = FlatTorus.proj z → w ∈ (extChartAt (𝓡 3) x₀).source →
        (tangentCoordChange (𝓡 3) w x₀ w).comp
          ((show Space3 →L[ℝ] Space3 from structureMap w).comp
            (tangentCoordChange (𝓡 3) x₀ w w)) = structureUpstairs z := by
      rintro w rfl h
      rw [FlatTorus.tangentCoordChange_eq_id (mem_extChartAt_source _) h,
        FlatTorus.tangentCoordChange_eq_id h (mem_extChartAt_source _)]
      exact structureMap_proj z
    exact key _ (FlatTorus.extChartAt_symm_apply x₀ z) ((extChartAt (𝓡 3) x₀).map_target hz)
  · obtain ⟨p, rfl⟩ := FlatTorus.proj_surjective x
    exact structureMap_eq_zero p v hv
  · obtain ⟨p, rfl⟩ := FlatTorus.proj_surjective x
    exact torusForm_structureMap p v
  · obtain ⟨p, rfl⟩ := FlatTorus.proj_surjective x
    exact ⟨structureMap_structureMap p v hv, extDeriv_structureMap_pos p v hv⟩

/-! ### The Reeb flow -/

/-- The Reeb vector depends on the height only, and lies in the plane. -/
theorem reebVector_add (p : Space3) (t : ℝ) : reebVector (p + t • reebVector p) = reebVector p := by
  have h : (p + t • reebVector p) 2 = p 2 := by simp [reebVector]
  simp only [reebVector] at h ⊢
  rw [h]

/-- The Reeb flow. -/
def flow (t : ℝ) (q : T3) : T3 :=
  FlatTorus.proj (FlatTorus.lift q + t • reebVector (FlatTorus.lift q))

/-- The Reeb flow upstairs is a translation on every line. -/
theorem flow_proj (t : ℝ) (p : Space3) :
    flow t (FlatTorus.proj p) = FlatTorus.proj (p + t • reebVector p) := by
  obtain ⟨n, e⟩ := exists_two_pi_mul_eq p
  have h : reebVector (FlatTorus.lift (FlatTorus.proj p)) = reebVector p := by
    simp only [reebVector, e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  rw [flow, h, FlatTorus.proj_add, FlatTorus.proj_lift, FlatTorus.proj_add]

/-- The velocity of a line. -/
theorem hasMFDerivAt_line (p v : Space3) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => FlatTorus.proj (p + t • v)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  have hp := ((FlatTorus.contMDiff_proj 1).mdifferentiable one_ne_zero (p + t • v)).hasMFDerivAt
  rw [FlatTorus.mfderiv_proj] at hp
  refine (hp.comp t
    (((hasDerivAt_id t).smul_const v).const_add p).hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
  exact ContinuousLinearMap.ext_ring (one_smul ℝ ((1 : ℝ) • v))

/-- The flow is the Reeb flow. -/
theorem isReebFlow_flow : IsReebFlow torusForm flow := by
  refine ⟨fun r => ?_, fun q => ?_, fun q => ?_⟩
  · have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × Space3) ∞
        (fun x : ℝ × T3 => (x.1, extChartAt (𝓡 3) r.2 x.2)) r :=
      contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp r contMDiffAt_snd)
    have hR : ContDiff ℝ ∞ fun x : ℝ × Space3 => reebVector x.2 := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp [reebVector] <;> fun_prop
    have hF : ContDiff ℝ ∞ fun x : ℝ × Space3 => x.2 + x.1 • reebVector x.2 := by fun_prop
    refine (((FlatTorus.contMDiff_proj ∞).comp hF.contMDiff).contMDiffAt.comp r
      hc).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto r).eventually
      (extChartAt_source_mem_nhds (I := 𝓡 3) r.2)] with x hx
    exact (congrArg (flow x.1) (FlatTorus.proj_extChartAt r.2 hx).symm).trans (flow_proj _ _)
  · rw [flow, zero_smul, add_zero, FlatTorus.proj_lift]
  · refine ⟨fun t => (hasMFDerivAt_line _ _ t).mdifferentiableAt, fun t => ?_⟩
    have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => flow t q) t = _ := (hasMFDerivAt_line _ _ t).mfderiv
    rw [h]
    exact (isReebVector_iff _ _).2 ((one_smul ℝ _).trans (reebVector_add _ t).symm)

/-- **The form is degenerate**: all trajectories at the height zero are closed. -/
theorem not_isNondegenerateReeb : ¬ IsNondegenerateReeb torusForm := by
  rintro ⟨φ, hφ, h⟩
  obtain rfl := Reeb.flow_unique isContactForm_torusForm hφ isReebFlow_flow
  let e : Space3 := EuclideanSpace.single 1 1
  have hc : ∀ s : ℝ, flow 1 (FlatTorus.proj (0 + s • e)) = FlatTorus.proj (0 + s • e) := fun s => by
    have hR : reebVector (0 + s • e) = EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [reebVector, e]
    rw [flow_proj, hR, one_smul, FlatTorus.proj_add_single_one]
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (flow 1) :=
    isReebFlow_flow.1.comp (contMDiff_const (c := (1 : ℝ)).prodMk contMDiff_id)
  have hd := ((hs.mdifferentiable (by simp)
    (FlatTorus.proj (0 + (0 : ℝ) • e))).hasMFDerivAt.comp 0
      (hasMFDerivAt_line 0 e 0)).congr_of_eventuallyEq (Eventually.of_forall fun s => (hc s).symm)
  have h1 : flowDifferential flow 1 (FlatTorus.proj (0 + (0 : ℝ) • e)) e = e := by
    have h2 := congrArg (fun L : ℝ →L[ℝ] Space3 => L 1)
      (hd.mfderiv.symm.trans (hasMFDerivAt_line 0 e 0).mfderiv)
    have h3 : flowDifferential flow 1 (FlatTorus.proj (0 + (0 : ℝ) • e)) ((1 : ℝ) • e) =
      (1 : ℝ) • e := h2
    rwa [one_smul] at h3
  have h0 := h _ 1 one_ne_zero (hc 0) e ((torusForm_proj _ e).trans (by simp [e])) h1
  simpa [e] using congrArg (fun v : Space3 => v 1) h0

/-! ### Classes of orbits -/

/-- The height as a point of the unit circle. -/
def height : C(T3, Circle) :=
  (⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ : C(UnitAddCircle, Circle)).comp
    ⟨fun q : T3 => q 2, continuous_apply (A := fun _ : Fin 3 => UnitAddCircle) 2⟩

/-- The height of a projected point. -/
theorem coe_height_proj (p : Space3) :
    (height (FlatTorus.proj p) : ℂ) = Complex.exp (2 * π * p 2 * Complex.I) := by
  show ((AddCircle.toCircle (p 2 : UnitAddCircle) : Circle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp

/-- The flow keeps the height. -/
theorem height_flow (t : ℝ) (q : T3) : height (flow t q) = height q := by
  obtain ⟨p, rfl⟩ := FlatTorus.proj_surjective q
  refine Subtype.ext ?_
  rw [flow_proj, coe_height_proj, coe_height_proj]
  simp [reebVector]

/-- First homology of the torus. -/
abbrev TorusH1 : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of T3)

/-- The number of turns in the third direction. -/
theorem exists_winding : ∃ w : TorusH1 →+ ℤ,
    AlgebraicTopology.IsWindingHom (fun q : T3 => (height q : ℂ)) w := by
  obtain ⟨e, he⟩ := AlgebraicTopology.exists_addEquiv_isWindingHom_circle
  exact ⟨_, he.comp_continuousMap height⟩

/-- Closed orbits do not wind in the third direction. -/
theorem winding_eq_zero {w : TorusH1 →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom (fun q : T3 => (height q : ℂ)) w) {m : Set T3 →₀ ℕ}
    {Γ : TorusH1} (h : HasOrbitSetClass torusForm m Γ) : w Γ = 0 := by
  obtain ⟨f, hf, rfl⟩ := h
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun C hC => ?_
  obtain ⟨γ, T, σ, hγ, -, hσ, hh⟩ := hf C hC
  have hflow := Reeb.trajectory_eq isContactForm_torusForm isReebFlow_flow hγ.2.1
    (isReebFlow_flow.2.2 (γ 0)) (t₀ := 0) (isReebFlow_flow.2.1 _).symm
  have hh' : ∀ s, height (σ s) = height (γ 0) := fun s =>
    (congrArg height ((hσ s).trans (congrFun hflow _))).trans (height_flow _ _)
  obtain ⟨p, hp⟩ := FlatTorus.proj_surjective (γ 0)
  have h1 := hw.2.2 σ (ContinuousMap.const _ (p 2)) ?_ fun s => ?_
  · rw [hh] at h1
    have h2 : w (f C) = 0 := by simpa using h1
    rw [map_nsmul, h2, smul_zero]
  · rw [hσ, hσ]
    simpa using (hγ.2.2.1 0).symm
  · refine (congrArg (fun z : Circle => (z : ℂ)) ((hh' s).trans (congrArg height hp.symm))).trans ?_
    exact (coe_height_proj p).trans (by simp)

/-- **The class of the circle in the third direction is that of no orbit set.** -/
theorem exists_forall_not_hasOrbitSetClass :
    ∃ Γ : TorusH1, ∀ m : Set T3 →₀ ℕ, ¬ HasOrbitSetClass torusForm m Γ := by
  obtain ⟨w, hw⟩ := exists_winding
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun x => (x : Fin 2 → ℝ) 1, (continuous_apply 1).comp continuous_subtype_val⟩
  let σ : C(stdSimplex ℝ (Fin 2), T3) :=
    ⟨fun x => FlatTorus.proj (θ x • EuclideanSpace.single 2 1), FlatTorus.continuous_proj.comp
      (θ.continuous.smul continuous_const)⟩
  refine ⟨AlgebraicTopology.cycleClass ℤ (AlgebraicTopology.singularChainComplexB ℤ T3) 1
    (AlgebraicTopology.singularChainComplexB.ofSimplex ℤ 1 σ), fun m hm => ?_⟩
  have h1 := hw.2.2 σ θ ?_ fun x => ?_
  · rw [winding_eq_zero hw hm] at h1
    simp [θ] at h1
  · refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [θ]⟩
  · exact (coe_height_proj _).trans (by simp)

end EmbeddedContact.TorusForm

end
