import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.CobordismProgram.StructuredFamily
import Canon.Lemmas.Bordism.Higher.Cup
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A bordism from nothing to two points

The curves `v^2 = ψ t` of the plane with coordinates `(v, t)`, for a smooth function `ψ` with
simple zeros, are framed families over the line.  For `ψ = 1` they are the two lines `v = ±1`
with opposite framings, an object; for a function that crosses zero at `1/4` and is `1` from
`3/4` on, the part over `[0, 1]` is a bordism to this object from the empty one, which is no
product.
-/

namespace CobordismProgram

open Bundle HigherBord
open scoped ContDiff

noncomputable section

variable {ψ : ℝ → ℝ}

/-- The curve `v^2 = ψ t` over the point. -/
def planeCurve (ψ : ℝ → ℝ) : Set (Total 1 1 0) :=
  {x | x.1 0 ^ 2 = ψ (x.2.1 0)}

/-- The equations of the curve `v^2 = ψ t` in the ambient space. -/
def planeCurveEquation (ψ : ℝ → ℝ) (e : Ambient 1 1 0) : Fin 2 → ℝ :=
  ![e.1 0 ^ 2 - ψ (e.2.1 0), e.2.2 0 - 1]

/-- The equations of the curve are smooth. -/
theorem contDiff_planeCurveEquation (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (planeCurveEquation ψ) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun e : Ambient 1 1 0 => e.1 0 ^ 2 - ψ (e.2.1 0)
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 1 1 0 => e.2.2 0 - 1
    fun_prop

/-- The derivative of the equations of the curve. -/
theorem fderiv_planeCurveEquation (hψ : ContDiff ℝ ∞ ψ) (x e : Ambient 1 1 0) :
    fderiv ℝ (planeCurveEquation ψ) x e =
      ![2 * x.1 0 * e.1 0 - deriv ψ (x.2.1 0) * e.2.1 0, e.2.2 0] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_planeCurveEquation hψ).differentiable (by simp) x) fun i => ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have ht : HasDerivAt (fun s : ℝ => x.2.1 0 + s * e.2.1 0) (e.2.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 0)).const_add (x.2.1 0)
  have hs : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0) (e.2.2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)
  have hc : HasDerivAt (fun s : ℝ => ψ (x.2.1 0 + s * e.2.1 0))
      (deriv ψ (x.2.1 0) * e.2.1 0) 0 :=
    HasDerivAt.comp 0 (by simpa using (hψ.differentiable (by simp) (x.2.1 0)).hasDerivAt) ht
  fin_cases i
  · have h : HasDerivAt
        (fun s : ℝ => (x.1 0 + s * e.1 0) ^ 2 - ψ (x.2.1 0 + s * e.2.1 0))
        (2 * x.1 0 * e.1 0 - deriv ψ (x.2.1 0) * e.2.1 0) 0 :=
      ((hv.pow 2).sub hc).congr_deriv (by norm_num)
    simpa [planeCurveEquation] using h
  · have h : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0 - 1) (e.2.2 0) 0 := hs.sub_const 1
    simpa [planeCurveEquation] using h

/-- Where the zeros of `ψ` are simple the gradient of `v^2 - ψ t` vanishes nowhere on the curve. -/
theorem planeCurve_gradient_pos (h0 : ∀ t, ψ t = 0 → deriv ψ t ≠ 0) {v t : ℝ}
    (h : v ^ 2 = ψ t) : 0 < 4 * v ^ 2 + deriv ψ t ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h' : deriv ψ t ≠ 0 := h0 t (by simpa using h.symm)
    positivity
  · positivity

/-- The equations of the curve are a local equation at each of its points. -/
theorem isLocalEquation_planeCurve (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ t, ψ t = 0 → deriv ψ t ≠ 0)
    {x : Total 1 1 0} (hx : x ∈ planeCurve ψ) :
    IsLocalEquation (Total.toAmbient '' planeCurve ψ) x.toAmbient (planeCurveEquation ψ) := by
  have hD := planeCurve_gradient_pos h0 (v := x.1 0) (t := x.2.1 0) hx
  refine ⟨contDiff_planeCurveEquation hψ, fun y => ?_, Set.univ, isOpen_univ, trivial, ?_⟩
  · let m : ℝ := y 0 / (4 * x.1 0 ^ 2 + deriv ψ (x.2.1 0) ^ 2)
    have hm : m * (4 * x.1 0 ^ 2 + deriv ψ (x.2.1 0) ^ 2) = y 0 := div_mul_cancel₀ _ hD.ne'
    refine ⟨(fun _ => 2 * x.1 0 * m, fun _ => -(deriv ψ (x.2.1 0) * m), fun _ => y 1), ?_⟩
    rw [fderiv_planeCurveEquation hψ]
    funext i
    fin_cases i
    · simp [Total.toAmbient]
      linear_combination hm
    · simp
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := y.2.2.2
      rw [Fin.sum_univ_one] at h
      funext i
      fin_cases i
      · exact sub_eq_zero.2 hy
      · exact sub_eq_zero.2 h
    · intro h
      have h1 : e.2.2 0 = 1 := sub_eq_zero.1 (congrFun h 1)
      exact ⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; exact h1⟩),
        sub_eq_zero.1 (congrFun h 0), rfl⟩

/-- The tangent vectors of the curve. -/
theorem mem_verticalSpace_planeCurve (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ t, ψ t = 0 → deriv ψ t ≠ 0)
    {x : Total 1 1 0} (hx : x ∈ planeCurve ψ) (w : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    w ∈ verticalSpace (planeCurve ψ) x ↔ 2 * x.1 0 * w.1 0 = deriv ψ (x.2.1 0) * w.2 0 := by
  change _ ∈ tangentSpace _ _ ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_planeCurve hψ h0 hx) ⟨x, hx, rfl⟩, LinearMap.mem_ker]
  change fderiv ℝ (planeCurveEquation ψ) x.toAmbient (w.1, w.2, 0) = 0 ↔ _
  rw [fderiv_planeCurveEquation hψ]
  constructor
  · intro h
    have h' := congrFun h 0
    simp [Total.toAmbient] at h'
    linarith
  · intro h
    funext i
    fin_cases i <;> simp [Total.toAmbient, h]

/-- The curve is a family of one-manifolds over the line. -/
theorem isFamily_planeCurve (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ t, ψ t = 0 → deriv ψ t ≠ 0) :
    IsFamily 1 Set.univ (planeCurve ψ) where
  mem_domain _ _ := trivial
  isCompact_inter K _ hK := by
    have hc : Continuous fun q : (Fin 1 → ℝ) × ExtSimplex 0 => ψ (q.1 0) :=
      hψ.continuous.comp ((continuous_apply 0).comp continuous_fst)
    obtain ⟨C, hC⟩ := (hK.image hc).bddAbove
    refine ((isCompact_Icc (a := fun _ : Fin 1 => -(|C| + 1)) (b := fun _ => |C| + 1)).prod
      hK).of_isClosed_subset
      ((isClosed_eq (((continuous_apply 0).comp continuous_fst).pow 2)
        (hc.comp continuous_snd)).inter (hK.isClosed.preimage continuous_snd))
      fun z ⟨hz, hzK⟩ => ⟨?_, hzK⟩
    have h1 : z.1 0 ^ 2 ≤ |C| := (le_of_eq hz).trans ((hC ⟨z.2, hzK, rfl⟩).trans (le_abs_self C))
    constructor <;> intro i <;> rw [Subsingleton.elim i 0] <;>
      nlinarith [sq_nonneg (z.1 0 - 1), sq_nonneg (z.1 0 + 1), abs_nonneg C]
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, planeCurveEquation ψ, by rw [finrank_ambient],
      isLocalEquation_planeCurve hψ h0 hx,
      fun e he => (isLocalEquation_planeCurve hψ h0 hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]

/-- The framing of the curve: a tangent vector `(a, b)` at `(v, t)` goes to `2 v b + ψ' t a`. -/
def planeCurveFraming (ψ : ℝ → ℝ) (q : verticalBundle (planeCurve ψ)) :
    TotalSpace (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) :=
  TotalSpace.mk PUnit.unit fun _ =>
    2 * q.1.1.1 0 * q.1.2.2 0 + deriv ψ (q.1.1.2.1 0) * q.1.2.1 0

/-- The graph of the framed curve `v^2 = ψ t`. -/
def planeCurveGraph (ψ : ℝ → ℝ) :
    Set (GraphInf (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 0) :=
  bundleGraph (planeCurveFraming ψ)

/-- The framed curve is a structured family. -/
theorem isStructuredFamily_planeCurveGraph (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ t, ψ t = 0 → deriv ψ t ≠ 0) :
    IsStructuredFamily (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 Set.univ
      (planeCurveGraph ψ) := by
  refine .of_isFamily (M := planeCurve ψ) (f := planeCurveFraming ψ)
    (isFamily_planeCurve hψ h0) ⟨?_, fun x => ?_⟩ rfl
  · have hd : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    exact (Bundle.Trivial.homeomorphProd PUnit.{1} (Fin 1 → ℝ)).symm.continuous.comp
      (continuous_const.prodMk (continuous_pi fun _ => by fun_prop))
  · have hD := planeCurve_gradient_pos h0 (v := x.1.1 0) (t := x.1.2.1 0) x.2
    let D : ℝ := 4 * x.1.1 0 ^ 2 + deriv ψ (x.1.2.1 0) ^ 2
    let L : verticalSpace (planeCurve ψ) x.1 ≃ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun w _ => 2 * x.1.1 0 * w.1.2 0 + deriv ψ (x.1.2.1 0) * w.1.1 0
        map_add' := fun u w => funext fun _ => by simp; ring
        map_smul' := fun c w => funext fun _ => by simp; ring
        invFun := fun u => ⟨((fun _ => deriv ψ (x.1.2.1 0) * (u 0 / D)),
          fun _ => 2 * x.1.1 0 * (u 0 / D)),
          (mem_verticalSpace_planeCurve hψ h0 x.2 _).2 (by ring)⟩
        left_inv := fun w => by
          have hw := (mem_verticalSpace_planeCurve hψ h0 x.2 _).1 w.2
          refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
          · rw [Subsingleton.elim i 0]
            simp only [D]
            rw [← mul_div_assoc, div_eq_iff hD.ne']
            linear_combination (-2 * x.1.1 0) * hw
          · rw [Subsingleton.elim i 0]
            simp only [D]
            rw [← mul_div_assoc, div_eq_iff hD.ne']
            linear_combination deriv ψ (x.1.2.1 0) * hw
        right_inv := fun u => funext fun i => by
          rw [Subsingleton.elim i 0]
          have hu : D * (u 0 / D) = u 0 := mul_div_cancel₀ _ hD.ne'
          simp only
          linear_combination hu }
    exact ⟨PUnit.unit, L, fun _ => rfl⟩

/-- The graph of the framed curve, spelled out. -/
theorem mem_planeCurveGraph (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ t, ψ t = 0 → deriv ψ t ≠ 0)
    (z : GraphInf (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 0) :
    z ∈ planeCurveGraph ψ ↔ ∃ v a b : ℝ, v ^ 2 = ψ (graphTime z) ∧
      2 * v * a = deriv ψ (graphTime z) * b ∧ z.1.1.1 = extendZero 1 (fun _ => v) ∧
      z.1.2.1 = extendZero 1 (fun _ => a) ∧ z.1.2.2 = (fun _ => b) ∧
      z.2 = TotalSpace.mk PUnit.unit (fun _ => 2 * v * b + deriv ψ (graphTime z) * a) := by
  have hc : ∀ w : Fin 1 → ℝ, w = fun _ => w 0 := fun w =>
    funext fun i => congrArg w (Subsingleton.elim i 0)
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1.1 0, q.1.2.1 0, q.1.2.2 0, q.2.1,
      (mem_verticalSpace_planeCurve hψ h0 q.2.1 _).1 q.2.2, congrArg (extendZero 1) (hc _),
      congrArg (extendZero 1) (hc _), hc _, rfl⟩
  · rintro ⟨v, a, b, hv, hab, h1, h2, h3, h4⟩
    let x : Total 1 1 0 := ((fun _ => v), z.1.1.2)
    have hx : x ∈ planeCurve ψ := hv
    refine ⟨⟨(x, ((fun _ => a), fun _ => b)), hx,
      (mem_verticalSpace_planeCurve hψ h0 hx _).2 hab⟩, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm h3.symm)) h4.symm

/-- A smooth function with one simple zero, at `1/4`, and equal to `1` from `3/4` on. -/
def capProfile (t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * t - 2)) * (4 * t - 1) + Real.smoothTransition (4 * t - 2)

/-- The profile of the cap is smooth. -/
theorem contDiff_capProfile : ContDiff ℝ ∞ capProfile := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (4 * t - 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold capProfile
  fun_prop

/-- The profile of the cap is `4 t - 1` up to `1/2`. -/
theorem capProfile_of_le {t : ℝ} (ht : t ≤ 1 / 2) : capProfile t = 4 * t - 1 := by
  simp [capProfile, Real.smoothTransition.zero_of_nonpos (show 4 * t - 2 ≤ 0 by linarith)]

/-- The profile of the cap is `1` from `3/4` on. -/
theorem capProfile_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : capProfile t = 1 := by
  simp [capProfile, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * t - 2 by linarith)]

/-- From `1/2` on the profile is at least `1`. -/
theorem one_le_capProfile {t : ℝ} (ht : 1 / 2 ≤ t) : 1 ≤ capProfile t := by
  have h1 := Real.smoothTransition.le_one (4 * t - 2)
  have h2 := Real.smoothTransition.nonneg (4 * t - 2)
  unfold capProfile
  nlinarith

/-- The profile of the cap has a simple zero only. -/
theorem deriv_capProfile_ne_zero (t : ℝ) (ht : capProfile t = 0) : deriv capProfile t ≠ 0 := by
  have ht2 : t < 1 / 2 := lt_of_not_ge fun h => by linarith [one_le_capProfile h]
  have he : capProfile =ᶠ[nhds t] fun s => 4 * s - 1 :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds ht2) fun s hs => capProfile_of_le (le_of_lt hs)
  rw [he.deriv_eq]
  simp

/-- After `3/4` the profile has derivative zero. -/
theorem deriv_capProfile_of_gt {t : ℝ} (ht : 3 / 4 < t) : deriv capProfile t = 0 := by
  have he : capProfile =ᶠ[nhds t] fun _ => (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs => capProfile_of_ge (le_of_lt hs)
  rw [he.deriv_eq]
  simp

/-- A non-product morphism with non-empty ends: there are a bordism from an empty object at time
`0` to the object of the two points `±1` at time `1`, framed oppositely, and a point of it at
which the tangent line is horizontal. -/
theorem exists_cap :
    ∃ (A B : CobObj (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 0) (W : Bordism A B),
      (∀ s, A.time s = 0) ∧ (∀ s, B.time s = 1) ∧ A.cylinder = ∅ ∧
      (∀ z, z ∈ B.cylinder ↔ ∃ v b : ℝ, (v = 1 ∨ v = -1) ∧
        z.1.1.1 = extendZero 1 (fun _ => v) ∧ z.1.2.1 = extendZero 1 (fun _ => (0 : ℝ)) ∧
        z.1.2.2 = (fun _ => b) ∧ z.2 = TotalSpace.mk PUnit.unit (fun _ => 2 * v * b)) ∧
      ∃ z ∈ W.graph, z.1.2.2 = 0 ∧ z.2.snd ≠ (0 : Fin 1 → ℝ) := by
  have hc : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ) := contDiff_const
  have hc0 : ∀ t : ℝ, (fun _ : ℝ => (1 : ℝ)) t = 0 → deriv (fun _ : ℝ => (1 : ℝ)) t ≠ 0 :=
    fun _ h => absurd h one_ne_zero
  have hB : ∀ z, z ∈ planeCurveGraph (fun _ => (1 : ℝ)) ↔ ∃ v b : ℝ, (v = 1 ∨ v = -1) ∧
      z.1.1.1 = extendZero 1 (fun _ => v) ∧ z.1.2.1 = extendZero 1 (fun _ => (0 : ℝ)) ∧
      z.1.2.2 = (fun _ => b) ∧ z.2 = TotalSpace.mk PUnit.unit (fun _ => 2 * v * b) := by
    intro z
    rw [mem_planeCurveGraph hc hc0]
    simp only [deriv_const, zero_mul, add_zero, sq_eq_one_iff]
    constructor
    · rintro ⟨v, a, b, hv, hab, h1, h2, h3, h4⟩
      obtain rfl : a = 0 := by rcases hv with rfl | rfl <;> linarith
      exact ⟨v, b, hv, h1, h2, h3, h4⟩
    · rintro ⟨v, b, hv, h1, h2, h3, h4⟩
      exact ⟨v, 0, b, hv, mul_zero _, h1, h2, h3, h4⟩
  let A : CobObj (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 0 :=
    { time := fun _ => 0
      isSmooth_time := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      cylinder := ∅
      translate_mem := fun _ _ hz => hz
      isFamily := IsStructuredFamily.empty _ }
  let B : CobObj (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 0 :=
    { time := fun _ => 1
      isSmooth_time := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
      cylinder := planeCurveGraph fun _ => 1
      translate_mem := fun t z hz => by
        rw [hB] at hz ⊢
        exact hz
      isFamily := isStructuredFamily_planeCurveGraph hc hc0 }
  have hG := isStructuredFamily_planeCurveGraph contDiff_capProfile deriv_capProfile_ne_zero
  have hG' := mem_planeCurveGraph contDiff_capProfile deriv_capProfile_ne_zero
  let W : Bordism A B :=
    { graph := planeCurveGraph capProfile ∩ {z | 0 ≤ graphTime z ∧ graphTime z ≤ 1}
      time_lt := fun _ => one_pos
      time_le_graphTime := fun _ hz => hz.2.1
      graphTime_le_time := fun _ hz => hz.2.2
      collar_left := ⟨fun _ => 1 / 4, continuous_const, fun _ => by norm_num, fun z _ h2 =>
        iff_of_false (fun h => by
          obtain ⟨v, a, b, hv, -⟩ := (hG' z).1 h.1
          have h2' : graphTime z < 1 / 4 := by
            change graphTime z < 0 + 1 / 4 at h2
            linarith
          rw [capProfile_of_le (by linarith)] at hv
          nlinarith [sq_nonneg v]) id⟩
      collar_right := ⟨fun _ => 1 / 4, continuous_const, fun _ => by norm_num, fun z h1 h2 => by
        change graphTime z ≤ 1 at h1
        change 1 - 1 / 4 < graphTime z at h2
        have ht : 3 / 4 < graphTime z := by linarith
        change z ∈ planeCurveGraph capProfile ∩ _ ↔ z ∈ planeCurveGraph fun _ => (1 : ℝ)
        rw [hB, Set.mem_inter_iff, hG', capProfile_of_ge ht.le, deriv_capProfile_of_gt ht]
        simp only [zero_mul, add_zero, sq_eq_one_iff]
        constructor
        · rintro ⟨⟨v, a, b, hv, hab, e1, e2, e3, e4⟩, -⟩
          obtain rfl : a = 0 := by rcases hv with rfl | rfl <;> linarith
          exact ⟨v, b, hv, e1, e2, e3, e4⟩
        · rintro ⟨v, b, hv, e1, e2, e3, e4⟩
          exact ⟨⟨v, 0, b, hv, mul_zero _, e1, e2, e3, e4⟩, by linarith, h1⟩⟩
      isFamily := by
        have h := hG.restrict (isOpen_timeSlab (a := A.time) (b := B.time) continuous_const
          continuous_const) (Set.subset_univ _)
        convert h using 1
        ext z
        exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2⟩⟩ }
  refine ⟨A, B, W, fun _ => rfl, fun _ => rfl, rfl, hB,
    (((extendZero 1 fun _ => (0 : ℝ), fun _ => 1 / 4, ExtSimplex.vertex 0),
      (extendZero 1 fun _ => (1 : ℝ), 0)),
      (TotalSpace.mk' (Fin 1 → ℝ) (E := Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) PUnit.unit
        (fun _ => 4 : Fin 1 → ℝ))), ?_, rfl, ?_⟩
  · have ht : (1 : ℝ) / 4 ≤ 1 / 2 := by norm_num
    have he : capProfile =ᶠ[nhds (1 / 4 : ℝ)] fun s => 4 * s - 1 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds (show (1 : ℝ) / 4 < 1 / 2 by norm_num))
        fun s hs => capProfile_of_le (le_of_lt hs)
    have hd : deriv capProfile (1 / 4) = 4 := by
      rw [he.deriv_eq]
      simp
    refine ⟨(hG' _).2 ⟨0, 1, 0, ?_, ?_, rfl, rfl, rfl, ?_⟩, ?_, ?_⟩
    · change (0 : ℝ) ^ 2 = capProfile (1 / 4)
      rw [capProfile_of_le ht]
      norm_num
    · simp
    · refine congrArg (TotalSpace.mk PUnit.unit) (funext fun _ => ?_)
      change (4 : ℝ) = 2 * 0 * 0 + deriv capProfile (1 / 4) * 1
      rw [hd]
      ring
    · change (0 : ℝ) ≤ 1 / 4
      norm_num
    · change (1 : ℝ) / 4 ≤ 1
      norm_num
  · intro h
    have h0 : (4 : ℝ) = 0 := congrFun h 0
    norm_num at h0

end

end CobordismProgram
