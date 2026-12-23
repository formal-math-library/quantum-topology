/-
Twists of the rotations of normal planes at an interior point of a curve.
-/
import Canon.Lemmas.BareCurves.Linear.AntiPart
import Canon.Lemmas.BareCurves.Linear.RotationPath
import Canon.Lemmas.Manifold.EquationSystem

/-!
# Twists at an interior point

A rotation `I` of the normal planes of a holomorphic curve splits them into the lines `I = J` and
`I = -J`.  A function with a simple zero at an interior point connects the two lines, and this gives
another rotation, whose line `I = J` is twisted once at the point.  The equations of the path that
connects the operators of both rotations have source terms near the point.  Their solutions are
holomorphic after a correction near the point.

## Main definitions

* `BareCurves.PointTwist J u I`: the data for the twist.
* `BareCurves.PointTwist.source`: the source terms.

## Main result

* `BareCurves.PointTwist.exists_correction`: solutions are holomorphic after a correction.
-/

open Manifold SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Data for the twist of a rotation `I` of the normal planes of `u` at an interior point.  Outside
the neighbourhood the function `coord` may have more zeros, as it must on a closed surface. -/
structure PointTwist (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (u : S → X)
    (I : S → E →L[ℝ] E) where
  /-- The point. -/
  point : S
  /-- A neighbourhood of the point. -/
  part : Set S
  /-- Fields on which the rotation is `J` and `-J`. -/
  frame : Fin 2 → S → E
  /-- The coefficients of vectors in these fields. -/
  coeff : S → E →L[ℝ] (Fin 2 → ℂ)
  /-- A function with a simple zero at the point, and no other zero in the neighbourhood. -/
  coord : S → ℂ
  /-- A function with support in the neighbourhood. -/
  cut : S → ℝ
  isOpen_part : IsOpen part
  part_subset : part ⊆ (𝓡∂ 2).interior S
  isSmoothAlong_frame : ∀ k, IsSmoothAlong u (frame k)
  turn_frame : ∀ p, I p (frame 0 p) = structureAt J (u p) (frame 0 p) ∧
    I p (frame 1 p) = -structureAt J (u p) (frame 1 p)
  contMDiff_coeff : ∀ w, IsSmoothAlong u w →
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun p => coeff p (w p)
  coeff_turn : ∀ p v, coeff p (I p v) = ![Complex.I * coeff p v 0, -(Complex.I * coeff p v 1)]
  coeff_pairMap : ∀ p ∈ part, ∀ z, coeff p (pairMap J u frame p z) = z
  pairMap_coeff : ∀ p ∈ part, ∀ v, pairMap J u frame p (coeff p v) = -I p (I p v)
  contMDiff_coord : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ coord
  coord_eq_zero_iff : ∀ p ∈ part, coord p = 0 ↔ p = point
  antiPart_coord : ∀ p ∈ part, antiPart coord p = 0
  exists_quotient : ∀ f, IsHolomorphicFunctionOn f part → ∃ k, IsHolomorphicFunctionOn k part ∧
    ∀ p ∈ part, f p - f point = coord p * k p
  contMDiff_cut : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ cut
  tsupport_cut : tsupport cut ⊆ part
  cut_eq_one : ∀ᶠ p in 𝓝 point, cut p = 1

namespace PointTwist

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}
  {I : S → E →L[ℝ] E} (T : PointTwist J u I) {p : S}

/-- The inverse of the coordinate, cut off at the point. -/
def inv (p : S) : ℂ := (1 - T.cut p) / T.coord p

/-- The antilinear part of the differential of this function, near the point. -/
def form (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  -(T.coord p)⁻¹ • antiPart (fun q => (T.cut q : ℂ)) p

theorem point_mem : T.point ∈ T.part :=
  T.tsupport_cut (subset_tsupport _ (by simp [T.cut_eq_one.self_of_nhds]))

theorem coord_point : T.coord T.point = 0 := (T.coord_eq_zero_iff _ T.point_mem).2 rfl

theorem coord_ne_zero (hp : p ∈ T.part) (hp' : p ≠ T.point) : T.coord p ≠ 0 :=
  fun h => hp' ((T.coord_eq_zero_iff p hp).1 h)

theorem coord_mul_inv (hp : p ∈ T.part) : T.coord p * T.inv p = 1 - T.cut p := by
  by_cases hp' : p = T.point
  · rw [hp', T.coord_point, T.cut_eq_one.self_of_nhds]
    simp
  · exact mul_div_cancel₀ _ (T.coord_ne_zero hp hp')

theorem contMDiff_cut_complex : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => (T.cut p : ℂ) :=
  Complex.ofRealCLM.contDiff.contMDiff.comp T.contMDiff_cut

theorem eventually_inv_eq_zero : ∀ᶠ q in 𝓝 T.point, T.inv q = 0 := by
  filter_upwards [T.cut_eq_one] with q hq
  simp [inv, hq]

theorem contMDiffAt_inv (h : T.coord p = 0 → p = T.point) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ T.inv p := by
  by_cases hp : p = T.point
  · exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hp ▸ T.eventually_inv_eq_zero)
  · exact (Manifold.contMDiffAt_complex_mul (contMDiffAt_const.sub (T.contMDiff_cut_complex p))
      (Manifold.contMDiffAt_complex_inv (T.contMDiff_coord p) (mt h hp))
      ).congr_of_eventuallyEq (.of_forall fun q => div_eq_mul_inv _ _)

theorem hasAntiPartAt_cut (hp : p ∈ T.part) (v : EuclideanSpace ℝ (Fin 2)) :
    HasAntiPartAt (fun q => (T.cut q : ℂ)) p v (-T.coord p * T.form p v) := by
  refine ⟨(T.contMDiff_cut_complex p).mdifferentiableAt (by simp), ?_⟩
  by_cases hp' : p = T.point
  · rw [antiPart_congr (g := fun _ => 1), antiPart_const, hp', T.coord_point, neg_zero, zero_mul]
    · rfl
    · rw [hp']
      filter_upwards [T.cut_eq_one] with q hq
      simp [hq]
  · simp [form, T.coord_ne_zero hp hp']

theorem hasAntiPartAt_coord (hp : p ∈ T.part) (v : EuclideanSpace ℝ (Fin 2)) :
    HasAntiPartAt T.coord p v 0 :=
  ⟨(T.contMDiff_coord p).mdifferentiableAt (by simp), by rw [T.antiPart_coord p hp, zero_apply]⟩

theorem form_eq_zero (hp : p ∉ tsupport T.cut) : T.form p = 0 := by
  have h : antiPart (fun q => (T.cut q : ℂ)) p = 0 := by
    rw [antiPart_congr (g := fun _ => 0), antiPart_const]
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
    simp [hq]
  ext v
  simp [form, h]

/-- The form is the antilinear part of the differential of the cut off inverse. -/
theorem hasAntiPartAt_inv (hp : p ∈ T.part) (v : EuclideanSpace ℝ (Fin 2)) :
    HasAntiPartAt T.inv p v (T.form p v) := by
  have h := HasAntiPartAt.of_contMDiffAt (v := v) (T.contMDiffAt_inv (T.coord_eq_zero_iff p hp).1)
  refine ⟨h.1, ?_⟩
  by_cases hp' : p = T.point
  · rw [hp', antiPart_congr T.eventually_inv_eq_zero, antiPart_const]
    simp [form, T.coord_point]
  have h1 := ((T.hasAntiPartAt_cut hp v).add ((T.hasAntiPartAt_coord hp v).mul h)).2
  have h2 : (fun q => (T.cut q : ℂ) + T.coord q * T.inv q) =ᶠ[𝓝 p] fun _ => 1 :=
    Filter.mem_of_superset (T.isOpen_part.mem_nhds hp) fun q hq => by
      simp [T.coord_mul_inv hq]
  rw [antiPart_congr h2, antiPart_const, zero_apply] at h1
  exact mul_left_cancel₀ (T.coord_ne_zero hp hp') (by linear_combination -h1)

/-- The right-hand sides of the equations that connect the two rotations, in coordinates. -/
def source (t : ℝ) (β : ℂ) (x : Fin 2 → ℂ) (p : S) : Fin 2 → ℂ :=
  let r : ℂ := 1 - t ^ 2 * (1 - T.cut p)
  let s := t * (t * T.coord p * x 0 + r * x 1) + β
  ![t * x 1 + r * s, -(t * T.coord p * s)]

/-- **Solutions of the equations of the family** are holomorphic after a correction near the point,
if a linear condition at the point is satisfied. -/
theorem exists_correction {t : ℝ} {β : ℂ} {x : S → Fin 2 → ℂ}
    (hx : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ x)
    (h : ∀ p ∈ T.part, ∀ v, dbar x p v = T.form p v • T.source t β (x p) p)
    (h0 : t * (2 - t ^ 2) * x T.point 1 + (1 - t ^ 2) * β = 0) :
    ∃ y : S → Fin 2 → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ y ∧ (∀ p ∉ tsupport T.cut, y p = 0) ∧
      (∀ p ∈ T.part, ∀ v, dbar (x + y) p v = 0) ∧ ((∀ p ∈ T.part, x p + y p = 0) →
        β = 0 ∧ ∀ p ∈ T.part, p ≠ T.point → x p = 0) := by
  have hxk (k : Fin 2) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun q => x q k := contMDiff_pi_space.1 hx k
  have hχ {p} (hp : p ∈ T.part) := T.hasAntiPartAt_cut hp
  have hg {p} (hp : p ∈ T.part) := T.hasAntiPartAt_coord hp
  have hP {p} (hp : p ∈ T.part) := T.hasAntiPartAt_inv hp
  have hx0 {p} (hp : p ∈ T.part) (v) (k : Fin 2) :
      HasAntiPartAt (fun q => x q k) p v (T.form p v * T.source t β (x p) p k) := by
    have h1 := HasAntiPartAt.of_contMDiffAt (v := v) (hxk k p)
    rwa [← dbar_apply (hx.mdifferentiable (by simp) p), h p hp] at h1
  have hc {p : S} {v} (c : ℂ) : HasAntiPartAt (fun _ => c) p v 0 := .const c
  have hm {f f' : S → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
      (hf' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f') : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun q => f q * f' q :=
    fun p => Manifold.contMDiffAt_complex_mul (hf p) (hf' p)
  have hcs (c : ℂ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun _ : S => c := contMDiff_const
  let H (p : S) : ℂ := t * (T.coord p * x p 0) + (1 + -t ^ 2 * (1 + -1 * T.cut p)) * x p 1
  have hHs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ H := (hm (hcs t) (hm T.contMDiff_coord (hxk 0))).add
    (hm ((hcs 1).add (hm (hcs _) ((hcs 1).add (hm (hcs _) T.contMDiff_cut_complex)))) (hxk 1))
  have hH {q} (hq : q ∈ T.part) (v) : HasAntiPartAt H q v 0 := by
    refine ⟨(hHs q).mdifferentiableAt (by simp), ?_⟩
    refine (((hc t).mul ((hg hq v).mul (hx0 hq v 0))).add (((hc 1).add ((hc (-t ^ 2)).mul
      ((hc 1).add ((hc (-1)).mul (hχ hq v))))).mul (hx0 hq v 1))).2.trans ?_
    simp [source]
    ring
  obtain ⟨k, hk, hk'⟩ := T.exists_quotient H ⟨hHs.contMDiffOn, fun q hq =>
    antiPart_eq_zero_iff.1 (ContinuousLinearMap.ext fun v => (hH hq v).2)⟩
  have hkp {q} (hq : q ∈ T.part) (v) : HasAntiPartAt k q v 0 :=
    ⟨(hk.1.contMDiffAt (T.isOpen_part.mem_nhds hq)).mdifferentiableAt (by simp), by
      rw [antiPart_eq_zero_iff.2 (hk.2 q hq), zero_apply]⟩
  have hHp : H T.point = x T.point 1 := by
    simp [H, T.coord_point, T.cut_eq_one.self_of_nhds]
  let Y : Fin 2 → S → ℂ := ![fun q => t * (2 - t ^ 2) * k q +
    -t ^ 2 * (x q 0 + -t * (T.inv q * x q 1)), fun q => -(t * β) + -t ^ 2 * H q]
  have hys : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun p => T.cut p • fun k => Y k p := by
    refine contMDiff_pi_space.2 fun l p => contMDiffAt_smul_of_tsupport (T.contMDiff_cut p)
      fun hp => ?_
    have hk1 := hk.1.contMDiffAt (T.isOpen_part.mem_nhds (T.tsupport_cut hp))
    fin_cases l
    · exact (Manifold.contMDiffAt_complex_mul (hcs _ p) hk1).add
        (Manifold.contMDiffAt_complex_mul (hcs _ p) ((hxk 0 p).add
          (Manifold.contMDiffAt_complex_mul (hcs _ p) (Manifold.contMDiffAt_complex_mul
            (T.contMDiffAt_inv (T.coord_eq_zero_iff p (T.tsupport_cut hp)).1) (hxk 1 p)))))
    · exact ((hcs _).add (hm (hcs _) hHs)) p
  refine ⟨fun p => T.cut p • fun k => Y k p, hys, fun p hp => ?_, fun p hp v => funext fun l => ?_,
    fun h1 => ?_⟩
  · beta_reduce
    rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
  · rw [dbar_apply ((hx.add hys).mdifferentiable (by simp) p)]
    have h1 := T.coord_mul_inv hp
    have h2 := hk' p hp
    rw [hHp] at h2
    fin_cases l
    · refine (((hx0 hp v 0).add ((hχ hp v).mul (((hc _).mul (hkp hp v)).add ((hc _).mul
        ((hx0 hp v 0).add ((hc _).mul ((hP hp v).mul (hx0 hp v 1))))))))).2.trans ?_
      change _ = (0 : ℂ)
      simp only [H] at h2
      simp only [source, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (-t ^ 4 * T.cut p * (t * (t * T.coord p * x p 0 +
        (1 - t ^ 2 * (1 - T.cut p)) * x p 1) + β) - t ^ 3 * x p 1) * T.form p v * h1 +
          t * (2 - t ^ 2) * T.form p v * h2 + T.form p v * h0
    · refine ((hx0 hp v 1).add ((hχ hp v).mul ((hc _).add ((hc _).mul (hH hp v))))).2.trans ?_
      change _ = (0 : ℂ)
      simp only [source, Matrix.cons_val_zero, Matrix.cons_val_one, H]
      ring
  · have e (p) (hp : p ∈ T.part) : x p 0 + T.cut p * (t * (2 - t ^ 2) * k p +
        -t ^ 2 * (x p 0 + -t * (T.inv p * x p 1))) = 0 ∧
          x p 1 + T.cut p * (-(t * β) + -t ^ 2 * H p) = 0 :=
      ⟨congrFun (h1 p hp) 0, congrFun (h1 p hp) 1⟩
    have h2 := (e _ T.point_mem).2
    rw [hHp, T.cut_eq_one.self_of_nhds] at h2
    have h3 : x T.point 1 = 0 := by
      push_cast at h2
      linear_combination (1 - t ^ 2) * h2 + t * h0
    have h4 : β = 0 := by
      rw [h3] at h2 h0
      push_cast at h2
      linear_combination h0 - t * h2
    refine ⟨h4, fun p hp hpp => ?_⟩
    obtain ⟨e0, e1⟩ := e p hp
    have h5 := T.coord_mul_inv hp
    have h6 := hk' p hp
    rw [hHp, h3] at h6
    have h7 : H p = t * (T.coord p * x p 0) + (1 + -t ^ 2 * (1 + -1 * T.cut p)) * x p 1 := rfl
    have h8 : H p = 0 := by
      linear_combination t * T.coord p * e0 + (1 - t ^ 2) * e1 + (1 - t ^ 2) * T.cut p * t * h4 +
        t * (2 - t ^ 2) * t * T.cut p * h6 - t ^ 4 * T.cut p * x p 1 * h5 +
          (1 - t ^ 2 * T.cut p) * h7
    have h9 : x p 1 = 0 := by
      linear_combination e1 + t * T.cut p * h4 + t ^ 2 * T.cut p * h8
    replace hpp := T.coord_ne_zero hp hpp
    have h10 : k p = 0 := mul_left_cancel₀ hpp (by linear_combination h8 - h6)
    have h11 : t * x p 0 = 0 := mul_left_cancel₀ hpp (by
      linear_combination h8 - h7 - (1 + -t ^ 2 * (1 + -1 * T.cut p)) * h9)
    refine funext (Fin.forall_fin_two.2 ⟨?_, h9⟩)
    change x p 0 = 0
    linear_combination e0 - T.cut p * t * (2 - t ^ 2) * h10 + t * T.cut p * h11 -
      t ^ 3 * T.cut p * T.inv p * h9

end PointTwist

end BareCurves
