/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.QuantumTrace.BadArc.CornerInverse
import Canon.Lemmas.Surface.HalfSpaceIsotopy
import Canon.Lemmas.Surface.PlaneMaps
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonStraightening
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A smooth arc of the half-plane cuts off a smooth half-disc

Let `ψ` be a map of the half-plane to itself that is smooth and orientation-preserving away from
the origin, sends exactly the boundary points to boundary points and is injective on the standard
curve.  The image of the standard curve is then a smooth arc of the half-plane that meets the
boundary line transversally at its two ends.  A diffeomorphism of the plane carries it onto the
semicircle on its ends (`Canon.PlaneCurves.IsHalfPlaneArc.exists_straightening`), and a change of
coordinates carries the standard curve onto the unit semicircle.  So the arc is the image of the
standard curve under an orientation-preserving chart at a boundary point, and the half-plane has
no corner arc.

## Main statements

* `Skein.exists_isOrientedHalfDisc_image_cornerCurve`: the chart.
* `Skein.not_isOrientedCorner_halfPlane`: the half-plane has no corner arc.
-/

open scoped Manifold ContDiff Topology
open Set Complex Canon.PlaneCurves

noncomputable section

namespace Skein.HalfPlaneStraightening

open PuncturedHalfPlane (pt)

/-! ### Plane coordinates -/

/-- The plane point `(x₀, x₁)` as the complex number `-x₁ + x₀ i`. -/
def toComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨-v 1, v 0⟩

/-- The complex number `a + b i` as the plane point `(b, -a)`. -/
def ofComplex (z : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[z.im, -z.re]

/-- The complex coordinate of the plane is smooth. -/
theorem contDiff_toComplex : ContDiff ℝ ∞ toComplex := by
  have e : toComplex = fun v => Complex.equivRealProdCLM.symm (-v 1, v 0) := by
    funext v
    rfl
  rw [e]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.neg).prodMk
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)

/-- The plane point of a complex number is smooth. -/
theorem contDiff_ofComplex : ContDiff ℝ ∞ ofComplex := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact imCLM.contDiff
  · exact reCLM.contDiff.neg

/-- The two changes of coordinates are inverse. -/
theorem ofComplex_toComplex (v : EuclideanSpace ℝ (Fin 2)) : ofComplex (toComplex v) = v := by
  ext i
  fin_cases i <;> simp [ofComplex, toComplex]

/-- The two changes of coordinates are inverse. -/
theorem toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z := by
  apply Complex.ext <;> simp [ofComplex, toComplex]

/-- The changes of coordinates carry the half-plane to the upper half-plane. -/
theorem ofComplex_apply_zero (z : ℂ) : ofComplex z 0 = z.im := rfl

/-! ### The semicircle chart -/

/-- The change of coordinates `(x₀, x₁) ↦ (4 x₀, x₁ √(1 + 4 x₀))` of the half-plane. -/
def semicircleChart (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[4 * x.1 0, x.1 1 * √(1 + 4 * x.1 0)], by
    have hx : 0 ≤ x.1 0 := x.2
    simpa using hx⟩

/-- The change of coordinates is injective. -/
theorem semicircleChart_injective : Function.Injective semicircleChart := fun x y h => by
  have h0 : 4 * x.1 0 = 4 * y.1 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) h
  have h1 : x.1 1 * √(1 + 4 * x.1 0) = y.1 1 * √(1 + 4 * y.1 0) :=
    congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
  have hx : 0 ≤ x.1 0 := x.2
  rw [← h0] at h1
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact mul_left_cancel₀ (by norm_num) h0
  · exact mul_right_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne' h1

/-- The change of coordinates fixes the boundary line as a set. -/
theorem semicircleChart_val_zero_eq_zero_iff (x : EuclideanHalfSpace 2) :
    (semicircleChart x).1 0 = 0 ↔ x.1 0 = 0 := by
  change 4 * x.1 0 = 0 ↔ x.1 0 = 0
  constructor <;> intro h <;> linarith

/-- A map of the half-plane that is smooth read in the plane is smooth. -/
theorem contMDiff_of_contDiffOn {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    {Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hQ : ContDiffOn ℝ ∞ Q (range (𝓡∂ 2))) (h : ∀ x, (f x).1 = Q x.1) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f := by
  have hcomp := ((𝓡∂ 2).contMDiffOn_symm (n := ∞)).comp
    (hQ.contMDiffOn.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞)).contMDiffOn
      (fun x (_ : x ∈ univ) => mem_range_self x))
    (fun x _ => ⟨f x, h x⟩)
  refine contMDiffOn_univ.1 (hcomp.congr fun x _ => ?_)
  have e : Q ((𝓡∂ 2) x) = (𝓡∂ 2) (f x) := (h x).symm
  exact ((congrArg (𝓡∂ 2).symm e).trans ((𝓡∂ 2).left_inv (f x))).symm

/-- The change of coordinates is smooth. -/
theorem contMDiff_semicircleChart : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ semicircleChart := by
  have hQ : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[4 * v 0, v 1 * √(1 + 4 * v 0)] : EuclideanSpace ℝ (Fin 2))) (range (𝓡∂ 2)) := by
    refine contDiffOn_euclidean.2 fun i => ?_
    have hp : ∀ j : Fin 2, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v j := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    fin_cases i
    · exact (contDiff_const.mul (hp 0)).contDiffOn
    · refine (hp 1).contDiffOn.mul (ContDiffOn.sqrt ?_ fun v hv => ?_)
      · exact (contDiff_const.add (contDiff_const.mul (hp 0))).contDiffOn
      · have h : 0 ≤ v 0 := (Surface.HalfSpace.mem_range_model_iff v).1 hv
        positivity
  exact contMDiff_of_contDiffOn hQ fun x => rfl

/-- The change of coordinates preserves the standard orientation. -/
theorem preserves_semicircleChart :
    halfPlaneOrientation.Preserves halfPlaneOrientation semicircleChart := by
  intro x
  have hx : 0 ≤ x.1 0 := x.2
  have h0 := ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := x.1)).const_mul (4 : ℝ)
  have hA : HasDerivAt (fun u : ℝ => √(1 + 4 * u)) (4 / (2 * √(1 + 4 * x.1 0))) (x.1 0) := by
    have h : HasDerivAt (fun u : ℝ => 1 + 4 * u) 4 (x.1 0) := by
      simpa using ((hasDerivAt_id (x.1 0)).const_mul (4 : ℝ)).const_add (1 : ℝ)
    exact h.sqrt (by positivity)
  refine (preservesAt_halfPlane_of_hasFDerivAt (G := semicircleChart)
    (Q := fun v => !₂[4 * v 0, v 1 * √(1 + 4 * v 0)]) (fun y => rfl) x h0
    ((hasFDerivAt_mul_coord x.1 hA (hasDerivAt_id (x.1 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => mul_comm _ _)) ?_).2
  simp [Real.sqrt_pos.2 (show 0 < 1 + 4 * x.1 0 by linarith)]

/-- The standard curve becomes the unit semicircle. -/
theorem image_semicircleChart :
    (fun x => toComplex (semicircleChart x).1) '' cornerCurve = semicircle 0 1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x.1 0 := x.2
    have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    refine ⟨(semicircleChart x).2, ?_⟩
    rw [ofReal_zero, sub_zero, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      Complex.sq_norm, Complex.normSq_apply]
    change -(x.1 1 * √(1 + 4 * x.1 0)) * -(x.1 1 * √(1 + 4 * x.1 0)) +
      4 * x.1 0 * (4 * x.1 0) = 1
    linear_combination x.1 1 ^ 2 * Real.sq_sqrt (show 0 ≤ 1 + 4 * x.1 0 by linarith) +
      (1 + 4 * x.1 0) * hx'
  · rintro ⟨hz0, hz⟩
    rw [ofReal_zero, sub_zero, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      Complex.sq_norm, Complex.normSq_apply] at hz
    have hs := Real.sqrt_pos.2 (show 0 < 1 + z.im by linarith)
    refine ⟨pt (z.im / 4) (-z.re / √(1 + z.im)) (by positivity), ?_, ?_⟩
    · change 4 * (z.im / 4) = 1 - (-z.re / √(1 + z.im)) ^ 2
      rw [div_pow, Real.sq_sqrt (by linarith)]
      field_simp
      linear_combination hz
    · apply Complex.ext
      · change -(-z.re / √(1 + z.im) * √(1 + 4 * (z.im / 4))) = z.re
        rw [show 1 + 4 * (z.im / 4) = 1 + z.im by ring, div_mul_cancel₀ _ hs.ne', neg_neg]
      · change 4 * (z.im / 4) = z.im
        ring

/-! ### Maps of the half-plane read in the plane -/

/-- A map of the half-plane that is smooth on a set is smooth there read in the plane. -/
theorem contDiffOn_val_comp_symm {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    {s : Set (EuclideanHalfSpace 2)} (hf : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ f s) :
    ContDiffOn ℝ ∞ (fun v => (f ((𝓡∂ 2).symm v)).1)
      (range (𝓡∂ 2) ∩ (𝓡∂ 2).symm ⁻¹' s) :=
  ((ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞)).comp_contMDiffOn
    (hf.comp (((𝓡∂ 2).contMDiffOn_symm (n := ∞)).mono inter_subset_left)
      fun _ h => h.2)).contDiffOn

/-- A smooth map of the plane with a left inverse that is the identity up to translation and
scaling on the boundary line and keeps the half-plane has positive Jacobian determinant. -/
theorem det_pos_of_line {P P' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ContDiff ℝ ∞ P) (hP' : ContDiff ℝ ∞ P') (hl : Function.LeftInverse P' P) {a b : ℝ}
    (ha : 0 < a) (hline : ∀ t, P !₂[0, t] = !₂[0, a * t + b])
    (hkeep : ∀ v, 0 ≤ v 0 → 0 ≤ P v 0) (v : EuclideanSpace ℝ (Fin 2)) :
    0 < fderiv ℝ P v (EuclideanSpace.single 0 1) 0 * fderiv ℝ P v (EuclideanSpace.single 1 1) 1 -
      fderiv ℝ P v (EuclideanSpace.single 1 1) 0 * fderiv ℝ P v (EuclideanSpace.single 0 1) 1 := by
  set d : EuclideanSpace ℝ (Fin 2) → ℝ := fun v =>
    fderiv ℝ P v (EuclideanSpace.single 0 1) 0 * fderiv ℝ P v (EuclideanSpace.single 1 1) 1 -
      fderiv ℝ P v (EuclideanSpace.single 1 1) 0 * fderiv ℝ P v (EuclideanSpace.single 0 1) 1
    with hd
  have hc : Continuous d := by
    have h : ∀ (e : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), Continuous fun v => fderiv ℝ P v e i :=
      fun e i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        ((hP.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact ((h _ 0).mul (h _ 1)).sub ((h _ 0).mul (h _ 1))
  have hne : ∀ v, d v ≠ 0 := by
    intro v hv
    set D := fderiv ℝ P v with hD
    have hinj : Function.Injective D := by
      have h := ((hP'.differentiable (by simp) (P v)).hasFDerivAt.comp v
        (hP.differentiable (by simp) v).hasFDerivAt).unique
          ((hasFDerivAt_id v).congr_of_eventuallyEq (Filter.Eventually.of_forall hl))
      exact fun p q hpq => by
        simpa [← hD, hpq] using (congr($h p).symm.trans
          (congrArg (fderiv ℝ P' (P v)) hpq)).trans congr($h q)
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he₀
    set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
    have h0 : D ((D e₁) 1 • e₀ - (D e₀) 1 • e₁) = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [map_sub, map_smul] <;> linarith [show d v = 0 from hv]
    have h0' := hinj (h0.trans (map_zero D).symm)
    have c1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h0'
    have c2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h0'
    simp [he₀, he₁] at c1 c2
    have h1 : D ((D e₁) 0 • e₀ - (D e₀) 0 • e₁) = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [map_sub, map_smul, he₀, he₁, c1, c2, mul_comm]
    have h1' := hinj (h1.trans (map_zero D).symm)
    have c3 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h1'
    have c4 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h1'
    simp [he₀, he₁] at c3 c4
    have h2 : D e₀ = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [he₀, c2, c4]
    simpa [he₀] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0)
      (hinj (h2.trans (map_zero D).symm))
  have hO : 0 < d 0 := by
    refine lt_of_le_of_ne ?_ (Ne.symm (hne 0))
    have hPd := (hP.differentiable (by simp) 0).hasFDerivAt
    have hl1 : HasDerivAt (fun t : ℝ => t • (EuclideanSpace.single 1 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single 1 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hl0 : HasDerivAt (fun t : ℝ => t • (EuclideanSpace.single 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single 0 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have key : ∀ {e : EuclideanSpace ℝ (Fin 2)} (i : Fin 2),
        HasDerivAt (fun t : ℝ => t • e) e 0 →
          HasDerivAt (fun t : ℝ => P (t • e) i) (fderiv ℝ P 0 e i) 0 := fun {e} i he =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hPd.comp_hasDerivAt_of_eq 0 he (by simp)))
    have eline : ∀ t : ℝ, t • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        !₂[0, t] := fun t => by
      ext i
      fin_cases i <;> simp
    have h10 : fderiv ℝ P 0 (EuclideanSpace.single 1 1) 0 = 0 :=
      (key 0 hl1).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [eline, hline]))
    have h11 : fderiv ℝ P 0 (EuclideanSpace.single 1 1) 1 = a :=
      (key 1 hl1).unique ((((hasDerivAt_id (0 : ℝ)).const_mul a).add_const b).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [eline, hline])) |>.trans (mul_one a)
    have h00 : 0 ≤ fderiv ℝ P 0 (EuclideanSpace.single 0 1) 0 := by
      have hP0 : P 0 0 = 0 := by
        have h := hline 0
        rw [← eline, zero_smul] at h
        simp [h]
      refine ge_of_tendsto (key 0 hl0).tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [zero_add, zero_smul, hP0, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (mem_Ioi.1 ht).le) (hkeep _ (by simp [(mem_Ioi.1 ht).le]))
    change 0 ≤ _ * _ - _ * _
    rw [h10, zero_mul, sub_zero, h11]
    exact mul_nonneg h00 ha.le
  by_contra hv
  obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ v) (mem_univ 0)
    hc.continuousOn ⟨not_lt.1 hv, hO.le⟩
  exact hne w hw

/-- The velocity of a plane curve is read coordinate by coordinate. -/
theorem hasDerivAt_pair {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => (!₂[a s, b s] : EuclideanSpace ℝ (Fin 2))) !₂[a', b'] t := by
  have e : ∀ x y : ℝ, (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) =
      x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := fun x y => by
    ext i
    fin_cases i <;> simp
  simp only [e]
  exact (ha.smul_const _).add (hb.smul_const _)

/-! ### The arc -/

/-- **The image of the standard curve is a smooth arc of the upper half-plane.** -/
theorem exists_isHalfPlaneArc {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ)
    (hp : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt halfPlaneOrientation ψ x)
    (hb : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0))
    (hinj : InjOn ψ cornerCurve) :
    ∃ u : ℝ → ℂ, IsHalfPlaneArc u ∧
      u '' Icc 0 1 = (fun x => toComplex (ψ x).1) '' cornerCurve := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => (ψ ((𝓡∂ 2).symm v)).1 with hg
  set S := range (𝓡∂ 2) ∩ (𝓡∂ 2).symm ⁻¹' {0}ᶜ with hS
  have hgS : ContDiffOn ℝ ∞ g S := contDiffOn_val_comp_symm hs
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun y => !₂[(1 - y ^ 2) / 4, y] with hc
  have hcs : ContDiff ℝ ∞ c := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (contDiff_const.sub (contDiff_id.pow 2)).div_const 4
    · exact contDiff_id
  have hcmem : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ x ∈ cornerCurve, x ≠ 0 ∧ x.1 = c y := by
    intro y hy
    have h0 : 0 ≤ (1 - y ^ 2) / 4 := by nlinarith [hy.1, hy.2]
    refine ⟨⟨c y, by simpa [hc] using h0⟩, ?_, fun h => ?_, rfl⟩
    · change 4 * ((1 - y ^ 2) / 4) = 1 - y ^ 2
      ring
    · have e0 : (1 - y ^ 2) / 4 = 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) h
      have e1 : y = 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
      rw [e1] at e0
      norm_num at e0
  have hgc : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ x : EuclideanHalfSpace 2, x.1 = c y → g (c y) = (ψ x).1 :=
    fun y _ x hx => by
      rw [← hx]
      exact congrArg (fun z => (ψ z).1) ((𝓡∂ 2).left_inv x)
  have hcS : MapsTo c (Icc (-1) 1) S := fun y hy => by
    obtain ⟨x, -, hx0, hxc⟩ := hcmem y hy
    rw [← hxc]
    refine ⟨mem_range_self x, ?_⟩
    change (𝓡∂ 2).symm ((𝓡∂ 2) x) ≠ 0
    rwa [(𝓡∂ 2).left_inv]
  -- the extension and the parameter
  obtain ⟨W, hW, hWeq⟩ := SeeleyExtension.exists_contDiff_extension_strip
    (P := Unit) (V := ℂ) (fun p : Unit × ℝ => toComplex (g (c p.2)))
    (contDiff_toComplex.comp_contDiffOn
      (hgS.comp (hcs.comp contDiff_snd).contDiffOn fun p hp => hcS hp.2))
  set u : ℝ → ℂ := fun t => W ((), 2 * t - 1) with hu
  have husm : ContDiff ℝ ∞ u :=
    hW.comp (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hy : ∀ t ∈ Icc (0 : ℝ) 1, 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hueq : ∀ t ∈ Icc (0 : ℝ) 1, u t = toComplex (g (c (2 * t - 1))) := fun t ht =>
    hWeq () _ (abs_le.2 (hy t ht))
  -- the differential along the curve
  have hD : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Function.Bijective D ∧ HasFDerivWithinAt g D (range (𝓡∂ 2)) (c y) := by
    intro y hy
    obtain ⟨x, -, hx0, hxc⟩ := hcmem y hy
    have hmd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ x :=
      (hs.contMDiffAt (isOpen_compl_singleton.mem_nhds hx0)).mdifferentiableAt (by simp)
    obtain ⟨A, hA, -⟩ := hp x hx0
    have e : mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x = fderivWithin ℝ g (range (𝓡∂ 2)) (c y) := by
      rw [← hxc]
      exact Manifold.mfderiv_modelSpace_eq_fderivWithin hmd
    refine ⟨fderivWithin ℝ g (range (𝓡∂ 2)) (c y), ?_, ?_⟩
    · rw [← e]
      exact (funext hA : ⇑A = _) ▸ A.bijective
    · refine ((hgS.differentiableOn (by simp) _ (hcS hy)).mono_of_mem_nhdsWithin
        ?_).hasFDerivWithinAt
      exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_compl_singleton.preimage (𝓡∂ 2).continuous_symm).mem_nhds (hcS hy).2))
  -- the velocity
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt g D (range (𝓡∂ 2)) (c (2 * t - 1)) →
        (deriv u t).im = 2 * D !₂[-(2 * t - 1) / 2, 1] 0 ∧
          (deriv u t).re = -(2 * D !₂[-(2 * t - 1) / 2, 1] 1) := by
    intro t ht D hDg
    have h2 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hc1 : HasDerivAt (fun s : ℝ => c (2 * s - 1))
        ((2 : ℝ) • !₂[-(2 * t - 1) / 2, 1]) t := by
      refine (hasDerivAt_pair (((h2.pow 2).const_sub (1 : ℝ)).div_const 4) h2).congr_deriv ?_
      ext k
      fin_cases k <;> simp
      ring
    have hgu : HasDerivWithinAt (fun s => g (c (2 * s - 1)))
        (D ((2 : ℝ) • !₂[-(2 * t - 1) / 2, 1])) (Icc 0 1) t :=
      hDg.comp_hasDerivWithinAt_of_eq t hc1.hasDerivWithinAt
        (fun s hs => (hcS (hy s hs)).1) rfl
    have hud := (husm.differentiable (by simp) t).hasDerivAt
    have huq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
    have key : ∀ i : Fin 2, HasDerivWithinAt (fun s => g (c (2 * s - 1)) i)
        (2 * D !₂[-(2 * t - 1) / 2, 1] i) (Icc 0 1) t := fun i => by
      have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivWithinAt t hgu
      exact h.congr_deriv (by simp [map_smul])
    constructor
    · exact huq.eq_deriv _ (imCLM.hasFDerivAt.comp_hasDerivAt t hud).hasDerivWithinAt
        ((key 0).congr (fun s hs => congrArg Complex.im (hueq s hs))
          (congrArg Complex.im (hueq t ht)))
    · exact huq.eq_deriv _ (reCLM.hasFDerivAt.comp_hasDerivAt t hud).hasDerivWithinAt
        ((key 1).fun_neg.congr (fun s hs => congrArg Complex.re (hueq s hs))
          (congrArg Complex.re (hueq t ht)))
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanHalfSpace 2, x.1 = c (2 * t - 1) →
      u t = toComplex (ψ x).1 := fun t ht x hx => by
    rw [hueq t ht, hgc _ (hy t ht) x hx]
  have him : ∀ t ∈ Icc (0 : ℝ) 1, ((u t).im = 0 ↔ t = 0 ∨ t = 1) ∧ 0 ≤ (u t).im := by
    intro t ht
    obtain ⟨x, -, hx0, hxc⟩ := hcmem _ (hy t ht)
    rw [hval t ht x hxc]
    refine ⟨?_, (ψ x).2⟩
    change (ψ x).1 0 = 0 ↔ _
    rw [← Surface.HalfSpace.mem_boundary_iff, hb x hx0, hxc]
    change (1 - (2 * t - 1) ^ 2) / 4 = 0 ↔ _
    rw [show (1 - (2 * t - 1) ^ 2) / 4 = t * (1 - t) by ring, mul_eq_zero, sub_eq_zero,
      eq_comm (a := (1 : ℝ))]
  -- transversality at the two ends
  have htrans : ∀ t ∈ Icc (0 : ℝ) 1, (2 * t - 1) ≠ 0 → (u t).im = 0 → (deriv u t).im ≠ 0 := by
    intro t ht hne h0 hzero
    obtain ⟨D, hDb, hDg⟩ := hD _ (hy t ht)
    rw [(hvel t ht D hDg).1] at hzero
    have hc0 : (1 - (2 * t - 1) ^ 2) / 4 = 0 := by
      rcases ((him t ht).1.1 h0) with rfl | rfl <;> norm_num
    have hl : HasDerivAt (fun s : ℝ => (!₂[0, s] : EuclideanSpace ℝ (Fin 2))) !₂[0, 1]
        (2 * t - 1) :=
      hasDerivAt_pair (hasDerivAt_const (2 * t - 1) (0 : ℝ)) (hasDerivAt_id (2 * t - 1))
    have hgl : HasDerivAt (fun s : ℝ => g !₂[0, s]) (D !₂[0, 1]) (2 * t - 1) :=
      hasDerivWithinAt_univ.1 (hDg.comp_hasDerivWithinAt_of_eq (2 * t - 1) hl.hasDerivWithinAt
        (fun s _ => ⟨Skein.PuncturedHalfPlane.pt 0 s le_rfl, rfl⟩) (by simp [hc, hc0]))
    have he1 : D !₂[0, 1] 0 = 0 := by
      refine ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt (2 * t - 1) hgl).unique
        ((hasDerivAt_const (2 * t - 1) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ne.mem_nhds hne] with s hs
      have hx0 : pt 0 s le_rfl ≠ 0 := PuncturedHalfPlane.ne_zero_of_val (Or.inr (by simpa using hs))
      have h := (hb _ hx0).2 rfl
      rw [Surface.HalfSpace.mem_boundary_iff] at h
      have e : g !₂[0, s] = (ψ (pt 0 s le_rfl)).1 :=
        congrArg (fun z => (ψ z).1) ((𝓡∂ 2).left_inv (pt 0 s le_rfl))
      simpa [e] using h
    obtain ⟨v, hv⟩ := hDb.2 (EuclideanSpace.single 0 1)
    have hv' : v = (-(2 * v 0) / (2 * t - 1)) • !₂[-(2 * t - 1) / 2, 1] +
        (v 1 + 2 * v 0 / (2 * t - 1)) • !₂[0, 1] := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp <;> field_simp <;> ring
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hv
    have hz0 : D !₂[-(2 * t - 1) / 2, 1] 0 = 0 := (mul_eq_zero.1 hzero).resolve_left two_ne_zero
    rw [hv', map_add, map_smul, map_smul] at h1
    simp only [PiLp.add_apply, PiLp.smul_apply, hz0, he1] at h1
    simp at h1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨u, ⟨⟨univ, isOpen_univ, subset_univ _, husm.contDiffOn⟩, fun t ht e => ?_,
    fun s hs t ht e => ?_, fun t ht => ?_, (him 0 h0).1.2 (Or.inl rfl),
    (him 1 h1).1.2 (Or.inr rfl), htrans 0 h0 (by norm_num) ((him 0 h0).1.2 (Or.inl rfl)),
    htrans 1 h1 (by norm_num) ((him 1 h1).1.2 (Or.inr rfl))⟩, ?_⟩
  · obtain ⟨D, hDb, hDg⟩ := hD _ (hy t ht)
    obtain ⟨e0, e1⟩ := hvel t ht D hDg
    rw [e] at e0 e1
    simp only [Complex.zero_im, Complex.zero_re] at e0 e1
    have z0 : D !₂[-(2 * t - 1) / 2, 1] 0 = 0 := by linarith
    have z1 : D !₂[-(2 * t - 1) / 2, 1] 1 = 0 := by linarith
    have h : D !₂[-(2 * t - 1) / 2, 1] = D 0 := by
      rw [map_zero]
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact z0
      · exact z1
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) (hDb.1 h)
  · obtain ⟨x, hxC, -, hxc⟩ := hcmem _ (hy s hs)
    obtain ⟨x', hxC', -, hxc'⟩ := hcmem _ (hy t ht)
    rw [hval s hs x hxc, hval t ht x' hxc'] at e
    have e' : x = x' := hinj hxC hxC' (Subtype.ext
      (by simpa [ofComplex_toComplex] using congrArg ofComplex e))
    have := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) e'
    simp only [hxc, hxc', hc] at this
    simpa using this
  · refine lt_of_le_of_ne (him t (Ioo_subset_Icc_self ht)).2 fun e => ?_
    rcases (him t (Ioo_subset_Icc_self ht)).1.1 e.symm with rfl | rfl
    · exact lt_irrefl 0 ht.1
    · exact lt_irrefl 1 ht.2
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, hxC, -, hxc⟩ := hcmem _ (hy t ht)
      exact ⟨x, hxC, (hval t ht x hxc).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
      have hx0 : 0 ≤ x.1 0 := x.2
      have ht : (x.1 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      refine ⟨_, ht, hval _ ht x (PiLp.ext fun i => ?_)⟩
      fin_cases i <;> simp [hc] <;> linarith

end Skein.HalfPlaneStraightening

namespace Skein

open HalfPlaneStraightening

/-- **A smooth arc of the half-plane cuts off a smooth half-disc.**  For a map `ψ` of the
half-plane to itself that away from the origin is smooth, preserves the orientation and sends
exactly the boundary points to boundary points, and is injective on the standard curve, the image
of this curve is also its image under an orientation-preserving chart at a boundary point; this
chart is injective on the whole half-plane. -/
theorem exists_isOrientedHalfDisc_image_cornerCurve
    {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ)
    (hp : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt halfPlaneOrientation ψ x)
    (hb : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0))
    (hinj : InjOn ψ cornerCurve) :
    ∃ ψ' : EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
      IsOrientedHalfDisc halfPlaneOrientation ψ' ∧ Function.Injective ψ' ∧
        ψ' '' cornerCurve = ψ '' cornerCurve := by
  obtain ⟨u, hu, himage⟩ := exists_isHalfPlaneArc hs hp hb hinj
  obtain ⟨F, G, hF, hG, hl, hr, hfix, hkeep, hFu⟩ := hu.exists_straightening
  set m : ℝ := ((u 0).re + (u 1).re) / 2
  set r : ℝ := |(u 0).re - (u 1).re| / 2
  have hr0 : 0 < r := by
    refine div_pos (abs_pos.2 (sub_ne_zero.2 fun e => ?_)) two_pos
    exact zero_ne_one (hu.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (Complex.ext e (hu.im_zero.trans hu.im_one.symm)))
  have hGfix : ∀ z : ℂ, z.im = 0 → G z = z := fun z hz => by
    simpa [hfix z hz] using hl z
  have hGkeep : ∀ z : ℂ, 0 ≤ (G z).im ↔ 0 ≤ z.im := fun z => by
    rw [← hkeep (G z), hr z]
  have hGzero : ∀ z : ℂ, (G z).im = 0 ↔ z.im = 0 := fun z =>
    ⟨fun h => by rw [← hr z, hfix _ h]; exact h, fun h => by rw [hGfix z h]; exact h⟩
  set P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => ofComplex (G (m + r * toComplex v)) with hP
  have hPs : ContDiff ℝ ∞ P := contDiff_ofComplex.comp
    (hG.comp (contDiff_const.add (contDiff_const.mul contDiff_toComplex)))
  have him : ∀ v, ((m : ℂ) + r * toComplex v).im = r * v 0 := fun v => by
    simp [toComplex]
  have hP0 : ∀ v, P v 0 = 0 ↔ v 0 = 0 := fun v => by
    rw [hP, ofComplex_apply_zero, hGzero, him, mul_eq_zero, or_iff_right hr0.ne']
  have hPkeep : ∀ v, 0 ≤ v 0 → 0 ≤ P v 0 := fun v hv => by
    rw [hP, ofComplex_apply_zero, hGkeep, him]
    exact mul_nonneg hr0.le hv
  have hdet := det_pos_of_line (P := P)
    (P' := fun w => ofComplex ((r : ℂ)⁻¹ * (F (toComplex w) - m))) hPs
    (contDiff_ofComplex.comp (contDiff_const.mul
      ((hF.comp contDiff_toComplex).sub contDiff_const)))
    (fun v => by
      simp only [hP, toComplex_ofComplex, hr _, add_sub_cancel_left]
      rw [inv_mul_cancel_left₀ (ofReal_ne_zero.2 hr0.ne'), ofComplex_toComplex])
    (a := r) (b := -m) hr0 (fun t => by
      have e : (m : ℂ) + r * toComplex !₂[0, t] = ((m - r * t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [toComplex]
        ring
      simp only [hP]
      rw [e, hGfix _ (ofReal_im _)]
      ext i
      fin_cases i <;> simp [ofComplex]
      ring) hPkeep
  let Λ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x => ⟨P x.1, hPkeep x.1 x.2⟩
  have hΛ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Λ := contMDiff_of_contDiffOn hPs.contDiffOn fun x => rfl
  have hΛinj : Function.Injective Λ := fun x y h => by
    have h' : toComplex (P x.1) = toComplex (P y.1) :=
      congrArg (fun z : EuclideanHalfSpace 2 => toComplex z.1) h
    simp only [hP, toComplex_ofComplex] at h'
    have h'' := add_left_cancel (hr.injective h')
    exact Subtype.ext (by
      simpa [ofComplex_toComplex] using congrArg ofComplex
        (mul_left_cancel₀ (ofReal_ne_zero.2 hr0.ne') h''))
  have hΛp : halfPlaneOrientation.Preserves halfPlaneOrientation Λ := fun x =>
    (preservesAt_halfPlane_of_hasFDerivAt (G := Λ) (Q := P) (fun y => rfl) x
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp x.1
        (hPs.differentiable (by simp) x.1).hasFDerivAt)
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp x.1
        (hPs.differentiable (by simp) x.1).hasFDerivAt) (hdet x.1)).2
  refine ⟨Λ ∘ semicircleChart, ⟨hΛ.comp contMDiff_semicircleChart, fun x => ?_,
    fun x _ y _ h => semicircleChart_injective (hΛinj h), fun x => ?_⟩,
    hΛinj.comp semicircleChart_injective, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hΛp _) (preserves_semicircleChart x)
      (hΛ.mdifferentiableAt (by simp)) (contMDiff_semicircleChart.mdifferentiableAt (by simp))
  · rw [Surface.HalfSpace.mem_boundary_iff]
    exact (hP0 _).trans (semicircleChart_val_zero_eq_zero_iff x)
  · have hinj' : Function.Injective fun x : EuclideanHalfSpace 2 => toComplex x.1 := fun x y h =>
      Subtype.ext (by simpa [ofComplex_toComplex] using congrArg ofComplex h)
    refine image_injective.2 hinj' ?_
    rw [image_image, image_image]
    rw [← himage]
    have hsc : (fun z : ℂ => (m : ℂ) + r * z) '' semicircle 0 1 = semicircle m r := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw0, hw⟩, rfl⟩
        refine ⟨by simpa using mul_nonneg hr0.le hw0, ?_⟩
        rw [add_sub_cancel_left, norm_mul, show ‖w‖ = 1 by simpa using hw, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hr0.le]
      · rintro ⟨hz0, hz⟩
        refine ⟨(r : ℂ)⁻¹ * (z - m), ⟨?_, ?_⟩, ?_⟩
        · rw [← ofReal_inv, im_ofReal_mul, sub_im, ofReal_im, sub_zero]
          exact mul_nonneg (inv_nonneg.2 hr0.le) hz0
        · rw [ofReal_zero, sub_zero, norm_mul, hz, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
        · dsimp only
          rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hr0.ne'), add_sub_cancel]
    calc (fun x => toComplex ((Λ ∘ semicircleChart) x).1) '' cornerCurve
        = (fun z => G ((m : ℂ) + r * z)) ''
            ((fun x => toComplex (semicircleChart x).1) '' cornerCurve) := by
          rw [image_image]
          exact image_congr fun x _ => toComplex_ofComplex _
      _ = G '' semicircle m r := by rw [image_semicircleChart, ← hsc, image_image]
      _ = u '' Icc 0 1 := by rw [← hFu, hl.image_image]

/-- The half-plane has no corner arc. -/
theorem not_isOrientedCorner_halfPlane (ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) :
    ¬IsOrientedCorner halfPlaneOrientation ψ := by
  rintro ⟨hs, hp, hc, hb, hno⟩
  have hsub : ∀ x ∈ cornerCurve, x ∈ standardHalfDisc \ {0} := by
    intro x hx
    have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    have hx0 : 0 ≤ x.1 0 := x.2
    refine ⟨fun k => ?_, fun h => ?_⟩
    · fin_cases k <;> rw [abs_le] <;> constructor <;> simp <;> nlinarith
    · rw [mem_singleton_iff.1 h,
        show (0 : EuclideanHalfSpace 2).1 = (0 : EuclideanSpace ℝ (Fin 2)) from rfl] at hx'
      simp at hx'
  obtain ⟨ψ', h', -, hi⟩ := exists_isOrientedHalfDisc_image_cornerCurve hs hp hb fun x hx y hy e =>
    congrArg Subtype.val (hc.injective (a₁ := ⟨x, hsub x hx⟩) (a₂ := ⟨y, hsub y hy⟩) e)
  exact hno ⟨ψ', h', hi⟩

end Skein
