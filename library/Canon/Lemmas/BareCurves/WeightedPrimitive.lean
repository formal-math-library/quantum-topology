/-
Weighted primitives of two-forms of a complex vector space, along maps of surfaces.
-/
import Canon.Lemmas.BareCurves.HolomorphicFunctions
import Canon.Lemmas.BareCurves.TameCurves
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SliceStokes

/-!
# A weighted primitive

An invariant positive two-form `B` of a complex vector space has, for each centre, the primitive
`B(v, dv) / 2`.  Multiplied with the power `-3/2` of the distance to the centre, its exterior
derivative is still positive on all planes that are nearly complex.  So the areas of nearly
holomorphic maps over small balls are small.

## Main results

* `BareCurves.le_apply_two_sub`: the linear algebra.
* `BareCurves.exists_weightedForm`: the weighted primitive, pulled back to a surface.
-/

open ConifoldTransition Manifold Set SkeinCount
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

section LinearAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A two-form is homogeneous in its second vector. -/
theorem apply_two_smul (f : E [⋀^Fin 2]→L[ℝ] ℝ) (t : ℝ) (v w : E) :
    f ![v, t • w] = t * f ![v, w] := by
  rw [apply_two_swap, smul_apply_two, apply_two_swap f w]
  ring

/-- The length of the projection to a complex line. -/
theorem sq_apply_add_sq_apply_le {B : E [⋀^Fin 2]→L[ℝ] ℝ} {A : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v)
    (hB : ∀ v w, B ![A v, A w] = B ![v, w]) (h0 : ∀ v, 0 ≤ B ![v, A v]) (y v : E) :
    B ![y, v] ^ 2 + B ![y, A v] ^ 2 ≤ B ![y, A y] * B ![v, A v] := by
  set s := B ![y, v]
  set t := B ![y, A v]
  have h1 : B ![y, s • v + t • A v] = s ^ 2 + t ^ 2 := by
    rw [apply_two_add, apply_two_smul, apply_two_smul]
    ring
  have h2 : B ![s • v + t • A v, A (s • v + t • A v)] = (s ^ 2 + t ^ 2) * B ![v, A v] := by
    have h3 : B ![v, v] = 0 := by linarith [apply_two_swap B v v]
    have h4 : B ![A v, A v] = 0 := (hB v v).trans h3
    have h5 : B ![A v, v] = -B ![v, A v] := apply_two_swap _ _ _
    simp only [map_add, map_smul, hA, apply_two_add, add_apply_two, apply_two_smul, smul_apply_two,
      apply_two_neg, h3, h4, h5]
    ring
  have h3 := abs_apply_two_le_of_invariant hA hB h0 y (s • v + t • A v)
  rw [h1, h2, ← Real.sqrt_mul (h0 y)] at h3
  rcases (by positivity : 0 ≤ s ^ 2 + t ^ 2).eq_or_lt with h4 | h4
  · rw [← h4]
    exact mul_nonneg (h0 y) (h0 v)
  · rw [abs_of_pos h4] at h3
    have h5 := (Real.le_sqrt' h4).1 h3
    nlinarith

/-- **The linear algebra of the growth of areas.** -/
theorem le_apply_two_sub {B : E [⋀^Fin 2]→L[ℝ] ℝ} {A : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v)
    (hB : ∀ v w, B ![A v, A w] = B ![v, w]) (h0 : ∀ v, 0 ≤ B ![v, A v]) {y a b : E}
    (h : 49 * B ![a - A b, A (a - A b)] ≤ 16 * B ![b, A b]) {t : ℝ} (ht : 0 ≤ t)
    (hty : t * B ![y, A y] ≤ 1) : 1 / 25 * B ![b, A b] ≤ B ![b, a] -
      3 / 4 * t * (B ![y, A b] * B ![y, a] - B ![y, A a] * B ![y, b]) := by
  have e1 : B ![a, A b] = B ![b, A a] := by
    rw [← hB, hA, apply_two_neg, apply_two_swap, neg_neg]
  have e2 : B ![a, b] = -B ![b, a] := apply_two_swap _ _ _
  have e3 : B ![A a, b] = -B ![b, A a] := apply_two_swap _ _ _
  have e4 : B ![A b, a] = -B ![b, A a] := by rw [← e1]; exact apply_two_swap _ _ _
  have e5 : B ![A a, A b] = -B ![b, a] := by rw [hB, e2]
  have e6 : B ![A b, A a] = B ![b, a] := hB _ _
  have e7 : B ![A a, a] = -B ![a, A a] := apply_two_swap _ _ _
  have e8 : B ![A b, b] = -B ![b, A b] := apply_two_swap _ _ _
  have hsub (v v' w : E) : B ![v - v', w] = B ![v, w] - B ![v', w] := by
    rw [apply_two_swap, sub_eq_add_neg, apply_two_add, apply_two_neg, apply_two_swap B w v,
      apply_two_swap B w v']
    ring
  have hsub' (v w w' : E) : B ![v, w - w'] = B ![v, w] - B ![v, w'] := by
    rw [sub_eq_add_neg, apply_two_add, apply_two_neg]
    ring
  -- the two parts of `b`
  have h1 : B ![a - A b, A (a - A b)] = B ![b, A b] + B ![a, A a] - 2 * B ![b, a] := by
    simp only [map_sub, hA, hsub, hsub', apply_two_neg, e2, e6, e8]
    ring
  have h2 : 0 ≤ 9 * B ![b, A b] + 49 * B ![a, A a] - 42 * B ![b, a] := by
    have h3 := h0 ((3 : ℝ) • b + (7 : ℝ) • A a)
    simp only [map_add, map_smul, hA, apply_two_add, add_apply_two, apply_two_smul, smul_apply_two,
      apply_two_neg, e5, e7] at h3
    linarith
  have h3 : B ![y, A b] * B ![y, a] - B ![y, A a] * B ![y, b] ≤
      B ![y, A y] * ((B ![b, A b] + B ![a, A a] + 2 * B ![b, a]) / 4) := by
    have h4 := sq_apply_add_sq_apply_le hA hB h0 y (b - A a)
    have h5 : B ![b - A a, A (b - A a)] = B ![b, A b] + B ![a, A a] + 2 * B ![b, a] := by
      simp only [map_sub, hA, hsub, hsub', apply_two_neg, e5, e7]
      ring
    rw [h5] at h4
    simp only [map_sub, hA, hsub', apply_two_neg] at h4
    nlinarith [sq_nonneg (B ![y, b] + B ![y, A a]), sq_nonneg (B ![y, A b] - B ![y, a])]
  rw [h1] at h
  have h4 : 0 ≤ (B ![b, A b] + B ![a, A a] + 2 * B ![b, a]) / 4 := by
    linarith [h0 b, h0 a]
  have h5 := mul_le_mul_of_nonneg_left h3 ht
  have h6 := mul_le_mul_of_nonneg_right hty h4
  linarith

end LinearAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]

set_option maxSynthPendingDepth 3 in
/-- The weighted primitive of a two-form of a complex vector space, centred at a point. -/
theorem exists_weightedForm {f : S → E} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f)
    {B : E [⋀^Fin 2]→L[ℝ] ℝ} {A : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v)
    (hB : ∀ v w, B ![A v, A w] = B ![v, w]) (h0 : ∀ v, 0 ≤ B ![v, A v]) (v₀ : E) {s : ℝ}
    (hs : 0 < s) : ∃ a : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡∂ 2) a ∧
      (∀ p j, a p ![EuclideanSpace.single j (1 : ℝ)] = (s ^ 2 + B ![f p - v₀, A (f p - v₀)]) ^
        (-(3 / 4) : ℝ) * (1 / 2 * B ![f p - v₀, partialDeriv f j p])) ∧
      ∀ p, 49 * B ![partialDeriv f 0 p - A (partialDeriv f 1 p),
          A (partialDeriv f 0 p - A (partialDeriv f 1 p))] ≤
            16 * B ![partialDeriv f 1 p, A (partialDeriv f 1 p)] →
        (s ^ 2 + B ![f p - v₀, A (f p - v₀)]) ^ (-(3 / 4) : ℝ) *
          (1 / 25 * B ![partialDeriv f 1 p, A (partialDeriv f 1 p)]) ≤
            density (Manifold.extDeriv (𝓡∂ 2) a) p := by
  set b := pullbackBilinear (ContinuousLinearMap.id ℝ E) B
  have hb (v w : E) : b v w = B ![v, w] := pullbackBilinear_apply _ B v w
  let K (v : E) : E →L[ℝ] ℝ := (1 / 2 : ℝ) • b (v - v₀)
  have hK (v : E) : HasFDerivAt K ((1 / 2 : ℝ) • b) v :=
    ((b.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const v₀)).const_smul (1 / 2 : ℝ))
  have hKs : ContDiff ℝ ∞ K := (b.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul _
  obtain ⟨a, ha, hav, hda⟩ := exists_oneForm hf (κ := fun p => K (f p)) (hKs.contMDiff.comp hf)
  let q (v : E) : ℝ := s ^ 2 + b (v - v₀) (A (v - v₀))
  have hq0 (v : E) : 0 < q v := by
    simp only [q, hb]
    linarith [h0 (v - v₀), sq_pos_of_pos hs]
  have hq (v : E) : HasFDerivAt q ((2 : ℝ) • (b (v - v₀)).comp A) v := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) v).sub_const v₀
    refine ((b.hasFDerivAt_of_bilinear h1 (A.hasFDerivAt.comp v h1)).const_add (s ^ 2)).congr_fderiv
      (ContinuousLinearMap.ext fun z => ?_)
    change b (v - v₀) (A z) + b z (A (v - v₀)) = 2 * b (v - v₀) (A z)
    rw [hb z, ← hB, hA, apply_two_neg, ← apply_two_swap, ← hb]
    ring
  have hqs : ContDiff ℝ ∞ q := contDiff_const.add ((b.contDiff.comp
    (contDiff_id.sub contDiff_const)).clm_apply (A.contDiff.comp (contDiff_id.sub contDiff_const)))
  let H (v : E) : ℝ := q v ^ (-(3 / 4) : ℝ)
  have hH (v : E) := (hq v).rpow_const (p := -(3 / 4)) (Or.inl (hq0 v).ne')
  have hHs : ContDiff ℝ ∞ H := hqs.rpow_const_of_ne fun v => (hq0 v).ne'
  have hfd (p : S) := (hf p).mdifferentiableAt (by simp)
  have hav' (p : S) (j : Fin 2) : a p ![EuclideanSpace.single j (1 : ℝ)] =
      1 / 2 * B ![f p - v₀, partialDeriv f j p] := by
    rw [hav, ← hb]
    rfl
  have hHq (p : S) : H (f p) = (s ^ 2 + B ![f p - v₀, A (f p - v₀)]) ^ (-(3 / 4) : ℝ) := by
    rw [← hb]
  refine ⟨fun p => H (f p) • a p, ha.fun_smul (hHs.contMDiff.comp hf), fun p j => ?_,
    fun p hp => ?_⟩
  · rw [← hHq, ← hav']
    rfl
  · have h1 (j : Fin 2) : partialDeriv (fun p => H (f p)) j p =
        -(3 / 2) * H (f p) * (q (f p))⁻¹ * B ![f p - v₀, A (partialDeriv f j p)] := by
      rw [partialDeriv_comp_fderiv (hH (f p)).differentiableAt (hfd p), (hH (f p)).fderiv,
        Real.rpow_sub_one (hq0 _).ne', ← hb]
      change _ * (2 * b (f p - v₀) (A (partialDeriv f j p))) = _
      ring
    have h2 (j : Fin 2) : partialDeriv (fun p => K (f p)) j p =
        (1 / 2 : ℝ) • b (partialDeriv f j p) :=
      (partialDeriv_comp_fderiv (hK (f p)).differentiableAt (hfd p) j).trans
        (congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T _) (hK (f p)).fderiv)
    refine le_of_le_of_eq ?_ (density_extDeriv_smul (hHs.contMDiff.comp hf) ha p).symm
    have h3 := le_apply_two_sub hA hB h0 (y := f p - v₀) hp (inv_nonneg.2 (hq0 (f p)).le) (by
      rw [inv_mul_le_iff₀ (hq0 _), mul_one, ← hb]
      exact le_add_of_nonneg_left (sq_nonneg s))
    have h4 : 0 < H (f p) := Real.rpow_pos_of_pos (hq0 _) _
    have h5 : B ![partialDeriv f 0 p, partialDeriv f 1 p] =
      -B ![partialDeriv f 1 p, partialDeriv f 0 p] := apply_two_swap _ _ _
    have h6 := mul_le_mul_of_nonneg_left h3 h4.le
    rw [← hHq, hav', hav', hda, h2, h2]
    change _ ≤ partialDeriv (fun p => H (f p)) 1 p * _ - partialDeriv (fun p => H (f p)) 0 p * _ +
      H (f p) * (1 / 2 * b (partialDeriv f 1 p) (partialDeriv f 0 p) -
        1 / 2 * b (partialDeriv f 0 p) (partialDeriv f 1 p))
    rw [h1, h1, hb, hb, h5]
    refine h6.trans_eq ?_
    ring

end BareCurves
