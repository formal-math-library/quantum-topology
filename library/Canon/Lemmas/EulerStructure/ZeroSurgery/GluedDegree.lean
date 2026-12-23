/-
The degree of the Euler structure presented by a charge on the unknot framed by zero.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.DirectedTube
import Canon.Lemmas.EulerStructure.ZeroSurgery.SphereDegree

/-!
# The degree of the gluing

The field of the exterior with the charge `2 n - 1` has the degree `n` on the spanning disc and a
field of the distinguished structure has the degree `-1` on the meridian disc.  So the gluing has
the degree `n - 1 = (k - 1) / 2` on the meridian sphere.

## Main results

* `Manifold3.ZeroSurgery.exists_degree_of_isChargeStructure`: the degree of the structure.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter PoleDegree ComplexConjugate SmoothEulerStructure

noncomputable section

namespace Manifold3.ZeroSurgery

open Knot.SphereTube ChargeDetermined UnknotCharge IsChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}
  {K' : Knot.Link (𝓡 3) M 1} {T'' : Knot.Tube K'}
  {u : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
  {u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The point of a seam with the disc coordinate `w`. -/
theorem seam_arg (t : ℝ) (w : ℂ) :
    Knot.Tube.polarMap (3 / 2) (-1) (t, Complex.arg w, 3 / 2 - ‖w‖) = (t, w) := by
  refine Prod.ext rfl ?_
  show ((3 / 2 + -1 * (3 / 2 - ‖w‖) : ℝ) : ℂ) * _ = w
  rw [show 3 / 2 + -1 * (3 / 2 - ‖w‖) = ‖w‖ by ring, Complex.norm_mul_exp_arg_mul_I]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates of the glued field and of its two parts on the seam. -/
theorem coords_seam (h : IsGluedField T'' u₀ u₁ G) {w : ℂ} (h1 : 1 / 2 ≤ ‖w‖)
    (h2 : ‖w‖ ≤ 3 / 2) :
    (T''.coords 0 G (0, w)).1 = Real.sin (Real.pi * (3 / 2 - ‖w‖)) ∧
    (T''.coords 0 G (0, w)).2 =
      ((-Real.cos (Real.pi * (3 / 2 - ‖w‖)) / ‖w‖ : ℝ) : ℂ) * w ∧
    (‖w‖ ≤ 1 → T''.coords 0 u₁ (0, w) = (0, ((‖w‖⁻¹ : ℝ) : ℂ) * w)) ∧
    (1 ≤ ‖w‖ → T''.coords 0 u₀ (0, w) = (0, ((-‖w‖⁻¹ : ℝ) : ℂ) * w)) := by
  set p : ℝ × ℝ × ℝ := (0, Complex.arg w, 3 / 2 - ‖w‖) with hp
  have hw0 : ‖w‖ ≠ 0 := by linarith
  have hpol := seam_arg 0 w
  rw [← hp] at hpol
  have hd : ∀ v : ℝ × ℝ × ℝ, v.2.1 = 0 →
      (fderiv ℝ (Knot.Tube.polarMap (3 / 2) (-1)) p v) =
        (v.1, ((-v.2.2 / ‖w‖ : ℝ) : ℂ) * w) := fun v hv => by
    rw [Knot.Tube.fderiv_polarMap, hv]
    refine Prod.ext rfl ?_
    have hexp : Complex.exp (p.2.1 * Complex.I) = ((‖w‖⁻¹ : ℝ) : ℂ) * w := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
      rw [← mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_norm, inv_mul_cancel₀ hw0, Complex.ofReal_one,
        one_mul]
    dsimp only
    rw [hexp]
    push_cast
    ring
  have hread : ∀ {v : ∀ x : M, TangentSpace (𝓡 3) x} (z : ℝ × ℝ × ℝ),
      v (seam T'' 0 p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T'' 0) p z →
      T''.coords 0 v (0, w) = fderiv ℝ (Knot.Tube.polarMap (3 / 2) (-1)) p z := fun z hz => by
    rw [← hpol]
    refine T''.coords_of_eq 0 ?_
    rw [Knot.SphereTube.seam_eq_polar] at hz
    exact hz.trans (T''.mfderiv_comp_polarMap 0 _ _ p z)
  rcases le_total ‖w‖ 1 with hle | hge
  · obtain ⟨hu, hG⟩ := h.2.1 0 p ⟨by simp [hp]; linarith, by simp [hp]; linarith⟩
    have e1 := hread _ hu
    have e2 : T''.coords 0 G (0, w) = -Real.cos (Real.pi * p.2.2) • T''.coords 0 u₁ (0, w) +
        Real.sin (Real.pi * p.2.2) • fderiv ℝ (Knot.Tube.polarMap (3 / 2) (-1)) p (1, 0, 0) := by
      rw [← hpol]
      rw [Knot.SphereTube.seam_eq_polar] at hG
      dsimp only at hG
      rw [T''.mfderiv_comp_polarMap] at hG
      exact T''.coords_add_smul 0 rfl hG
    rw [hd _ rfl] at e1
    rw [e1, hd _ rfl] at e2
    refine ⟨?_, ?_, fun _ => ?_, fun hge => ?_⟩
    · rw [e2]; simp [hp]
    · rw [e2]
      simp [hp, Complex.real_smul]
      ring
    · rw [e1]
      simp
    · have hw1 : ‖w‖ = 1 := le_antisymm hle hge
      obtain ⟨hu₀, -⟩ := h.1 0 p ⟨by simp [hp, hw1]; norm_num, by simp [hp, hw1]; norm_num⟩
      rw [hread _ hu₀, hd _ rfl]
      simp [hw1]
  · obtain ⟨hu, hG⟩ := h.1 0 p ⟨by simp [hp]; linarith, by simp [hp]; linarith⟩
    have e1 := hread _ hu
    have e2 : T''.coords 0 G (0, w) = Real.cos (Real.pi * p.2.2) • T''.coords 0 u₀ (0, w) +
        Real.sin (Real.pi * p.2.2) • fderiv ℝ (Knot.Tube.polarMap (3 / 2) (-1)) p (1, 0, 0) := by
      rw [← hpol]
      rw [Knot.SphereTube.seam_eq_polar] at hG
      dsimp only at hG
      rw [T''.mfderiv_comp_polarMap] at hG
      exact T''.coords_add_smul 0 rfl hG
    rw [hd _ rfl] at e1
    rw [e1, hd _ rfl] at e2
    refine ⟨?_, ?_, fun hle => ?_, fun _ => ?_⟩
    · rw [e2]; simp [hp]
    · rw [e2]
      simp [hp, Complex.real_smul]
      ring
    · have hw1 : ‖w‖ = 1 := le_antisymm hle hge
      obtain ⟨hu₁, -⟩ := h.2.1 0 p ⟨by simp [hp, hw1]; norm_num, by simp [hp, hw1]; norm_num⟩
      rw [hread _ hu₁, hd _ rfl]
      simp [hw1]
    · rw [e1]
      simp [neg_div]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Inside the seam the glued field is the field of the solid torus. -/
theorem coords_inner (h : IsGluedField T'' u₀ u₁ G) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    T''.coords 0 G (0, w) = T''.coords 0 u₁ (0, w) := by
  have hG : G (T'' 0 (0, w)) = u₁ (T'' 0 (0, w)) := by
    by_cases hseam : ∃ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 ∧ T'' 0 (0, w) = seam T'' 0 p
    · obtain ⟨p, hp, hpe⟩ := hseam
      obtain ⟨-, hw', -⟩ := T''.injective (w' := ((3 / 2 - p.2.2 : ℝ) : ℂ) *
        Complex.exp (p.2.1 * Complex.I)) hpe
      rw [hw', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hp.2])] at hw
      obtain ⟨-, hG⟩ := h.2.1 0 p ⟨by linarith, hp.2⟩
      rw [hpe, hG, show p.2.2 = 1 by linarith [hp.2], mul_one, Real.cos_pi, Real.sin_pi,
        neg_neg, one_smul, zero_smul, add_zero]
    · simp only [not_exists, not_and] at hseam
      refine (h.2.2 _ fun i p hp => ?_).2 (mem_iUnion.2 ⟨0, (0, w),
        ⟨mem_univ _, mem_closedBall_zero_iff.2 (hw.trans (by norm_num))⟩, rfl⟩)
      obtain rfl := Subsingleton.elim i 0
      exact hseam p hp
  simp only [Knot.Tube.coords, hG]
  rfl

/-- The inner half of the glued field at the radius `3 / 2` has the degree `-1`. -/
theorem hasPoleDegree_innerReading_glued {s : ℤ}
    (hs : ∀ (t : ℝ) (w : ℂ),
      T'' 0 (t, w) = T' 0 (t, Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) * w))
    (hG : IsRelativeVectorField (𝓡 3) G) (hd : IsDistinguishedField T'' 0 u₁)
    (h : IsGluedField T'' u₀ u₁ G) : HasPoleDegree (innerReading T' G (3 / 2)) (-1) := by
  obtain ⟨hu₁c, hu₁0⟩ : ContinuousOn (fun x => (⟨x, u₁ x⟩ : TangentBundle (𝓡 3) M))
      (solidTorus T'' 0) ∧ ∀ x ∈ solidTorus T'' 0, u₁ x ≠ 0 := by
    obtain ⟨c, l, V, -, ū, ⟨u', hu', -⟩, -⟩ := hd
    exact ⟨hu'.1.1, hu'.1.2.1⟩
  have hm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ‖(((1 - p.1) * a + p.1 * b : ℝ) : ℂ) * p.2‖ ≤ max a b := by
    intro p hp a b ha hb
    have h1 := mem_closedBall_zero_iff.1 hp.2
    have h2 : 0 ≤ (1 - p.1) * a + p.1 * b :=
      add_nonneg (mul_nonneg (by linarith [hp.1.2]) ha) (mul_nonneg hp.1.1 hb)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
    refine (mul_le_of_le_one_right h2 h1).trans ?_
    nlinarith [le_max_left a b, le_max_right a b, hp.1.1, hp.1.2]
  have hsc : ∀ a b : ℝ, Continuous fun p : ℝ × ℂ =>
      (((1 - p.1) * a + p.1 * b : ℝ) : ℂ) * p.2 := fun a b =>
    (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_snd
  -- the field of the solid torus on the disc of radius `1 / 2`
  have hA : HasPoleDegree (fun ζ => T''.coords 0 u₁ (0, ((1 / 2 : ℝ) : ℂ) * ζ)) (-1) := by
    refine hasPoleDegree_homotopy_of_not_south_rim (F := fun p : ℝ × ℂ =>
      T''.coords 0 u₁ (0, (((1 - p.1) * 1 + p.1 * (1 / 2) : ℝ) : ℂ) * p.2)) ?_ (fun p hp e => ?_)
      (fun t ht θ => ?_) (fun ζ _ => by norm_num) (fun ζ _ => by norm_num)
      (T''.hasPoleDegree_coords_of_isDistinguishedField 0 hd)
    · refine T''.continuousOn_coords 0 (F := fun _ => u₁)
        (continuous_const.prodMk (hsc 1 (1 / 2))).continuousOn (hu₁c.comp
          ((T''.continuous 0).comp (continuous_const.prodMk (hsc 1 (1 / 2)))).continuousOn
          fun p hp => ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2
            ((hm p hp 1 (1 / 2) zero_le_one (by norm_num)).trans (by norm_num))⟩, rfl⟩)
    · exact hu₁0 _ ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2
        ((hm p hp 1 (1 / 2) zero_le_one (by norm_num)).trans (by norm_num))⟩, rfl⟩
        ((T''.coords_eq_zero_iff 0).1 e)
    · have hn : ‖(((1 - t) * 1 + t * (1 / 2) : ℝ) : ℂ) * rim θ‖ = (1 - t) * 1 + t * (1 / 2) := by
        rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg]
        linarith [ht.1, ht.2]
      refine not_south_of_snd_ne_zero ?_
      rw [(coords_seam h (by rw [hn]; linarith [ht.2]) (by rw [hn]; linarith [ht.1])).2.2.1
        (by rw [hn]; linarith [ht.1])]
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero ?_))
        (norm_ne_zero_iff.1 ?_) <;> rw [hn] <;> linarith [ht.2]
  have hA' : HasPoleDegree (fun ζ => T''.coords 0 G (0, ((1 / 2 : ℝ) : ℂ) * ζ)) (-1) := by
    obtain ⟨S, hS, hSx, hw⟩ := hA
    refine ⟨S, hS, fun ζ hζ => ?_, hw⟩
    have := hSx ζ hζ
    dsimp only at this ⊢
    rwa [← coords_inner h (by
      rw [norm_mul, Complex.norm_real]
      have := mem_closedBall_zero_iff.1 hζ
      norm_num
      linarith)] at this
  have hcG : ∀ {f : ℝ × ℂ → ℂ}, Continuous f →
      Continuous fun p : ℝ × ℂ => T''.coords 0 G (0, f p) := fun {f} hf => by
    rw [← continuousOn_univ]
    exact T''.continuousOn_coords 0 (F := fun _ => G)
      (continuous_const.prodMk hf).continuousOn
      (hG.1.comp ((T''.continuous 0).comp (continuous_const.prodMk hf))).continuousOn
  -- through the seam
  have hB : HasPoleDegree (fun ζ => T''.coords 0 G (0, ((3 / 2 : ℝ) : ℂ) * ζ)) (-1) := by
    refine hasPoleDegree_homotopy_of_not_south_rim (F := fun p : ℝ × ℂ =>
      T''.coords 0 G (0, (((1 - p.1) * (1 / 2) + p.1 * (3 / 2) : ℝ) : ℂ) * p.2))
      (hcG (hsc _ _)).continuousOn (fun p _ e => hG.2.1 _ ((T''.coords_eq_zero_iff 0).1 e))
      (fun t ht θ => ?_) (fun ζ _ => by norm_num) (fun ζ _ => by norm_num) hA'
    have hn : ‖(((1 - t) * (1 / 2) + t * (3 / 2) : ℝ) : ℂ) * rim θ‖ = 1 / 2 + t := by
      rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg] <;>
        linarith [ht.1, ht.2]
    have h1 : 0 ≤ (T''.coords 0 G (0,
        (((1 - t) * (1 / 2) + t * (3 / 2) : ℝ) : ℂ) * rim θ)).1 := by
      rw [(coords_seam h (by rw [hn]; linarith [ht.1]) (by rw [hn]; linarith [ht.2])).1, hn]
      refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith [ht.2]))
        (mul_le_of_le_one_right Real.pi_pos.le (by linarith [ht.1]))
    have h2 := len_pos (v := T''.coords 0 G (0,
      (((1 - t) * (1 / 2) + t * (3 / 2) : ℝ) : ℂ) * rim θ))
      fun e => hG.2.1 _ ((T''.coords_eq_zero_iff 0).1 e)
    dsimp only
    linarith
  -- turning the frame
  let f : ℝ × ℂ → ℝ × ℂ := fun p => T''.coords 0 G (0, ((3 / 2 : ℝ) : ℂ) * p.2)
  let sheared : ℝ × ℂ → ℝ × ℂ := fun p => ((f p).1, (f p).2 +
    ((p.1 * (s * (f p).1) : ℝ) : ℂ) * Complex.I * (((3 / 2 : ℝ) : ℂ) * p.2))
  have hfc : Continuous f := hcG (continuous_const.mul continuous_snd)
  have hsh : Continuous sheared := hfc.fst.prodMk (hfc.snd.add
    (((Complex.continuous_ofReal.comp (continuous_fst.mul (continuous_const.mul hfc.fst))).mul
      continuous_const).mul (continuous_const.mul continuous_snd)))
  refine hasPoleDegree_homotopy_of_not_south_rim
    (F := fun p : ℝ × ℂ => frameChange ((p.1 : ℂ) * (((3 / 2 : ℝ) : ℂ) * p.2)) (sheared p))
    (continuous_frameChange.comp (((Complex.continuous_ofReal.comp continuous_fst).mul
      (continuous_const.mul continuous_snd)).prodMk hsh)).continuousOn
    (fun p _ => frameChange_ne_zero fun e => ?_) (fun t _ θ => ?_) (fun ζ _ => ?_)
    (fun ζ _ => ?_) hB
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [sheared, Prod.fst_zero, Prod.snd_zero] at e1 e2
    rw [e1] at e2
    simp at e2
    exact hG.2.1 _ ((T''.coords_eq_zero_iff 0).1 (Prod.ext e1 e2))
  · set w := ((3 / 2 : ℝ) : ℂ) * rim θ with hw
    have hn : ‖w‖ = 3 / 2 := by
      rw [hw, norm_mul, norm_rim, mul_one, Complex.norm_real]
      norm_num
    obtain ⟨e1, e2, -, -⟩ := coords_seam h (by rw [hn]; norm_num) hn.le
    rw [hn] at e1 e2
    norm_num at e1 e2
    have hv : sheared (t, rim θ) = (0, ((-(2 / 3) : ℝ) : ℂ) * w) := by
      simp only [sheared, f, ← hw, e1, e2]
      refine Prod.ext rfl ?_
      simp
    refine not_south_of_snd_ne_zero ?_
    dsimp only
    rw [hv, frameChange_radial]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by norm_num))
      (norm_ne_zero_iff.1 (by rw [hn]; norm_num))
  · simp [sheared, f, frameChange_zero]
  · simp only [sheared, f, innerReading, one_mul, Complex.ofReal_one]
    rw [coords_shear hs]

variable (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
  (hT' : IsNewTube φ T')

include hT' in
omit [IsManifold (𝓡 3) ∞ M] in
/-- The preimage of a point of a directed tube has the value of `Q` of its radius. -/
theorem sndSq_of_eq [T2Space M] {s : ℤ}
    (hs : ∀ (t : ℝ) (w : ℂ),
      T'' 0 (t, w) = T' 0 (t, Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) * w))
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ greatCircle.complement)
    (hinj : InjOn φ (greatCircle.complement : Set _))
    (hcore : ∀ t, T' 0 (t, 0) ≠ φ y) {t : ℝ} {w : ℂ} (e : T'' 0 (t, w) = φ y) :
    sndSq y = ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
  rw [hs] at e
  set z := Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) * w with hz
  have hn : ‖z‖ = ‖w‖ := by rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hz0 : z ≠ 0 := fun h0 => hcore t (by rw [← e, h0])
  obtain ⟨a, θ, he⟩ := SurgeryData.exists_exp_eq hz0
  rw [← he, hT'] at e
  have h := hinj ((tube 0).mem_complement 0 _ (Complex.exp_ne_zero _)) hy e
  rw [← h, sndSq_tube, ← hn, ← he]
  simp [Complex.norm_exp]

include hφ hT' in
/-- **The degree of the structure presented by a charge is `(k - 1) / 2`.** -/
theorem exists_degree_of_isChargeStructure {k : Fin 1 → ℤ} {σ : SmoothEulerStructure (𝓡 3) M}
    (h : IsChargeStructure o (tube 0) φ k σ) :
    ∃ (G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G) (d : ℤ),
      mk G hG = σ ∧ k 0 = 2 * d + 1 ∧ HasSphereDegree φ T' 1 G d := by
  have := hφ.1
  obtain ⟨-, -, u, K', T'', u₀, u₁, G, hG, hu, hd, hu₀, hdist, hglue, hσ⟩ := h
  obtain ⟨s, hs⟩ := exists_twist_eq hT' hd
  have hrange := range_eq_complement hφ hT'
  have hcore : ∀ y ∈ (greatCircle.complement : Set _), ∀ t, T' 0 (t, 0) ≠ φ y :=
    fun y hy t e => core_notMem_image hrange 0 t ⟨y, hy, e.symm⟩
  obtain ⟨d, hdeg⟩ := exists_hasSphereDegree hφ hT' hG (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  refine ⟨G, hG, d, hσ, ?_, hdeg.radius hφ hT' hG (by norm_num) le_rfl⟩
  have hurel : IsRelativeOn {collar (tube 0) 0 1} (tube 0).exterior u := by
    obtain ⟨l, V, ⟨ū, ⟨u', hu', -⟩, -⟩, -⟩ := hu
    rw [range_collar_tube] at hu'
    exact hu'.1
  have hpull : ∀ y ∈ (tube 0).exterior, pullBack φ u₀ y = u y := fun y hy =>
    pullBack_of_eq (bijective_mfderiv hφ ((tube 0).exterior_subset_coe_complement hy)) (hu₀ y hy)
  -- on the collar the field of the exterior is not vertical
  have hnv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ,
      (exteriorDisc u (collarRadius t * rim θ)).2 ≠ 0 := by
    intro t ht θ e
    have hρ : 1 ≤ 1 + t / 2 := by linarith [ht.1]
    set w := ((1 + t / 2 : ℝ) : ℂ) * rim (-θ) with hw
    have hn : ‖w‖ = 1 + t / 2 := by
      rw [hw, norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hc := (coords_seam hglue (by rw [hn]; linarith [ht.1]) (by rw [hn]; linarith [ht.2])).2.2.2
      (by rw [hn]; linarith [ht.1])
    have h1 := congrArg Prod.snd (outerReading_rim hφ hT' hρ (G := u₀) (-θ))
    rw [innerReading, ← hw, coords_shear hs, hc] at h1
    dsimp only at h1
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at h1
    have hfr := frameChange_radial 1 (-‖w‖⁻¹) w
    rw [Complex.ofReal_one, one_mul] at hfr
    rw [hfr] at h1
    have hconj : conj (rim (-θ)) = rim θ := by
      rw [rim, rim, ← Complex.exp_conj]
      simp
    have hout : exteriorDisc (pullBack φ u₀) ((outerScale (1 + t / 2) : ℂ) * conj (rim (-θ))) =
        exteriorDisc u (collarRadius t * rim θ) := by
      unfold exteriorDisc
      rw [hpull _ (exteriorPoint_mem _), hconj]
      rfl
    rw [outerReading, Prod.smul_snd, hout, e, smul_zero] at h1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero (by
      rw [hn]; linarith [ht.1])))) (norm_ne_zero_iff.1 (by rw [hn]; linarith [ht.1])) h1.symm
  obtain ⟨n, hn⟩ := exists_exterior_degree hurel
  have hk := charge_eq_degree hu hn
  have hsmall := (degree_shrink hurel fun t ht θ => not_south_of_snd_ne_zero (hnv t ht θ)).1 hn
  -- the outer half is the field of the exterior
  have hscale : outerScale (3 / 2) = collarRadius 1 := by norm_num [outerScale, collarRadius]
  have houter : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      exteriorDisc (pullBack φ G) ((collarRadius 1 : ℂ) * ζ) =
        exteriorDisc u (collarRadius 1 * ζ) := by
    intro ζ hζ
    set y := exteriorPoint (1, (collarRadius 1 : ℂ) * ζ)
    have hye : y ∈ (tube 0).exterior := exteriorPoint_mem _
    have hyc := (tube 0).exterior_subset_coe_complement hye
    have hq : 9 / 13 ≤ sndSq y := by
      have hr : ‖(collarRadius 1 : ℂ) * ζ‖ ≤ collarRadius 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (collarRadius_mem zero_le_one).1]
        exact mul_le_of_le_one_right (collarRadius_mem zero_le_one).1
          (mem_closedBall_zero_iff.1 hζ)
      rw [sndSq_exteriorPoint, CircleLog.retract_of_mem (mem_closedBall_zero_iff.2
        (hr.trans (collarRadius_mem zero_le_one).2))]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
      have h3 : collarRadius 1 ^ 2 = 8 / 13 := by
        rw [collarRadius, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have hGy : G (φ y) = u₀ (φ y) := by
      by_cases hseam : ∃ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 ∧ φ y = seam T'' 0 p
      · obtain ⟨p, hp, hpe⟩ := hseam
        have hsn := sndSq_of_eq hT' hs hyc hφ.injOn (hcore y hyc) hpe.symm
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hp.2])] at hsn
        rw [hsn, le_div_iff₀ (by positivity)] at hq
        have hp0 : p.2.2 = 0 := by nlinarith [hp.1, hp.2]
        obtain ⟨-, hG'⟩ := hglue.1 0 p ⟨hp.1, by rw [hp0]; norm_num⟩
        rw [hpe, hG', hp0, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
      · simp only [not_exists, not_and] at hseam
        refine (hglue.2.2 _ fun i p hp => ?_).1 fun hm => ?_
        · obtain rfl := Subsingleton.elim i 0
          exact hseam p hp
        · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hm
          obtain rfl := Subsingleton.elim i 0
          rw [mem_ball_zero_iff] at hw
          rw [sndSq_of_eq hT' hs hyc hφ.injOn (hcore y hyc) e, le_div_iff₀ (by positivity)] at hq
          nlinarith [norm_nonneg w]
    have hpb : pullBack φ G y = u y := by
      rw [← hpull y hye]
      simp only [pullBack, hGy]
    simp only [exteriorDisc, y] at hpb ⊢
    rw [hpb]
  have hout : HasPoleDegree (outerReading φ G (3 / 2)) (-n) := by
    refine hasPoleDegree_outerReading ?_
    obtain ⟨S, hS, hSx, hw⟩ := hsmall
    refine ⟨S, hS, fun ζ hζ => ?_, hw⟩
    dsimp only
    rw [hscale, houter ζ hζ]
    exact hSx ζ hζ
  have := hdeg.eq_sub hφ hT' hG.2.1 (by norm_num)
    (hasPoleDegree_innerReading_glued hs hG (hdist 0) hglue) hout
  omega

end Manifold3.ZeroSurgery
