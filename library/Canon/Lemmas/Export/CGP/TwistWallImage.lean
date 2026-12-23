/-
A flattened loop, an image that is a bundle, and a reflection.
-/
import Canon.Export.CGP.TwistWall
import Canon.Lemmas.Export.CGP.UprightLoop
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Images that are straight bundles

`Export.flatten` is a diffeomorphism of space that moves points along the second axis and makes
the upright unit circle straight between the heights `-1/4` and `1/4`.  The image of the upright
loop is there a bundle of two opposite strands with the framing of the first axis.  The loop is
not its own image under the reflection of the first axis, which turns the framing round.

## Main results

* `Export.exists_bundle_flatten`: the image of the loop is a straight bundle at all those heights.
* `Export.not_isImageUnder_reflection`: the differential moves the framing.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Skein (ofCoords3 ofCoords3_apply)
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace Export

/-- The bump that is `1` up to the height `1/2` and `0` from the height `3/4` on. -/
def flatBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The half width of the circle at the height `z`, continued to a positive function. -/
def halfWidth (z : ℝ) : ℝ :=
  Real.sqrt (1 - z ^ 2 * flatBump z)

theorem halfWidth_arg_pos (z : ℝ) : 0 < 1 - z ^ 2 * flatBump z := by
  rcases le_or_gt (3 / 4) |z| with h | h
  · rw [flatBump.zero_of_le_dist (by simpa [flatBump, Real.dist_eq] using h)]
    norm_num
  · nlinarith [flatBump.le_one (x := z), flatBump.nonneg (x := z), sq_nonneg z, sq_abs z,
      abs_nonneg z]

theorem halfWidth_pos (z : ℝ) : 0 < halfWidth z :=
  Real.sqrt_pos.2 (halfWidth_arg_pos z)

theorem contDiff_halfWidth : ContDiff ℝ ∞ halfWidth :=
  (contDiff_const.sub ((contDiff_id.pow 2).mul flatBump.contDiff)).sqrt
    fun z => (halfWidth_arg_pos z).ne'

theorem halfWidth_of_abs_le {z : ℝ} (hz : |z| ≤ 1 / 2) : halfWidth z = Real.sqrt (1 - z ^ 2) := by
  rw [halfWidth, flatBump.one_of_mem_closedBall (by simpa [flatBump, Real.dist_eq] using hz),
    mul_one]

/-- The map `(x, y, z) ↦ (x, y / halfWidth z, z)` as a diffeomorphism of space. -/
def flatten : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0, p 1 / halfWidth (p 2), p 2]
  invFun p := !₂[p 0, p 1 * halfWidth (p 2), p 2]
  left_inv p := by ext i; fin_cases i <;> simp [div_mul_cancel₀ _ (halfWidth_pos _).ne']
  right_inv p := by ext i; fin_cases i <;> simp [mul_div_cancel_right₀ _ (halfWidth_pos _).ne']
  contMDiff_toFun := contMDiff_iff_contDiff.2 <| contDiff_euclidean.2 fun i => by
    have h0 := fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff (n := ∞)
    fin_cases i
    · exact h0 0
    · exact (h0 1).div (contDiff_halfWidth.comp (h0 2)) fun p => (halfWidth_pos _).ne'
    · exact h0 2
  contMDiff_invFun := contMDiff_iff_contDiff.2 <| contDiff_euclidean.2 fun i => by
    have h0 := fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff (n := ∞)
    fin_cases i
    · exact h0 0
    · exact (h0 1).mul (contDiff_halfWidth.comp (h0 2))
    · exact h0 2

theorem flatten_apply (p : EuclideanSpace ℝ (Fin 3)) :
    flatten p = !₂[p 0, p 1 / halfWidth (p 2), p 2] :=
  rfl

theorem hasFDerivAt_flatten (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt flatten (fderiv ℝ flatten p) p :=
  ((contMDiff_iff_contDiff.1 flatten.contMDiff).differentiable (by simp) p).hasFDerivAt

/-- The differential keeps the third component and the first, and stretches the second. -/
theorem fderiv_flatten (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ flatten p v 0 = v 0 ∧ fderiv ℝ flatten p v 2 = v 2 ∧
      (v 2 = 0 → fderiv ℝ flatten p v 1 = v 1 / halfWidth (p 2)) := by
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hd : ∀ i, HasDerivAt (fun t : ℝ => flatten (p + t • v) i) (fderiv ℝ flatten p v i) 0 :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      0 ((hasFDerivAt_flatten p).comp_hasDerivAt_of_eq 0 hline (by simp))
  have haff : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  refine ⟨(hd 0).unique ?_, (hd 2).unique ?_, fun h => (hd 1).unique ?_⟩
  · simpa [flatten_apply] using haff (p 0) (v 0)
  · simpa [flatten_apply] using haff (p 2) (v 2)
  · simpa [flatten_apply, h] using (haff (p 1) (v 1)).div_const (halfWidth (p 2))

theorem preserves_flatten :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) flatten := by
  intro p
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  have h := fun j : Fin 3 => fderiv_flatten p (EuclideanSpace.single j (1 : ℝ))
  have e00 := (h 0).1
  have e20 := (h 0).2.1
  have e10 := (h 0).2.2 (by simp)
  have e01 := (h 1).1
  have e21 := (h 1).2.1
  have e11 := (h 1).2.2 (by simp)
  have e02 := (h 2).1
  have e22 := (h 2).2.1
  simp [Module.Basis.toMatrix_apply, e00, e20, e10, e01, e21, e11, e02, e22] at *
  simp [halfWidth_pos]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The point of the upright unit circle at the angle `θ`. -/
def upCircle (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, Real.cos θ, Real.sin θ]

/-- The velocity of the upright unit circle. -/
def upVel (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, -Real.sin θ, Real.cos θ]

theorem hasDerivAt_upCircle (θ : ℝ) : HasDerivAt upCircle (upVel θ) θ := by
  have h : upCircle = fun t => ofCoords3 (0, Real.cos t, Real.sin t) :=
    funext fun t => by rw [ofCoords3_apply]; rfl
  have h' : upVel θ = ofCoords3 (0, -Real.sin θ, Real.cos θ) := by rw [ofCoords3_apply]; rfl
  rw [h, h']
  exact ofCoords3.hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ (0 : ℝ)).prodMk ((Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)))

/-- A coloured point of the upright unit loop: on the circle, directed as it, framed by the first
axis up to multiples of the tangent. -/
theorem exists_of_mem_strands_uprightLoop {X : C}
    {z : Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ (uprightLoop 1 one_pos X).strands) :
    ∃ θ : ℝ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z.1 = upCircle θ ∧
      (z.2.1 : EuclideanSpace ℝ (Fin 3)) = a • upVel θ ∧
      (z.2.2.1 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 (1 : ℝ) + c • upVel θ ∧
      z.2.2.2 = X := by
  obtain ⟨_, ⟨r, s, -, a, ha, b, hb, c, rfl⟩, rfl⟩ := hz
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (4 : ℝ) •
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hA : HasFDerivAt (fun q => ofCoords3 (standUpBy 1 q)) (ofCoords3.comp A)
      (roundStrand s) := by
    refine ofCoords3.hasFDerivAt.comp (roundStrand s) ?_
    have h : standUpBy 1 = fun q => A q + (-2, -2, -2) := by
      funext q
      simp [standUpBy, A, Prod.ext_iff]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    rw [h]
    exact A.hasFDerivAt.add_const _
  have hD : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => ofCoords3 (standUpBy 1 q))
      (roundStrand s) v = ofCoords3 (A v) := fun v => by
    rw [mfderiv_eq_fderiv, hA.fderiv]
    rfl
  have hvel : ofCoords3 (A (deriv roundStrand s)) = (2 * Real.pi) • upVel (2 * Real.pi * s) := by
    rw [deriv_roundStrand, ofCoords3_apply]
    ext i
    fin_cases i <;> simp [A, upVel] <;> ring
  have hframe : ofCoords3 (A (0, 0, 1)) = (4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
    rw [ofCoords3_apply]
    ext i
    fin_cases i <;> simp [A]
  refine ⟨2 * Real.pi * s, a * (2 * Real.pi), by positivity, 4 * b, by positivity,
    c * (2 * Real.pi), ?_, ?_, ?_, rfl⟩
  · show ofCoords3 (standUpBy 1 (roundStrand s)) = _
    rw [ofCoords3_apply]
    ext i
    fin_cases i <;> simp [standUpBy, roundStrand, upCircle]
  · refine (hD ((a * outward true) • deriv roundStrand s)).trans ?_
    rw [map_smul, map_smul, hvel]
    simp [outward, smul_smul]
    rfl
  · have key : ∀ v w : ℝ × ℝ × ℝ, ofCoords3 (A (b • v + c • w)) =
        b • ofCoords3 (A v) + c • ofCoords3 (A w) := by simp
    refine (hD _).trans ((key (0, 0, 1) (deriv roundStrand s)).trans ?_)
    rw [hvel, hframe, smul_smul, smul_smul, mul_comm b 4]
    rfl

/-- The upright loop has no coupon. -/
theorem coupons_uprightLoop {ρ : ℝ} (hρ : 0 < ρ) (X : C) :
    (uprightLoop ρ hρ X).coupons = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro w ⟨_, ⟨c, -⟩, -⟩
  exact c.elim0

/-- Near the height zero the flattened circle runs straight: `y` is the sign of the cosine and
the velocity is vertical. -/
theorem flatten_upCircle {θ : ℝ} (hθ : |Real.sin θ| ≤ 1 / 4) :
    (Real.cos θ / |Real.cos θ| = 1 ∧ 0 < Real.cos θ ∨
        Real.cos θ / |Real.cos θ| = -1 ∧ Real.cos θ < 0) ∧
      flatten (upCircle θ) 1 = Real.cos θ / |Real.cos θ| ∧
      fderiv ℝ flatten (upCircle θ) (upVel θ) = Real.cos θ • EuclideanSpace.single 2 (1 : ℝ) := by
  have hne : Real.cos θ ≠ 0 := fun h => by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [h] at h1
    nlinarith [sq_abs (Real.sin θ), abs_nonneg (Real.sin θ)]
  have hside : ∀ᶠ t in 𝓝 θ, flatten (upCircle t) 1 = Real.cos θ / |Real.cos θ| := by
    have h1 : ∀ᶠ t in 𝓝 θ, |Real.sin t| < 1 / 2 :=
      (Real.continuous_sin.abs.continuousAt.eventually_lt continuousAt_const (by linarith))
    have h2 : ∀ᶠ t in 𝓝 θ, 0 < Real.cos t * Real.cos θ :=
      continuousAt_const.eventually_lt (Real.continuous_cos.mul continuous_const).continuousAt
        (mul_self_pos.2 hne)
    filter_upwards [h1, h2] with t ht htc
    simp only [flatten_apply, upCircle]
    simp [halfWidth_of_abs_le ht.le, ← Real.abs_cos_eq_sqrt_one_sub_sin_sq]
    rcases lt_or_gt_of_ne hne with h | h
    · have : Real.cos t < 0 := by nlinarith
      simp [abs_of_neg h, abs_of_neg this, h.ne, this.ne]
    · have : 0 < Real.cos t := by nlinarith
      simp [abs_of_pos h, abs_of_pos this, h.ne', this.ne']
  refine ⟨?_, hside.self_of_nhds, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact .inr ⟨by rw [abs_of_neg h, div_neg, div_self hne], h⟩
    · exact .inl ⟨by rw [abs_of_pos h, div_self hne], h⟩
  have h1 : HasDerivAt (fun t => flatten (upCircle t) 1)
      (fderiv ℝ flatten (upCircle θ) (upVel θ) 1) θ :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt θ
      ((hasFDerivAt_flatten _).comp_hasDerivAt θ (hasDerivAt_upCircle θ))
  have h0 :=
    h1.unique ((hasDerivAt_const θ (Real.cos θ / |Real.cos θ|)).congr_of_eventuallyEq hside)
  have hv := fderiv_flatten (upCircle θ) (upVel θ)
  ext i
  fin_cases i
  · simpa [upVel] using hv.1
  · simpa using h0
  · simpa [upVel] using hv.2.1

/-- **An image that is a bundle.**  The flattened upright loop is the image of the loop and is,
at all heights from `-1/4` to `1/4`, a bundle of two opposite straight strands. -/
theorem exists_bundle_flatten (X : C) :
    ∃ T : InManifold C (Manifold.Orientation.euclidean 3),
      IsImageUnder flatten (uprightLoop 1 one_pos X) T ∧
        IsStraightBundle T [(X, false), (X, true)] univ 6 (-(1 / 4)) (1 / 4) := by
  refine ⟨(uprightLoop 1 one_pos X).mapDiffeomorph flatten preserves_flatten, ⟨rfl, rfl⟩,
    ?_, fun j h hh => ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ - h0
    obtain ⟨θ, a, ha, b, hb, c, hp, hu, hv, hX⟩ := exists_of_mem_strands_uprightLoop hz
    have hD : ∀ w : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) (𝓡 3) flatten z.1 w = fderiv ℝ flatten (upCircle θ) w := fun w => by
      rw [mfderiv_eq_fderiv, hp]
      rfl
    have h0' : flatten z.1 2 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := h0
    have hsin : |Real.sin θ| ≤ 1 / 4 := by
      rw [hp] at h0'
      exact abs_le.2 (by simpa [flatten_apply, upCircle] using h0')
    obtain ⟨hsign, hy, hvel⟩ := flatten_upCircle hsin
    have he := fderiv_flatten (upCircle θ) (EuclideanSpace.single 0 (1 : ℝ))
    have hframe : fderiv ℝ flatten (upCircle θ) (EuclideanSpace.single 0 (1 : ℝ)) =
        EuclideanSpace.single 0 (1 : ℝ) := by
      ext i
      fin_cases i
      · simpa using he.1
      · simpa using he.2.2 (by simp)
      · simpa using he.2.1
    have ht : (mfderiv (𝓡 3) (𝓡 3) flatten z.1 z.2.1 : EuclideanSpace ℝ (Fin 3)) =
        (a * Real.cos θ) • EuclideanSpace.single 2 (1 : ℝ) := by
      refine (hD _).trans ?_
      rw [hu, map_smul, hvel, smul_smul]
    have hf : (mfderiv (𝓡 3) (𝓡 3) flatten z.1 z.2.2.1 : EuclideanSpace ℝ (Fin 3)) =
        b • EuclideanSpace.single 0 (1 : ℝ) +
          (c * Real.cos θ) • EuclideanSpace.single 2 (1 : ℝ) := by
      have key : ∀ v w : EuclideanSpace ℝ (Fin 3), fderiv ℝ flatten (upCircle θ) (b • v + c • w) =
          b • fderiv ℝ flatten (upCircle θ) v + c • fderiv ℝ flatten (upCircle θ) w := by simp
      refine (hD _).trans ?_
      rw [hv]
      exact (key _ _).trans (by rw [hvel, hframe, smul_smul]; rfl)
    rcases hsign with ⟨hq, hc⟩ | ⟨hq, hc⟩
    · refine ⟨⟨1, by simp⟩, ?_, ?_, hX, ⟨a * Real.cos θ, mul_pos ha hc, ?_⟩, b, hb, _, hf⟩
      · show flatten z.1 0 = 0
        rw [hp]
        simp [flatten_apply, upCircle]
      · show flatten z.1 1 = bundleLane 6 2 1
        rw [hp, hy, hq]
        norm_num [bundleLane]
      · exact ht.trans (by simp [outward]; rfl)
    · refine ⟨⟨0, by simp⟩, ?_, ?_, hX, ⟨a * -Real.cos θ, mul_pos ha (neg_pos.2 hc), ?_⟩,
        b, hb, _, hf⟩
      · show flatten z.1 0 = 0
        rw [hp]
        simp [flatten_apply, upCircle]
      · show flatten z.1 1 = bundleLane 6 2 0
        rw [hp, hy, hq]
        norm_num [bundleLane]
      · exact ht.trans (by simp [outward]; rfl)
  · have hh' : |h| ≤ 1 / 4 := abs_le.2 hh
    have h1 : -1 ≤ h ∧ h ≤ 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hcos : 0 < Real.cos (Real.arcsin h) := by
      rw [Real.cos_arcsin]
      exact Real.sqrt_pos.2 (by nlinarith [sq_abs h, abs_nonneg h])
    have key : ∀ θ : ℝ, Real.sin θ = h →
        ∃ z ∈ ((uprightLoop 1 one_pos X).mapDiffeomorph flatten preserves_flatten).strands,
          z.1 = flatten (upCircle θ) := by
      intro θ _
      obtain ⟨z, hz, hp, -⟩ := exists_strand_uprightLoop (ρ := 1) one_pos X
        (θ := toIcoMod Real.two_pi_pos 0 θ)
        ⟨(toIcoMod_mem_Ico' Real.two_pi_pos θ).1, (toIcoMod_mem_Ico' Real.two_pi_pos θ).2.le⟩
      refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      show flatten z.1 = _
      have hcos : Real.cos (toIcoMod Real.two_pi_pos 0 θ) = Real.cos θ := by
        rw [toIcoMod, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi]
      have hsin : Real.sin (toIcoMod Real.two_pi_pos 0 θ) = Real.sin θ := by
        rw [toIcoMod, zsmul_eq_mul, Real.sin_sub_int_mul_two_pi]
      rw [hp, one_mul, one_mul, hcos, hsin]
      rfl
    have hend : ∀ θ : ℝ, Real.sin θ = h → (0 < Real.cos θ ↔ (j : ℕ) = 1) →
        ∃ z ∈ ((uprightLoop 1 one_pos X).mapDiffeomorph flatten preserves_flatten).strands,
          z.1 = !₂[0, bundleLane 6 2 j, h] := by
      intro θ hs hj
      obtain ⟨z, hz, hp⟩ := key θ hs
      obtain ⟨hsign, hy, -⟩ := flatten_upCircle (θ := θ) (by rw [hs]; exact hh')
      refine ⟨z, hz, hp.trans ?_⟩
      ext i
      fin_cases i
      · simp [flatten_apply, upCircle]
      · simp only [Fin.mk_one, Fin.isValue]
        rw [hy]
        rcases hsign with ⟨hq, hc⟩ | ⟨hq, hc⟩
        · simp [hq, hj.1 hc, bundleLane]
          norm_num
        · have h0 : (j : ℕ) = 0 := by
            have h2 : (j : ℕ) < 2 := j.isLt
            rcases Nat.lt_succ_iff.1 h2 |>.lt_or_eq with h3 | h3
            · omega
            · exact absurd (hj.2 h3) hc.not_gt
          simp [hq, h0, bundleLane]
          norm_num
      · simp [flatten_apply, upCircle, hs]
    by_cases hj : (j : ℕ) = 1
    · exact hend (Real.arcsin h) (Real.sin_arcsin h1.1 h1.2) (iff_of_true hcos hj)
    · refine hend (Real.pi - Real.arcsin h)
        (by rw [Real.sin_pi_sub, Real.sin_arcsin h1.1 h1.2]) (iff_of_false ?_ hj)
      rw [Real.cos_pi_sub]
      linarith
  · rintro w ⟨w₀, hw₀, rfl⟩
    rw [coupons_uprightLoop] at hw₀
    exact hw₀.elim

/-- The reflection of the first axis keeps the points of the loop and turns its framing round. -/
theorem not_isImageUnder_reflection (X : C) :
    ¬ IsImageUnder (fun p : EuclideanSpace ℝ (Fin 3) => !₂[-p 0, p 1, p 2])
      (uprightLoop 1 one_pos X) (uprightLoop 1 one_pos X) := by
  intro h
  obtain ⟨z, hz, -⟩ := exists_strand_uprightLoop (ρ := 1) one_pos X (θ := 0)
    ⟨le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨θ, a, ha, b, hb, c, hp, -, hv, -⟩ := exists_of_mem_strands_uprightLoop hz
  obtain ⟨θ', a', -, b', hb', c', -, -, hv', -⟩ :=
    exists_of_mem_strands_uprightLoop (h.1.symm ▸ mem_image_of_mem _ hz)
  let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ofCoords3.comp ((-EuclideanSpace.proj 0).prod
      ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2)))
  have hR : (fun p : EuclideanSpace ℝ (Fin 3) => !₂[-p 0, p 1, p 2]) = R := by
    funext p
    simp [R, ofCoords3_apply]
  simp only [hR, mfderiv_eq_fderiv, R.fderiv] at hv'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv'
  have e : ∀ v : EuclideanSpace ℝ (Fin 3), R v 0 = -v 0 := fun v => by simp [R, ofCoords3_apply]
  have e1 : ∀ (x : ℝ) (y : ℝ) (φ : ℝ),
      (x • EuclideanSpace.single 0 (1 : ℝ) + y • upVel φ : EuclideanSpace ℝ (Fin 3)) 0 = x :=
    fun x y φ => by simp [upVel]
  have h1 : -b = b' := by
    refine Eq.trans ?_ (h0.trans (e1 b' c' θ'))
    exact ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) => R v 0) hv).trans
      ((e _).trans (congrArg Neg.neg (e1 b c θ)))).symm
  linarith

end Export

end
