/-
The radial homotopy that makes the fields of degree -1 constant.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.LocalParametrix
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotAlgebra
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial homotopy

When all derivatives of the fields of degree `-1` are seen by an operator of degree one, line
integrals from the origin are a homotopy that makes these fields constant on a ball, as in
Poincaré's lemma.  A cut-off keeps the supports compact.

## Main definitions

* `BVTheory.radialHomotopy`

## Main results

* `BVTheory.isProperFieldMap_radialHomotopy`
* `BVTheory.homotopyRemainder_radialHomotopy`: up to the homotopy the fields of degree `-1` are
  their values at the origin.
-/

open scoped Manifold ContDiff Topology
open Set Function MeasureTheory

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {Q : FieldOp E}

/-- The line integrals from the origin of the fields of degree zero, read by the constants `L` as
one-forms, with values in degree `-1` and cut off by `χ`. -/
def radialHomotopy (E : FieldBundle n (EuclideanSpace ℝ (Fin n)))
    (L : Fin E.size → Fin n → Fin E.size → ℝ) (χ : EuclideanSpace ℝ (Fin n) → ℝ) : FieldOp E :=
  fun u x a => if E.degree a = -1 then
    χ x * ∫ s in (0 : ℝ)..1, ∑ i, x i * ∑ b, L a i b * u (s • x) b else 0

variable {L : Fin E.size → Fin n → Fin E.size → ℝ} {χ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The integrand is continuous along the ray. -/
theorem continuous_radialIntegrand {u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ}
    (hu : Continuous u) (x : EuclideanSpace ℝ (Fin n)) (a : Fin E.size) :
    Continuous fun s : ℝ => ∑ i, x i * ∑ b, L a i b * u (s • x) b :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul <| continuous_finsetSum _ fun b _ =>
    continuous_const.mul ((continuous_apply b).comp (hu.comp (continuous_id.smul continuous_const)))

/-- The rays from the origin to a compact set are a compact set. -/
theorem isCompact_rays {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) :
    IsCompact ((fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.1 • p.2) '' (Icc 0 1 ×ˢ C)) :=
  (isCompact_Icc.prod hC).image (continuous_fst.smul continuous_snd)

/-- The value over a compact set is decided on the rays. -/
theorem radialHomotopy_eq_zero {C : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ}
    (h0 : ∀ y ∈ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.1 • p.2) '' (Icc 0 1 ×ˢ C),
      u =ᶠ[𝓝 y] 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    radialHomotopy E L χ u x = 0 := by
  funext a
  simp only [radialHomotopy, Pi.zero_apply, ite_eq_right_iff]
  intro _
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
  · simp
  · rw [uIcc_of_le zero_le_one] at hs
    have hu : u (s • x) = 0 := (h0 _ ⟨(s, x), ⟨hs, hx⟩, rfl⟩).eq_of_nhds
    simp [hu]

/-- **The radial homotopy is a proper map.** -/
theorem isProperFieldMap_radialHomotopy (hE : ∀ x, E.proj x = 1) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) : IsProperFieldMap (radialHomotopy E L χ) := by
  have hP : ∀ u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ, E.projectField u = u := fun u => by
    funext x
    simp [FieldBundle.projectField, hE]
  refine ⟨fun u v hu hv => ?_, fun c u _ => ?_, fun m Φ hΦ => ?_, fun u _ => by rw [hP],
    fun u _ => hP _, fun C hC => ⟨_, isCompact_rays hC, fun u _ h0 x hx =>
      radialHomotopy_eq_zero h0 hx⟩, fun C _ => ⟨tsupport χ, hχc, fun u _ _ x hx => ?_⟩⟩
  · funext x a
    simp only [radialHomotopy, Pi.add_apply]
    split_ifs
    · rw [← mul_add, ← intervalIntegral.integral_add
        ((continuous_radialIntegrand hu.continuous x a).intervalIntegrable _ _)
        ((continuous_radialIntegrand hv.continuous x a).intervalIntegrable _ _)]
      simp only [mul_add, Finset.sum_add_distrib]
    · simp
  · funext x a
    simp only [radialHomotopy, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [mul_left_comm c, ← intervalIntegral.integral_const_mul c]
      simp only [Finset.mul_sum, mul_left_comm c]
    · simp
  · have hΦ' : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        Φ q.1 q.2 := contMDiff_iff_contDiff.1 (hΦ.comp
      (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
    refine contMDiff_pi_space.2 fun a => ?_
    by_cases ha : E.degree a = -1
    · simp only [radialHomotopy, if_pos ha]
      refine (ContDiff.contMDiff
        (f := fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          χ q.2 * ∫ s in (0 : ℝ)..1, ∑ i, q.2 i * ∑ b, L a i b * Φ q.1 (s • q.2) b) ?_).comp
          (contMDiff_fst.prodMk_space contMDiff_snd)
      refine (hχ.comp contDiff_snd).mul (contDiff_intervalIntegral_of_contDiff ?_)
      refine ContDiff.sum fun i _ => ContDiff.mul ?_ (ContDiff.sum fun b _ => contDiff_const.mul ?_)
      · exact (contDiff_piLp_apply 2 (i := i)).comp (contDiff_snd.comp contDiff_fst)
      · exact (contDiff_apply ℝ ℝ b).comp (hΦ'.comp ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))))
    · simp only [radialHomotopy, if_neg ha]
      exact contMDiff_const
  · funext a
    simp [radialHomotopy, image_eq_zero_of_notMem_tsupport hx]

/-- It lowers the degree by one. -/
theorem isHomogeneousFieldMap_radialHomotopy (hL : ∀ a i b, E.degree b ≠ 0 → L a i b = 0) :
    IsHomogeneousFieldMap (-1) (radialHomotopy E L χ) := fun u _ a x h => by
  simp only [radialHomotopy, ite_eq_right_iff]
  intro ha
  have h0 : ∀ (s : ℝ) i b, L a i b * u (s • x) b = 0 := fun s i b => by
    by_cases hb : E.degree b = 0
    · rw [h _ _ (by omega), mul_zero]
    · rw [hL a i b hb, zero_mul]
  simp [h0]

/-- It keeps the balls around the origin. -/
theorem keepsCompactsIn_radialHomotopy (r : ℝ) :
    KeepsCompactsIn (radialHomotopy E L χ) (Metric.ball 0 r) := fun C hC hCc => by
  refine ⟨_, ?_, isCompact_rays hCc, fun u _ h0 x hx => radialHomotopy_eq_zero h0 hx⟩
  rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
  have := mem_ball_zero_iff.1 (hC hx)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans_lt this

/-- **The fields of degree `-1` are constant up to the homotopy** when `L` reads their derivatives
off the operator. -/
theorem homotopyRemainder_radialHomotopy (hE : ∀ x, E.proj x = 1) (hQ : IsFieldOperator 1 Q)
    (hlow : ∀ a, -1 ≤ E.degree a)
    (hL : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ a, E.degree a = -1 → ∀ i y,
      ∑ b, L a i b * Q u y b = fderiv ℝ (fun z => u z a) y (EuclideanSpace.single i 1))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) {a : Fin E.size} (ha : E.degree a = -1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : χ x = 1) :
    homotopyRemainder Q (radialHomotopy E L χ) u x a = u 0 a := by
  have hH := isProperFieldMap_radialHomotopy (L := L) hE hχ hχc
  have h1 : Q (radialHomotopy E L χ u) x a = 0 :=
    hQ.apply_eq_zero _ (hH.contMDiff_apply hu) a x fun y c hc => by
      have := hlow c
      omega
  have hua : ContDiff ℝ ∞ fun z => u z a :=
    (contDiff_apply ℝ ℝ a).comp (contMDiff_iff_contDiff.1 hu)
  have h2 : ∀ s : ℝ, ∑ i, x i * ∑ b, L a i b * Q u (s • x) b =
      fderiv ℝ (fun z => u z a) (s • x) x := fun s => by
    simp only [hL u hu a ha]
    rw [← congrArg (fderiv ℝ (fun z => u z a) (s • x))
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x), map_sum]
    simp
  have h3 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (s • x) a)
      (fderiv ℝ (fun z => u z a) (s • x) x) s := fun s => by
    have := ((hua.differentiable (by simp)) (s • x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const x)
    rwa [one_smul] at this
  have h4 : radialHomotopy E L χ (Q u) x a = u x a - u 0 a := by
    simp only [radialHomotopy, if_pos ha, hx, one_mul, h2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h3 s)]
    · simp
    · exact (((hua.continuous_fderiv (by simp)).comp
        (continuous_id.smul continuous_const)).clm_apply continuous_const).intervalIntegrable _ _
  simp only [homotopyRemainder, Pi.sub_apply, h1, h4]
  simp [FieldBundle.projectField, hE]

end BVTheory
