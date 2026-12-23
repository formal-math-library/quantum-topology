/-
The handle of the trace of the zero-framed unknot.
-/
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Cylinder
import Canon.Manifold.FramedSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The handle of the trace

The handle is the part of the trace in `chart (-1)`: the point `(u, v)` of `D² × D²` goes to the
point with coordinates `(u, conj v)`.  It meets the cylinder in the solid torus over the equator,
which is the standard tube of the great circle at the top of the cylinder.

## Main definitions

* `FloerAnalysis.UnknotTrace.handle`: the handle.
* `FloerAnalysis.UnknotTrace.tubeVec`: the framed circle, `(u, v) ↦ (u, conj v)` normalised.

## Main results

* `FloerAnalysis.UnknotTrace.range_cyl_union_image_handle`: the two pieces cover the trace.
* `FloerAnalysis.UnknotTrace.handle_eq_cyl`, `FloerAnalysis.UnknotTrace.norm_eq_one_of_cyl_eq`:
  they meet in the tube at the top.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Module Set Filter
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

/-- The plane as the complex numbers. -/
def cx : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The complex number of a point of the plane. -/
theorem cx_eq (v : EuclideanSpace ℝ (Fin 2)) : cx v = ⟨v 0, v 1⟩ := by
  obtain ⟨w, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective v
  simp [cx]

/-- The pairing of coordinates is additive. -/
theorem pair_add (a b a' b' : ℂ) : pair (a + a') (b + b') = pair a b + pair a' b' := by
  ext i
  fin_cases i <;> rfl

/-- The pairing of coordinates is homogeneous. -/
theorem pair_smul (r : ℝ) (a b : ℂ) : pair (r • a) (r • b) = r • pair a b := by
  ext i
  fin_cases i <;> simp [pair]

/-- The point of `ℝ⁴` with coordinates `(u, conj v)`, as a linear map. -/
def handleVec : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => pair (cx q.1) (conj (cx q.2))
      map_add' := fun q q' => by
        rw [← pair_add, Prod.fst_add, Prod.snd_add, map_add, map_add, map_add]
      map_smul' := fun r q => by
        rw [RingHom.id_apply, ← pair_smul]
        simp [Complex.real_smul] }

@[simp] theorem zCoord_handleVec (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    zCoord (handleVec q) = cx q.1 := by
  simp [handleVec]

@[simp] theorem wCoord_handleVec (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    wCoord (handleVec q) = conj (cx q.2) := by
  simp [handleVec]

/-- The linear map is injective. -/
theorem injective_handleVec : Function.Injective handleVec := fun q q' h => by
  have h1 := congrArg zCoord h
  have h2 := congrArg wCoord h
  simp only [zCoord_handleVec, wCoord_handleVec] at h1 h2
  exact Prod.ext (cx.injective h1) (cx.injective ((starRingEnd ℂ).injective h2))

/-- The domain of the handle. -/
abbrev handleBox : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  closedBall 0 1 ×ˢ closedBall 0 1

/-- The points of the handle lie in the domain. -/
theorem chart_handleVec_mem {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ handleBox) : chart neg (handleVec q) ∈ domain := by
  have hu : ‖q.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hq.1)
  have hv : ‖q.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hq.2
  refine ⟨?_, by simpa using hv⟩
  set p := chart neg (handleVec q)
  have hz : height p ≤ 0 := by
    simp only [p, height_chart, zCoord_handleVec, LinearIsometryEquiv.norm_map, neg]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hh := abs_le.1 (abs_height_le p)
  have : 0 ≤ ‖fib p‖ ^ 2 := sq_nonneg _
  unfold outerFun
  nlinarith

/-- The handle. -/
def handle (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : Trace :=
  toTrace (chart neg (handleVec q))

/-- The handle in `S² × ℂ`. -/
theorem val_handle {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hq : q ∈ handleBox) :
    (handle q : Ambient) = chart neg (handleVec q) :=
  val_toTrace (chart_handleVec_mem hq)

/-- The handle is injective. -/
theorem injOn_handle : InjOn handle handleBox := fun q hq q' hq' h =>
  injective_handleVec (injective_chart neg (by rw [← val_handle hq, h, val_handle hq']))

/-- The handle is smooth up to its boundary. -/
theorem contMDiffWithinAt_handle {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ handleBox) :
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) ∞
      handle handleBox q :=
  contMDiffWithinAt_toTrace (fun _ h => chart_handleVec_mem h) hq
    ((contMDiff_chart neg _).comp q handleVec.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt

/-- The handle is an immersion up to its boundary. -/
theorem injective_mfderivWithin_handle {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ handleBox) :
    Function.Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      (𝓡∂ 4) handle handleBox q) := by
  let J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
  have hu : UniqueMDiffWithinAt J handleBox q :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _))
        (by simp [interior_prod_eq, interior_closedBall]) q hq)
  have hh := (contMDiffWithinAt_handle hq).mdifferentiableWithinAt (by simp)
  have h1 : mfderivWithin J (𝓡 4) (fun w => (handle w : Ambient)) handleBox q =
      (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) (handle q)).comp
        (mfderivWithin J (𝓡∂ 4) handle handleBox q) :=
    mfderiv_comp_mfderivWithin q ((contMDiff_val (handle q)).mdifferentiableAt (by simp)) hh hu
  have hL : MDifferentiableAt J (𝓡 4) (⇑handleVec) q :=
    handleVec.differentiableAt.mdifferentiableAt
  have hcomp : MDifferentiableAt J (𝓡 4) (chart neg ∘ handleVec) q :=
    ((contMDiff_chart neg _).mdifferentiableAt (by simp)).comp q hL
  have h2 : mfderivWithin J (𝓡 4) (fun w => (handle w : Ambient)) handleBox q =
      mfderiv J (𝓡 4) (chart neg ∘ handleVec) q := by
    rw [← mfderivWithin_eq_mfderiv hu hcomp]
    exact mfderivWithin_congr (fun w hw => val_handle hw) (val_handle hq)
  rw [h2, mfderiv_comp q ((contMDiff_chart neg _).mdifferentiableAt (by simp)) hL] at h1
  intro v v' hvv'
  have h3 : (mfderiv J (𝓡 4) (⇑handleVec) q) v = (mfderiv J (𝓡 4) (⇑handleVec) q) v' := by
    apply (bijective_mfderiv_chart neg (handleVec q)).1
    exact ((congrArg (fun L => L v) h1).trans (congrArg
      (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) (handle q)) hvv')).trans
        (congrArg (fun L => L v') h1).symm
  rw [mfderiv_eq_fderiv, handleVec.fderiv] at h3
  exact injective_handleVec h3

/-- The framed circle of the great circle with its standard framing, as a point of `ℝ⁴`. -/
def tubeVec (u v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (√(1 + ‖v‖ ^ 2))⁻¹ • handleVec (u, v)

/-- The framed circle lies on the sphere. -/
theorem tubeVec_mem {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : tubeVec u v ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : ‖handleVec (u, v)‖ = √(1 + ‖v‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (handleVec (u, v))), norm_sq_eq]
    simp [hu]
  rw [mem_sphere_zero_iff_norm, tubeVec, norm_smul, h, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀]
  positivity

/-- A point of the framed circle has balance `(1 - ‖v‖²) / (1 + ‖v‖²)`. -/
theorem balance_tubeVec {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    balance (tubeVec u v) = (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) := by
  have hp : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by positivity
  rw [balance, tubeVec, zCoord_smul, wCoord_smul, norm_smul, norm_smul, mul_pow, mul_pow,
    zCoord_handleVec, wCoord_handleVec, RCLike.norm_conj, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, hu, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hp]
  field_simp

/-- The top of the cylinder over the framed circle is the side of the handle in `ℝ⁴`. -/
theorem cylVec_tubeVec {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) :
    cylVec (⟨tubeVec u v, tubeVec_mem hu v⟩, 1) = handleVec (u, v) := by
  have hp : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have hb : 0 ≤ balance (tubeVec u v) := by
    rw [balance_tubeVec hu]
    have : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
    exact div_nonneg (by linarith) hp.le
  have hM : radiusInv (tubeVec u v) 0 = (1 + ‖v‖ ^ 2)⁻¹ := by
    rw [radiusInv, radicand, sub_zero, one_mul, mul_zero, add_zero, Real.sqrt_sq hb,
      balance_tubeVec hu]
    field_simp
    ring
  show (√(radiusInv (tubeVec u v) (1 - ((1 : unitInterval) : ℝ))))⁻¹ • tubeVec u v = _
  rw [show (1 : ℝ) - ((1 : unitInterval) : ℝ) = 0 by simp, hM, Real.sqrt_inv, inv_inv, tubeVec,
    smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne', one_smul]

/-- The side of the handle is the top of the cylinder over the framed circle. -/
theorem handle_eq_cyl {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) :
    handle (u, v) = cyl (⟨tubeVec u v, tubeVec_mem hu v⟩, 1) := by
  apply Subtype.ext
  have hq : (u, v) ∈ handleBox := ⟨by simp [hu], mem_closedBall_zero_iff.2 hv⟩
  rw [val_handle hq, val_cyl, cylVec_tubeVec hu hv]
  have hne : cx u ≠ 0 := by
    intro h0
    rw [← LinearIsometryEquiv.norm_map cx, h0, norm_zero] at hu
    exact zero_ne_one hu
  have h := chart_neg_pair hne (conj (cx v))
  rw [LinearIsometryEquiv.norm_map, hu] at h
  simpa [handleVec] using h

/-- The cylinder meets the handle only in its side. -/
theorem norm_eq_one_of_cyl_eq {z : S3 × unitInterval}
    {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hq : q ∈ handleBox)
    (h : cyl z = handle q) : ‖q.1‖ = 1 := by
  have hu : ‖q.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hq.1
  have hh : height (chart pos (cylVec z)) = height (chart neg (handleVec q)) := by
    rw [← val_cyl, h, val_handle hq]
  simp only [height_chart, pos, neg, zCoord_handleVec, LinearIsometryEquiv.norm_map] at hh
  have ha := (bounds_cylVec z).2.1
  have h1 : 0 ≤ 1 * (1 - ‖zCoord (cylVec z)‖ ^ 2) / (1 + ‖zCoord (cylVec z)‖ ^ 2) :=
    div_nonneg (by nlinarith [norm_nonneg (zCoord (cylVec z))]) (by positivity)
  rw [hh] at h1
  have h2 := (div_nonneg_iff.1 h1).resolve_right fun h' => absurd h'.2 (not_le.2 (by positivity))
  nlinarith [norm_nonneg q.1]

/-- Every point of the bidisc outside the open ball is on the cylinder. -/
theorem exists_cylVec_eq {y : EuclideanSpace ℝ (Fin 4)} (hS : 1 / 4 ≤ ‖y‖ ^ 2)
    (ha : ‖zCoord y‖ ≤ 1) (hb : ‖wCoord y‖ ≤ 1) : ∃ z, cylVec z = y := by
  have hy : y ≠ 0 := fun h => by
    rw [h, norm_zero] at hS
    norm_num at hS
  have hden := depth_den_pos hy
  have hD : |balance y| ≤ 2 - ‖y‖ ^ 2 := by
    rw [norm_sq_eq, abs_le]
    have := pow_le_one₀ (n := 2) (norm_nonneg _) ha
    have := pow_le_one₀ (n := 2) (norm_nonneg _) hb
    unfold balance
    constructor <;> linarith
  have hnum : balance y ^ 2 ≤ (2 - ‖y‖ ^ 2) ^ 2 := by
    rw [← sq_abs (balance y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hδ0 : 0 ≤ depth y := div_nonneg (by linarith) hden.le
  have hδ1 : depth y ≤ 1 := (div_le_one hden).2 (by nlinarith [abs_nonneg (balance y)])
  let x : S3 := ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]⟩
  refine ⟨(x, ⟨1 - depth y, by linarith, by linarith⟩), ?_⟩
  have hSp : 0 < ‖y‖ ^ 2 := by positivity
  have hbx : balance x.1 = balance y / ‖y‖ ^ 2 := by
    simp only [x, balance, zCoord_smul, wCoord_smul, norm_smul, norm_inv, norm_norm, mul_pow,
      inv_pow]
    field_simp
  have hrad : radicand x.1 (depth y) = ((2 - ‖y‖ ^ 2) / ‖y‖ ^ 2) ^ 2 := by
    have key : depth y * (49 * (‖y‖ ^ 2) ^ 2 - balance y ^ 2) =
        (2 - ‖y‖ ^ 2) ^ 2 - balance y ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [radicand, hbx]
    field_simp
    linear_combination key
  have hnn : 0 ≤ (2 - ‖y‖ ^ 2) / ‖y‖ ^ 2 :=
    div_nonneg (le_trans (abs_nonneg _) hD) hSp.le
  show (√(radiusInv x.1 (1 - (1 - depth y))))⁻¹ • (‖y‖⁻¹ • y) = y
  rw [sub_sub_cancel, radiusInv, hrad, Real.sqrt_sq hnn,
    show (1 + (2 - ‖y‖ ^ 2) / ‖y‖ ^ 2) / 2 = (‖y‖ ^ 2)⁻¹ by field_simp; ring,
    Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _), inv_inv, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

/-- The cylinder and the handle cover the trace. -/
theorem range_cyl_union_image_handle : range cyl ∪ handle '' handleBox = univ := by
  refine eq_univ_of_forall fun p => ?_
  have hh := abs_le.1 (abs_height_le p.1)
  have hb : ‖fib p.1‖ ≤ 1 := p.2.2
  have hA : ∀ σ : {σ : ℝ // σ ^ 2 = 1}, 0 ≤ σ.1 * height p.1 →
      ‖zCoord (chartInv σ p.1)‖ ≤ 1 := fun σ hσ => by
    have hne : 1 + σ.1 * height p.1 ≠ 0 := by linarith
    have h := one_add_mul_height σ (chartInv σ p.1)
    rw [chart_chartInv σ hne] at h
    have h3 : 1 + ‖zCoord (chartInv σ p.1)‖ ^ 2 ≤ 2 := by
      by_contra hc
      push Not at hc
      have : 2 / (1 + ‖zCoord (chartInv σ p.1)‖ ^ 2) < 1 := by
        rw [div_lt_one (by linarith)]
        exact hc
      linarith
    nlinarith [norm_nonneg (zCoord (chartInv σ p.1))]
  rcases le_or_gt 0 (height p.1) with hz | hz
  · left
    have hσ : 0 ≤ (pos.1 : ℝ) * height p.1 := by simpa [pos] using hz
    have hne : 1 + (pos.1 : ℝ) * height p.1 ≠ 0 := by linarith
    have hcy := chart_chartInv pos hne
    have hg : 0 ≤ outerFun (chart pos (chartInv pos p.1)) := hcy.symm ▸ p.2.1
    rw [outerFun_chart_pos] at hg
    have hS : 1 / 4 ≤ ‖chartInv pos p.1‖ ^ 2 := by
      have hc : 0 < 2 / (1 + ‖zCoord (chartInv pos p.1)‖ ^ 2) := by positivity
      nlinarith
    obtain ⟨z, hzy⟩ := exists_cylVec_eq hS (hA pos hσ) (by simpa [chartInv] using hb)
    exact ⟨z, Subtype.ext (by rw [val_cyl, hzy, hcy])⟩
  · right
    have hσ : 0 ≤ (neg.1 : ℝ) * height p.1 := by simp only [neg]; linarith
    have hne : 1 + (neg.1 : ℝ) * height p.1 ≠ 0 := by linarith
    set y := chartInv neg p.1 with hy
    refine ⟨(cx.symm (zCoord y), cx.symm (conj (wCoord y))), ?_, ?_⟩
    · exact ⟨by simpa using hA neg hσ, by simpa [hy, chartInv] using hb⟩
    · apply Subtype.ext
      rw [val_handle ⟨by simpa using hA neg hσ, by simpa [hy, chartInv] using hb⟩,
        show handleVec (cx.symm (zCoord y), cx.symm (conj (wCoord y))) = y by simp [handleVec],
        chart_chartInv neg hne]

end FloerAnalysis.UnknotTrace
