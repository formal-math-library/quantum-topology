/-
A function on the 3-sphere whose square roots are the double cover branched along a trivial link.
-/
import Canon.Lemmas.BranchedCover.SqrtCover
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.UnlinkCircles
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The square root cover of the chord link

The function `x₃ + height(x₀) + i x₂` vanishes on the sphere exactly on the circles of the chords,
and near each of them it is the restriction of an affine function which is a coordinate there.
So its square roots form a double cover branched along this trivial link.

## Main results

* `FloerAnalysis.BDC.UnlinkChord.exists_link_isDoubleBranchedCover`.
-/

open Set Metric Filter Topology Function Module Manifold3
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FloerAnalysis.BDC.UnlinkChord

/-- Four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The function cutting out the circles of the chords. -/
def cutFun (g : ℕ) (X : sphere (0 : E4) 1) : ℂ :=
  ⟨(X : E4) 3 + height g ((X : E4) 0), (X : E4) 2⟩

/-- The function is continuous. -/
theorem continuous_cutFun (g : ℕ) : Continuous (cutFun g) := by
  have h := continuous_height g
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (by fun_prop) (by fun_prop))

/-- The zeros are the points of the chord circles. -/
theorem cutFun_eq_zero_iff {g : ℕ} (hg : 0 < g) (X : sphere (0 : E4) 1) :
    cutFun g X = 0 ↔ (X : E4) 2 = 0 ∧ ∃ j ≤ g,
      (X : E4) 3 = -chord g j ((X : E4) 0) ∧ (X : E4) 0 ∈ Icc (left g j) (right g j) := by
  set x := (X : E4) 0
  have hX := EuclideanSpace.norm_sq_eq (X : E4)
  rw [mem_sphere_zero_iff_norm.1 X.2, Fin.sum_univ_four] at hX
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at hX
  have hx : x ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
    nlinarith [sq_nonneg ((X : E4) 1), sq_nonneg ((X : E4) 2), sq_nonneg ((X : E4) 3)]))
  simp only [cutFun, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h3, h2⟩
    have hle : height g x ≤ √(1 - x ^ 2) := by
      rw [Real.le_sqrt (height_nonneg hg hx) (by nlinarith [hx.1, hx.2]),
        show height g x = -(X : E4) 3 by linarith]
      nlinarith [sq_nonneg ((X : E4) 1), sq_nonneg ((X : E4) 2)]
    by_contra hcon
    push Not at hcon
    refine hle.not_gt ((lt_height_iff hg hx).2 ((forall_notMem_segment_iff hg hx).1
      fun j hj hm => hcon h2 j hj ?_ hm))
    rw [← (eventually_height_eq hg hj hm).self_of_nhds]
    linarith
  · rintro ⟨h2, j, hj, h3, hm⟩
    exact ⟨by rw [(eventually_height_eq hg hj hm).self_of_nhds, h3, neg_add_cancel], h2⟩

/-- A point of a chord circle lies over the segment of the chord. -/
theorem mem_segment_of_eq {g j : ℕ} (hg : 0 < g) (hj : j ≤ g) {X : sphere (0 : E4) 1}
    (h2 : (X : E4) 2 = 0) (h3 : (X : E4) 3 = -chord g j ((X : E4) 0)) :
    (X : E4) 0 ∈ Icc (left g j) (right g j) := by
  set x := (X : E4) 0
  have hX := EuclideanSpace.norm_sq_eq (X : E4)
  rw [mem_sphere_zero_iff_norm.1 X.2, Fin.sum_univ_four] at hX
  simp only [Real.norm_eq_abs, sq_abs, one_pow, h2, h3] at hX
  have hx : x ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
    nlinarith [sq_nonneg ((X : E4) 1), sq_nonneg (chord g j x)]))
  by_contra hcon
  have := (Real.sqrt_lt (by nlinarith [hx.1, hx.2]) (chord_nonneg hg hj hx)).1
    ((lt_chord_iff hg hj hx).2 hcon)
  nlinarith [sq_nonneg ((X : E4) 1)]

/-- The line of a chord meets the open unit disc. -/
theorem sq_lt_one_add_sq {g j : ℕ} (hg : 0 < g) (hj : j ≤ g) :
    ((1 + endProd g j) / (1 - endProd g j)) ^ 2 <
      1 + (-(endSum g j) / (1 - endProd g j)) ^ 2 := by
  have hd := sub_pos.2 (endProd_lt_one hg hj)
  have h := stereo_left_lt hg hj
  rw [div_pow, div_pow, one_add_div (pow_ne_zero 2 hd.ne'), div_lt_div_iff_of_pos_right
    (by positivity)]
  simp only [endSum, endProd]
  nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h)]

/-- **An affine chart across a chord circle.** -/
theorem exists_chart {g j : ℕ} (hg : 0 < g) (hj : j ≤ g) {b : sphere (0 : E4) 1}
    (h2 : (b : E4) 2 = 0) (h3 : (b : E4) 3 = -chord g j ((b : E4) 0)) :
    ∃ e : OpenPartialHomeomorph (sphere (0 : E4) 1) (ℂ × ℝ), b ∈ e.source ∧
      ∀ X ∈ e.source, cutFun g X = (e X).1 := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set m := -(endSum g j) / (1 - endProd g j)
  set k := (1 + endProd g j) / (1 - endProd g j)
  have hchord : ∀ x, chord g j x = k + m * x := fun x => by
    simp only [chord, k, m]
    ring
  set x := (b : E4) 0
  set y := (b : E4) 1
  set z := (b : E4) 3
  let P : Fin 4 → E4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let T : E4 →L[ℝ] ℂ × ℝ := ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((P 3 + m • P 0).prod (P 2))).prod
    (y • P 0 - (x - m * z) • P 1 - (m * y) • P 3)
  let Λ : sphere (0 : E4) 1 → ℂ × ℝ := fun X => T X + ((k : ℂ), 0)
  have hΛ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Λ :=
    (T.contDiff.add contDiff_const).contMDiff.comp contMDiff_coe_sphere
  have hbij : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) Λ b) := by
    have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) Λ b
        (T.comp (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : sphere (0 : E4) 1 → E4) b)) :=
      HasMFDerivAt.comp b ((T.hasFDerivAt.add_const ((k : ℂ), 0)).hasMFDerivAt)
        ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
    rw [hd.mfderiv]
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ :=
      T.comp (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : sphere (0 : E4) 1 → E4) b)
    have hinj : Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun w hw =>
        injective_mvfderiv_subtypeVal_sphere b (Eq.trans ?_ (map_zero _).symm)
      set v : E4 := mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : sphere (0 : E4) 1 → E4) b w
      have hTv : T v = 0 := hw
      have hv : ⟪(b : E4), v⟫ = 0 := by
        have h := (range_mvfderiv_subtypeVal (n := 3) b).le ⟨w, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
      simp [T, P, Prod.ext_iff, Complex.ext_iff, Complex.equivRealProdCLM_symm_apply] at hTv
      obtain ⟨⟨e3, e2⟩, ed⟩ := hTv
      rw [PiLp.inner_apply, Fin.sum_univ_four] at hv
      simp only [RCLike.inner_apply, conj_trivial, h2, e2] at hv
      replace hv : v 0 * x + v 1 * y + v 3 * z = 0 := by
        simp only [x, y, z]
        linear_combination hv
      have hne : (x - m * z) ^ 2 + (1 + m ^ 2) * y ^ 2 ≠ 0 := fun h0 => by
        have hy : y = 0 := by nlinarith [sq_nonneg (x - m * z), sq_nonneg (m * y), sq_nonneg y]
        have hx : x - m * z = 0 := by nlinarith [sq_nonneg (m * y), sq_nonneg y]
        have hb := EuclideanSpace.norm_sq_eq (b : E4)
        rw [mem_sphere_zero_iff_norm.1 b.2, Fin.sum_univ_four] at hb
        simp only [Real.norm_eq_abs, sq_abs, one_pow, h2] at hb
        replace hb : 1 = x ^ 2 + y ^ 2 + z ^ 2 := by
          simp only [x, y, z]
          linear_combination hb
        have hz : z = -(k + m * x) := h3.trans (by rw [hchord])
        have : k ^ 2 < 1 + m ^ 2 := sq_lt_one_add_sq hg hj
        have hk : k = -(z * (1 + m ^ 2)) := by linear_combination hz - m * hx
        have hkey : k ^ 2 = 1 + m ^ 2 := by
          rw [hk]
          linear_combination -((1 + m ^ 2) * (1 : ℝ)) * hb - (1 + m ^ 2) * y * hy
            - (1 + m ^ 2) * (x + m * z) * hx
        linarith
      have e0 : ((x - m * z) ^ 2 + (1 + m ^ 2) * y ^ 2) * v 0 = 0 := by
        linear_combination (x - m * z) * hv + y * ed + (m * y ^ 2 - z * (x - m * z)) * e3
      have e1 : ((x - m * z) ^ 2 + (1 + m ^ 2) * y ^ 2) * v 1 = 0 := by
        linear_combination (1 + m ^ 2) * y * hv - (x - m * z) * ed
          - ((1 + m ^ 2) * y * z + m * y * (x - m * z)) * e3
      have v0 := (mul_eq_zero.1 e0).resolve_left hne
      have v1 := (mul_eq_zero.1 e1).resolve_left hne
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact v0
      · exact v1
      · exact e2
      · show v 3 = 0
        linear_combination e3 - m * v0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hinj⟩
  obtain ⟨Φ, hbΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun X => hΛ X) hbij
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1
    (eventually_height_eq hg hj (mem_segment_of_eq hg hj h2 h3))
  have hUo' : IsOpen ((fun X : sphere (0 : E4) 1 => (X : E4) 0) ⁻¹' U) :=
    hUo.preimage (by fun_prop)
  refine ⟨Φ.toOpenPartialHomeomorph.restrOpen _ hUo', ⟨hbΦ, hxU⟩, fun X hX => ?_⟩
  show cutFun g X = (Φ X).1
  rw [← hΦ hX.1]
  simp [cutFun, Λ, T, P, hU _ hX.2, hchord, Complex.ext_iff, Complex.equivRealProdCLM_symm_apply]
  ring

/-- **The branched double cover of the chord link.**  The chord circles are a link isotopic to
the unlink of `g + 1` components, along which the square roots of the cutting function are a
double cover of the sphere. -/
theorem exists_link_isDoubleBranchedCover {g : ℕ} (hg : 0 < g) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) (g + 1),
      L.IsotopicB (Knot.unlink (g + 1)).toSphere ∧
        IsDoubleBranchedCover
          (fun y : {q : sphere (0 : E4) 1 × ℂ // cutFun g q.1 = q.2 ^ 2} => y.1.1) L.carrier := by
  obtain ⟨L, hL, hmem⟩ := exists_link hg
  refine ⟨L, hL, ?_⟩
  have hzero : cutFun g ⁻¹' {0} = L.carrier := ext fun X => by
    rw [mem_preimage, mem_singleton_iff, cutFun_eq_zero_iff hg, hmem]
    exact ⟨fun ⟨h2, j, hj, h3, _⟩ => ⟨h2, j, hj, h3⟩,
      fun ⟨h2, j, hj, h3⟩ => ⟨h2, j, hj, h3, mem_segment_of_eq hg hj h2 h3⟩⟩
  rw [← hzero]
  refine BranchedCover.isDoubleBranchedCover_sqrt (continuous_cutFun g) fun b hb => ?_
  obtain ⟨h2, j, hj, h3, -⟩ := (cutFun_eq_zero_iff hg b).1 hb
  obtain ⟨e, he, heq⟩ := exists_chart hg hj h2 h3
  exact ⟨e, fun _ => 1, he, continuousOn_const, fun X hX => ⟨one_ne_zero, by
    rw [heq X hX, mul_one]⟩⟩

end FloerAnalysis.BDC.UnlinkChord

end
