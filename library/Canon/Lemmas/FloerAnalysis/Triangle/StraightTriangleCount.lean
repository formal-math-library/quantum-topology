/-
The holomorphic triangles of the straight triple on the torus, and how many avoid the basepoints.
-/
import Canon.Lemmas.BorderedFloer.ConformalTriangle
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.Points
import Canon.Lemmas.FloerAnalysis.Triangle.ScaledTriangle

/-!
# Holomorphic triangles of the straight triple

Every class of triangles of the straight triple on the torus holds exactly one holomorphic triangle,
the projection of a conformal map of the disc onto a plane triangle.  A basepoint off the three
circles is avoided by two of the classes, so by two rigid triangles, which cancel modulo two.

## Main results

* `FloerAnalysis.StraightTriangleCount.exists_triangleModuli_eq`: one triangle in every class.
* `FloerAnalysis.StraightTriangleCount.ncard_rigid_eq_two`: two rigid triangles avoid a basepoint.
* `FloerAnalysis.StraightTriangleCount.ncard_rigid_eq_one`: one avoids basepoints in two
  neighbouring regions.
* `FloerAnalysis.StraightTriangleCount.torus_inter_torus`: the vertices.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Complex Metric Set HeegaardFloer HeegaardFloer.AngleTorus

namespace FloerAnalysis.StraightTriangleCount

open ScaledTriangle TorusTriangle TriangleModel TorusTriple
open FloerTheory.FingerTriangle (coord coord_single single_coord mem_torus_iff contMDiff_proj
  differentiableOn_lift)

/-! ### The conformal map -/

/-- The automorphism of the disc that sends `-i`, `-1`, `i` to `i`, `1`, `-1`. -/
def vertexTurn (z : ℂ) : ℂ := ((2 * I - 1) * z + I) / (z + 2 - I)

/-- The denominator has no zero on the disc. -/
theorem vertexTurn_denominator {z : ℂ} (hz : ‖z‖ ≤ 1) : z + 2 - I ≠ 0 := fun h => by
  have h1 : z = -2 + I := by linear_combination h
  have h2 := abs_re_le_norm z
  rw [h1] at h2 hz
  norm_num at h2
  linarith

/-- The map keeps the disc and its interior. -/
theorem norm_vertexTurn {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖vertexTurn z‖ ≤ 1 ∧ (‖z‖ < 1 → ‖vertexTurn z‖ < 1) ∧ (‖z‖ = 1 → ‖vertexTurn z‖ = 1) := by
  have h0 : 0 < ‖z + 2 - I‖ := norm_pos_iff.2 (vertexTurn_denominator hz)
  have h1 : ‖z + 2 - I‖ ^ 2 - ‖(2 * I - 1) * z + I‖ ^ 2 = 4 * (1 - ‖z‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq]
    simp [normSq_apply]
    ring
  have h2 := norm_nonneg ((2 * I - 1) * z + I)
  have h3 := norm_nonneg z
  rw [vertexTurn, norm_div, div_le_one h0, div_lt_one h0, div_eq_one_iff_eq h0.ne']
  exact ⟨by nlinarith, fun h => by nlinarith, fun h => by rw [h] at h1; nlinarith⟩

/-- The coordinates of the map on the circle, up to a positive factor. -/
theorem exists_vertexTurn_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ (vertexTurn z).re = -(r * (1 + 2 * z.re + z.im)) ∧
      (vertexTurn z).im = 2 * r * (1 + z.re - z.im) := by
  have h0 := normSq_pos.2 (vertexTurn_denominator hz.le)
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  refine ⟨2 / normSq (z + 2 - I), by positivity, ?_, ?_⟩
  · rw [vertexTurn, div_re, ← add_div, div_mul_eq_mul_div, ← neg_div]
    congr 1
    simp
    linear_combination (-1 : ℝ) * h1
  · rw [vertexTurn, div_im, ← sub_div, mul_div_assoc', div_mul_eq_mul_div]
    congr 1
    simp
    linear_combination (2 : ℝ) * h1

/-- A conformal map of the disc with its edges in the lines of the plane triangle enlarged
by `c`. -/
theorem exists_conformal_lift (c : ℝ) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closedBall 0 1) ∧ DifferentiableOn ℂ L (ball 0 1) ∧
      HasStraightEdges c fun z => L z := by
  obtain ⟨Φ, hc, -, hd, -, -, hup, hlow, -⟩ := BorderedFloer.ConformalTriangle.exists_conformal
  have hv : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ vertexTurn z := fun z hz =>
    DifferentiableAt.div (by fun_prop) (by fun_prop) (vertexTurn_denominator hz)
  have hre : ∀ w : ℂ, (((c / π : ℝ) : ℂ) * (I * w)).re = -(c / π * w.im) ∧
      (((c / π : ℝ) : ℂ) * (I * w)).im = c / π * w.re := fun w => by
    rw [re_ofReal_mul, im_ofReal_mul]
    simp
  have hsq : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z hz => by
    have := normSq_eq_norm_sq (z : ℂ)
    rw [hz, normSq_apply] at this
    linarith
  refine ⟨fun z => ((c / π : ℝ) : ℂ) * (I * Φ (vertexTurn z)), ?_, ?_, fun z hz h => ?_,
    fun z hz h hi => ?_, fun z hz h hi => ?_⟩
  · exact continuousOn_const.mul (continuousOn_const.mul (hc.comp
      (fun z hz => (hv z (mem_closedBall_zero_iff.1 hz)).continuousAt.continuousWithinAt)
      fun z hz => mem_closedBall_zero_iff.2 (norm_vertexTurn (mem_closedBall_zero_iff.1 hz)).1))
  · exact ((hd.comp (fun z hz => (hv z (mem_ball_zero_iff.1 hz).le).differentiableWithinAt)
      fun z hz => mem_ball_zero_iff.2 ((norm_vertexTurn (mem_ball_zero_iff.1 hz).le).2.1
        (mem_ball_zero_iff.1 hz))).const_mul I).const_mul _
  · obtain ⟨r, hr, e1, e2⟩ := exists_vertexTurn_eq hz
    have := hsq z hz
    rw [(hre _).2, (hup _ ((norm_vertexTurn hz.le).2.2 hz) (e2 ▸ mul_nonneg (by positivity)
      (by nlinarith))).1 (e1 ▸ neg_nonpos.2 (mul_nonneg hr.le (by nlinarith))), mul_zero]
  · obtain ⟨r, hr, e1, e2⟩ := exists_vertexTurn_eq hz
    have := hsq z hz
    rw [(hre _).1, (hup _ ((norm_vertexTurn hz.le).2.2 hz) (e2 ▸ mul_nonneg (by positivity)
      (by nlinarith))).2 (e1 ▸ neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hr.le
        (by nlinarith))), mul_zero, neg_zero]
  · obtain ⟨r, hr, e1, e2⟩ := exists_vertexTurn_eq hz
    have := hsq z hz
    have key := hlow _ ((norm_vertexTurn hz.le).2.2 hz)
      (e2 ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith))
    rw [(hre _).1, (hre _).2, neg_add_eq_sub, ← mul_sub, key, div_mul_cancel₀ _ Real.pi_ne_zero]

/-! ### The triangles -/

/-- Two maps of the disc to the plane that are holomorphic inside and have their edges in the same
lines are equal: the fourth power of their difference is real on the circle. -/
theorem eq_of_hasStraightEdges {c : ℝ} {L L' : C(closedBall (0 : ℂ) 1, ℂ)}
    (hd : DifferentiableOn ℂ (diskExtension L) (ball 0 1))
    (hd' : DifferentiableOn ℂ (diskExtension L') (ball 0 1)) (h : HasStraightEdges c L)
    (h' : HasStraightEdges c L') : L = L' := by
  have hmem : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun hz =>
    mem_closedBall_zero_iff.2 hz.le
  have hext : ∀ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1),
      diskExtension L z - diskExtension L' z = L ⟨z, hz⟩ - L' ⟨z, hz⟩ := fun hz => by
    rw [PlaneModel.diskExtension_of_mem _ hz, PlaneModel.diskExtension_of_mem _ hz]
  have him : ∀ w : ℂ, (w ^ 4).im = 4 * w.re * w.im * (w.re - w.im) * (w.re + w.im) := fun w => by
    simp [pow_succ]
    ring
  have key := eqOn_const_of_im_eq_zero_of_norm_eq_one
    (f := fun z => (diskExtension L z - diskExtension L' z) ^ 4)
    (((PlaneModel.continuousOn_diskExtension L).sub
      (PlaneModel.continuousOn_diskExtension L')).pow 4) ((hd.sub hd').pow 4) fun z hz => by
    rw [him, hext (hmem hz), sub_re, sub_im]
    rcases le_total 0 z.re with h1 | h1
    · rw [h.1 ⟨z, hmem hz⟩ hz h1, h'.1 ⟨z, hmem hz⟩ hz h1]
      ring
    rcases le_total z.im 0 with h2 | h2
    · rw [h.2.1 ⟨z, hmem hz⟩ hz h1 h2, h'.2.1 ⟨z, hmem hz⟩ hz h1 h2]
      ring
    · linear_combination 4 * ((L ⟨z, hmem hz⟩).re - (L' ⟨z, hmem hz⟩).re) *
        ((L ⟨z, hmem hz⟩).im - (L' ⟨z, hmem hz⟩).im) * ((L ⟨z, hmem hz⟩).re -
          (L' ⟨z, hmem hz⟩).re - ((L ⟨z, hmem hz⟩).im - (L' ⟨z, hmem hz⟩).im)) *
        (h.2.2 ⟨z, hmem hz⟩ hz h1 h2 - h'.2.2 ⟨z, hmem hz⟩ hz h1 h2)
  have hI : ‖(-I : ℂ)‖ = 1 := by simp
  have h0 : diskExtension L (-I) - diskExtension L' (-I) = 0 := by
    rw [hext (hmem hI)]
    refine Complex.ext ?_ ?_
    · rw [sub_re, h.2.1 ⟨_, hmem hI⟩ hI (by simp) (by simp),
        h'.2.1 ⟨_, hmem hI⟩ hI (by simp) (by simp), sub_zero, zero_re]
    · rw [sub_im, h.1 ⟨_, hmem hI⟩ hI (by simp), h'.1 ⟨_, hmem hI⟩ hI (by simp), sub_zero, zero_im]
  refine ContinuousMap.ext fun z => sub_eq_zero.1 ?_
  rw [← hext z.2]
  refine eq_zero_of_pow_eq_zero (n := 4) ?_
  rw [key z z.2, ← key _ (hmem hI), h0, zero_pow four_ne_zero]

/-- **Existence and uniqueness.**  The class of each scaled triangle holds one holomorphic triangle
for the complex structure. -/
theorem exists_triangleModuli_eq (m : ℤ) :
    ∃ u, triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (scaledClass m) = {u} := by
  obtain ⟨L, hc, hd, hL⟩ := exists_conformal_lift (scale m)
  obtain ⟨u, hu, hol⟩ := exists_productDisc (S := AngleTorus) (Ψ := fun _ : Fin 1 => proj ∘ L)
    (fun _ => continuous_proj.comp_continuousOn hc) fun _ z hz =>
      ((contMDiff_proj (L z)).mdifferentiableAt (by simp)).comp z
        (mdifferentiableAt_iff_differentiableAt.2 (hd.differentiableAt (isOpen_ball.mem_nhds hz)))
  have hW := isWhitneyTriangle_of_hasStraightEdges hL hu
  have hu' : u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (scaledClass m) :=
    ⟨hW, mk_eq_scaledClass (L := ⟨fun z => L z, hc.comp_continuous continuous_subtype_val
      fun z => z.2⟩) hL hW hu, hol.1, hol.2⟩
  have key : ∀ v ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (scaledClass m),
      ∃ K : C(closedBall (0 : ℂ) 1, ℂ), DifferentiableOn ℂ (diskExtension K) (ball 0 1) ∧
        HasStraightEdges (scale m) K ∧ ∀ z, v z = torusPt (K z) := by
    rintro v ⟨h, hm, hsm, hh⟩
    obtain ⟨n, K, hK, hv⟩ := exists_straight_lift h
    obtain rfl : n = m := scaledClass_injective ((mk_eq_scaledClass hK h hv).symm.trans hm)
    refine ⟨K, differentiableOn_lift (u := v) ⟨hsm, hh⟩ fun z => ?_, hK, hv⟩
    rw [hv]
    exact (coord_single _).symm
  obtain ⟨K, hKd, hK, hKu⟩ := key u hu'
  refine ⟨u, eq_singleton_iff_unique_mem.2 ⟨hu', fun v hv => ContinuousMap.ext fun z => ?_⟩⟩
  obtain ⟨K', hKd', hK', hKv⟩ := key v hv
  rw [hKv, hKu, eq_of_hasStraightEdges hKd' hKd hK' hK]

/-! ### Basepoints -/

/-- A basepoint in the region `r` is avoided by the classes `r - 1` and `r - 2`. -/
theorem isWFreeTriangle_iff {k : ℕ} {w : Fin k → AngleTorus} {r : Fin k → Fin 3}
    (hw : ∀ i, w i ∈ regionSet (r i)) (m : ℤ) :
    IsWFreeTriangle w (scaledClass m) ↔ ∀ i, m = r i - 1 ∨ m = r i - 2 := by
  refine forall_congr' fun i => ?_
  have h0 : regionCount m (r i) = 0 ↔ m = r i - 1 ∨ m = r i - 2 := by
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (m - r i + 1)
    have h1 : (m - r i + 1) * (m - r i + 1 + 1) = 0 ↔ m = r i - 1 ∨ m = r i - 2 := by
      rw [mul_eq_zero]
      omega
    rw [regionCount, ← h1, show m - r i + 2 = m - r i + 1 + 1 by ring, ht]
    omega
  rw [← h0]
  refine ⟨fun h => ((isTriangleMultiplicity_iff m (hw i)).1 ((h 0).2 rfl)).symm, fun h n => ?_⟩
  rw [isTriangleMultiplicity_iff m (hw i), h]

/-- **The number of rigid triangles that avoid the basepoints** is that of the classes that do. -/
theorem ncard_rigid_eq {k : ℕ} {w : Fin k → AngleTorus} {r : Fin k → Fin 3}
    (hw : ∀ i, w i ∈ regionSet (r i)) :
    {u | ∃ ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
        (torus (range ∘ curveC)) (torusPt 0) (torusPt (π * I)) (torusPt π), IsWFreeTriangle w ψ ∧
      (∀ μ, IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) ψ μ ↔ μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ}.ncard =
      {m : ℤ | ∀ i, m = r i - 1 ∨ m = r i - 2}.ncard := by
  choose u hu using exists_triangleModuli_eq
  have hmem : ∀ m, u m ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (scaledClass m) := fun m =>
    hu m ▸ mem_singleton _
  have hinj : Function.Injective u := fun m n h => by
    obtain ⟨_, h1, -⟩ := hmem m
    obtain ⟨_, h2, -⟩ := hmem n
    refine scaledClass_injective (h1.symm.trans (Eq.trans ?_ h2))
    congr
  rw [← ncard_image_of_injective _ hinj]
  congr 1
  ext v
  constructor
  · rintro ⟨ψ, h1, -, h2⟩
    obtain ⟨m, rfl⟩ := exists_eq_scaledClass ψ
    exact ⟨m, (isWFreeTriangle_iff hw m).1 h1, (mem_singleton_iff.1 (hu m ▸ h2)).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, (isWFreeTriangle_iff hw m).2 hm, isTriangleIndex_iff m, hmem m⟩

/-- A basepoint off the three circles is avoided by two rigid triangles. -/
theorem ncard_rigid_eq_two {p : AngleTorus} (hp : p ∉ ⋃ j, range (curve j)) :
    {u | ∃ ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
        (torus (range ∘ curveC)) (torusPt 0) (torusPt (π * I)) (torusPt π),
      IsWFreeTriangle (fun _ : Fin 1 => p) ψ ∧
      (∀ μ, IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) ψ μ ↔ μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ}.ncard = 2 := by
  obtain ⟨r, hr⟩ := exists_mem_regionSet hp
  rw [ncard_rigid_eq fun _ : Fin 1 => hr, ← ncard_pair (a := (r - 1 : ℤ)) (b := r - 2) (by omega)]
  congr 1
  ext m
  simp

/-- Two basepoints, one in the first triangle and one in the hexagon, are avoided by one rigid
triangle. -/
theorem ncard_rigid_eq_one {p q : AngleTorus} (hp : p ∈ regionSet 0) (hq : q ∈ regionSet 1) :
    {u | ∃ ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
        (torus (range ∘ curveC)) (torusPt 0) (torusPt (π * I)) (torusPt π),
      IsWFreeTriangle ![p, q] ψ ∧
      (∀ μ, IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) ψ μ ↔ μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ}.ncard = 1 := by
  rw [ncard_rigid_eq (r := ![0, 1]) (by simp [Fin.forall_fin_two, hp, hq]),
    ← ncard_singleton (-1 : ℤ)]
  congr 1
  ext m
  simp [Fin.forall_fin_two]
  omega

/-- Two tori of the triple meet in one point. -/
theorem torus_inter_torus :
    torus (range ∘ curveA) ∩ torus (range ∘ curveB) = {torusPt 0} ∧
      torus (range ∘ curveB) ∩ torus (range ∘ curveC) = {torusPt (π * I)} ∧
      torus (range ∘ curveA) ∩ torus (range ∘ curveC) = {torusPt π} := by
  obtain ⟨hA, hB, hC⟩ := range_comp_curves
  have key : ∀ (p : SymmetricProductSpace AngleTorus 1) (w : ℂ), p = torusPt w ↔
      (coord p).1 = Circle.exp w.re ∧ (coord p).2 = Circle.exp w.im := fun p w =>
    Iff.trans ⟨fun h => h ▸ coord_single _, fun h => (single_coord p).symm.trans
      (congrArg FloerTheory.FingerTriangle.single h)⟩ Prod.ext_iff
  rw [hA, hB, hC]
  refine ⟨?_, ?_, ?_⟩ <;> ext p <;>
    rw [mem_inter_iff, mem_torus_iff, mem_torus_iff, mem_singleton_iff, key] <;>
    simp only [single, meridian, longitude, TorusTriangle.antidiagonal, mem_ofPred_eq]
  · simp [and_comm]
  · simp +contextual
  · simp +contextual [and_comm]

end FloerAnalysis.StraightTriangleCount
