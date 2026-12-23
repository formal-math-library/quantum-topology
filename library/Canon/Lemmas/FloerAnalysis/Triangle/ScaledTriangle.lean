/-
The triangles of the straight triple on the torus, one for every odd multiple of the small one.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.TorusClass
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleCurves
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Scaled triangles on the torus

The plane triangle enlarged by `(2 m + 1) π` and projected is a Whitney triangle of the straight
triple on the torus for every integer `m`.  Its multiplicity on the region `r = 0, 1, 2` is
`(m - r + 1) (m - r + 2) / 2` and its index is zero.

## Main results

* `FloerAnalysis.ScaledTriangle.scaledClass`: the class.
* `FloerAnalysis.ScaledTriangle.isTriangleMultiplicity_iff`: its multiplicities.
* `FloerAnalysis.ScaledTriangle.isTriangleIndex_iff`: its index.
* `FloerAnalysis.ScaledTriangle.exists_straight_lift`: the lifts of the triangles to the plane.
* `FloerAnalysis.ScaledTriangle.exists_eq_scaledClass`: there are no other classes.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real

open Complex Metric Set Filter
open HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open HeegaardFloer.CurveFamily

namespace FloerAnalysis.ScaledTriangle

open TorusTriangle TriangleModel TorusTriple PlaneTriangle

/-- The family of the meridian of the triple. -/
def curveA : Fin 1 → Circle → AngleTorus := fun _ => curve 1

/-- The family of the longitude of the triple. -/
def curveB : Fin 1 → Circle → AngleTorus := fun _ => curve 0

/-- The family of the third circle of the triple. -/
def curveC : Fin 1 → Circle → AngleTorus := fun _ => curve 2

/-- The image of the meridian. -/
theorem range_curve_one : range (curve 1) = meridian := by
  ext q
  refine ⟨?_, fun h => ⟨q.1, Prod.ext rfl (Eq.symm h)⟩⟩
  rintro ⟨u, rfl⟩
  rfl

/-- The image of the longitude. -/
theorem range_curve_zero : range (curve 0) = longitude := by
  ext q
  refine ⟨?_, fun h => ⟨q.2, Prod.ext (Eq.symm h) rfl⟩⟩
  rintro ⟨u, rfl⟩
  rfl

/-- The image of the third circle. -/
theorem range_curve_two : range (curve 2) = antidiagonal := by
  ext q
  refine ⟨?_, fun h => ⟨q.1, Prod.ext rfl ?_⟩⟩
  · rintro ⟨u, rfl⟩
    show u * (Circle.exp π * u⁻¹) = Circle.exp π
    rw [mul_comm u, inv_mul_cancel_right]
  · show Circle.exp π * q.1⁻¹ = q.2
    rw [mul_inv_eq_iff_eq_mul, mul_comm]
    exact (Eq.symm h)

/-- The three families as families of sets. -/
theorem range_comp_curves : range ∘ curveA = single meridian ∧ range ∘ curveB = single longitude ∧
    range ∘ curveC = single antidiagonal :=
  ⟨funext fun _ => range_curve_one, funext fun _ => range_curve_zero,
    funext fun _ => range_curve_two⟩

/-- The circles other than each of the three. -/
theorem circleSets_eq : Manifold3.circleSet curveB ∪ Manifold3.circleSet curveC = others 1 ∧
    Manifold3.circleSet curveA ∪ Manifold3.circleSet curveC = others 0 ∧
    Manifold3.circleSet curveA ∪ Manifold3.circleSet curveB = others 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext p <;>
    simp [Manifold3.circleSet, curveA, curveB, curveC, others, iUnion_const, Fin.exists_fin_succ]
  tauto

/-- The scale of the `m`-th triangle. -/
def scale (m : ℤ) : ℝ := (2 * m + 1) * π

/-- The scale is not zero. -/
theorem scale_ne_zero (m : ℤ) : scale m ≠ 0 := by
  refine mul_ne_zero ?_ Real.pi_ne_zero
  exact_mod_cast show (2 * m + 1 : ℤ) ≠ 0 by omega

/-- The scale is half a turn up to whole turns. -/
theorem exp_scale (m : ℤ) : Circle.exp (scale m) = Circle.exp π :=
  Circle.exp_eq_exp.2 ⟨m, by rw [scale]; ring⟩

/-- The plane triangle enlarged and projected, in the first power of the torus. -/
def scaledDisk (m : ℤ) : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus) :=
  ⟨fun z _ => proj (scale m * triangleMap z),
    continuous_pi fun _ => continuous_proj.comp (continuous_const.mul triangleDisk.continuous)⟩

/-- The map `L` of the disc to the plane sends the three edges of the triangle into the lines of the
plane triangle enlarged by `c`. -/
def HasStraightEdges (c : ℝ) (L : closedBall (0 : ℂ) 1 → ℂ) : Prop :=
  (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → (L z).im = 0) ∧
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
      (L z).re = 0) ∧
    ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
      (L z).re + (L z).im = c

/-- The projection of a map to the plane with its edges in the lines of the `m`-th scaled triangle
is a Whitney triangle of the straight triple. -/
theorem isWhitneyTriangle_of_hasStraightEdges {m : ℤ} {L : closedBall (0 : ℂ) 1 → ℂ}
    (hL : HasStraightEdges (scale m) L)
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hU : ∀ z, U z = torusPt (L z)) :
    IsWhitneyTriangle (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC))
      (torusPt 0) (torusPt (π * I)) (torusPt π) U := by
  obtain ⟨hA, hB, hC⟩ := range_comp_curves
  obtain ⟨a, b, c⟩ := hL
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz h => ?_,
    fun z hz h hi => ?_, fun z hz h hi => ?_⟩ <;> rw [hU]
  · have hn : ‖(z : ℂ)‖ = 1 := by rw [hz]; simp
    exact congrArg torusPt (Complex.ext (b z hn (by rw [hz]; simp) (by rw [hz]; simp))
      (a z hn (by rw [hz]; simp)))
  · have hn : ‖(z : ℂ)‖ = 1 := by rw [hz]; simp
    have r0 := b z hn (by rw [hz]; simp) (by rw [hz]; simp)
    have r1 := c z hn (by rw [hz]; simp) (by rw [hz]; simp)
    rw [r0, zero_add] at r1
    refine congrArg SymmetricProductSpace.mk (funext fun _ => Prod.ext ?_ ?_)
    · simp [proj, AngleTorus.mk, r0]
    · simp [proj, AngleTorus.mk, r1, exp_scale]
  · have hn : ‖(z : ℂ)‖ = 1 := by rw [hz]; simp
    have r0 := a z hn (by rw [hz]; simp)
    have r1 := c z hn (by rw [hz]; simp) (by rw [hz]; simp)
    rw [r0, add_zero] at r1
    refine congrArg SymmetricProductSpace.mk (funext fun _ => Prod.ext ?_ ?_)
    · simp [proj, AngleTorus.mk, r1, exp_scale]
    · simp [proj, AngleTorus.mk, r0]
  · rw [hA]
    refine (mk_mem_torus_single_iff _).2 (show Circle.exp (L z).im = 1 from ?_)
    rw [a z hz h, Circle.exp_zero]
  · rw [hB]
    refine (mk_mem_torus_single_iff _).2 (show Circle.exp (L z).re = 1 from ?_)
    rw [b z hz h hi, Circle.exp_zero]
  · rw [hC]
    refine (mk_mem_torus_single_iff _).2
      (show Circle.exp (L z).re * Circle.exp (L z).im = Circle.exp π from ?_)
    rw [← Circle.exp_add, c z hz h hi, exp_scale]

/-- The plane triangle enlarged by `c` has its edges in these lines. -/
theorem hasStraightEdges_triangleMap (c : ℝ) :
    HasStraightEdges c fun z => c * triangleMap z := by
  refine ⟨fun z hz h => ?_, fun z hz h hi => ?_, fun z hz h hi => ?_⟩
  · have e : (triangleMap z).im = 0 := (triangleDisk_mem z hz).1 h
    rw [im_ofReal_mul, e, mul_zero]
  · have e : (triangleMap z).re = 0 := (triangleDisk_mem z hz).2.2 h hi
    rw [re_ofReal_mul, e, mul_zero]
  · have e : (triangleMap z).re + (triangleMap z).im = 1 := (triangleDisk_mem z hz).2.1 h hi
    rw [re_ofReal_mul, im_ofReal_mul, ← mul_add, e, mul_one]

/-- The projected triangle is a Whitney triangle. -/
theorem isWhitneyTriangle_scaled (m : ℤ) :
    IsWhitneyTriangle (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC))
      (torusPt 0) (torusPt (π * I)) (torusPt π)
      ((torusSym.toHomeomorph : C(Fin 1 → AngleTorus,
          SymmetricProductSpace AngleTorus 1)).comp (scaledDisk m)) :=
  isWhitneyTriangle_of_hasStraightEdges (hasStraightEdges_triangleMap _) fun _ => rfl

/-- The class of the `m`-th triangle. -/
def scaledClass (m : ℤ) : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
    (torus (range ∘ curveC)) (torusPt 0) (torusPt (π * I)) (torusPt π) :=
  Quot.mk _ ⟨_, isWhitneyTriangle_scaled m⟩

/-! ### Multiplicities -/

/-- The plane triangle lies in the closed triangle. -/
theorem triangleMap_bounds {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 ≤ (triangleMap z).re ∧ 0 ≤ (triangleMap z).im ∧
      (triangleMap z).re + (triangleMap z).im ≤ 1 := by
  obtain ⟨⟨r0, -⟩, i0, -⟩ := triangleMap_mem hz
  refine ⟨r0, i0, ?_⟩
  have h1 : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
  have hi := max_le (le_abs_self z.im) (abs_nonneg z.im)
  simp only [triangleMap]
  rcases le_total 0 z.re with h | h
  · rw [max_eq_right (neg_nonpos.2 h), min_eq_right (by linarith : (0 : ℝ) ≤ 1 - |z.im|)]
    have := min_le_left (1 - |z.im|) (max z.re 0)
    linarith
  · rw [max_eq_right h, min_eq_right (by linarith : (0 : ℝ) ≤ 1 - |z.im|)]
    have := min_le_left (1 - |z.im|) (max (-z.re) 0)
    linarith

/-- The extension of the projected triangle. -/
theorem diskExtension_scaledDisk (m : ℤ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (scaledDisk m) z = fun _ => proj (scale m * diskExtension triangleDisk z) := by
  unfold diskExtension
  rw [dif_pos hz, dif_pos hz]
  rfl

/-- The point of the disc that goes to the point `a` of the open triangle. -/
def preimagePoint (a : ℂ) : ℂ := ⟨-a.im, a.re⟩

/-- The multiplicity at a point off the three circles is the number of the points of the open
triangle over it. -/
theorem hasMultiplicity_scaled (m : ℤ) (w : ℂ) (hw : proj w ∉ ⋃ j, range (curve j))
    (T : Finset ℂ)
    (hT : ∀ a : ℂ, (0 < a.re ∧ 0 < a.im ∧ a.re + a.im < 1 ∧ proj (scale m * a) = proj w) ↔
      a ∈ T) :
    HasMultiplicity (fun p : Fin 1 → AngleTorus => p) (proj w) (scaledDisk m) T.card := by
  classical
  have hinj : Function.Injective preimagePoint := fun a b h =>
    Complex.ext (congrArg Complex.im h) (neg_injective (congrArg Complex.re h))
  have hdisc : ∀ a ∈ T, ‖preimagePoint a‖ < 1 := by
    intro a ha
    obtain ⟨h1, h2, h3, -⟩ := (hT a).2 ha
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp [preimagePoint, abs_of_pos h1, abs_of_pos h2]
    linarith
  refine ⟨T.image preimagePoint, fun _ => 1, fun z hz => ?_, fun z₀ hz₀ => ?_, ?_⟩
  · have hmap : diskExtension triangleDisk z = triangleMap z := dif_pos hz
    constructor
    · rintro ⟨p, hp, k, hk⟩
      have hk' : proj (scale m * triangleMap z) = proj w := by
        have := congrFun hp k
        rw [diskExtension_scaledDisk m hz, hmap] at this
        exact this.symm.trans hk
      obtain ⟨b1, b2, b3⟩ := triangleMap_bounds hz
      have hoff : ∀ j, Circle.exp (form j (scale m * triangleMap z)) ≠ 1 := fun j h =>
        hw (hk' ▸ mem_iUnion.2 ⟨j, (proj_mem_range_curve _ j).2 h⟩)
      have c1 : 0 < (triangleMap z).re := b1.lt_of_ne fun h => hoff 0 (by
        simp [form, ← h])
      have c2 : 0 < (triangleMap z).im := b2.lt_of_ne fun h => hoff 1 (by
        simp [form, ← h])
      have c3 : (triangleMap z).re + (triangleMap z).im < 1 := b3.lt_of_ne fun h => hoff 2 (by
        simp only [form, Matrix.cons_val, re_ofReal_mul, im_ofReal_mul]
        rw [← mul_add, h, mul_one, Circle.exp_sub, exp_scale, div_self'])
      refine Finset.mem_image.2 ⟨_, (hT _).1 ⟨c1, c2, c3, hk'⟩, ?_⟩
      exact ((diskExtension_eq_iff c1 c2 c3 hz).1 hmap).symm
    · intro hzT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hzT
      obtain ⟨h1, h2, h3, h4⟩ := (hT a).2 ha
      refine ⟨_, rfl, 0, ?_⟩
      rw [diskExtension_scaledDisk m hz, (diskExtension_eq_iff h1 h2 h3 hz).2 rfl]
      exact h4
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz₀
    obtain ⟨h1, h2, h3, h4⟩ := (hT a).2 ha
    have hn := hdisc a ha
    have hzb : preimagePoint a ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn.le
    have he : diskExtension triangleDisk (preimagePoint a) = a :=
      (diskExtension_eq_iff h1 h2 h3 hzb).2 rfl
    set L : ℂ →L[ℝ] ℂ := ((-I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ with hL
    have hLd : HasFDerivAt (diskExtension triangleDisk) L (preimagePoint a) := by
      refine L.hasFDerivAt.congr_of_eventuallyEq ?_
      have o : IsOpen {z : ℂ | z.re < 0 ∧ 0 < z.im ∧ -z.re + z.im < 1} :=
        (isOpen_lt continuous_re continuous_const).inter
          ((isOpen_lt continuous_const continuous_im).inter
            (isOpen_lt (continuous_re.neg.add continuous_im) continuous_const))
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn),
        o.mem_nhds (show preimagePoint a ∈ _ from ⟨by simp [preimagePoint, h2],
          by simp [preimagePoint, h1], by simp [preimagePoint]; linarith⟩)] with z hz hzo
      obtain ⟨g1, g2, g3⟩ := hzo
      have hz' := ball_subset_closedBall hz
      rw [(diskExtension_eq_iff (w := -I * z) (by simpa using g2) (by simpa using g1)
        (by simp; linarith) hz').2 (by apply Complex.ext <;> simp)]
      simp [hL]
    have hdet : L.det = 1 := by
      rw [hL, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
        Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    have hπL : HasFDerivAt (fun z => (scale m : ℂ) * diskExtension triangleDisk z)
        ((scale m : ℂ) • L) (preimagePoint a) := hLd.const_mul _
    have hsrc : proj (scale m * a) ∈ (chartAt ℂ (proj w)).source :=
      h4.symm ▸ mem_chart_source ℂ (proj w)
    obtain ⟨c, hc⟩ := AngleTorus.eventually_chart_proj (proj w) (scale m * a) hsrc
    have hd : HasFDerivAt
        (fun z => chartAt ℂ (proj w) (proj (scale m * diskExtension triangleDisk z)))
        ((scale m : ℂ) • L) (preimagePoint a) := by
      refine (hπL.add_const c).congr_of_eventuallyEq ?_
      have hcont : Tendsto (fun z => (scale m : ℂ) * diskExtension triangleDisk z)
          (𝓝 (preimagePoint a)) (𝓝 (scale m * a)) := by
        conv => arg 3; rw [← he]
        exact hπL.continuousAt
      exact (hcont.eventually hc).mono fun z hz => hz
    refine ⟨hn, fun p hp => ?_, fun z => proj (scale m * diskExtension triangleDisk z),
      (scale m : ℂ) • L, by show proj _ = _; rw [he, h4],
      continuous_proj.continuousAt.comp hπL.continuousAt, ?_, hd, Or.inl rfl, ?_⟩
    · rw [diskExtension_scaledDisk m hzb] at hp
      refine ⟨0, ?_, fun k _ => Subsingleton.elim _ _⟩
      rw [← h4, ← he]
      exact congrFun hp 0
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)] with z hz
      exact ⟨_, (diskExtension_scaledDisk m (ball_subset_closedBall hz)).symm, 0, rfl⟩
    · rw [clm_det_smul, Complex.normSq_ofReal, hdet]
      have := mul_self_pos.2 (scale_ne_zero m)
      push_cast
      linarith
  · rw [Finset.sum_const, Finset.card_image_of_injective _ hinj]
    simp

/-! ### Counting the points over a point of a region -/

/-- The coordinates of a point of the `r`-th piece. -/
theorem piece_bounds {r : Fin 3} {z : ℂ} (hz : z ∈ piece r) :
    0 < z.re ∧ z.re < 2 * π ∧ 0 < z.im ∧ z.im < 2 * π ∧
      (2 * (r : ℕ) - 1) * π < z.re + z.im ∧ z.re + z.im < (2 * (r : ℕ) + 1) * π := by
  have hπ := Real.pi_pos
  fin_cases r <;> simp [piece] at hz ⊢ <;> obtain ⟨h1, h2, h3⟩ := hz <;>
    (repeat' constructor) <;> linarith

/-- The pairs of natural numbers with sum below `K`. -/
def pairsBelow (K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range K).biUnion Finset.antidiagonal

/-- Membership in `pairsBelow`. -/
theorem mem_pairsBelow {K : ℕ} {p : ℕ × ℕ} : p ∈ pairsBelow K ↔ p.1 + p.2 < K := by
  simp [pairsBelow]

/-- The number of these pairs. -/
theorem two_mul_card_pairsBelow (K : ℕ) : 2 * (pairsBelow K).card = K * (K + 1) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hd : Disjoint (Finset.antidiagonal K) (pairsBelow K) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [mem_pairsBelow] at hp'
      omega
    rw [pairsBelow, Finset.range_add_one, Finset.biUnion_insert, ← pairsBelow,
      Finset.card_union_of_disjoint hd, Finset.Nat.card_antidiagonal]
    change 2 * (K + 1 + (pairsBelow K).card) = _
    rw [mul_add, ih]
    ring

/-- The multiplicity of the `m`-th triangle on the `r`-th region. -/
def regionCount (m : ℤ) (r : Fin 3) : ℤ := (m - r + 1) * (m - r + 2) / 2

/-- The multiplicities on the first triangle, the hexagon and the second triangle. -/
theorem two_mul_regionCount (m : ℤ) :
    2 * regionCount m 0 = (m + 1) * (m + 2) ∧ 2 * regionCount m 1 = m * (m + 1) ∧
      2 * regionCount m 2 = (m - 1) * m := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [regionCount, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat]
      rw [Int.mul_ediv_cancel']
      · ring
      · exact even_iff_two_dvd.1 (by
          rw [show ∀ a : ℤ, a + 2 = (a + 1) + 1 from fun a => by ring]
          exact Int.even_mul_succ_self _)

/-- At a point of the `r`-th region the class has the multiplicity `regionCount m r`. -/
theorem isTriangleMultiplicity_regionCount (m : ℤ) {r : Fin 3} {p : AngleTorus}
    (hp : p ∈ regionSet r) : IsTriangleMultiplicity p (scaledClass m) (regionCount m r) := by
  classical
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := piece_bounds hz
  have hπ := Real.pi_pos
  have hs := scale_ne_zero m
  have hoff : proj z ∉ ⋃ j, range (curve j) :=
    regionSet_subset r (mem_image_of_mem _ hz)
  have hr3 : (r : ℕ) ≤ 2 := Nat.le_of_lt_succ r.2
  let point : ℤ × ℤ → ℂ := fun q =>
    ⟨(z.re + q.1 * (2 * π)) / scale m, (z.im + q.2 * (2 * π)) / scale m⟩
  let shift : ℕ × ℕ → ℤ × ℤ := fun q =>
    if 0 ≤ m then (q.1, q.2) else (-1 - q.1, -1 - q.2)
  set K : ℕ := (if 0 ≤ m then m - (r : ℕ) + 1 else -m - 2 + (r : ℕ)).toNat with hK
  have hpoint : Function.Injective (point ∘ shift) := by
    intro q q' h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Function.comp_apply, point, div_left_inj' hs, add_right_inj,
      mul_eq_mul_right_iff, Int.cast_inj] at h1 h2
    have e1 := h1.resolve_right (by positivity)
    have e2 := h2.resolve_right (by positivity)
    simp only [shift] at e1 e2
    split_ifs at e1 e2 <;> simp at e1 e2 <;> exact Prod.ext e1 e2
  have hcond : ∀ k l : ℤ,
      (0 < (point (k, l)).re ∧ 0 < (point (k, l)).im ∧
        (point (k, l)).re + (point (k, l)).im < 1) ↔
      if 0 ≤ m then 0 ≤ k ∧ 0 ≤ l ∧ k + l + (r : ℕ) ≤ m
      else k ≤ -1 ∧ l ≤ -1 ∧ m + 1 ≤ k + l + (r : ℕ) := by
    intro k l
    have sgn : ∀ (x : ℝ) (n : ℤ), 0 < x → x < 2 * π →
        (0 < x + n * (2 * π) ↔ 0 ≤ n) ∧ (x + n * (2 * π) < 0 ↔ n ≤ -1) := by
      intro x n hx hx'
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · by_contra hn
        have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        nlinarith
      · have : (0 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
      · by_contra hn
        have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
        nlinarith
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast h
        nlinarith
    have hlt : z.re + k * (2 * π) + (z.im + l * (2 * π)) < scale m ↔ k + l + (r : ℕ) ≤ m := by
      constructor <;> intro h
      · by_contra hn
        have : (m : ℝ) + 1 ≤ k + l + (r : ℕ) := by
          exact_mod_cast (by omega : m + 1 ≤ k + l + (r : ℕ))
        simp only [scale] at h
        nlinarith
      · have : (k : ℝ) + l + (r : ℕ) ≤ m := by exact_mod_cast h
        simp only [scale]
        nlinarith
    have hgt : scale m < z.re + k * (2 * π) + (z.im + l * (2 * π)) ↔
        m + 1 ≤ k + l + (r : ℕ) := by
      constructor <;> intro h
      · by_contra hn
        have : (k : ℝ) + l + (r : ℕ) ≤ m := by
          exact_mod_cast (by omega : k + l + (r : ℕ) ≤ m)
        simp only [scale] at h
        nlinarith
      · have : (m : ℝ) + 1 ≤ k + l + (r : ℕ) := by exact_mod_cast h
        simp only [scale]
        nlinarith
    by_cases hm : 0 ≤ m
    · have hpos : 0 < scale m := by
        refine mul_pos ?_ hπ
        exact_mod_cast (by omega : (0 : ℤ) < 2 * m + 1)
      rw [if_pos hm, ← (sgn _ k z1 z2).1, ← (sgn _ l z3 z4).1, ← hlt]
      simp only [point]
      rw [← add_div, div_lt_one hpos, div_pos_iff_of_pos_right hpos,
        div_pos_iff_of_pos_right hpos]
    · have hneg : scale m < 0 := by
        refine mul_neg_of_neg_of_pos ?_ hπ
        exact_mod_cast (by omega : 2 * m + 1 < (0 : ℤ))
      rw [if_neg hm, ← (sgn _ k z1 z2).2, ← (sgn _ l z3 z4).2, ← hgt]
      simp only [point]
      rw [← add_div, div_lt_one_of_neg hneg]
      simp [div_pos_iff, not_lt.2 hneg.le, hneg]
  have hT : ∀ a : ℂ, (0 < a.re ∧ 0 < a.im ∧ a.re + a.im < 1 ∧ proj (scale m * a) = proj z) ↔
      a ∈ (pairsBelow K).image (point ∘ shift) := by
    intro a
    constructor
    · rintro ⟨a1, a2, a3, a4⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst a4)
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd a4)
      rw [re_ofReal_mul] at hk
      rw [im_ofReal_mul] at hl
      have ea : point (k, l) = a :=
        Complex.ext (by simp only [point]; rw [← hk]; field_simp)
          (by simp only [point]; rw [← hl]; field_simp)
      subst ea
      have h := (hcond k l).1 ⟨a1, a2, a3⟩
      refine Finset.mem_image.2 ⟨if 0 ≤ m then (k.toNat, l.toNat)
        else ((-1 - k).toNat, (-1 - l).toNat), mem_pairsBelow.2 ?_, congrArg point ?_⟩
      · split_ifs at h hK ⊢ <;> simp only [hK] <;> omega
      · simp only [shift]
        split_ifs at h ⊢ <;> exact Prod.ext (by simp only; omega) (by simp only; omega)
    · intro ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      have hq' := mem_pairsBelow.1 hq
      have h := (hcond (shift q).1 (shift q).2).2 (by
        simp only [shift]
        split_ifs at hK ⊢ <;> simp only [hK] at hq' <;> simp only <;> omega)
      refine ⟨h.1, h.2.1, h.2.2, Prod.ext (Circle.exp_eq_exp.2 ⟨(shift q).1, ?_⟩)
        (Circle.exp_eq_exp.2 ⟨(shift q).2, ?_⟩)⟩
      · simp only [Function.comp_apply, point, re_ofReal_mul]
        field_simp
      · simp only [Function.comp_apply, point, im_ofReal_mul]
        field_simp
  have hcard : (((pairsBelow K).image (point ∘ shift)).card : ℤ) = regionCount m r := by
    rw [Finset.card_image_of_injective _ hpoint]
    have h2 : (2 : ℤ) * (pairsBelow K).card = K * (K + 1) := by
      exact_mod_cast two_mul_card_pairsBelow K
    have key : (m - (r : ℕ) + 1) * (m - (r : ℕ) + 2) = (K : ℤ) * (K + 1) := by
      by_cases hm : 0 ≤ m
      · rw [if_pos hm] at hK
        rcases le_or_gt 0 (m - (r : ℕ) + 1) with h | h
        · rw [hK, Int.toNat_of_nonneg h]
          ring
        · rw [hK, Int.toNat_of_nonpos h.le, show m - (r : ℕ) + 2 = 0 by omega]
          simp
      · rw [if_neg hm] at hK
        rcases le_or_gt 0 (-m - 2 + (r : ℕ)) with h | h
        · rw [hK, Int.toNat_of_nonneg h]
          ring
        · rw [hK, Int.toNat_of_nonpos h.le, show m - (r : ℕ) + 1 = 0 by omega]
          simp
    simp only [regionCount]
    rw [key, ← h2, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  refine ⟨_, isWhitneyTriangle_scaled m, rfl, ?_⟩
  rw [← hcard]
  exact (ComplexTransport.hasMultiplicity_comp_iff torusSym.toHomeomorph.injective (fun _ => rfl)
    _ _ _).2 (hasMultiplicity_scaled m z hoff _ hT)

/-- The multiplicity of the class at a point of the `r`-th region is `regionCount m r` only. -/
theorem isTriangleMultiplicity_iff (m : ℤ) {r : Fin 3} {p : AngleTorus} (hp : p ∈ regionSet r)
    {n : ℤ} : IsTriangleMultiplicity p (scaledClass m) n ↔ n = regionCount m r := by
  have hp0 : ∀ k : Fin 1, p ∉ (range ∘ curveA) k ∧ p ∉ (range ∘ curveB) k ∧
      p ∉ (range ∘ curveC) k := fun k =>
    ⟨fun h => regionSet_subset r hp (mem_iUnion.2 ⟨1, h⟩),
      fun h => regionSet_subset r hp (mem_iUnion.2 ⟨0, h⟩),
      fun h => regionSet_subset r hp (mem_iUnion.2 ⟨2, h⟩)⟩
  exact ⟨fun h => isTriangleMultiplicity_unique hp0 h (isTriangleMultiplicity_regionCount m hp),
    fun h => h ▸ isTriangleMultiplicity_regionCount m hp⟩

/-- Different scaled triangles have different classes. -/
theorem scaledClass_injective : Function.Injective scaledClass := fun m m' h => by
  have key : ∀ r, regionCount m r = regionCount m' r := fun r =>
    (isTriangleMultiplicity_iff m' (regionPoint_mem r)).1
      (h ▸ isTriangleMultiplicity_regionCount m (regionPoint_mem r))
  have h0 := two_mul_regionCount m
  have h0' := two_mul_regionCount m'
  rw [key, key, h0'.1, h0'.2.1] at h0
  linarith [h0.1, h0.2.1]

/-! ### The index -/

/-- The three families are families of embedded circles. -/
theorem isCurveFamily_curves (i : Fin 3) : IsCurveFamily (fun _ : Fin 1 => curve i) where
  injective _ := (isSmoothEmbedding_curve i).isEmbedding.injective
  disjoint := fun a b h => absurd (Subsingleton.elim a b) h
  contMDiff _ := by
    fin_cases i
    · exact (AngleTorus.contMDiff_of_eq_proj (c := curve 0)
        (φ := fun θ : ℝ => ((0 + 0 * θ : ℝ) : ℂ) + ((0 + 1 * θ : ℝ) : ℂ) * Complex.I)
        (fun θ => by
          rw [AngleTorus.proj_ofReal_add, zero_add, zero_mul, zero_add, one_mul, Circle.exp_zero]
          rfl)
        (AngleTorus.contDiff_affine 0 0 0 1)).of_le (by exact_mod_cast le_top)
    · exact (AngleTorus.contMDiff_of_eq_proj (c := curve 1)
        (φ := fun θ : ℝ => ((0 + 1 * θ : ℝ) : ℂ) + ((0 + 0 * θ : ℝ) : ℂ) * Complex.I)
        (fun θ => by
          rw [AngleTorus.proj_ofReal_add, zero_add, zero_mul, zero_add, one_mul, Circle.exp_zero]
          rfl)
        (AngleTorus.contDiff_affine 0 0 1 0)).of_le (by exact_mod_cast le_top)
    · exact (AngleTorus.contMDiff_of_eq_proj (c := curve 2)
        (φ := fun θ : ℝ => ((0 + 1 * θ : ℝ) : ℂ) + ((π + (-1) * θ : ℝ) : ℂ) * Complex.I)
        (fun θ => by
          rw [AngleTorus.proj_ofReal_add, zero_add, one_mul, neg_one_mul, ← sub_eq_add_neg,
            Circle.exp_sub, div_eq_mul_inv]
          rfl)
        (AngleTorus.contDiff_affine 0 π 1 (-1))).of_le (by exact_mod_cast le_top)
  velocity_ne_zero _ s := by
    rw [velocity_curve]
    fin_cases i <;> simp [sub_eq_zero, Complex.ext_iff]

/-- Two different circles cross. -/
theorem crosses_curves {i j : Fin 3} (h : i ≠ j) :
    Crosses (fun _ : Fin 1 => curve i) (fun _ : Fin 1 => curve j) := by
  intro _ _ s t _
  rw [velocity_curve, velocity_curve]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | simp

/-- The index of each of the classes is zero. -/
theorem isTriangleIndex_zero (m : ℤ) :
    IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) (scaledClass m) 0 := by
  have hπ := Real.pi_pos
  obtain ⟨hA, hB, hC⟩ := range_comp_curves
  have hu : ∀ t : ℝ, scaledDisk m (circlePt t) 0 = proj (scale m * triangleMap (circlePt t)) :=
    fun _ => rfl
  obtain ⟨-, -, -, ea, eb, ec⟩ := isWhitneyTriangle_scaled m
  rw [hA] at ea
  rw [hB] at eb
  rw [hC] at ec
  set u := scaledDisk m
  have hsq : ((I - 1 : ℂ)) ^ 2 =
      ((‖(I - 1 : ℂ)‖ : ℂ) ^ 2) * Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) := by
    have he : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
      rw [← coe_circlePt, coe_circlePt_three_pi_div_two]
    rw [he, ← ofReal_pow, ← Complex.normSq_eq_norm_sq]
    apply Complex.ext <;> norm_num [pow_two, Complex.normSq_apply]
  obtain ⟨l1, l2, l3, -⟩ := lineAngle_lines
  have hmem : ∀ {A : Set AngleTorus} (w : ℂ),
      SymmetricProductSpace.mk (fun _ : Fin 1 => proj w) ∈ torus (single A) → proj w ∈ A :=
    fun w h => (mk_mem_torus_single_iff _).1 h
  refine ⟨_, isWhitneyTriangle_scaled m, rfl, _, fun _ => 0, fun _ => π, fun _ => 3 * π / 2,
    π / 2, π / 4, 3 * π / 4,
    MaslovTransport.isTrivialization_comp torusSym ((TorusModel.isTrivialization_iff u
      fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).2 fun _ _ =>
        ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]
    exact MaslovTransport.isBoundaryAngle_comp torusSym (isBoundaryAngle_torus one_ne_zero
      (fun t ht => hmem _ (ea (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)))
      (fun p hp => TorusModel.isTangentVector_one hp) (by simp))
  · rw [hC]
    exact MaslovTransport.isBoundaryAngle_comp torusSym (isBoundaryAngle_torus
      (w := I - 1) (fun h => by simpa using congrArg Complex.im h)
      (fun t ht => hmem _ (ec (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2]⟩)
        (by rw [im_circlePt]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)))
      (fun p hp => isTangentVector_antidiagonal hp) hsq)
  · rw [hB]
    exact MaslovTransport.isBoundaryAngle_comp torusSym (isBoundaryAngle_torus I_ne_zero
      (fun t ht => hmem _ (eb (circlePt t) (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1], ht.2⟩)
        (by rw [im_circlePt, show Real.sin t = -Real.sin (t - π) by simp [Real.sin_sub_pi]]
            exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
              (by linarith [ht.2])))))
      (fun p hp => TorusModel.isTangentVector_I hp) (by simp))
  · rw [hA, hB]
    exact MaslovTransport.isCornerAngle_comp torusSym (l1 ▸ isCornerAngle_torus
      (p := proj 0) (show Circle.exp (0 : ℂ).im = 1 by simp)
      (TorusModel.isTangentVector_one (by simp [proj, AngleTorus.mk])) one_ne_zero
      (TorusModel.isTangentVector_I (by simp [proj, AngleTorus.mk])) I_ne_zero)
  · rw [hB, hC]
    exact MaslovTransport.isCornerAngle_comp torusSym (l2 ▸ isCornerAngle_torus
      (p := proj (π * I)) (show Circle.exp (π * I : ℂ).re = 1 by simp)
      (TorusModel.isTangentVector_I (by simp [proj, AngleTorus.mk])) I_ne_zero
      (isTangentVector_antidiagonal (show Circle.exp (π * I : ℂ).re * Circle.exp (π * I : ℂ).im =
        Circle.exp π by simp))
      (fun h => by simpa using congrArg Complex.im h))
  · rw [hA, hC]
    exact MaslovTransport.isCornerAngle_comp torusSym (l3 ▸ isCornerAngle_torus
      (p := proj π) (show Circle.exp (π : ℂ).im = 1 by simp)
      (TorusModel.isTangentVector_one (by simp [proj, AngleTorus.mk])) one_ne_zero
      (isTangentVector_antidiagonal (show Circle.exp (π : ℂ).re * Circle.exp (π : ℂ).im =
        Circle.exp π by simp))
      (fun h => by simpa using congrArg Complex.im h))
  · push_cast
    ring

/-- The index of each of the classes is zero and nothing else. -/
theorem isTriangleIndex_iff (m μ : ℤ) :
    IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) (scaledClass m) μ ↔
      μ = 0 :=
  ⟨fun h => (Polygon.existsUnique_isTriangleIndex (isCurveFamily_curves 1)
      (isCurveFamily_curves 0) (isCurveFamily_curves 2) (crosses_curves (by decide))
      (crosses_curves (by decide)) (crosses_curves (by decide)) (scaledClass m)).unique h
      (isTriangleIndex_zero m), fun h => h ▸ isTriangleIndex_zero m⟩

/-! ### All classes -/

/-- A continuous function on a connected set all whose values are a fixed number plus whole
turns is constant there. -/
theorem eq_of_forall_exp_eq {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K)
    {f : X → ℝ} (hf : ContinuousOn f K) {u : Circle} (h : ∀ x ∈ K, Circle.exp (f x) = u)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  have key : ∀ x ∈ K, ∀ y ∈ K, ¬ f x < f y := by
    intro x hx y hy hlt
    have hπ := Real.pi_pos
    obtain ⟨c, hc⟩ : ∃ c, c = min (f x + π) (f y) := ⟨_, rfl⟩
    obtain ⟨z, hz, hzc⟩ := hK.intermediate_value hx hy hf
      (⟨by rw [hc]; exact le_min (by linarith) hlt.le, by rw [hc]; exact min_le_right _ _⟩ :
        c ∈ Icc (f x) (f y))
    have he : Circle.exp (c - f x) = 1 := by
      rw [Circle.exp_sub, ← hzc, h z hz, h x hx, div_self']
    rcases min_choice (f x + π) (f y) with h' | h'
    · exact exp_ne_one (t := c - f x) (by rw [hc, h']; linarith) (by rw [hc, h']; linarith)
        (by rw [hc, h']; linarith) he
    · have hle : f y ≤ f x + π := h' ▸ min_le_left _ _
      exact exp_ne_one (t := c - f x) (by rw [hc, h']; linarith) (by rw [hc, h']; linarith)
        (by rw [hc, h']; linarith) he
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-- A map of the disc to the torus is the projection of a map to the plane with any given value
over the value at a point. -/
theorem exists_disk_lift (f : C(closedBall (0 : ℂ) 1, AngleTorus)) (z₀ : closedBall (0 : ℂ) 1)
    {a : ℂ} (ha : proj a = f z₀) :
    ∃ L : C(closedBall (0 : ℂ) 1, ℂ), L z₀ = a ∧ ∀ z, proj (L z) = f z := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let f₁ : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨_, AngleTorus.continuous_fst.comp f.continuous⟩
  let f₂ : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨_, AngleTorus.continuous_snd.comp f.continuous⟩
  obtain ⟨F₁, ⟨e₁, h₁⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f₁ z₀
    a.re (congrArg Prod.fst ha)
  obtain ⟨F₂, ⟨e₂, h₂⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f₂ z₀
    a.im (congrArg Prod.snd ha)
  refine ⟨⟨fun z => (F₁ z : ℂ) + (F₂ z : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp F₁.continuous).add
      ((Complex.continuous_ofReal.comp F₂.continuous).mul continuous_const)⟩, ?_, fun z => ?_⟩
  · show (F₁ z₀ : ℂ) + (F₂ z₀ : ℂ) * Complex.I = a
    rw [e₁, e₂, Complex.re_add_im]
  · rw [ContinuousMap.coe_mk, AngleTorus.proj_ofReal_add]
    exact Prod.ext (congrFun h₁ z) (congrFun h₂ z)

/-- The closed arc of the circle between two angles is connected, in the disc. -/
theorem isPreconnected_arc (t₀ t₁ : ℝ) : IsPreconnected (circlePt '' Icc t₀ t₁) :=
  isPreconnected_Icc.image _ (by
    refine Continuous.continuousOn ?_
    exact Continuous.subtype_mk (by fun_prop) _)

/-- Every triangle of the straight triple lifts to the plane with its edges in the lines of one of
the scaled triangles. -/
theorem exists_straight_lift {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hU : IsWhitneyTriangle (torus (range ∘ curveA)) (torus (range ∘ curveB))
      (torus (range ∘ curveC)) (torusPt 0) (torusPt (π * I)) (torusPt π) U) :
    ∃ (m : ℤ) (L : C(closedBall (0 : ℂ) 1, ℂ)), HasStraightEdges (scale m) L ∧
      ∀ z, U z = torusPt (L z) := by
  obtain ⟨hA, hB, hC⟩ := range_comp_curves
  let f : C(closedBall (0 : ℂ) 1, AngleTorus) :=
    ⟨fun z => torusSym.symm (U z) 0, (continuous_apply 0).comp
      (torusSym.symm.continuous.comp U.continuous)⟩
  have hUf : ∀ z, U z = SymmetricProductSpace.mk fun _ => f z := fun z => by
    refine (torusSym.apply_symm_apply (U z)).symm.trans (congrArg torusSym (funext fun k => ?_))
    rw [Subsingleton.elim k 0]
    rfl
  obtain ⟨hx, hy, hv, ha, hb, hc⟩ := hU
  set p₀ := circlePt (-(π / 2)) with hp₀
  have hp₀' : (p₀ : ℂ) = -I := by
    rw [hp₀, coe_circlePt]
    exact ModelDisk.exp_neg_pi_div_two_mul_I
  have hpI : (circlePt (π / 2) : ℂ) = I := coe_circlePt_pi_div_two
  have hval : ∀ {z w}, U z = torusPt w → f z = proj w := fun {z w} h =>
    congrFun (TorusModel.mk_injective ((hUf z).symm.trans h)) 0
  obtain ⟨L, hL0, hL⟩ := exists_disk_lift f p₀ (a := 0) (hval (hx _ hp₀')).symm
  have hmem : ∀ {A : Set AngleTorus} z, U z ∈ torus (single A) → proj (L z) ∈ A :=
    fun z h => by rw [hL]; exact (mk_mem_torus_single_iff _).1 (hUf z ▸ h)
  have hπ := Real.pi_pos
  rw [hA] at ha
  rw [hB] at hb
  rw [hC] at hc
  have la : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      Circle.exp (L z).im = 1 := fun z h h' => hmem z (ha z h h')
  have lb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
      Circle.exp (L z).re = 1 := fun z h h' h'' => hmem z (hb z h h' h'')
  have lc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
      Circle.exp ((L z).re + (L z).im) = Circle.exp π := fun z h h' h'' => by
    rw [Circle.exp_add]
    exact hmem z (hc z h h' h'')
  set Ea : Set (closedBall (0 : ℂ) 1) := circlePt '' Icc (-(π / 2)) (π / 2) with hEa
  set Eb : Set (closedBall (0 : ℂ) 1) := circlePt '' Icc π (3 * π / 2) with hEb
  set Ec : Set (closedBall (0 : ℂ) 1) := circlePt '' Icc (π / 2) π with hEc
  have arcA : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → z ∈ Ea := by
    intro z h h'
    refine ⟨(z : ℂ).arg, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h'), Subtype.ext ?_⟩
    rw [coe_circlePt]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (z : ℂ), h, ofReal_one, one_mul]
  have arcC : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
      z ∈ Ec := by
    intro z h h' h''
    refine ⟨(z : ℂ).arg, ⟨?_, Complex.arg_le_pi _⟩, Subtype.ext ?_⟩
    · rcases eq_or_lt_of_le h' with he | he
      · have hi : (z : ℂ) = I := by
          refine Complex.ext (by simpa using he) ?_
          have := Complex.sq_norm (z : ℂ)
          rw [h, Complex.normSq_apply, he] at this
          simp only [I_im]
          nlinarith
        rw [hi, Complex.arg_I]
      · by_contra hlt
        have hp := Complex.cos_arg (x := (z : ℂ)) (fun hz => by simp [hz] at h)
        rw [h, div_one] at hp
        have : 0 ≤ Real.cos (z : ℂ).arg := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [(Complex.arg_nonneg_iff (z := (z : ℂ))).2 h''], (not_le.1 hlt).le⟩
        linarith
    · rw [coe_circlePt]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (z : ℂ), h, ofReal_one, one_mul]
  have arcB : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
      z ∈ Eb := by
    intro z h h' h''
    let w : closedBall (0 : ℂ) 1 := ⟨-(z : ℂ), mem_closedBall_zero_iff.2
      (by rw [norm_neg, h])⟩
    have hw : ‖(w : ℂ)‖ = 1 := by rw [norm_neg, h]
    refine ⟨(w : ℂ).arg + π, ⟨?_, ?_⟩, Subtype.ext ?_⟩
    · have : 0 ≤ (w : ℂ).arg := Complex.arg_nonneg_iff.2 (by simp [w]; linarith)
      linarith
    · have := Complex.arg_le_pi_div_two_iff.2 (Or.inl (show 0 ≤ (w : ℂ).re by simp [w]; linarith))
      linarith
    · rw [coe_circlePt, ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      have e := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
      rw [hw, ofReal_one, one_mul] at e
      rw [e]
      simp [w]
  have hre : ∀ t : ℝ, ‖(circlePt t : ℂ)‖ = 1 := norm_circlePt
  have ea : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → (L z).im = 0 := by
    intro z h h'
    have := eq_of_forall_exp_eq (K := Ea) (f := fun z => (L z).im) (isPreconnected_arc _ _)
      (continuous_im.comp L.continuous).continuousOn
      (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := hx
        exact la _ (hre t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
      (arcA z h h') (arcA p₀ (hre _) (by rw [hp₀']; simp))
    simpa [hL0] using this
  have eb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
      (L z).re = 0 := by
    intro z h h' h''
    have := eq_of_forall_exp_eq (K := Eb) (f := fun z => (L z).re) (isPreconnected_arc _ _)
      (continuous_re.comp L.continuous).continuousOn
      (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := hx
        refine lb _ (hre t) ?_ ?_
        · rw [re_circlePt]
          exact cos_nonpos_of_mem ⟨by linarith [ht.1], ht.2⟩
        · rw [im_circlePt, show Real.sin t = -Real.sin (t - π) by simp [Real.sin_sub_pi]]
          exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
            (by linarith [ht.2])))
      (arcB z h h' h'') (arcB p₀ (hre _) (by rw [hp₀']; simp) (by rw [hp₀']; simp))
    simpa [hL0] using this
  have hIv : (L (circlePt (π / 2))).im = 0 := ea _ (hre _) (by rw [hpI]; simp)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst
    ((hL _).trans (hval (hv _ hpI))) :
      Circle.exp (L (circlePt (π / 2))).re = Circle.exp (π : ℂ).re)
  have hsum : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
      (L z).re + (L z).im = scale m := by
    intro z h h' h''
    have := eq_of_forall_exp_eq (K := Ec) (f := fun z => (L z).re + (L z).im)
      (isPreconnected_arc _ _)
      ((continuous_re.comp L.continuous).add (continuous_im.comp L.continuous)).continuousOn
      (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := hx
        refine lc _ (hre t) ?_ ?_
        · rw [re_circlePt]
          exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2]⟩
        · rw [im_circlePt]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
      (arcC z h h' h'') (arcC _ (hre _) (by rw [hpI]; simp) (by rw [hpI]; simp))
    rw [this, hIv, hm, scale]
    simp
    ring
  exact ⟨m, L, ⟨ea, eb, hsum⟩, fun z => (hUf z).trans
    (congrArg SymmetricProductSpace.mk (funext fun _ => (hL z).symm))⟩

/-- A triangle with a lift whose edges lie in the lines of the `m`-th scaled triangle has the class
of that triangle: the segments between the two maps to the plane are a homotopy. -/
theorem mk_eq_scaledClass {m : ℤ} {L : C(closedBall (0 : ℂ) 1, ℂ)}
    (hL : HasStraightEdges (scale m) L)
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hU : IsWhitneyTriangle (torus (range ∘ curveA)) (torus (range ∘ curveB))
      (torus (range ∘ curveC)) (torusPt 0) (torusPt (π * I)) (torusPt π) U)
    (hUL : ∀ z, U z = torusPt (L z)) : Quot.mk _ ⟨U, hU⟩ = scaledClass m := by
  obtain ⟨a, b, c⟩ := hL
  obtain ⟨a', b', c'⟩ := hasStraightEdges_triangleMap (scale m)
  let G : ℝ → closedBall (0 : ℂ) 1 → ℂ := fun s z =>
    (1 - (s : ℂ)) * (scale m * triangleMap z) + (s : ℂ) * L z
  have hGc : Continuous fun p : unitInterval × closedBall (0 : ℂ) 1 => G p.1 p.2 := by
    have h1 : Continuous fun p : unitInterval × closedBall (0 : ℂ) 1 => triangleMap p.2 :=
      triangleDisk.continuous.comp continuous_snd
    have h2 : Continuous fun p : unitInterval × closedBall (0 : ℂ) 1 => L p.2 :=
      L.continuous.comp continuous_snd
    simp only [G]
    fun_prop
  have hre : ∀ (s : ℝ) z, (G s z).re = (1 - s) * (scale m * triangleMap z).re + s * (L z).re :=
    fun s z => by simp [G]
  have him : ∀ (s : ℝ) z, (G s z).im = (1 - s) * (scale m * triangleMap z).im + s * (L z).im :=
    fun s z => by simp [G]
  refine (Quot.sound ⟨⟨⟨⟨fun p => torusPt (G p.1 p.2), SymmetricProductSpace.mk.continuous.comp
    (continuous_pi fun _ => continuous_proj.comp hGc)⟩, fun z => congrArg torusPt (by simp [G]),
    fun z => .trans (congrArg torusPt (by simp [G])) (hUL z).symm⟩, fun s =>
      isWhitneyTriangle_of_hasStraightEdges (m := m) (L := G s) ⟨fun z hz h => ?_,
        fun z hz h hi => ?_, fun z hz h hi => ?_⟩ fun _ => rfl⟩⟩).symm
  · rw [him, a z hz h, a' z hz h]
    ring
  · rw [hre, b z hz h hi, b' z hz h hi]
    ring
  · rw [hre, him]
    linear_combination (1 - (s : ℝ)) * c' z hz h hi + (s : ℝ) * c z hz h hi

/-- Every class of triangles of the straight triple is the class of one of the scaled
triangles. -/
theorem exists_eq_scaledClass (ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
    (torus (range ∘ curveC)) (torusPt 0) (torusPt (π * I)) (torusPt π)) :
    ∃ m, ψ = scaledClass m := by
  induction ψ using Quot.ind with
  | _ u =>
    obtain ⟨m, L, hL, hUL⟩ := exists_straight_lift u.2
    exact ⟨m, mk_eq_scaledClass hL u.2 hUL⟩

end FloerAnalysis.ScaledTriangle
