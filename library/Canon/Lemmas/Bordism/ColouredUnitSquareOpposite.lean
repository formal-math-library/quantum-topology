/-
The coloured unit square with the opposite orientation, and the diffeomorphisms of the square
that fix its lower edge.
-/
import Canon.Lemmas.Bordism.ColouredUnitSquare
import Canon.Lemmas.Bordism.OpenClosedEquivalence

/-!
# The opposite orientation of the coloured unit square

A diffeomorphism of the unit square that fixes every point of the lower edge `{t = 0}` does
not reverse the standard orientation.  At the corner `(0, 0)` its differential fixes the
direction of the lower edge and sends the direction of the left edge to a vector that points
into the square, so its determinant is positive.

* `ColouredUnitSquare.oppSquare`: the coloured unit square with the opposite orientation.
* `ColouredUnitSquare.not_isPreservedBy_neg_of_fix`: a diffeomorphism of the square that fixes
  the lower edge does not carry the standard orientation to its opposite.
-/

noncomputable section

namespace ColouredUnitSquare

open Set Topology Manifold SquareTwoBordism Filter
open scoped ContDiff

/-- The plane `ℝ²`, the model vector space of surfaces with corners. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The model of surfaces with corners: the quadrant of the plane. -/
abbrev quadrant : ModelWithCorners ℝ Plane (EuclideanQuadrant 2) :=
  modelWithCornersEuclideanQuadrant 2

/-- The unit square with the colours `a` on its left edge and `b` on its right edge, as
`ColouredUnitSquare.square a b`, but with the opposite of the standard orientation. -/
def oppSquare {S : Type} (a b : S) : OpenClosedCobordism.{0} S :=
  { square a b with orientation := orientation.neg }

/-- The point of the square with the coordinates of a vector of `[0, 1]²`. -/
def ptOf (w : Plane) (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1) (h0' : w 0 ≤ 1) (h1' : w 1 ≤ 1) : Sq :=
  pt ⟨w 0, h0, h0'⟩ ⟨w 1, h1, h1'⟩

/-- A map of the square that fixes the corner `(0, 0)`, read in the chart at this corner: on
`[0, 1]²` it is the map itself in the coordinates `(s, t)`. -/
theorem writtenInExtChartAt_corner (f : Sq → Sq) (hf : f (pt 0 0) = pt 0 0) (w : Plane)
    (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1) (h0' : w 0 ≤ 1) (h1' : w 1 ≤ 1) :
    writtenInExtChartAt quadrant quadrant (pt 0 0) f w =
      WithLp.toLp 2 ![(sc (f (ptOf w h0 h1 h0' h1')) : ℝ), tc (f (ptOf w h0 h1 h0' h1'))] := by
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
  rw [extend_chartAt_symm_apply (pt 0 0) w h0 h1 h0' h1', hf, extend_chartAt_apply]
  have hp : pt ⟨chartCoord (sc (pt 0 0)) (w 0), by
        unfold chartCoord; split_ifs <;> constructor <;> linarith⟩
      ⟨chartCoord (tc (pt 0 0)) (w 1), by
        unfold chartCoord; split_ifs <;> constructor <;> linarith⟩ = ptOf w h0 h1 h0' h1' :=
    ext_coord (by simp [chartCoord, sc, tc, pt, ptOf]) (by simp [chartCoord, sc, tc, pt, ptOf])
  rw [hp]
  ext i
  fin_cases i <;> simp [chartCoord, sc, tc, pt]

/-- The quadrant of the plane: the range of the model of surfaces with corners. -/
theorem range_quadrant : range quadrant = {y : Plane | ∀ i, 0 ≤ y i} := by
  change range (Subtype.val : EuclideanQuadrant 2 → _) = _
  exact range_euclideanQuadrant 2

/-- The derivative `L` of a map of the square at the corner `(0, 0)`, which the map fixes, along
a vector `v` with nonnegative coordinates is the limit of the difference quotients of the map,
in the coordinates `(s, t)`, along the points `v / n`. -/
theorem tendsto_corner (f : Sq → Sq) (hf : f (pt 0 0) = pt 0 0) (L : Plane →L[ℝ] Plane)
    (hL : HasMFDerivAt quadrant quadrant f (pt 0 0) L) (v : Plane) (hv : ∀ i, 0 ≤ v i) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) • writtenInExtChartAt quadrant quadrant (pt 0 0) f ((n : ℝ)⁻¹ • v))
      atTop (𝓝 (L v)) := by
  have hz : extChartAt quadrant (pt 0 0 : Sq) (pt 0 0) = 0 := by
    show (chartAt (EuclideanQuadrant 2) (pt 0 0 : Sq)).extend quadrant (pt 0 0) = 0
    rw [extend_chartAt_apply]
    ext i
    fin_cases i <;> simp [chartCoord, sc, tc, pt]
  have hd : HasFDerivWithinAt (writtenInExtChartAt quadrant quadrant (pt 0 0) f) L
      (range quadrant) 0 := by
    have h := hL.2
    rw [hz] at h
    exact h
  have h0 : writtenInExtChartAt quadrant quadrant (pt 0 0) f 0 = 0 := by
    rw [writtenInExtChartAt_corner f hf 0 (by simp) (by simp) (by simp) (by simp)]
    have hp : ptOf 0 (by simp) (by simp) (by simp) (by simp) = pt 0 0 :=
      ext_coord (by simp [ptOf, sc, pt]) (by simp [ptOf, tc, pt])
    rw [hp, hf]
    ext i
    fin_cases i <;> simp [sc, tc, pt]
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := hd.lim (l := atTop) (c := fun n : ℕ => (n : ℝ)) (d := fun n : ℕ => (n : ℝ)⁻¹ • v)
    (v := v) (by simpa using hinv.smul_const v)
    (Eventually.of_forall fun n => by
      rw [range_quadrant, zero_add]
      intro i
      have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      simpa using mul_nonneg this (hv i))
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [smul_smul, mul_inv_cancel₀ hn', one_smul])
  simp only [h0, sub_zero, zero_add] at h
  exact h

/-- A diffeomorphism of the unit square that fixes every point of the lower edge `{t = 0}` does
not carry the standard orientation to its opposite: at the corner `(0, 0)` its differential
fixes the vector `e₀` and sends `e₁` to a vector with nonnegative second coordinate. -/
theorem not_isPreservedBy_neg_of_fix (f : Sq ≃ₘ^∞⟮quadrant, quadrant⟯ Sq)
    (hfix : ∀ s : unitInterval, f (pt s 0) = pt s 0) :
    ¬ orientation.IsPreservedBy orientation.neg f := by
  intro hpres
  have hf : f (pt 0 0) = pt 0 0 := hfix 0
  obtain ⟨L, hLdef⟩ : ∃ L : Plane ≃L[ℝ] Plane,
      L = f.mfderivToContinuousLinearEquiv (by simp) (pt 0 0) := ⟨_, rfl⟩
  have hLf : HasMFDerivAt quadrant quadrant f (pt 0 0) (L : Plane →L[ℝ] Plane) := by
    rw [hLdef]
    exact (f.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hunit : ∀ (n : ℕ), 0 ≤ (n : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ ≤ 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  -- the differential fixes `e₀`
  have hA : L (stdBasis 0) = stdBasis 0 := by
    have h := tendsto_corner f hf L hLf (stdBasis 0) fun i => by
      fin_cases i <;> simp [stdBasis]
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h0 : (0 : ℝ) ≤ ((n : ℝ)⁻¹ • stdBasis 0 : Plane) 0 := by simp [stdBasis]
    have h1 : (0 : ℝ) ≤ ((n : ℝ)⁻¹ • stdBasis 0 : Plane) 1 := by simp [stdBasis]
    have h0' : ((n : ℝ)⁻¹ • stdBasis 0 : Plane) 0 ≤ 1 := by
      simpa [stdBasis] using (hunit n).2
    have h1' : ((n : ℝ)⁻¹ • stdBasis 0 : Plane) 1 ≤ 1 := by simp [stdBasis]
    rw [writtenInExtChartAt_corner f hf _ h0 h1 h0' h1']
    have hp : ptOf ((n : ℝ)⁻¹ • stdBasis 0 : Plane) h0 h1 h0' h1' =
        pt ⟨(n : ℝ)⁻¹, (hunit n).1, (hunit n).2⟩ 0 :=
      ext_coord (by simp [ptOf, sc, pt, stdBasis]) (by simp [ptOf, tc, pt, stdBasis])
    rw [hp, hfix]
    ext i
    fin_cases i <;> simp [sc, tc, pt, stdBasis, hn']
  -- and sends `e₁` to a vector that points into the square
  have hB : 0 ≤ (L (stdBasis 1) : Plane) 1 := by
    have h := tendsto_corner f hf L hLf (stdBasis 1) fun i => by
      fin_cases i <;> simp [stdBasis]
    have h' := ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.tendsto _).comp h
    refine ge_of_tendsto' h' fun n => ?_
    have h0 : (0 : ℝ) ≤ ((n : ℝ)⁻¹ • stdBasis 1 : Plane) 0 := by simp [stdBasis]
    have h1 : (0 : ℝ) ≤ ((n : ℝ)⁻¹ • stdBasis 1 : Plane) 1 := by simp [stdBasis]
    have h0' : ((n : ℝ)⁻¹ • stdBasis 1 : Plane) 0 ≤ 1 := by simp [stdBasis]
    have h1' : ((n : ℝ)⁻¹ • stdBasis 1 : Plane) 1 ≤ 1 := by
      simpa [stdBasis] using (hunit n).2
    simp only [Function.comp_apply]
    rw [writtenInExtChartAt_corner f hf _ h0 h1 h0' h1']
    have ht : (0 : ℝ) ≤ tc (f (ptOf ((n : ℝ)⁻¹ • stdBasis 1 : Plane) h0 h1 h0' h1')) :=
      (tc _).2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simpa using mul_nonneg hn ht
  -- so it has positive determinant
  let b' : Module.Basis (Fin 2) ℝ Plane := stdBasis.map L.toLinearEquiv
  have hb' : ∀ i, b' i = L (stdBasis i) := fun i => rfl
  have hdet : stdBasis.det b' = (L (stdBasis 1) : Plane) 1 := by
    rw [det_stdBasis, hb', hb', hA]
    simp [stdBasis]
  have hpos : 0 < stdBasis.det b' :=
    lt_of_le_of_ne (hdet ▸ hB) (Ne.symm (stdBasis.isUnit_det b').ne_zero)
  have hor : stdBasis.orientation = b'.orientation :=
    (Module.Basis.orientation_eq_iff_det_pos _ _).2 hpos
  -- but the orientation would be reversed
  have hneg : ∀ z : Sq, z = pt 0 0 →
      (orientation.neg.toFun z : Orientation ℝ Plane (Fin 2)) = -stdBasis.orientation := by
    rintro _ rfl
    exact congrArg Neg.neg orientation_toFun_zero_zero
  have hL2 : ∀ v : Plane, L v = (mfderiv quadrant quadrant f (pt 0 0) : Plane →L[ℝ] Plane) v :=
    fun v => by
      rw [hLdef]
      rfl
  have key := (hpres (pt 0 0) stdBasis b' fun i => (hb' i).trans (hL2 _)).1
    orientation_toFun_zero_zero.symm
  have hcontra : stdBasis.orientation = -stdBasis.orientation :=
    hor.trans (key.trans (hneg _ hf))
  exact Module.Ray.ne_neg_self _ hcontra

end ColouredUnitSquare
