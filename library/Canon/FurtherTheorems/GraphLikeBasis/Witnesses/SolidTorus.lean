/-
The solid torus over the annulus, presented as a rounded product.
-/
import Canon.FurtherTheorems.GraphLikeBasis
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.StripGraphExamples
import Canon.Lemmas.WRT.PointStateSpace.SolidTorusModel
import Canon.Lemmas.WRT.PointStateSpace.TorusGluing

/-!
# The solid torus without points

The solid torus `|z₂|² ≤ 1/2` of the 3-sphere is the product of an annulus and an interval with its
edges rounded: the point `(z₁, z₂)` lies over the point of the annulus in the direction of `z₁` at
the distance `2 + c Re z₂` from the origin, at the height `c Im z₂`.

## Main results

* `FurtherTheorems.GraphLikeBasis.SolidTorus.exists_isPlanarHandlebody_present`: the presentation.
* `FurtherTheorems.GraphLikeBasis.SolidTorus.exists_isPlanarHandlebody_ring`: there is such a solid
  torus.
-/

open scoped Manifold ContDiff
open BordismB WRT Set WRT.Clifford Skein.RingGraph

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.SolidTorus

/-- The distance from the middle of the open annulus, stretched to the real line: the inverse of
`Skein.RingGraph.radius`. -/
def width (r : ℝ) : ℝ := Real.tan (Real.pi / 2 * (r - 2))

/-- The angle of a radius between `1` and `3` is less than a right one. -/
theorem angle_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 3) :
    Real.pi / 2 * (r - 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hπ := Real.pi_pos
  constructor <;> nlinarith [hr.1, hr.2]

/-- The radius of the width of a radius. -/
theorem radius_width {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 3) : radius (width r) = r := by
  rw [radius, width, Real.arctan_tan (angle_mem_Ioo hr).1 (angle_mem_Ioo hr).2]
  field_simp
  ring

/-- The width of a radius. -/
theorem width_radius (s : ℝ) : width (radius s) = s := by
  rw [radius, width, add_sub_cancel_left, show Real.pi / 2 * (2 / Real.pi * Real.arctan s) =
    Real.arctan s by field_simp, Real.tan_arctan]

/-- The width depends smoothly on the radius. -/
theorem contDiffAt_width {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 3) : ContDiffAt ℝ ∞ width r :=
  (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (angle_mem_Ioo hr)).ne').comp r
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))

/-- The quotient of the radii `3/2` and `√(1/2)` of the cross-sections. -/
def scale : ℝ := 3 / 2 * √2

/-- The square of the quotient of the radii. -/
theorem scale_sq : scale ^ 2 = 9 / 2 := by
  rw [scale, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The quotient of the radii is positive. -/
theorem scale_pos : 0 < scale := mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))

/-- The point of the plane under a point of the solid torus. -/
def planePoint (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  (radius (scale * v 2) / √(normSq₁ v)) • !₂[v 0, v 1]

/-- The point of the sphere over a point of the thickened annulus. -/
def spacePoint (q : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let r := √(1 - (width ‖q.1‖ / scale) ^ 2 - (q.2 / scale) ^ 2) / ‖q.1‖
  !₂[r * q.1 0, r * q.1 1, width ‖q.1‖ / scale, q.2 / scale]

/-- The distance of the point of the plane from the origin. -/
theorem norm_planePoint {v : EuclideanSpace ℝ (Fin 4)} (h₁ : 0 < normSq₁ v) :
    ‖planePoint v‖ = radius (scale * v 2) := by
  have hn : ‖(!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2))‖ = √(normSq₁ v) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [normSq₁]
  rw [planePoint, norm_smul, hn, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (zero_lt_one.trans (radius_mem_Ioo _).1).le (Real.sqrt_nonneg _)),
    div_mul_cancel₀ _ (Real.sqrt_pos.2 h₁).ne']

/-- The point of the thickened plane determines the point of the solid torus. -/
theorem spacePoint_planePoint {v : EuclideanSpace ℝ (Fin 4)} (h : normSq₁ v + normSq₂ v = 1)
    (h₁ : 0 < normSq₁ v) : spacePoint (planePoint v, scale * v 3) = v := by
  have hn := norm_planePoint h₁
  have hs := scale_pos.ne'
  have hp : radius (scale * v 2) ≠ 0 := (zero_lt_one.trans (radius_mem_Ioo _).1).ne'
  have h2 : scale * v 2 / scale = v 2 := by field_simp
  have h3 : scale * v 3 / scale = v 3 := by field_simp
  have hr : √(1 - v 2 ^ 2 - v 3 ^ 2) = √(normSq₁ v) := by
    congr 1
    unfold normSq₂ at h
    linarith
  have hq := (Real.sqrt_pos.2 h₁).ne'
  ext i
  fin_cases i
  · simp only [spacePoint, hn, width_radius, h2, h3, hr]
    simp [planePoint]
    field_simp
  · simp only [spacePoint, hn, width_radius, h2, h3, hr]
    simp [planePoint]
    field_simp
  · simpa [spacePoint, hn, width_radius] using h2
  · simpa [spacePoint] using h3

/-- The point of the sphere over a point of the rounded product lies in the solid torus. -/
theorem planePoint_spacePoint {q : EuclideanSpace ℝ (Fin 2) × ℝ} (h0 : ‖q.1‖ ∈ Ioo (1 : ℝ) 3)
    (hq : width ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 9 / 4) :
    normSq₁ (spacePoint q) + normSq₂ (spacePoint q) = 1 ∧
      normSq₂ (spacePoint q) = 2 / 9 * (width ‖q.1‖ ^ 2 + q.2 ^ 2) ∧
      planePoint (spacePoint q) = q.1 ∧ scale * spacePoint q 3 = q.2 := by
  have hs := scale_pos.ne'
  have hn : 0 < ‖q.1‖ := zero_lt_one.trans h0.1
  have hN : q.1 0 ^ 2 + q.1 1 ^ 2 = ‖q.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have h2 : normSq₂ (spacePoint q) = 2 / 9 * (width ‖q.1‖ ^ 2 + q.2 ^ 2) := by
    simp [normSq₂, spacePoint, div_pow, scale_sq]
    ring
  set r := 1 - (width ‖q.1‖ / scale) ^ 2 - (q.2 / scale) ^ 2 with hr
  have hr0 : 0 < r := by
    rw [hr, div_pow, div_pow, scale_sq]
    linarith
  have h1 : normSq₁ (spacePoint q) = r := by
    have h : normSq₁ (spacePoint q) = (√r / ‖q.1‖) ^ 2 * (q.1 0 ^ 2 + q.1 1 ^ 2) := by
      simp only [normSq₁, spacePoint, ← hr]
      simp
      ring
    rw [h, hN, div_pow, Real.sq_sqrt hr0.le]
    field_simp
  have hsq := (Real.sqrt_pos.2 hr0).ne'
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [h1, h2, hr, div_pow, div_pow, scale_sq]
    ring
  · have h3 : radius (scale * spacePoint q 2) = ‖q.1‖ := by
      have h4 : scale * spacePoint q 2 = width ‖q.1‖ := by
        simp [spacePoint]
        field_simp
      rw [h4, radius_width h0]
    rw [planePoint, h1, h3]
    ext i
    fin_cases i <;>
    · simp only [spacePoint, ← hr]
      simp
      field_simp
  · simp [spacePoint]
    field_simp

/-- The point of the plane depends smoothly on the point of the solid torus. -/
theorem contDiffAt_planePoint {v : EuclideanSpace ℝ (Fin 4)} (h : 0 < normSq₁ v) :
    ContDiffAt ℝ ∞ planePoint v := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have h1 : ContDiff ℝ ∞ normSq₁ := ((hc 0).pow 2).add ((hc 1).pow 2)
  have h2 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) =>
      (!₂[z 0, z 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [hc 0, hc 1]
  exact ((contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
    (contDiff_const.mul (hc 2))))).contDiffAt.div
    (h1.contDiffAt.sqrt h.ne') (Real.sqrt_pos.2 h).ne').smul h2.contDiffAt

/-- The width depends smoothly on the point of the annulus. -/
theorem contDiffAt_width_norm {x : EuclideanSpace ℝ (Fin 2)} (h : ‖x‖ ∈ Ioo (1 : ℝ) 3) :
    ContDiffAt ℝ ∞ (fun y => width ‖y‖) x :=
  (contDiffAt_width h).comp x (contDiffAt_norm ℝ (norm_pos_iff.1 (zero_lt_one.trans h.1)))

/-- The point of the sphere depends smoothly on the point of the thickened plane. -/
theorem contDiffAt_spacePoint {q : EuclideanSpace ℝ (Fin 2) × ℝ} (h0 : ‖q.1‖ ∈ Ioo (1 : ℝ) 3)
    (hq : width ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 9 / 4) : ContDiffAt ℝ ∞ spacePoint q := by
  have hn0 := norm_pos_iff.1 (zero_lt_one.trans h0.1)
  have hn : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) q :=
    (contDiffAt_norm ℝ hn0).comp q contDiffAt_fst
  have ha : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => width ‖p.1‖ / scale) q :=
    ((contDiffAt_width_norm h0).comp q contDiffAt_fst).div_const _
  have hb : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 / scale) q :=
    contDiffAt_snd.div_const _
  have hr : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      √(1 - (width ‖p.1‖ / scale) ^ 2 - (p.2 / scale) ^ 2) / ‖p.1‖) q := by
    refine (((contDiffAt_const.sub (ha.pow 2)).sub (hb.pow 2)).sqrt ?_).div hn
      (norm_ne_zero_iff.2 hn0)
    rw [div_pow, div_pow, scale_sq]
    linarith
  have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 j) q :=
    fun j => (contDiff_euclidean.1 contDiff_id j).contDiffAt.comp q contDiffAt_fst
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  exacts [hr.mul (hc 0), hr.mul (hc 1), ha, hb]

/-- The rounding function of the annulus. -/
def rounding (x : region) : ℝ := 9 / 4 - width ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2

/-- The rounding function is smooth. -/
theorem contMDiff_rounding : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ rounding := fun x =>
  (contDiffAt_const.sub ((contDiffAt_width_norm x.2).pow 2)).contMDiffAt.comp x
    contMDiff_subtype_val.contMDiffAt

/-- The parts of the annulus where the rounding function is bounded below are compact. -/
theorem isCompact_le_rounding (c : ℝ) : IsCompact {x | c ≤ rounding x} := by
  let R := 9 / 4 + |c|
  have hR : 1 ≤ R := by have := abs_nonneg c; simp only [R]; linarith
  have hK : IsCompact {y : EuclideanSpace ℝ (Fin 2) | radius (-R) ≤ ‖y‖ ∧ ‖y‖ ≤ radius R} :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (radius R)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun y hy => mem_closedBall_zero_iff.2 hy.2
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage' (f := (Subtype.val : region → _)) hK
    ?_).of_isClosed_subset (isClosed_le continuous_const contMDiff_rounding.continuous)
    fun x hx => ?_
  · rw [Subtype.range_coe]
    exact fun y hy => ⟨(radius_mem_Ioo _).1.trans_le hy.1, hy.2.trans_lt (radius_mem_Ioo _).2⟩
  · have hx : c ≤ 9 / 4 - width ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := hx
    have h : |width ‖(x : EuclideanSpace ℝ (Fin 2))‖| ≤ R := by
      refine abs_le_of_sq_le_sq ?_ (by linarith)
      have h1 : width ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ R := by
        simp only [R]
        linarith [neg_abs_le c]
      nlinarith
    show radius (-R) ≤ _ ∧ _ ≤ radius R
    rw [← radius_width x.2]
    exact ⟨radius_strictMono.monotone (abs_le.1 h).1, radius_strictMono.monotone (abs_le.1 h).2⟩

/-- The rounding function is critical on the middle circle only. -/
theorem mfderiv_rounding_ne_zero {x : region} (hx : rounding x ≤ 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) rounding x ≠ 0 := by
  intro h
  have hn : 0 < ‖(x : EuclideanSpace ℝ (Fin 2))‖ := zero_lt_one.trans x.2.1
  let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    (radius t / ‖(x : EuclideanSpace ℝ (Fin 2))‖) • (x : EuclideanSpace ℝ (Fin 2))
  have hγn : ∀ t, ‖γ' t‖ = radius t := fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos
      (div_pos (zero_lt_one.trans (radius_mem_Ioo t).1) hn), div_mul_cancel₀ _ hn.ne']
  let γ : ℝ → region := fun t => ⟨γ' t, by
    show 1 < ‖γ' t‖ ∧ ‖γ' t‖ < 3
    rw [hγn]
    exact radius_mem_Ioo t⟩
  have hγ' : ContDiff ℝ ∞ γ' := ((contDiff_const.add (contDiff_const.mul
    Real.contDiff_arctan)).div_const _).smul contDiff_const
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := fun t =>
    (ContMDiffAt.subtypeVal_comp_iff region γ t).1 hγ'.contMDiff.contMDiffAt
  set t := width ‖(x : EuclideanSpace ℝ (Fin 2))‖ with ht
  have hx' : γ t = x := Subtype.ext (by
    show (radius t / _) • _ = _
    rw [ht, radius_width x.2, div_self hn.ne', one_smul])
  have hρ : rounding ∘ γ = fun t => 9 / 4 - t ^ 2 := funext fun t => by
    show 9 / 4 - width ‖γ' t‖ ^ 2 = _
    rw [hγn, width_radius]
  have hc := mfderiv_comp t (contMDiff_rounding.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))
  rw [hρ, hx', h, mfderiv_eq_fderiv] at hc
  have h1 : fderiv ℝ (fun t : ℝ => 9 / 4 - t ^ 2) t 1 = 0 := DFunLike.congr_fun hc 1
  rw [fderiv_apply_one_eq_deriv] at h1
  have h2 : t = 0 := by simpa using h1
  have hx : 9 / 4 - t ^ 2 ≤ 0 := hx
  rw [h2] at hx
  norm_num at hx

variable {H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended}
  {N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty}
  {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier}
  {j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}

/-- The point of `ℝ⁴` under a point of the solid torus. -/
def coords (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier) (w : H.toBordismB.carrier) :
    EuclideanSpace ℝ (Fin 4) :=
  (CGP.UnitBall.s3Diffeo.symm (j₁ w)).1

/-- The second coordinate of a point of the solid torus. -/
theorem normSq_coords_le (hrange : range j₁ =
      {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2})
    (w : H.toBordismB.carrier) : normSq₂ (coords j₁ w) ≤ 1 / 2 :=
  hrange.subset (mem_range_self w)

/-- In the solid torus the first coordinate is the larger one. -/
theorem normSq_coords (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2) (w : H.toBordismB.carrier) :
    normSq₁ (coords j₁ w) + normSq₂ (coords j₁ w) = 1 ∧ 0 < normSq₁ (coords j₁ w) := by
  have h := normSq_add (CGP.UnitBall.s3Diffeo.symm (j₁ w))
  exact ⟨h, by have := hr w; unfold coords at this ⊢; linarith⟩

/-- The presentation of the solid torus. -/
def present (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2) (w : H.toBordismB.carrier) :
    Skein.RingGraph.region × ℝ :=
  (⟨planePoint (coords j₁ w), by
    show 1 < ‖planePoint (coords j₁ w)‖ ∧ ‖planePoint (coords j₁ w)‖ < 3
    rw [norm_planePoint (normSq_coords hr w).2]
    exact radius_mem_Ioo _⟩, scale * coords j₁ w 3)

/-- The presentation is smooth. -/
theorem contMDiff_present (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2) :
    ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (present hr) := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hc : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (coords j₁) :=
    contMDiff_coe_sphere.comp (CGP.UnitBall.s3Diffeo.symm.contMDiff.comp
      (BordismB.IsGluing.contMDiff_left hG.1))
  intro w
  refine ContMDiffAt.prodMk ?_ ?_
  · rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact (contDiffAt_planePoint (normSq_coords hr w).2).contMDiffAt.comp w (hc w)
  · exact (contDiff_const.mul (contDiff_euclidean.1 contDiff_id 3)).contMDiff.contMDiffAt.comp w
      (hc w)

/-- The point of the solid torus is the point of the sphere over its presentation. -/
theorem spacePoint_present (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2) (w : H.toBordismB.carrier) :
    spacePoint ((present hr w).1.1, (present hr w).2) = coords j₁ w :=
  spacePoint_planePoint (normSq_coords hr w).1 (normSq_coords hr w).2

/-- The presentation is injective. -/
theorem injective_present (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2) : Function.Injective (present hr) := fun w w' h => by
  have h' : coords j₁ w = coords j₁ w' := by
    rw [← spacePoint_present hr w, ← spacePoint_present hr w', h]
  exact hG.1.2.1.1 (CGP.UnitBall.s3Diffeo.symm.injective (Subtype.ext h'))

/-- The presented point lies in the rounded product. -/
theorem present_sq (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2) (w : H.toBordismB.carrier) :
    width ‖((present hr w).1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + (present hr w).2 ^ 2 =
      9 / 2 * normSq₂ (coords j₁ w) := by
  show width ‖planePoint (coords j₁ w)‖ ^ 2 + (scale * coords j₁ w 3) ^ 2 = _
  rw [norm_planePoint (normSq_coords hr w).2, width_radius, mul_pow, mul_pow, scale_sq, normSq₂]
  ring

/-- The coordinates in `ℝ⁴` are an immersion of the solid torus. -/
theorem injective_mfderiv_coords (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (w : H.toBordismB.carrier) :
    Function.Injective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (coords j₁) w) := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 → EuclideanSpace ℝ (Fin (3 + 1)) :=
    Subtype.val
  have hs := CGP.UnitBall.s3Diffeo.symm.isLocalDiffeomorph (j₁ w)
  have hd := (BordismB.IsGluing.contMDiff_left hG.1 w).mdifferentiableAt (by simp)
  have e1 := mfderiv_comp w (g := CGP.UnitBall.s3Diffeo.symm) (hs.mdifferentiableAt (by simp)) hd
  have e2 := mfderiv_comp w (g := ν) (f := CGP.UnitBall.s3Diffeo.symm ∘ j₁)
    (Manifold.mdifferentiableAt_coe_sphere (n := 3) _) ((hs.mdifferentiableAt (by simp)).comp w hd)
  rw [e1] at e2
  show Function.Injective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 + 1)))
    (ν ∘ CGP.UnitBall.s3Diffeo.symm ∘ j₁) w)
  rw [e2]
  exact (injective_mvfderiv_subtypeVal_sphere (E := EuclideanSpace ℝ (Fin (3 + 1))) (n := 3)
    (CGP.UnitBall.s3Diffeo.symm (j₁ w))).comp
      ((hs.mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (BordismB.IsGluing.injective_mfderiv_left hG.1 w))

/-- The presentation is an immersion. -/
theorem bijective_mfderiv_present (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2) (w : H.toBordismB.carrier) :
    Function.Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (present hr) w) := by
  let G : Skein.RingGraph.region × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => spacePoint (q.1.1, q.2)
  have hG' : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G
      (present hr w) := by
    have h0 : ‖((present hr w).1 : EuclideanSpace ℝ (Fin 2))‖ ∈ Ioo (1 : ℝ) 3 := (present hr w).1.2
    have h1 := present_sq hr w
    have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        fun q : Skein.RingGraph.region × ℝ => ((q.1 : EuclideanSpace ℝ (Fin 2)), q.2) :=
      (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space contMDiff_snd
    exact (((contDiffAt_spacePoint (q := ((present hr w).1.1, (present hr w).2)) h0
      (by simp only; rw [h1]; linarith [hr w])).contMDiffAt).comp (present hr w)
        (h2 _)).mdifferentiableAt (by simp)
  have e : G ∘ present hr = coords j₁ := funext (spacePoint_present hr)
  have h := mfderiv_comp w hG' ((contMDiff_present hG hr w).mdifferentiableAt (by simp))
  rw [e] at h
  have hi := injective_mfderiv_coords hG w
  rw [h] at hi
  have hi' : Function.Injective
      (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (present hr) w) := fun u v huv =>
    hi (congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G (present hr w)) huv)
  exact ⟨hi', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) by simp)).1 hi'⟩

/-- Every point of the rounded product is presented. -/
theorem exists_present_eq (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2)
    (hrange : range j₁ =
      {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2})
    {q : Skein.RingGraph.region × ℝ}
    (hq : width ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + q.2 ^ 2 ≤ 9 / 4) :
    ∃ w, present hr w = q := by
  obtain ⟨h1, h2, h3, h4⟩ := planePoint_spacePoint (q := (q.1.1, q.2)) q.1.2 hq
  set v := spacePoint (q.1.1, q.2)
  have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    unfold normSq₁ normSq₂ at h1
    linarith
  obtain ⟨w, hw⟩ : CGP.UnitBall.s3Diffeo ⟨v, hv⟩ ∈ range j₁ := by
    rw [hrange, mem_ofPred_eq, CGP.UnitBall.s3Diffeo.symm_apply_apply, h2]
    linarith
  have hc : coords j₁ w = v := by
    rw [coords, hw, CGP.UnitBall.s3Diffeo.symm_apply_apply]
  refine ⟨w, Prod.ext (Subtype.ext ?_) ?_⟩
  · show planePoint (coords j₁ w) = _
    rw [hc, h3]
  · show scale * coords j₁ w 3 = _
    rw [hc, h4]

/-- The piece of the 3-sphere is the standard handlebody of genus one. -/
theorem nonempty_homeomorph_handlebody (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (hrange : range j₁ =
      {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2}) :
    Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) := by
  obtain ⟨c, hc⟩ := exists_homeomorph_sphere_complexSphere
  obtain ⟨d, -⟩ := Manifold3.exists_homeomorph_cliffordSolidTorus'_handlebody_one
  let k := CGP.UnitBall.s3Diffeo.symm.toHomeomorph.trans c
  have hk : ∀ x, x ∈ range j₁ ↔ ‖(k x : ℂ × ℂ).2‖ ≤ ‖(k x : ℂ × ℂ).1‖ := fun x => by
    rw [hrange, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h := normSq_add (CGP.UnitBall.s3Diffeo.symm x)
    simp only [k, Homeomorph.trans_apply, hc, mem_ofPred_eq, normSq₂, normSq₁, Complex.sq_norm,
      Complex.normSq_mk, Diffeomorph.coe_toHomeomorph] at h ⊢
    constructor <;> intro h' <;> linarith
  exact ⟨((hG.1.1.1.isClosedEmbedding hG.1.2.1.1).isEmbedding.toHomeomorph.trans
    (k.subtype hk)).trans d⟩

/-- The points with second coordinate less than `1/√2` lie in the solid torus, off its boundary. -/
theorem notMem_boundary_of_lt
    (hbd : ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔
      normSq₂ (CGP.UnitBall.s3Diffeo.symm (j₁ w) : EuclideanSpace ℝ (Fin 4)) = 1 / 2)
    {w : H.toBordismB.carrier} (h : normSq₂ (coords j₁ w) < 1 / 2) :
    w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := fun hb => h.ne ((hbd w).1 hb)

/-- The open solid torus is presented over the annulus. -/
theorem exists_present_eq_of_lt (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2)
    (hrange : range j₁ =
      {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2})
    (hbd : ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔
      normSq₂ (CGP.UnitBall.s3Diffeo.symm (j₁ w) : EuclideanSpace ℝ (Fin 4)) = 1 / 2)
    {q : Skein.RingGraph.region × ℝ}
    (hq : width ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + q.2 ^ 2 < 9 / 4) :
    ∃ w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier, present hr w = q := by
  obtain ⟨w, hw⟩ := exists_present_eq hr hrange hq.le
  have e := present_sq hr w
  rw [hw] at e
  exact ⟨w, notMem_boundary_of_lt hbd (by linarith), hw⟩

/-- The presentation is a local diffeomorphism off the boundary. -/
theorem isLocalDiffeomorphAt_present (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2) {w : H.toBordismB.carrier}
    (hw : w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (present hr) w :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    ((𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint w |>.resolve_right hw)
    (.of_forall (contMDiff_present hG hr)) (bijective_mfderiv_present hG hr w)

/-- The annulus has an orientation for which an immersion of the connected solid torus in its
product with a line preserves the orientations. -/
theorem exists_preserves [ConnectedSpace H.toBordismB.carrier]
    {κ : H.toBordismB.carrier → Skein.RingGraph.region × ℝ}
    (h1 : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 κ)
    (h2 : ∀ w, Function.Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ w)) :
    ∃ o : Manifold.Orientation (𝓡 2) Skein.RingGraph.region,
      H.toBordismB.orientation.Preserves (Skein.thickenedOrientation o) κ := by
  let o₀ := (Manifold.Orientation.euclidean 2).restrictOpens Skein.RingGraph.region
  rcases Manifold.Orientation.eq_or_eq_neg H.toBordismB.orientation
      ((Skein.thickenedOrientation o₀).comap κ h1 h2) with h | h
  · exact ⟨o₀, (Manifold.Orientation.preserves_iff_eq_comap h1 h2).2 h⟩
  · refine ⟨-o₀, (Manifold.Orientation.preserves_iff_eq_comap h1 h2).2 ?_⟩
    rw [Skein.thickenedOrientation, Manifold.Orientation.neg_prod]
    exact h.trans (Manifold.Orientation.comap_neg ..).symm

/-- **The solid torus is a product with the loop at level zero.** -/
theorem exists_isPlanarHandlebody_present [ConnectedSpace H.toBordismB.carrier]
    (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (hr : ∀ w, normSq₂ (coords j₁ w) ≤ 1 / 2)
    (hrange : range j₁ =
      {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2})
    (hbd : ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔
      normSq₂ (CGP.UnitBall.s3Diffeo.symm (j₁ w) : EuclideanSpace ℝ (Fin 4)) = 1 / 2) :
    ∃ o : Manifold.Orientation (𝓡 2) Skein.RingGraph.region, ∀ point,
      IsPlanarHandlebody Skein.StripGraphExamples.ring o point
        (BandedPoints.empty flatTorusExtended) H (present hr) := by
  obtain ⟨o, ho⟩ := exists_preserves ((contMDiff_present hG hr).of_le (by norm_num))
    (bijective_mfderiv_present hG hr)
  exact ⟨o, fun point => {
    contMDiff := contMDiff_present hG hr
    injective := injective_present hG hr
    preserves := ho
    range_eq := by
      refine ⟨rounding, contMDiff_rounding, ?_, isCompact_le_rounding,
        fun x => mfderiv_rounding_ne_zero⟩
      ext q
      constructor
      · rintro ⟨w, rfl⟩
        show (present hr w).2 ^ 2 ≤ 9 / 4 - width _ ^ 2
        linarith [present_sq hr w, hr w]
      · intro h
        have h' : q.2 ^ 2 ≤ 9 / 4 - width ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := h
        exact exists_present_eq hr hrange (by linarith)
    inside := fun x hx => by
      have hx' : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2) := by
        have h : x ∈ Skein.StripGraphExamples.ring.support :=
          hx.imp (fun h => by
            simp only [mem_iUnion] at h ⊢
            obtain ⟨v, -, h⟩ := h
            exact ⟨v, h⟩) id
        rwa [Skein.StripGraphExamples.support_ring] at h
      rw [← image_radius] at hx'
      obtain ⟨t, ht, hx'⟩ := hx'
      obtain ⟨w, hw, e⟩ := exists_present_eq_of_lt hr hrange hbd (q := (x, 0)) (by
        simp only [← hx', width_radius]
        nlinarith [ht.1, ht.2])
      exact ⟨w, e, fun hb => absurd hb hw⟩
    ends := fun i => i.elim0
    points := fun h hh => by
      have h2 := Skein.StripGraphExamples.card_halfEdges_ring
      have h1 : (Skein.StripGraphExamples.ring.halfEdges
        (Skein.StripGraphExamples.ring.ends h.1 h.2)).card = 1 := (Finset.mem_filter.1 hh).2
      rw [Subsingleton.elim (Skein.StripGraphExamples.ring.ends h.1 h.2) 0] at h1
      omega
    level := ⟨1, one_pos, fun i => i.elim0⟩
    directed := fun i => i.elim0
    isEmpty := inferInstanceAs (IsEmpty ExtendedSurface.empty.surface.carrier)
    holes := ⟨1, Skein.RingGraph.nonempty_homeomorph_region⟩
    retract := Skein.StripGraphExamples.support_ring.symm ▸
      Skein.RingGraph.isDeformationRetract_ring }⟩

/-- There is such a solid torus.  Its presentation is a local diffeomorphism off the boundary, which
covers the open solid torus over the annulus. -/
theorem exists_isPlanarHandlebody_ring :
    ∃ (o : Manifold.Orientation (𝓡 2) Skein.RingGraph.region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → Skein.RingGraph.region × ℝ)
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty)
      (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
      (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier),
      (∀ point, IsPlanarHandlebody Skein.StripGraphExamples.ring o point
        (BandedPoints.empty flatTorusExtended) H κ) ∧
      Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) ∧
      H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧
      (∀ w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier,
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ w) ∧
      ∀ q : Skein.RingGraph.region × ℝ,
        width ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + q.2 ^ 2 < 9 / 4 →
          ∃ w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier, κ w = q := by
  obtain ⟨H, N, j₁, j₂, hG, hc, hrange, hbd⟩ := exists_torusGluing
  have hr := normSq_coords_le hrange
  obtain ⟨o, ho⟩ := exists_isPlanarHandlebody_present hG hr hrange hbd
  exact ⟨o, H, present hr, N, j₁, j₂, ho, nonempty_homeomorph_handlebody hG hrange, hG,
    fun _ hw => isLocalDiffeomorphAt_present hG hr hw,
    fun _ hq => exists_present_eq_of_lt hr hrange hbd hq⟩

end FurtherTheorems.GraphLikeBasis.SolidTorus
