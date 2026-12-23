/-
Decomposing surfaces that meet toral boundary components.
-/
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Sutured.SolidTorus.Sutures
import Canon.Sutured.DecomposingSurface
import Canon.TopologicalFour.Immersion.ClosedDisc

/-!
# The solid torus with toral boundary

The boundary of a solid torus is one torus.  Taken as the toral part `T(γ)`, with no annuli and with
`R(γ)` empty, it makes the solid torus a sutured manifold, as for every compact oriented manifold
whose boundary consists of tori.  Two of its meridian discs are a decomposing surface exactly when
they are cooriented alike round the torus, as then their boundary circles are homologous.

## Main definitions

* `Checks.SuturedTori.toral`: the solid torus with toral boundary.
* `Checks.SuturedTori.meridianPair`: a decomposing surface of two of its meridian discs.
* `Checks.SuturedTori.emptySurface`: the empty decomposing surface.

## Main results

* `Checks.SuturedTori.isDecomposingTube_pairTube_iff`: the coorientations that two discs may have.
* `Checks.SuturedTori.isDecomposition_emptySurface`: the decomposition along the empty surface is
  the sutured manifold itself, with its tori.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Sutured SolidTorus
open TopologicalFour (ClosedDisc)

noncomputable section

namespace Checks.SuturedTori

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The point of four-space with the angles `q`. -/
def anglePoint (q : Circle × Circle) : Space :=
  (Real.sqrt 2)⁻¹ • !₂[(q.1 : ℂ).re, (q.1 : ℂ).im, (q.2 : ℂ).re, (q.2 : ℂ).im]

/-- Its first two coordinates lie on the circle of radius `1/√2`. -/
theorem radial_anglePoint (q : Circle × Circle) : radial (anglePoint q) = 1 / 2 := by
  simp [radial, anglePoint]
  linear_combination (Real.sqrt 2)⁻¹ ^ 2 * re_sq_add_im_sq q.1 + inv_sqrt_two_sq

/-- So do the other two. -/
theorem sq_add_sq_anglePoint (q : Circle × Circle) :
    anglePoint q 2 ^ 2 + anglePoint q 3 ^ 2 = 1 / 2 := by
  simp [anglePoint]
  linear_combination (Real.sqrt 2)⁻¹ ^ 2 * re_sq_add_im_sq q.2 + inv_sqrt_two_sq

/-- A point of four-space on both circles lies on the sphere. -/
theorem mem_sphere_of_sq {x : Space} (h : x 0 ^ 2 + x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2) = 1) :
    x ∈ Metric.sphere (0 : Space) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

/-- The coordinates of a point of the solid torus in four-space are continuous. -/
theorem continuous_coord (k : Fin 4) : Continuous fun x : SolidTorus => x.ambient k :=
  (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.comp continuous_ambient

/-- The point of the boundary torus with the angles `q`. -/
def torusPoint (q : Circle × Circle) : SolidTorus :=
  mk ⟨anglePoint q, mem_sphere_of_sq (by
    have h := radial_anglePoint q
    unfold radial at h
    linarith [sq_add_sq_anglePoint q])⟩ (by
    show 0 ≤ 1 / 2 - radial (anglePoint q)
    rw [radial_anglePoint, sub_self])

/-- In four-space the point of the boundary torus with the angles `q` is `anglePoint q`. -/
@[simp]
theorem ambient_torusPoint (q : Circle × Circle) : (torusPoint q).ambient = anglePoint q := rfl

/-- The boundary torus is an embedded product of two circles. -/
theorem isEmbedding_torusPoint : Topology.IsEmbedding torusPoint := by
  have h : Continuous fun q : Circle × Circle =>
      (!₂[(q.1 : ℂ).re, (q.1 : ℂ).im, (q.2 : ℂ).re, (q.2 : ℂ).im] : Space) := by
    have h1 : Continuous fun q : Circle × Circle => (q.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun q : Circle × Circle => (q.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    refine (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [Complex.continuous_re.comp h1, Complex.continuous_im.comp h1,
      Complex.continuous_re.comp h2, Complex.continuous_im.comp h2]
  have hc : Continuous torusPoint :=
    Continuous.subtype_mk (Continuous.subtype_mk (h.const_smul (Real.sqrt 2)⁻¹) _) _
  refine (hc.isClosedEmbedding fun q q' h => ?_).isEmbedding
  have h0 : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
  have h' : anglePoint q = anglePoint q' := congrArg SolidTorus.ambient h
  have hi := fun i => congrArg (fun x : Space => x i) (smul_right_injective _ h0 h')
  exact Prod.ext (Circle.ext (Complex.ext (hi 0) (hi 1))) (Circle.ext (Complex.ext (hi 2) (hi 3)))

/-- The points with angles are those of the boundary. -/
theorem range_torusPoint : range torusPoint = (𝓡∂ 3).boundary SolidTorus := by
  ext p
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨q, rfl⟩
    exact (mem_boundary_iff _).2 (radial_anglePoint q)
  have hr : p.ambient 0 ^ 2 + p.ambient 1 ^ 2 = 1 / 2 := (mem_boundary_iff p).1 hp
  have hr' : p.ambient 2 ^ 2 + p.ambient 3 ^ 2 = 1 / 2 := by linarith [sum_sq_ambient p]
  have key : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 / 2 → ∃ z : Circle,
      (z : ℂ).re = Real.sqrt 2 * a ∧ (z : ℂ).im = Real.sqrt 2 * b := fun a b h =>
    ⟨⟨⟨Real.sqrt 2 * a, Real.sqrt 2 * b⟩, by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_zero_iff_norm]
      rw [Complex.norm_eq_sqrt_sq_add_sq, mul_pow, mul_pow, ← mul_add, h,
        Real.sq_sqrt (by norm_num)]
      norm_num⟩, rfl, rfl⟩
  obtain ⟨z, h0, h1⟩ := key _ _ hr
  obtain ⟨w, h2, h3⟩ := key _ _ hr'
  refine ⟨(z, w), ambient_injective ?_⟩
  ext i
  fin_cases i <;> simp [anglePoint, h0, h1, h2, h3]

/-- The boundary is connected. -/
theorem isPreconnected_boundary : IsPreconnected ((𝓡∂ 3).boundary SolidTorus) :=
  range_torusPoint ▸ isPreconnected_range isEmbedding_torusPoint.continuous

/-- The solid torus as a sutured manifold whose whole boundary is toral. -/
def toral : SuturedManifold orientation where
  numAnnuli := 0
  collar i := i.elim0
  collar_isEmbedding i := i.elim0
  collar_subset i := i.elim0
  collar_disjoint i := i.elim0
  tori := (𝓡∂ 3).boundary SolidTorus
  rPlus := ∅
  rMinus := ∅
  isClosed_tori := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  isClosed_rPlus := isClosed_empty
  isClosed_rMinus := isClosed_empty
  disjoint_rPlus_rMinus := disjoint_empty _
  disjoint_tori := by simp
  disjoint_tori_collar i := i.elim0
  tori_torus x hx := by
    rw [isPreconnected_boundary.connectedComponentIn hx, ← range_torusPoint]
    exact ⟨isEmbedding_torusPoint.toHomeomorph.symm⟩
  boundary_eq := by simp
  mem_rPlus_iff i := i.elim0
  mem_rMinus_iff i := i.elim0
  positive i := i.elim0

/-! ### Meridian discs -/

/-- The distance from the first plane of the points over `z`. -/
def height (z : ℂ) : ℝ := Real.sqrt (1 - Complex.normSq z / 2)

/-- For `z` in the closed unit disc the distance `height z` is positive. -/
theorem height_pos {z : ℂ} (hz : Complex.normSq z ≤ 1) : 0 < height z :=
  Real.sqrt_pos.2 (by linarith)

/-- For `z` in the closed unit disc the square of `height z` is `1 - |z|² / 2`. -/
theorem sq_height {z : ℂ} (hz : Complex.normSq z ≤ 1) : height z ^ 2 = 1 - Complex.normSq z / 2 :=
  Real.sq_sqrt (by linarith)

/-- The point of four-space over `z` in the half-plane of slope `t` on the side `i`, where the slope
counts in the direction `j`. -/
def slopePoint (i j : Fin 2) (p : ℂ × ℝ) : Space :=
  !₂[(Real.sqrt 2)⁻¹ * p.1.re, (Real.sqrt 2)⁻¹ * p.1.im,
    side i * (height p.1 * (Real.sqrt (1 + p.2 ^ 2))⁻¹),
    side j * (height p.1 * (p.2 * (Real.sqrt (1 + p.2 ^ 2))⁻¹))]

/-- The squares of the first two coordinates of a point over `z` add up to `|z|² / 2`. -/
theorem radial_slopePoint (i j : Fin 2) (p : ℂ × ℝ) :
    radial (slopePoint i j p) = Complex.normSq p.1 / 2 := by
  simp [radial, slopePoint, Complex.normSq_apply]
  linear_combination (p.1.re ^ 2 + p.1.im ^ 2) * inv_sqrt_two_sq

/-- The squares of the last two coordinates of a point over `z` add up to `1 - |z|² / 2`. -/
theorem sq_add_sq_slopePoint (i j : Fin 2) {p : ℂ × ℝ} (hp : Complex.normSq p.1 ≤ 1) :
    slopePoint i j p 2 ^ 2 + slopePoint i j p 3 ^ 2 = 1 - Complex.normSq p.1 / 2 := by
  simp [slopePoint]
  linear_combination height p.1 ^ 2 * inv_sqrt_one_add_sq p.2 + sq_height hp +
    height p.1 ^ 2 * (Real.sqrt (1 + p.2 ^ 2))⁻¹ ^ 2 * side_mul_side i +
    height p.1 ^ 2 * (p.2 * (Real.sqrt (1 + p.2 ^ 2))⁻¹) ^ 2 * side_mul_side j

/-- The square of the absolute value of a point of the closed disc is at most one. -/
theorem normSq_val_le (x : ClosedDisc) : Complex.normSq x.val ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_one₀ (norm_nonneg _) x.norm_val_le

/-- The product neighbourhood of the meridian disc on the side `i`, cooriented by `j`. -/
def discTube (i j : Fin 2) (p : ClosedDisc × ℝ) : SolidTorus :=
  mk ⟨slopePoint i j (p.1.val, p.2), mem_sphere_of_sq (by
    have h := radial_slopePoint i j (p.1.val, p.2)
    unfold radial at h
    linarith [sq_add_sq_slopePoint i j (p := (p.1.val, p.2)) (normSq_val_le p.1)])⟩ (by
    show 0 ≤ 1 / 2 - radial (slopePoint i j (p.1.val, p.2))
    rw [radial_slopePoint]
    linarith [normSq_val_le p.1])

/-- In four-space the point `(x, t)` of the neighbourhood is the point over `x` with the slope `t`.
-/
@[simp]
theorem ambient_discTube (i j : Fin 2) (p : ClosedDisc × ℝ) :
    (discTube i j p).ambient = slopePoint i j (p.1.val, p.2) := rfl

/-- The point over `z` with the slope `t` depends smoothly on `z` and `t`, for `z` in the closed
disc. -/
theorem contDiffAt_slopePoint (i j : Fin 2) {p : ℂ × ℝ} (hp : Complex.normSq p.1 ≤ 1) :
    ContDiffAt ℝ ∞ (slopePoint i j) p := by
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hh : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => height q.1) p :=
    (contDiff_const.sub (((hre.mul hre).add (him.mul him)).div_const 2)).contDiffAt.sqrt (by
      rw [← Complex.normSq_apply]; linarith)
  have hr : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => (Real.sqrt (1 + q.2 ^ 2))⁻¹) p :=
    ((contDiffAt_const.add (contDiffAt_snd.pow 2)).sqrt (by positivity)).inv (by positivity)
  rw [contDiffAt_euclidean]
  intro k
  fin_cases k
  exacts [contDiffAt_const.mul hre.contDiffAt, contDiffAt_const.mul him.contDiffAt,
    contDiffAt_const.mul (hh.mul hr), contDiffAt_const.mul (hh.mul (contDiffAt_snd.mul hr))]

/-- The coordinates of a point of the disc with its place in the neighbourhood. -/
def discCoord (p : ClosedDisc × ℝ) : ℂ × ℝ := (p.1.val, p.2)

/-- The coordinates of a point of the disc and its place in the neighbourhood are smooth. -/
theorem contMDiff_discCoord :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ discCoord :=
  (ClosedDisc.contMDiff_val.comp contMDiff_fst).prodMk_space contMDiff_snd

/-- The product neighbourhood of a meridian disc is a smooth map. -/
theorem contMDiff_discTube (i j : Fin 2) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (discTube i j) :=
  contMDiff_mk (ContMDiff.codRestrict_sphere (fun p =>
    (contDiffAt_slopePoint i j (normSq_val_le p.1)).contMDiffAt.comp p (contMDiff_discCoord p)) _)

/-- The disc point and the slope of a point of four-space. -/
def slopeCoord (i j : Fin 2) (x : Space) : ℂ × ℝ :=
  (⟨Real.sqrt 2 * x 0, Real.sqrt 2 * x 1⟩, side i * side j * (x 3 / x 2))

/-- The disc point and the slope of the point over `z` with the slope `t` are `z` and `t`, for `z`
in the closed disc. -/
theorem slopeCoord_slopePoint (i j : Fin 2) {p : ℂ × ℝ} (hp : Complex.normSq p.1 ≤ 1) :
    slopeCoord i j (slopePoint i j p) = p := by
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  have hh := (height_pos hp).ne'
  have hr : (Real.sqrt (1 + p.2 ^ 2)) ≠ 0 := by positivity
  have hi := side_ne_zero i
  have hj := side_mul_side j
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp [slopeCoord, slopePoint, h0]
  · simp [slopeCoord, slopePoint, h0]
  · simp [slopeCoord, slopePoint]
    field_simp
    linear_combination p.2 * hj

/-- The neighbourhood of the disc is the half of the solid torus on the side `i`. -/
theorem range_discTube (i j : Fin 2) : range (discTube i j) = {x | 0 < side i * x.ambient 2} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have h := height_pos (normSq_val_le p.1)
    have e : side i * (discTube i j p).ambient 2 =
        height p.1.val * (Real.sqrt (1 + p.2 ^ 2))⁻¹ := by
      simp [slopePoint]
      linear_combination (height p.1.val * (Real.sqrt (1 + p.2 ^ 2))⁻¹) * side_mul_side i
    show 0 < side i * (discTube i j p).ambient 2
    rw [e]
    positivity
  · intro (hx : 0 < side i * x.ambient 2)
    have h1 : 0 ≤ 1 / 2 - radial x.ambient := x.2
    have h2 := sum_sq_ambient x
    have hn : Complex.normSq (slopeCoord i j x.ambient).1 = 2 * radial x.ambient := by
      simp [slopeCoord, Complex.normSq_apply, radial]
      linear_combination (x.ambient 0 ^ 2 + x.ambient 1 ^ 2) * Real.sq_sqrt (zero_le_two (α := ℝ))
    have hle : ‖(slopeCoord i j x.ambient).1‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hn]
      linarith
    refine ⟨(ClosedDisc.mk _ hle, (slopeCoord i j x.ambient).2), ambient_injective ?_⟩
    have h0 : x.ambient 2 ≠ 0 := fun h => by simp [h] at hx
    have hi := side_mul_side i
    have hj := side_mul_side j
    have hh : height (slopeCoord i j x.ambient).1 =
        Real.sqrt (x.ambient 2 ^ 2 + x.ambient 3 ^ 2) := by
      unfold height
      rw [hn]
      congr 1
      unfold radial
      linarith
    set r := Real.sqrt (x.ambient 2 ^ 2 + x.ambient 3 ^ 2) with hr
    have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hs : Real.sqrt (1 + (slopeCoord i j x.ambient).2 ^ 2) = r / (side i * x.ambient 2) := by
      rw [hr, ← Real.sqrt_sq hx.le, ← Real.sqrt_div (by positivity)]
      congr 1
      simp only [slopeCoord, mul_pow, div_pow, sq (side _), hi, hj]
      field_simp
    have hσ := side_ne_zero i
    rw [ambient_discTube]
    ext k
    fin_cases k
    · simp [slopePoint, slopeCoord]
    · simp [slopePoint, slopeCoord]
    · simp only [slopePoint, ClosedDisc.val_mk, hh, hs]
      simp
      field_simp
      linear_combination hi
    · simp only [slopePoint, ClosedDisc.val_mk, hh, hs]
      simp [slopeCoord]
      field_simp
      linear_combination x.ambient 3 * (side j ^ 2 * hi + hj)

/-- The product neighbourhood of a meridian disc is an open embedding. -/
theorem isOpenEmbedding_discTube (i j : Fin 2) : Topology.IsOpenEmbedding (discTube i j) := by
  refine ⟨?_, ?_⟩
  · let W : Set SolidTorus := {x | 0 < side i * x.ambient 2}
    let f : ClosedDisc × ℝ → W := fun p => ⟨discTube i j p,
      (range_discTube i j).subset (mem_range_self p)⟩
    have hf : Continuous f := (contMDiff_discTube i j).continuous.subtype_mk _
    have hg : Continuous fun x : W => slopeCoord i j x.1.ambient := by
      have h (k : Fin 4) : Continuous fun x : W => x.1.ambient k :=
        (continuous_coord k).comp continuous_subtype_val
      refine Continuous.prodMk ?_ (continuous_const.mul ((h 3).div (h 2) fun x e => ?_))
      · exact Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_const.mul (h 0)).prodMk (continuous_const.mul (h 1)))
      · have h2 : 0 < side i * x.1.ambient 2 := x.2
        rw [e, mul_zero] at h2
        exact h2.false
    have hgf : (fun x : W => slopeCoord i j x.1.ambient) ∘ f = discCoord :=
      funext fun p => slopeCoord_slopePoint i j (p := (p.1.val, p.2)) (normSq_val_le p.1)
    have hd : Topology.IsEmbedding discCoord :=
      (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding ClosedDisc.val).prodMap .id
    exact Topology.IsEmbedding.subtypeVal.comp (.of_comp hf hg (hgf ▸ hd))
  · rw [range_discTube]
    exact isOpen_lt continuous_const (continuous_const.mul (continuous_coord 2))

/-- The differential of the product neighbourhood of a meridian disc is bijective at every point. -/
theorem bijective_mfderiv_discTube (i j : Fin 2) (p : ClosedDisc × ℝ) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (discTube i j) p) := by
  have hp : slopePoint i j (p.1.val, p.2) 2 ≠ 0 := fun h => by
    have h1 := (range_discTube i j).subset (mem_range_self p)
    change 0 < side i * slopePoint i j (p.1.val, p.2) 2 at h1
    rw [h, mul_zero] at h1
    exact h1.false
  have hs : ContDiffAt ℝ ∞ (slopeCoord i j) (slopePoint i j (p.1.val, p.2)) := by
    have h (k : Fin 4) : ContDiff ℝ ∞ fun x : Space => x k :=
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff
    exact (Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.mul (h 0)).prodMk
      (contDiff_const.mul (h 1)))).contDiffAt.prodMk
        (contDiffAt_const.mul ((h 3).contDiffAt.div (h 2).contDiffAt hp))
  have hd : Function.Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) discCoord p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hD : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) discCoord p :=
      (contMDiff_discCoord p).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp p (ContinuousLinearMap.fst ℝ ℂ ℝ).mdifferentiableAt hD
    have h2 := mfderiv_comp p (ContinuousLinearMap.snd ℝ ℂ ℝ).mdifferentiableAt hD
    have h3 := mfderiv_comp p ((ClosedDisc.contMDiff_val p.1).mdifferentiableAt (by simp))
      (mdifferentiableAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)))
    have h4 := congrArg (fun L => L v) (h3.symm.trans h1)
    have h5 := congrArg (fun L => L v) ((mfderiv_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))).symm.trans h2)
    rw [mfderiv_fst] at h4
    have h6 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val p.1 v.1 = 0 :=
      h4.trans ((congrArg _ hv).trans
        (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) (ContinuousLinearMap.fst ℝ ℂ ℝ) (discCoord p)).map_zero)
    have h7 : v.2 = 0 := h5.trans ((congrArg _ hv).trans
      (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (ContinuousLinearMap.snd ℝ ℂ ℝ) (discCoord p)).map_zero)
    exact Prod.ext ((ClosedDisc.bijective_mfderiv_val p.1).1 (h6.trans (map_zero _).symm)) h7
  have hc : slopeCoord i j ∘ SolidTorus.ambient ∘ discTube i j = discCoord :=
    funext fun p => slopeCoord_slopePoint i j (p := (p.1.val, p.2)) (normSq_val_le p.1)
  have hT : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (discTube i j) p :=
    (contMDiff_discTube i j p).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) (slopeCoord i j ∘ SolidTorus.ambient)
      (discTube i j p) :=
    (hs.contMDiffAt.comp (discTube i j p) (contMDiff_ambient _)).mdifferentiableAt (by simp)
  have e := mfderiv_comp p hg hT
  rw [Function.comp_assoc, hc] at e
  rw [e] at hd
  have hi : Function.Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (discTube i j) p) :=
    Function.Injective.of_comp hd
  refine ⟨hi, ?_⟩
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (discTube i j) p).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)).1 hi

/-- The neighbourhood meets the boundary over the rim. -/
theorem discTube_mem_boundary_iff (i j : Fin 2) (p : ClosedDisc × ℝ) :
    discTube i j p ∈ (𝓡∂ 3).boundary SolidTorus ↔ p.1 ∈ (𝓡∂ 2).boundary ClosedDisc := by
  have h : p.1 ∈ (𝓡∂ 2).boundary ClosedDisc ↔ ‖p.1.val‖ = 1 := ClosedDisc.isBoundaryPoint_iff p.1
  rw [h, mem_boundary_iff, ambient_discTube, radial_slopePoint, Complex.normSq_eq_norm_sq,
    div_left_inj' two_ne_zero]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

/-! ### Meridians -/

/-- On a set where `f` has no zeros, a connected part with the positive values is a component. -/
theorem connectedComponentIn_eq_of_pos {X : Type*} [TopologicalSpace X] {F : Set X} {f : X → ℝ}
    (hf : Continuous f) (h0 : ∀ y ∈ F, f y ≠ 0) (hP : IsPreconnected (F ∩ {y | 0 < f y})) {y : X}
    (hy : y ∈ F) (hpos : 0 < f y) : connectedComponentIn F y = F ∩ {y | 0 < f y} := by
  refine subset_antisymm (fun z hz => ?_)
    (hP.subset_connectedComponentIn ⟨hy, hpos⟩ inter_subset_left)
  have hzF := connectedComponentIn_subset _ _ hz
  refine ⟨hzF, ?_⟩
  by_contra hle
  rw [mem_ofPred_eq, not_lt] at hle
  obtain ⟨r, hr, he⟩ := isPreconnected_connectedComponentIn.intermediate_value hz
    (mem_connectedComponentIn hy) hf.continuousOn ⟨hle, hpos.le⟩
  exact h0 r (connectedComponentIn_subset _ _ hr) he

/-- For every nonzero number one of the two signs makes it positive. -/
theorem exists_side_pos {a : ℝ} (h : a ≠ 0) : ∃ i, 0 < side i * a := by
  rcases h.lt_or_gt with h | h
  exacts [⟨1, by simpa [side] using h⟩, ⟨0, by simpa [side] using h⟩]

/-- At most one of the two signs makes a given number positive. -/
theorem eq_of_side_pos {i j : Fin 2} {a : ℝ} (hi : 0 < side i * a) (hj : 0 < side j * a) :
    i = j := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [side] at hi hj ⊢ <;> linarith

/-- The part of the boundary torus whose second angle lies in `s`. -/
def strip (s : Set Circle) : Set SolidTorus := torusPoint '' (univ ×ˢ s)

/-- The part of the boundary torus whose second angle lies in a preconnected set is preconnected. -/
theorem isPreconnected_strip {s : Set Circle} (hs : IsPreconnected s) :
    IsPreconnected (strip s) :=
  (isPreconnected_univ.prod hs).image _ isEmbedding_torusPoint.continuous.continuousOn

/-- A part of the boundary that contains a point exactly when its second angle lies in `s` is the
strip of `s`. -/
theorem eq_strip {s : Set Circle} {A : Set SolidTorus} (hA : A ⊆ (𝓡∂ 3).boundary SolidTorus)
    (h : ∀ z w, torusPoint (z, w) ∈ A ↔ w ∈ s) : A = strip s := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨z, w⟩, rfl⟩ := range_torusPoint.symm.subset (hA hx)
    exact ⟨(z, w), ⟨trivial, (h z w).1 hx⟩, rfl⟩
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact (h z w).2 hw

/-- The third coordinate of a boundary point is the real part of its second angle, divided by `√2`.
-/
theorem torusPoint_two (z w : Circle) :
    (torusPoint (z, w)).ambient 2 = (Real.sqrt 2)⁻¹ * (w : ℂ).re := by
  simp [anglePoint]

/-- The fourth coordinate of a boundary point is the imaginary part of its second angle, divided by
`√2`. -/
theorem torusPoint_three (z w : Circle) :
    (torusPoint (z, w)).ambient 3 = (Real.sqrt 2)⁻¹ * (w : ℂ).im := by
  simp [anglePoint]

/-- The two meridians of the boundary over the line `x₃ = 0`. -/
def meridians : Set SolidTorus := {x | x ∈ (𝓡∂ 3).boundary SolidTorus ∧ x.ambient 3 = 0}

/-- The meridian on the side `i`. -/
def meridian (i : Fin 2) : Set SolidTorus := meridians ∩ {x | 0 < side i * x.ambient 2}

/-- The part of the boundary between the meridians on the side `k`. -/
def between (k : Fin 2) : Set SolidTorus :=
  ((𝓡∂ 3).boundary SolidTorus \ meridians) ∩ {x | 0 < side k * x.ambient 3}

/-- The angle of the meridian on the side `i`. -/
def pole (i : Fin 2) : Circle := Circle.exp (meridianAngle i)

/-- As a complex number the angle of the meridian on the side `i` is the sign of this side. -/
theorem coe_pole (i : Fin 2) : (pole i : ℂ) = side i := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [pole, meridianAngle, side]

/-- A point of the circle is the angle of the meridian on the side `i` exactly when it is real and
has the sign of this side. -/
theorem eq_pole_iff {i : Fin 2} {w : Circle} :
    w = pole i ↔ (w : ℂ).im = 0 ∧ 0 < side i * (w : ℂ).re := by
  constructor
  · rintro rfl
    rw [coe_pole]
    simp [side_mul_side]
  · rintro ⟨h0, h⟩
    have h1 := re_sq_add_im_sq w
    rw [h0, zero_pow two_ne_zero, add_zero] at h1
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [coe_pole, Complex.ofReal_re]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [side] at h ⊢ <;> nlinarith
    · rw [coe_pole, Complex.ofReal_im, h0]

/-- The meridian on the side `i` consists of the boundary points whose second angle is that of this
side. -/
theorem meridian_eq_strip (i : Fin 2) : meridian i = strip {pole i} := by
  refine eq_strip (fun x hx => hx.1.1) fun z w => ?_
  have h2 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hb : torusPoint (z, w) ∈ (𝓡∂ 3).boundary SolidTorus :=
    range_torusPoint.subset (mem_range_self _)
  rw [mem_singleton_iff, eq_pole_iff]
  show (_ ∧ (torusPoint (z, w)).ambient 3 = 0) ∧ 0 < side i * (torusPoint (z, w)).ambient 2 ↔ _
  rw [torusPoint_two, torusPoint_three, mul_left_comm, mul_pos_iff_of_pos_left h2,
    mul_eq_zero_iff_left h2.ne', and_iff_right hb]

/-- Each of the two open half circles above and below the real line is preconnected. -/
theorem isPreconnected_halfCircle (k : Fin 2) :
    IsPreconnected {w : Circle | 0 < side k * (w : ℂ).im} := by
  have h : {w : Circle | 0 < side k * (w : ℂ).im} =
      (fun θ : ℝ => Circle.exp (side k * θ)) '' Ioo 0 Real.pi := by
    ext w
    constructor
    · intro (hw : 0 < side k * (w : ℂ).im)
      have hw' : 0 < side k * Complex.arg w ∧ side k * Complex.arg w < Real.pi := by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · simp only [side, if_pos, one_mul] at hw ⊢
          refine ⟨(Complex.arg_nonneg_iff.2 hw.le).lt_of_ne fun h => ?_,
            Complex.arg_lt_pi_iff.2 (Or.inr hw.ne')⟩
          exact hw.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
        · simp only [side, one_ne_zero, if_false, neg_one_mul, neg_pos] at hw ⊢
          exact ⟨Complex.arg_neg_iff.2 hw, by linarith [Complex.neg_pi_lt_arg w]⟩
      refine ⟨side k * Complex.arg w, hw', ?_⟩
      show Circle.exp (side k * (side k * Complex.arg w)) = w
      rw [← mul_assoc, side_mul_side, one_mul, Circle.exp_arg]
    · rintro ⟨θ, hθ, rfl⟩
      have hs := Real.sin_pos_of_mem_Ioo hθ
      show 0 < side k * (Circle.exp (side k * θ) : ℂ).im
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simpa [side] using hs
  rw [h]
  exact isPreconnected_Ioo.image _ (by fun_prop)

/-- Each of the two parts of the boundary between the meridians is preconnected. -/
theorem isPreconnected_between (k : Fin 2) : IsPreconnected (between k) := by
  rw [eq_strip (s := {w : Circle | 0 < side k * (w : ℂ).im}) (A := between k) (fun x hx => hx.1.1)
    fun z w => ?_]
  · exact isPreconnected_strip (isPreconnected_halfCircle k)
  have h2 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hb : torusPoint (z, w) ∈ (𝓡∂ 3).boundary SolidTorus :=
    range_torusPoint.subset (mem_range_self _)
  have h3 : 0 < side k * (torusPoint (z, w)).ambient 3 ↔ 0 < side k * (w : ℂ).im := by
    rw [torusPoint_three, mul_left_comm, mul_pos_iff_of_pos_left h2]
  refine ⟨fun h => h3.1 h.2, fun h => ⟨⟨hb, fun h' => ?_⟩, h3.2 h⟩⟩
  have := h3.2 h
  rw [h'.2, mul_zero] at this
  exact this.false

/-- The boundary torus without one of the two meridians is preconnected. -/
theorem isPreconnected_sdiff_meridian (i : Fin 2) :
    IsPreconnected ((𝓡∂ 3).boundary SolidTorus \ meridian i) := by
  rw [eq_strip (s := {pole i}ᶜ) sdiff_subset fun z w => ?_]
  · exact isPreconnected_strip (Circle.isPathConnected_compl_singleton _).isConnected.isPreconnected
  have hb : torusPoint (z, w) ∈ (𝓡∂ 3).boundary SolidTorus :=
    range_torusPoint.subset (mem_range_self _)
  rw [mem_sdiff, and_iff_right hb, meridian_eq_strip, mem_compl_iff, not_iff_not]
  refine ⟨?_, fun h => ⟨(z, w), ⟨trivial, h⟩, rfl⟩⟩
  rintro ⟨q, ⟨-, hq⟩, he⟩
  rwa [isEmbedding_torusPoint.injective he] at hq

/-- Each of the two meridians is homeomorphic to a circle. -/
theorem nonempty_meridian_homeomorph (i : Fin 2) : Nonempty (meridian i ≃ₜ Circle) := by
  have h : meridian i = range fun z => torusPoint (z, pole i) := by
    rw [meridian_eq_strip]
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, ⟨-, (rfl : w = pole i)⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, pole i), ⟨trivial, rfl⟩, rfl⟩
  rw [h]
  exact ⟨(isEmbedding_torusPoint.comp (isEmbedding_prodMkLeft (pole i))).toHomeomorph.symm⟩

/-- Each of the two meridians is preconnected. -/
theorem isPreconnected_meridian (i : Fin 2) : IsPreconnected (meridian i) :=
  meridian_eq_strip i ▸ isPreconnected_strip isPreconnected_singleton

/-- The last two coordinates do not both vanish. -/
theorem ne_zero_of_three_eq_zero {x : SolidTorus} (hx : x ∈ meridians) : x.ambient 2 ≠ 0 := by
  intro h
  have h2 := sum_sq_ambient x
  have h3 : x.ambient 0 ^ 2 + x.ambient 1 ^ 2 = 1 / 2 := (mem_boundary_iff x).1 hx.1
  rw [h3, hx.2, h] at h2
  norm_num at h2

/-- The connected component of a point of the two meridians is the meridian on its side. -/
theorem connectedComponentIn_meridians {y : SolidTorus} (hy : y ∈ meridians) {i : Fin 2}
    (hi : 0 < side i * y.ambient 2) : connectedComponentIn meridians y = meridian i := by
  exact connectedComponentIn_eq_of_pos (f := fun x : SolidTorus => side i * x.ambient 2)
    (continuous_const.mul (continuous_coord 2))
    (fun x hx h => ne_zero_of_three_eq_zero hx ((mul_eq_zero_iff_left (side_ne_zero i)).1 h))
    (isPreconnected_meridian i) hy hi

/-- Off the meridians the connected component of a boundary point is the part between them on its
side. -/
theorem connectedComponentIn_between {z : SolidTorus} (hz : z ∈ (𝓡∂ 3).boundary SolidTorus)
    {k : Fin 2} (hk : 0 < side k * z.ambient 3) :
    connectedComponentIn ((𝓡∂ 3).boundary SolidTorus \ meridians) z = between k := by
  refine connectedComponentIn_eq_of_pos (f := fun x : SolidTorus => side k * x.ambient 3)
    (continuous_const.mul (continuous_coord 3)) (fun x hx h => ?_) (isPreconnected_between k)
    ⟨hz, fun h => ?_⟩ hk
  · exact hx.2 ⟨hx.1, (mul_eq_zero_iff_left (side_ne_zero k)).1 h⟩
  · rw [h.2, mul_zero] at hk
    exact hk.false

/-! ### The neighbourhood of two discs -/

/-- The number of the disc that contains a point of the two discs. -/
def sheet (s : ClosedDisc ⊕ ClosedDisc) : Fin 2 := s.elim (fun _ => 0) fun _ => 1

/-- The neighbourhood of the two meridian discs `x₃ = 0`, cooriented by `c`. -/
def pairTube (c : Fin 2 → Fin 2) (p : (ClosedDisc ⊕ ClosedDisc) × ℝ) : SolidTorus :=
  discTube (sheet p.1) (c (sheet p.1)) (p.1.elim id id, p.2)

/-- A point of the neighbourhood of the two discs lies on the boundary exactly when it lies over the
rim of a disc. -/
theorem pairTube_mem_boundary_iff (c : Fin 2 → Fin 2) (p : (ClosedDisc ⊕ ClosedDisc) × ℝ) :
    pairTube c p ∈ (𝓡∂ 3).boundary SolidTorus ↔
      p.1 ∈ (𝓡∂ 2).boundary (ClosedDisc ⊕ ClosedDisc) := by
  rw [ModelWithCorners.boundary_disjointUnion, pairTube, discTube_mem_boundary_iff]
  obtain ⟨x | x, t⟩ := p <;> simp

/-- The fourth coordinate of a point of the neighbourhood is a positive multiple of its place, with
the sign of the coorientation of its disc. -/
theorem pairTube_three (c : Fin 2 → Fin 2) (p : (ClosedDisc ⊕ ClosedDisc) × ℝ) :
    ∃ r > 0, (pairTube c p).ambient 3 = side (c (sheet p.1)) * (r * p.2) := by
  have h := height_pos (normSq_val_le (p.1.elim id id))
  refine ⟨height (p.1.elim id id : ClosedDisc).val * (Real.sqrt (1 + p.2 ^ 2))⁻¹, by positivity, ?_⟩
  show side _ * (height _ * (p.2 * _)) = _
  ring

/-- The third coordinate of a point of the neighbourhood has the sign of the side of its disc. -/
theorem pairTube_two (c : Fin 2 → Fin 2) (p : (ClosedDisc ⊕ ClosedDisc) × ℝ) :
    0 < side (sheet p.1) * (pairTube c p).ambient 2 :=
  (range_discTube _ _).subset (mem_range_self _)

/-- The two discs meet the boundary exactly in the two meridians. -/
theorem pairTube_image_inter_boundary (c : Fin 2 → Fin 2) :
    pairTube c '' {p | p.2 = 0} ∩ (𝓡∂ 3).boundary SolidTorus = meridians := by
  ext x
  constructor
  · rintro ⟨⟨p, (hp : p.2 = 0), rfl⟩, hx⟩
    obtain ⟨r, -, hr⟩ := pairTube_three c p
    exact ⟨hx, by rw [hr, hp, mul_zero, mul_zero]⟩
  · rintro ⟨hx, h3⟩
    refine ⟨?_, hx⟩
    obtain ⟨i, hi⟩ := exists_side_pos (ne_zero_of_three_eq_zero ⟨hx, h3⟩)
    obtain ⟨⟨d, t⟩, rfl⟩ := (range_discTube i (c i)).symm.subset hi
    obtain ⟨s, rfl, rfl⟩ : ∃ s : ClosedDisc ⊕ ClosedDisc, sheet s = i ∧ s.elim id id = d := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      exacts [⟨Sum.inl d, rfl, rfl⟩, ⟨Sum.inr d, rfl, rfl⟩]
    obtain ⟨r, hr, he⟩ := pairTube_three c (s, t)
    refine ⟨(s, t), ?_, rfl⟩
    have := he.symm.trans h3
    simpa [side_ne_zero, hr.ne'] using this

/-- On the side `k`, the direction `σ` of the disc `i` points into the part between the meridians
according to the signs. -/
theorem pointsInto_iff (c : Fin 2 → Fin 2) (i k : Fin 2) (σ : ℤˣ) :
    PointsInto (pairTube c) (meridian i) (between k) σ ↔
      0 < side k * side (c i) * ((σ : ℤ) : ℝ) := by
  constructor
  · intro h
    obtain ⟨s, hs, hd⟩ : ∃ s : ClosedDisc ⊕ ClosedDisc,
        sheet s = i ∧ s ∈ (𝓡∂ 2).boundary (ClosedDisc ⊕ ClosedDisc) := by
      have h1 : ClosedDisc.mk 1 (by simp) ∈ (𝓡∂ 2).boundary ClosedDisc :=
        (ClosedDisc.isBoundaryPoint_iff _).2 (by simp)
      rw [ModelWithCorners.boundary_disjointUnion]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      exacts [⟨Sum.inl _, rfl, Or.inl (mem_image_of_mem _ h1)⟩,
        ⟨Sum.inr _, rfl, Or.inr (mem_image_of_mem _ h1)⟩]
    have hm : pairTube c (s, 0) ∈ meridian i :=
      ⟨(pairTube_image_inter_boundary c).subset
        ⟨⟨(s, 0), rfl, rfl⟩, (pairTube_mem_boundary_iff c (s, 0)).2 hd⟩, hs ▸ pairTube_two c (s, 0)⟩
    obtain ⟨ε, hε, h⟩ := h s hm
    have h1 := (h (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).2
    obtain ⟨r, hr, he⟩ := pairTube_three c (s, ((σ : ℤ) : ℝ) * (ε / 2))
    rw [mem_ofPred_eq, he, hs] at h1
    have h2 : 0 < r * (ε / 2) := by positivity
    refine (mul_pos_iff_of_pos_right h2).1 (h1.trans_eq ?_)
    ring
  · intro h s hs
    have hi : sheet s = i := eq_of_side_pos (pairTube_two c (s, 0)) hs.2
    refine ⟨1, one_pos, fun t ht => ?_⟩
    have hb : pairTube c (s, ((σ : ℤ) : ℝ) * t) ∈ (𝓡∂ 3).boundary SolidTorus :=
      (pairTube_mem_boundary_iff c _).2 ((pairTube_mem_boundary_iff c (s, 0)).1 hs.1.1)
    obtain ⟨r, hr, he⟩ := pairTube_three c (s, ((σ : ℤ) : ℝ) * t)
    have h2 : 0 < side k * (pairTube c (s, ((σ : ℤ) : ℝ) * t)).ambient 3 := by
      rw [he, hi]
      have := mul_pos h (mul_pos hr ht.1)
      refine this.trans_eq ?_
      ring
    refine ⟨⟨hb, fun h' => ?_⟩, h2⟩
    rw [h'.2, mul_zero] at h2
    exact h2.false

/-- Two meridian discs have an allowed trace exactly when they are cooriented alike round the solid
torus, so differently with respect to `x₃`. -/
theorem hasParallelToralTrace_pairTube_iff (c : Fin 2 → Fin 2) :
    HasParallelToralTrace ((𝓡∂ 3).boundary SolidTorus) (pairTube c) ↔ c 0 ≠ c 1 := by
  have hT {y : SolidTorus} (hy : y ∈ (𝓡∂ 3).boundary SolidTorus) :
      connectedComponentIn ((𝓡∂ 3).boundary SolidTorus) y = (𝓡∂ 3).boundary SolidTorus :=
    isPreconnected_boundary.connectedComponentIn hy
  have hu {i j : Fin 2} (h : i ≠ j) : meridian i ∪ meridian j = meridians := by
    ext x
    refine ⟨fun hx => hx.elim (·.1) (·.1), fun hx => ?_⟩
    obtain ⟨k, hk⟩ := exists_side_pos (ne_zero_of_three_eq_zero hx)
    rcases (show k = i ∨ k = j by omega) with rfl | rfl
    exacts [Or.inl ⟨hx, hk⟩, Or.inr ⟨hx, hk⟩]
  rw [HasParallelToralTrace, pairTube_image_inter_boundary]
  constructor
  · intro h he
    have hy (i : Fin 2) : torusPoint (1, pole i) ∈ meridian i :=
      meridian_eq_strip i ▸ ⟨(1, pole i), ⟨trivial, rfl⟩, rfl⟩
    have h3 : 0 < side 0 * (torusPoint (1, Circle.exp (Real.pi / 2))).ambient 3 := by
      rw [torusPoint_three, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
      simp [side]
    have hz : torusPoint (1, Circle.exp (Real.pi / 2)) ∈ (𝓡∂ 3).boundary SolidTorus :=
      range_torusPoint.subset (mem_range_self _)
    have h1 := (h _ (hy 0).1).2.2 _ (hy 1).1
    rw [hT (hy 0).1.1, hT (hy 1).1.1, connectedComponentIn_meridians (hy 0).1 (hy 0).2,
      connectedComponentIn_meridians (hy 1).1 (hy 1).2, hu zero_ne_one] at h1
    have h2 := h1 rfl (fun e => zero_ne_one (eq_of_side_pos (hy 0).2 (e ▸ hy 0).2)) _
      ⟨hz, fun h => by rw [h.2, mul_zero] at h3; exact h3.false⟩
    rw [connectedComponentIn_between hz h3] at h2
    simp only [AreCoorientedInParallel, pointsInto_iff, he] at h2
    rcases h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> simp at h4 h5 <;> linarith
  · intro hc y hy
    obtain ⟨i, hi⟩ := exists_side_pos (ne_zero_of_three_eq_zero hy)
    rw [connectedComponentIn_meridians hy hi, hT hy.1]
    refine ⟨nonempty_meridian_homeomorph i, isPreconnected_sdiff_meridian i,
      fun y' hy' _ hne z hz => ?_⟩
    obtain ⟨j, hj⟩ := exists_side_pos (ne_zero_of_three_eq_zero hy')
    rw [connectedComponentIn_meridians hy' hj] at hne hz ⊢
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    rw [hu hij] at hz ⊢
    obtain ⟨k, hk⟩ := exists_side_pos fun h => hz.2 ⟨hz.1, h⟩
    rw [connectedComponentIn_between hz.1 hk]
    have hcij : c i ≠ c j := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      exacts [absurd rfl hij, hc, hc.symm, absurd rfl hij]
    simp only [AreCoorientedInParallel, pointsInto_iff]
    generalize c i = a, c j = b at hcij
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
      rcases (show a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [side]

/-- The product neighbourhood of the two discs is an open embedding. -/
theorem isOpenEmbedding_pairTube (c : Fin 2 → Fin 2) : Topology.IsOpenEmbedding (pairTube c) := by
  have h0 := isOpenEmbedding_discTube 0 (c 0)
  have h1 := isOpenEmbedding_discTube 1 (c 1)
  have h : pairTube c = Sum.elim (discTube 0 (c 0)) (discTube 1 (c 1)) ∘
      Homeomorph.sumProdDistrib := by
    funext ⟨x, t⟩
    rcases x with x | x <;> rfl
  rw [h]
  refine (h0.sumElim h1 (h0.injective.sumElim h1.injective fun p q e => ?_)).comp
    Homeomorph.sumProdDistrib.isOpenEmbedding
  have h2 := (range_discTube 0 (c 0)).subset (mem_range_self p)
  have h3 := (range_discTube 1 (c 1)).subset (mem_range_self q)
  rw [e] at h2
  exact zero_ne_one (eq_of_side_pos h2 h3)

/-- The product neighbourhood of the two discs is a smooth map. -/
theorem contMDiff_pairTube (c : Fin 2 → Fin 2) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (pairTube c) := by
  have h : pairTube c = Sum.elim (discTube 0 (c 0) ∘ Prod.swap) (discTube 1 (c 1) ∘ Prod.swap) ∘
      Equiv.prodSumDistrib ℝ ClosedDisc ClosedDisc ∘ Prod.swap := by
    funext ⟨x, t⟩
    rcases x with x | x <;> rfl
  rw [h]
  exact (ContMDiff.sumElim
    ((contMDiff_discTube 0 (c 0)).comp (contMDiff_snd.prodMk contMDiff_fst))
    ((contMDiff_discTube 1 (c 1)).comp (contMDiff_snd.prodMk contMDiff_fst))).comp
      ((Diffeomorph.contMDiff_prodSumDistrib (𝓡∂ 2) 𝓘(ℝ, ℝ) ClosedDisc ClosedDisc ℝ ∞).comp
        (contMDiff_snd.prodMk contMDiff_fst))

/-- The differential of the product neighbourhood of the two discs is bijective at every point. -/
theorem bijective_mfderiv_pairTube (c : Fin 2 → Fin 2) (p : (ClosedDisc ⊕ ClosedDisc) × ℝ) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (pairTube c) p) := by
  have key (ι : ClosedDisc → ClosedDisc ⊕ ClosedDisc) (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ι)
      (i : Fin 2) (h : ∀ q : ClosedDisc × ℝ, pairTube c (ι q.1, q.2) = discTube i (c i) q)
      (q : ClosedDisc × ℝ) :
      Function.Surjective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (pairTube c) (ι q.1, q.2)) := by
    have e := mfderiv_comp q ((contMDiff_pairTube c (ι q.1, q.2)).mdifferentiableAt (by simp))
      ((((hι.comp contMDiff_fst).prodMk contMDiff_snd) q).mdifferentiableAt (by simp) :
        MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (fun x : ClosedDisc × ℝ => (ι x.1, x.2)) q)
    have h1 := (bijective_mfderiv_discTube i (c i) q).2
    rw [← show pairTube c ∘ (fun x : ClosedDisc × ℝ => (ι x.1, x.2)) = _ from funext h] at h1
    exact Function.Surjective.of_comp (e ▸ h1 :)
  have hs : Function.Surjective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (pairTube c) p) := by
    obtain ⟨x | x, t⟩ := p
    exacts [key Sum.inl ContMDiff.inl 0 (fun _ => rfl) (x, t),
      key Sum.inr ContMDiff.inr 1 (fun _ => rfl) (x, t)]
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (pairTube c) p).toLinearMap
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)).2 hs, hs⟩

/-- Two meridian discs are a decomposing surface of the solid torus with toral boundary exactly when
they are cooriented alike round the torus. -/
theorem isDecomposingTube_pairTube_iff (c : Fin 2 → Fin 2) :
    IsDecomposingTube toral (pairTube c) ↔ c 0 ≠ c 1 := by
  rw [← hasParallelToralTrace_pairTube_iff]
  refine ⟨fun h => h.2.2.2.2.1, fun h => ⟨contMDiff_pairTube c, isOpenEmbedding_pairTube c,
    bijective_mfderiv_pairTube c, pairTube_mem_boundary_iff c, h, fun x _ t _ => ?_,
    fun i => i.elim0⟩⟩
  have ha (y : SolidTorus) : y ∉ toral.annuli := fun hy => by
    obtain ⟨i, -⟩ := mem_iUnion.1 hy
    exact i.elim0
  exact ⟨iff_of_false (notMem_empty _) (notMem_empty _),
    iff_of_false (notMem_empty _) (notMem_empty _), iff_of_false (ha _) (ha _)⟩

/-- The two meridian discs `x₃ = 0`, cooriented alike round the solid torus. -/
def meridianPair : DecomposingSurface toral where
  Surface := ClosedDisc ⊕ ClosedDisc
  tube := pairTube id
  isDecomposingTube := (isDecomposingTube_pairTube_iff id).2 zero_ne_one

/-- Its boundary is the two meridians of the boundary torus. -/
theorem carrier_meridianPair_inter_tori : meridianPair.carrier ∩ toral.tori = meridians :=
  pairTube_image_inter_boundary id

/-! ### The empty surface -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The empty surface is a decomposing surface of every sutured manifold. -/
def emptySurface (γ : SuturedManifold o) : DecomposingSurface γ where
  Surface := Empty
  chartedSpace := ChartedSpace.empty _ Empty
  isManifold := @IsManifold.empty _ _ _ _ _ _ _ (𝓡∂ 2) ∞ Empty _ (ChartedSpace.empty _ Empty) _
  tube p := p.1.elim
  isDecomposingTube := by
    have h (q : Empty × ℝ → Prop) (p) : q p := p.1.elim
    refine ⟨h _, ⟨.of_subsingleton _, by simp [range_eq_empty]⟩, h _, h _, ?_, fun x => x.elim, ?_⟩
    · rintro y ⟨⟨p, -, -⟩, -⟩
      exact p.1.elim
    · rintro i y ⟨⟨p, -, -⟩, -⟩
      exact p.1.elim

/-- The points of a collar beyond the edge of the annulus lie in no annulus and no torus. -/
theorem collar_notMem (γ : SuturedManifold o) (i : Fin γ.numAnnuli) {p : Circle × ℝ}
    (hp : p.2 ∉ Icc (-1 : ℝ) 1) : γ.collar i p ∉ γ.annuli ∪ γ.tori := by
  rintro (h | h)
  · obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (γ.collar_disjoint hij) (mem_range_self q) (he ▸ mem_range_self p)
    exact hp ((γ.collar_isEmbedding j).injective he ▸ hq)
  · exact disjoint_left.1 (γ.disjoint_tori_collar i) h (mem_range_self p)

/-- The parts of `R₊` and `R₋` off the annuli and tori are dense in them. -/
theorem closure_sdiff_annuli (γ : SuturedManifold o) {R : Set M} {σ : ℝ} (hσ : σ * σ = 1)
    (hR : IsClosed R) (hsub : R ⊆ γ.surfaceR) (h : ∀ i p, γ.collar i p ∈ R ↔ 1 ≤ σ * p.2) :
    closure (R \ (γ.annuli ∪ γ.tori)) = R := by
  refine subset_antisymm (closure_minimal sdiff_subset hR) fun x hx => ?_
  by_cases hA : x ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hA
    have ht1 : 1 ≤ σ * t := (h i _).1 hx
    have hc : Continuous fun s : ℝ => γ.collar i (z, σ * s) :=
      (γ.collar_isEmbedding i).continuous.comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))
    have hm : MapsTo (fun s : ℝ => γ.collar i (z, σ * s)) (Ioi 1)
        (R \ (γ.annuli ∪ γ.tori)) := fun s (hs : 1 < s) => by
      refine ⟨(h i _).2 (by rw [← mul_assoc, hσ, one_mul]; exact hs.le),
        collar_notMem γ i fun hs' => ?_⟩
      have h1 : 0 ≤ (1 - σ * s) * (1 + σ * s) :=
        mul_nonneg (sub_nonneg.2 hs'.2) (neg_le_iff_add_nonneg'.1 hs'.1)
      have h2 : (1 - σ * s) * (1 + σ * s) = 1 - s ^ 2 := by linear_combination (-(s ^ 2)) * hσ
      have h3 : 1 < s := hs
      nlinarith
    have h1 : γ.collar i (z, σ * (σ * t)) ∈ closure (R \ (γ.annuli ∪ γ.tori)) :=
      hm.closure hc (closure_Ioi (1 : ℝ) ▸ ht1 : σ * t ∈ closure (Ioi (1 : ℝ)))
    rwa [← mul_assoc, hσ, one_mul] at h1
  · exact subset_closure ⟨hx, fun h => h.elim hA fun h =>
      disjoint_left.1 γ.disjoint_tori h (hsub hx)⟩

/-- The decomposition along the empty surface is the sutured manifold itself, with its tori. -/
theorem isDecomposition_emptySurface (γ : SuturedManifold o) :
    (emptySurface γ).IsDecomposition γ := by
  have ht (s : Set ((emptySurface γ).Surface × ℝ)) : (emptySurface γ).tube '' s = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨p, -, -⟩
    exact p.1.elim
  have hcut : (emptySurface γ).cut = univ := (congrArg _ (ht _)).trans compl_empty
  have hside (σ : ℤˣ) : (emptySurface γ).side σ = ∅ := ht _
  have hE : IsEmpty (↥(((emptySurface γ).side 1 ∩ γ.rMinus) ∪
      ((emptySurface γ).side (-1) ∩ γ.rPlus)) × Icc (-1 : ℝ) 1) :=
    ⟨fun z => by simpa [hside] using z.1.2⟩
  refine ⟨id, .id, by rw [range_id, hcut], contMDiffOn_id, fun p _ v hv => ?_, isEmptyElim,
    .of_subsingleton _, fun z => ?_, isEmptyElim, ?_, ?_, ?_, ?_⟩
  · simpa [mfderiv_id] using hv
  · exact isEmptyElim (z, (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1))
  · simp [range_eq_empty]
  · simp [hcut, range_eq_empty]
  · rw [range_eq_empty, hcut, hside, inter_univ, inter_univ, union_empty, union_empty, image_id]
    exact (closure_sdiff_annuli γ (one_mul 1) γ.isClosed_rPlus subset_union_left fun i p => by
      rw [γ.mem_rPlus_iff, one_mul]).symm
  · rw [range_eq_empty, hcut, hside, inter_univ, inter_univ, union_empty, union_empty, image_id]
    exact (closure_sdiff_annuli γ (σ := -1) (by norm_num) γ.isClosed_rMinus subset_union_right
      fun i p => by rw [γ.mem_rMinus_iff, neg_one_mul, le_neg]).symm

end

end Checks.SuturedTori
