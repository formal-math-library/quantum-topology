/-
A smooth map of space into the 3-sphere that takes the outside of the standard handlebody of genus
one into a solid torus.
-/
import Canon.Export.TQFT.StandardHandlebodies
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.WRT.CliffordSplitting

/-!
# The standard handlebody of genus one and the solid tori of the 3-sphere

For `e = ±1` the map `toSphere e` sends the point `p` of space to the point of the 3-sphere in the
direction of `(q, 4 (h - 1/2), 2 |q|² - 25/8)`, where `h` is the height of `p` and `q` its plane
coordinate from the centre of the hole, or the conjugate of that.  It is a diffeomorphism onto the
complement of an arc, with the inverse `toSpace e`.

## Main results

* `Export.StandardTorus.isLocalDiffeomorph_toSphere`: the map is a local diffeomorphism.
* `Export.StandardTorus.toSphere_mem_upper`: it takes the outside of the handlebody into the second
  solid torus.
* `Export.StandardTorus.normSq₂_toSphere_lt`: points of the second solid torus near its core come
  from the outside.
* `Export.StandardTorus.exists_preserves_toSphere`: for a suitable `e` it preserves orientation.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Export.StandardTorus

open WRT.Clifford (normSq₁ normSq₂ lower upper)

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The direction of the image of a point of space. -/
def ray (e : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 0 - 3, e * p 1, 4 * (p 2 - 1 / 2), 2 * ((p 0 - 3) ^ 2 + p 1 ^ 2) - 25 / 8]

variable {e : ℝ} (he : e ^ 2 = 1)

/-- The squared moduli of the complex coordinates of the direction. -/
theorem normSq₁_ray (he : e ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    normSq₁ (ray e p) = (p 0 - 3) ^ 2 + p 1 ^ 2 := by
  simp only [normSq₁, ray, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, he,
    one_mul]

/-- The direction is not zero. -/
theorem ray_ne_zero (he : e ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) : ray e p ≠ 0 := by
  intro h
  have h1 := normSq₁_ray he p
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  rw [h] at h1
  simp [normSq₁, ray] at h1 h3
  linarith

/-- The image of a point of space. -/
def toSphere (e : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if h : ray e p = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩ else
    ⟨‖ray e p‖⁻¹ • ray e p, by simp [norm_smul, h]⟩

/-- The image as a vector. -/
theorem coe_toSphere (he : e ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphere e p : EuclideanSpace ℝ (Fin 4)) = ‖ray e p‖⁻¹ • ray e p := by
  rw [toSphere, dif_neg (ray_ne_zero he p)]

/-- The root in the formula of the inverse. -/
def root (x : EuclideanSpace ℝ (Fin 4)) : ℝ := √(x 3 ^ 2 + 25 * (x 0 ^ 2 + x 1 ^ 2))

/-- The factor in the formula of the inverse. -/
def scale (x : EuclideanSpace ℝ (Fin 4)) : ℝ := 25 / (4 * (root x - x 3))

/-- The inverse. -/
def toSpace (e : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 + scale x * x 0, e * (scale x * x 1), 1 / 2 + scale x * x 2 / 4]

/-- The root of a positive multiple of a direction. -/
theorem root_smul_ray (he : e ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c) :
    root (c • ray e p) = c * (2 * ((p 0 - 3) ^ 2 + p 1 ^ 2) + 25 / 8) := by
  rw [root, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  simp only [ray, PiLp.smul_apply, smul_eq_mul]
  simp
  linear_combination (25 * c ^ 2 * p 1 ^ 2) * he

/-- The factor of a positive multiple of a direction. -/
theorem scale_smul_ray (he : e ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c) :
    root (c • ray e p) - (c • ray e p) 3 = c * (25 / 4) ∧ scale (c • ray e p) = c⁻¹ := by
  have h : root (c • ray e p) - (c • ray e p) 3 = c * (25 / 4) := by
    rw [root_smul_ray he p hc]
    simp [ray]
    ring
  refine ⟨h, ?_⟩
  rw [scale, h]
  field_simp

/-- The direction of a point determines it. -/
theorem toSpace_smul_ray (he : e ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c) :
    toSpace e (c • ray e p) = p := by
  have hc' := hc.ne'
  rw [toSpace, (scale_smul_ray he p hc).2]
  ext i
  fin_cases i <;> simp only [ray, PiLp.smul_apply, smul_eq_mul]
  · simp [hc']
  · simp [hc', ← mul_assoc, ← sq, he]
  · simp [hc']

/-- The map to the sphere has a left inverse. -/
theorem toSpace_toSphere (he : e ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    toSpace e (toSphere e p) = p := by
  rw [coe_toSphere he]
  exact toSpace_smul_ray he p (inv_pos.2 (norm_pos_iff.2 (ray_ne_zero he p)))

/-- The factor of a vector off the closed half plane that is left out is positive, and the vector
times it is the direction of the image under the inverse. -/
theorem ray_toSpace (he : e ^ 2 = 1) {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 < root x) :
    0 < scale x ∧ ray e (toSpace e x) = scale x • x := by
  have hr : 0 < root x - x 3 := sub_pos.2 hx
  have h1 : scale x * (root x - x 3) = 25 / 4 := by
    rw [scale]
    field_simp
  have h2 : root x ^ 2 = x 3 ^ 2 + 25 * (x 0 ^ 2 + x 1 ^ 2) := Real.sq_sqrt (by positivity)
  refine ⟨by unfold scale; positivity, ?_⟩
  ext i
  fin_cases i <;> simp [ray, toSpace]
  · rw [← mul_assoc, ← sq, he, one_mul]
  · ring
  · linear_combination (2 * scale x ^ 2 * x 1 ^ 2) * he - (2 * scale x ^ 2 / 25) * h2 +
      (2 * scale x * (root x + x 3) / 25 + 1 / 2) * h1

/-- The map to the sphere is onto the complement of an arc. -/
theorem toSphere_toSpace (he : e ^ 2 = 1) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin 4)) 3 < root x) : toSphere e (toSpace e x) = x := by
  obtain ⟨h0, h⟩ := ray_toSpace he hx
  refine Subtype.ext ?_
  rw [coe_toSphere he, h, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h0.le,
    inv_smul_smul₀ h0.ne']

/-! ### Smoothness -/

/-- The direction depends smoothly on the point. -/
theorem contDiff_ray (e : ℝ) : ContDiff ℝ ∞ (ray e) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hc 0).sub contDiff_const
  · exact contDiff_const.mul (hc 1)
  · exact contDiff_const.mul ((hc 2).sub contDiff_const)
  · exact (contDiff_const.mul ((((hc 0).sub contDiff_const).pow 2).add ((hc 1).pow 2))).sub
      contDiff_const

/-- The map to the sphere is smooth. -/
theorem contMDiff_toSphere (he : e ^ 2 = 1) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (toSphere e) := by
  refine ContMDiff.codRestrict_sphere (f := fun p => (toSphere e p : EuclideanSpace ℝ (Fin 4))) ?_
    fun p => (toSphere e p).2
  rw [show (fun p => (toSphere e p : EuclideanSpace ℝ (Fin 4))) =
    fun p => ‖ray e p‖⁻¹ • ray e p from funext fun p => coe_toSphere he p]
  exact (((contDiff_ray e).norm ℝ (ray_ne_zero he)).inv fun p =>
    norm_ne_zero_iff.2 (ray_ne_zero he p)).smul (contDiff_ray e) |>.contMDiff

/-- The inverse is smooth. -/
theorem contDiffAt_toSpace (e : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 < root x) :
    ContDiffAt ℝ ∞ (toSpace e) x := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => x i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have h0 : x 3 ^ 2 + 25 * (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := fun h => by
    have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 3), sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [root, h, Real.sqrt_zero, h3] at hx
    exact lt_irrefl _ hx
  have hr : ContDiffAt ℝ ∞ root x :=
    (((hc 3).pow 2).add (contDiffAt_const.mul (((hc 0).pow 2).add ((hc 1).pow 2)))).sqrt h0
  have hs : ContDiffAt ℝ ∞ scale x :=
    contDiffAt_const.div (contDiffAt_const.mul (hr.sub (hc 3)))
      (mul_ne_zero four_ne_zero (sub_pos.2 hx).ne')
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiffAt_const.add (hs.mul (hc 0))
  · exact contDiffAt_const.mul (hs.mul (hc 1))
  · exact contDiffAt_const.add ((hs.mul (hc 2)).div_const 4)

/-- The root is continuous. -/
theorem continuous_root : Continuous root := by
  have hc : ∀ i : Fin 4, Continuous fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact Real.continuous_sqrt.comp
    (((hc 3).pow 2).add (continuous_const.mul (((hc 0).pow 2).add ((hc 1).pow 2))))

/-- The image of a point of space is off the half plane that is left out. -/
theorem toSphere_lt_root (he : e ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphere e p : EuclideanSpace ℝ (Fin 4)) 3 < root (toSphere e p) := by
  have hc : 0 < ‖ray e p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (ray_ne_zero he p))
  rw [coe_toSphere he, ← sub_pos, (scale_smul_ray he p hc).1]
  positivity

/-- The map to the sphere as a diffeomorphism onto the complement of an arc. -/
def toSphereDiffeomorph (he : e ^ 2 = 1) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ where
  toFun := toSphere e
  invFun x := toSpace e x
  source := univ
  target := {x | (x : EuclideanSpace ℝ (Fin 4)) 3 < root x}
  map_source' p _ := toSphere_lt_root he p
  map_target' _ _ := mem_univ _
  left_inv' p _ := toSpace_toSphere he p
  right_inv' _ hx := toSphere_toSpace he hx
  open_source := isOpen_univ
  open_target := isOpen_lt
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp continuous_subtype_val)
    (continuous_root.comp continuous_subtype_val)
  contMDiffOn_toFun := (contMDiff_toSphere he).contMDiffOn
  contMDiffOn_invFun _ hx :=
    ((contDiffAt_toSpace e hx).contMDiffAt.comp _ (contMDiff_coe_sphere _)).contMDiffWithinAt

/-- The map to the sphere is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toSphere (he : e ^ 2 = 1) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (toSphere e) := fun p =>
  (toSphereDiffeomorph he).isLocalDiffeomorphAt _ _ _ (mem_univ p)

/-- The map to the sphere is injective. -/
theorem injective_toSphere (he : e ^ 2 = 1) : Function.Injective (toSphere e) := fun p p' h => by
  rw [← toSpace_toSphere he p, h, toSpace_toSphere he]

/-! ### Orientation -/

/-- The reflection of space in the plane `y = 0`. -/
def mirror : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ EuclideanSpace.single (1 : Fin 3) (1 : ℝ))ᗮ.reflection.toContinuousLinearEquiv

/-- The reflection changes the sign of the second coordinate. -/
theorem mirror_apply (p : EuclideanSpace ℝ (Fin 3)) : mirror p = !₂[p 0, -p 1, p 2] := by
  have h : mirror p = p - (2 * p 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    refine (Submodule.reflection_orthogonal_apply _ p).trans ?_
    rw [Submodule.reflection_singleton_apply, neg_sub]
    congr 1
    simp [EuclideanSpace.inner_single_left, two_smul, two_mul, add_smul]
  rw [h]
  ext i
  fin_cases i <;> simp
  ring

/-- The reflection reverses the orientation of space. -/
theorem preserves_neg_mirror :
    (Manifold.Orientation.euclidean 3).Preserves (-Manifold.Orientation.euclidean 3) mirror := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv mirror
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ mirror.toLinearEquiv (by simp)).2 (by
    refine (congrArg (· < (0 : ℝ)) (Submodule.det_reflection _)).mpr ?_
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp)]
    norm_num)] at h
  exact h

/-- For one of the two signs the map to the sphere preserves a given orientation. -/
theorem exists_preserves_toSphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ (Manifold.Orientation.euclidean 3).Preserves o (toSphere e) := by
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (Manifold.Orientation.euclidean 3) o
    (n := ∞) (by simp) isPreconnected_univ fun p _ =>
      isLocalDiffeomorph_toSphere (one_pow 2) p with h | h
  · exact ⟨1, one_pow 2, fun p => h p trivial⟩
  refine ⟨-1, by norm_num, fun p => ?_⟩
  have hc : toSphere (-1) = toSphere 1 ∘ mirror := by
    funext p
    refine Subtype.ext ?_
    have hr : ray (-1) p = ray 1 (mirror p) := by
      rw [mirror_apply]
      ext i
      fin_cases i <;> simp [ray]
    rw [Function.comp_apply, coe_toSphere (by norm_num), coe_toSphere (one_pow 2), hr]
  rw [hc]
  have h1 := h (mirror p) trivial
  rw [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg] at h1
  exact Manifold.Orientation.PreservesAt.comp h1 (preserves_neg_mirror p)
    ((contMDiff_toSphere (one_pow 2)).mdifferentiable (by simp) _)
    (mirror.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _)

/-! ### The handlebody -/

/-- The points of the standard handlebody of genus one. -/
theorem mem_handlebody_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ standardHandlebodies [1] ↔
      (0 < p 2 ∧ p 2 < 1) ∧ p 0 ^ 2 + p 1 ^ 2 < 25 ∧ 1 < (p 0 - 3) ^ 2 + p 1 ^ 2 := by
  have h5 : ‖spacePlaneCoord p‖ < 5 ↔ p 0 ^ 2 + p 1 ^ 2 < 25 := by
    rw [spacePlaneCoord, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : 1 < ‖spacePlaneCoord p - 3‖ ↔ 1 < (p 0 - 3) ^ 2 + p 1 ^ 2 := by
    rw [spacePlaneCoord, Complex.norm_eq_sqrt_sq_add_sq, Real.lt_sqrt zero_le_one, one_pow]
    simp
  rw [← h5, ← h1]
  constructor
  · rintro ⟨k, ⟨h2, h3⟩, h4, hj⟩
    obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
    have hj0 := hj ⟨0, Nat.one_pos⟩
    norm_num at h2 h3 h4 hj0
    exact ⟨⟨h2, h3⟩, h4, hj0⟩
  · rintro ⟨⟨h2, h3⟩, h4, h5⟩
    refine ⟨⟨0, Nat.one_pos⟩, ⟨?_, ?_⟩, ?_, fun j => ?_⟩
    · simpa using h2
    · simpa using h3
    · norm_num
      exact h4
    · rw [show (j : ℕ) = 0 from Nat.lt_one_iff.1 j.2]
      norm_num
      exact h5

/-- The squared moduli of the coordinates of the image of a point. -/
theorem normSq_toSphere (he : e ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ c : ℝ, 0 < c ∧
      normSq₁ (toSphere e p : EuclideanSpace ℝ (Fin 4)) = c * ((p 0 - 3) ^ 2 + p 1 ^ 2) ∧
      normSq₂ (toSphere e p : EuclideanSpace ℝ (Fin 4)) =
        c * ((4 * (p 2 - 1 / 2)) ^ 2 + (2 * ((p 0 - 3) ^ 2 + p 1 ^ 2) - 25 / 8) ^ 2) := by
  have hc : 0 < ‖ray e p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (ray_ne_zero he p))
  refine ⟨‖ray e p‖⁻¹ ^ 2, by positivity, ?_, ?_⟩
  · rw [coe_toSphere he, ← normSq₁_ray he p]
    simp only [normSq₁, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [coe_toSphere he]
    simp only [normSq₂, PiLp.smul_apply, smul_eq_mul, ray]
    simp
    ring

/-- A point outside the standard handlebody goes into the second solid torus. -/
theorem toSphere_mem_upper (he : e ^ 2 = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ standardHandlebodies [1]) : toSphere e p ∈ upper := by
  obtain ⟨c, hc, h1, h2⟩ := normSq_toSphere he p
  by_contra h
  replace h := not_lt.1 (show ¬ normSq₁ _ < normSq₂ _ from h)
  rw [h1, h2] at h
  replace h := le_of_mul_le_mul_left h hc
  refine hp ((mem_handlebody_iff p).2 ?_)
  set Q := (p 0 - 3) ^ 2 + p 1 ^ 2 with hQ
  have hQ1 : 1 < Q := by
    by_contra hQ1
    nlinarith [sq_nonneg (4 * (p 2 - 1 / 2))]
  have hQ2 : Q < 7 / 3 := by nlinarith [sq_nonneg (4 * (p 2 - 1 / 2))]
  have hz : (4 * (p 2 - 1 / 2)) ^ 2 < 7 / 3 := by
    nlinarith [sq_nonneg (2 * Q - 25 / 8)]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, hQ1⟩
  nlinarith [sq_nonneg (p 0 - 3 - 8 / 5), sq_nonneg (p 1)]

/-- A point of the standard handlebody does not go near the core of the second solid torus. -/
theorem normSq₂_toSphere_lt (he : e ^ 2 = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandlebodies [1]) :
    normSq₂ (toSphere e p : EuclideanSpace ℝ (Fin 4)) <
      260 * normSq₁ (toSphere e p : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨c, hc, h1, h2⟩ := normSq_toSphere he p
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := (mem_handlebody_iff p).1 hp
  rw [h1, h2, mul_left_comm]
  refine mul_lt_mul_of_pos_left ?_ hc
  set Q := (p 0 - 3) ^ 2 + p 1 ^ 2 with hQ
  have hQ2 : Q < 64 := by
    have : -5 < p 0 := by nlinarith [sq_nonneg (p 1)]
    nlinarith
  nlinarith

end Export.StandardTorus

end
