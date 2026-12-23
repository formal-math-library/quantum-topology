/-
The isometries of the hyperbolic plane as isometries of hyperbolic space.
-/
import Canon.Geometry.Hyperbolic.Kleinian.ConvexCore
import Canon.Lemmas.ComplementaryLemmas.Pinching.Polygons

/-!
# Isometries of the plane acting on space

A line in the cone of hyperbolic space is given by a point of the hyperbolic plane and a level, so
that the points of level zero form a plane. A group of isometries of the plane acts on the cone and
keeps the levels.

## Main definitions and results

* `Pinching.spaceVec`: the vector with a given point of the plane and a given level.
* `Pinching.shadow`, `Pinching.level`, `Pinching.scale`: the point, the level and the factor of a
  vector.
* `Pinching.spaceGroup`: the group of matrices that acts on the cone.
-/

open Set Topology UpperHalfPlane Matrix Hyperboloid
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The vector with the level `t` over the point `z` of the plane. -/
def spaceVec (z : ℍ) (t : ℝ) : Fin (3 + 1) → ℝ :=
  ![(z.re ^ 2 + z.im ^ 2 + 4) / (4 * z.im), (z.re ^ 2 + z.im ^ 2 - 4) / (4 * z.im), z.re / z.im, t]

/-- The Minkowski form in coordinates. -/
theorem minkowskiForm_eq (v w : Fin (3 + 1) → ℝ) :
    minkowskiForm v w = -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2 + v 3 * w 3) := by
  rw [minkowskiForm, Fin.sum_univ_three]
  rfl

/-- **The Minkowski form** of two vectors, by the distance of the points and the levels. -/
theorem minkowskiForm_spaceVec (z w : ℍ) (t s : ℝ) :
    minkowskiForm (spaceVec z t) (spaceVec w s) = t * s - Real.cosh (dist z w) := by
  have hz := z.im_pos.ne'
  have hw := w.im_pos.ne'
  rw [minkowskiForm_eq, Geodesic.cosh_dist_eq]
  simp only [spaceVec, cons_val]
  field_simp
  ring

/-- The first coordinate is positive. -/
theorem spaceVec_zero_pos (z : ℍ) (t : ℝ) : 0 < spaceVec z t 0 := by
  have := z.im_pos
  simp only [spaceVec, cons_val]
  positivity

/-- The vectors that are of the form `c • spaceVec z t`. -/
def tube : Set (Fin (3 + 1) → ℝ) := {v | v 1 ^ 2 + v 2 ^ 2 < v 0 ^ 2}

/-- The factor of a vector. -/
def scale (v : Fin (3 + 1) → ℝ) : ℝ := |v 0| / v 0 * √(v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2)

/-- The level of a vector. -/
def level (v : Fin (3 + 1) → ℝ) : ℝ := v 3 / scale v

/-- The first two coordinates differ, in the direction of the factor. -/
theorem scale_div_pos {v : Fin (3 + 1) → ℝ} (hv : v ∈ tube) : 0 < 2 * scale v / (v 0 - v 1) := by
  have h : v 1 ^ 2 + v 2 ^ 2 < v 0 ^ 2 := hv
  have h1 : 0 < √(v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h2 : |v 1| < |v 0| := sq_lt_sq.1 (by nlinarith [sq_nonneg (v 2)])
  rcases lt_trichotomy (v 0) 0 with h3 | h3 | h3
  · rw [abs_of_neg h3, abs_lt] at h2
    rw [scale, abs_of_neg h3, neg_div_self h3.ne]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [h3, abs_zero] at h2
    exact absurd (abs_nonneg (v 1)) (not_le.2 h2)
  · rw [abs_of_pos h3, abs_lt] at h2
    rw [scale, abs_of_pos h3, div_self h3.ne']
    exact div_pos (by linarith) (by linarith)

/-- The point of the plane under a vector. -/
def shadow (v : tube) : ℍ :=
  planePoint (2 * v.1 2 / (v.1 0 - v.1 1)) (2 * scale v / (v.1 0 - v.1 1)) (scale_div_pos v.2)

/-- The factor is not zero. -/
theorem scale_ne_zero {v : Fin (3 + 1) → ℝ} (hv : v ∈ tube) : scale v ≠ 0 := fun h => by
  have := scale_div_pos hv
  rw [h, mul_zero, zero_div] at this
  exact lt_irrefl _ this

/-- **A vector of the tube** is given by its factor, its point and its level. -/
theorem scale_smul_spaceVec (v : tube) : scale v.1 • spaceVec (shadow v) (level v.1) = v.1 := by
  obtain ⟨v, hv⟩ := v
  have h : v 1 ^ 2 + v 2 ^ 2 < v 0 ^ 2 := hv
  have h0 := scale_ne_zero hv
  have h1 : v 0 - v 1 ≠ 0 := fun h => by
    have := scale_div_pos hv
    rw [h, div_zero] at this
    exact lt_irrefl _ this
  have h2 : scale v ^ 2 = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 := by
    have h3 : v 0 ≠ 0 := fun h3 => by
      rw [h3] at h
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    rw [scale, mul_pow, Real.sq_sqrt (by linarith), div_pow, sq_abs, div_self (pow_ne_zero 2 h3),
      one_mul]
  ext i
  fin_cases i
  · simp only [spaceVec, shadow, planePoint_re, planePoint_im, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, cons_val]
    field_simp
    linear_combination 4 * h2
  · simp only [spaceVec, shadow, planePoint_re, planePoint_im, Pi.smul_apply, smul_eq_mul,
      Fin.mk_one, cons_val]
    field_simp
    linear_combination 4 * h2
  · simp only [spaceVec, shadow, planePoint_re, planePoint_im, Pi.smul_apply, smul_eq_mul,
      Fin.reduceFinMk, cons_val]
    field_simp
  · simp only [spaceVec, level, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, cons_val]
    field_simp

/-- The multiples of the vectors over the plane lie in the tube. -/
theorem smul_spaceVec_mem_tube {c : ℝ} (hc : c ≠ 0) (z : ℍ) (t : ℝ) : c • spaceVec z t ∈ tube := by
  have hz := z.im_pos.ne'
  have h : spaceVec z t 0 ^ 2 - spaceVec z t 1 ^ 2 - spaceVec z t 2 ^ 2 = 1 := by
    simp only [spaceVec, cons_val]
    field_simp
    ring
  show (c * spaceVec z t 1) ^ 2 + (c * spaceVec z t 2) ^ 2 < (c * spaceVec z t 0) ^ 2
  have := pow_two_pos_of_ne_zero hc
  nlinarith

/-- The factor of a multiple. -/
theorem scale_smul (c : ℝ) (z : ℍ) (t : ℝ) : scale (c • spaceVec z t) = c := by
  have hz := z.im_pos.ne'
  have h : spaceVec z t 0 ^ 2 - spaceVec z t 1 ^ 2 - spaceVec z t 2 ^ 2 = 1 := by
    simp only [spaceVec, cons_val]
    field_simp
    ring
  have h0 := spaceVec_zero_pos z t
  show |c * spaceVec z t 0| / (c * spaceVec z t 0) * √((c * spaceVec z t 0) ^ 2 -
    (c * spaceVec z t 1) ^ 2 - (c * spaceVec z t 2) ^ 2) = c
  rw [show (c * spaceVec z t 0) ^ 2 - (c * spaceVec z t 1) ^ 2 - (c * spaceVec z t 2) ^ 2 = c ^ 2 by
    linear_combination c ^ 2 * h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos h0,
    mul_div_mul_right _ _ h0.ne', div_mul_eq_mul_div, abs_mul_abs_self, mul_self_div_self]

/-- The level of a multiple. -/
theorem level_smul {c : ℝ} (hc : c ≠ 0) (z : ℍ) (t : ℝ) : level (c • spaceVec z t) = t := by
  rw [level, scale_smul c]
  exact mul_div_cancel_left₀ t hc

/-- The point under a multiple. -/
theorem shadow_smul {c : ℝ} (hc : c ≠ 0) (z : ℍ) (t : ℝ) :
    shadow ⟨_, smul_spaceVec_mem_tube hc z t⟩ = z := by
  have hz := z.im_pos.ne'
  have h : (c • spaceVec z t) 0 - (c • spaceVec z t) 1 = c * (2 / z.im) := by
    simp only [spaceVec, Pi.smul_apply, smul_eq_mul, cons_val]
    field_simp
    ring
  refine ext_re_im ?_ ?_
  · show 2 * (c * (z.re / z.im)) / _ = _
    rw [h]
    field_simp
  · show 2 * scale (c • spaceVec z t) / _ = _
    rw [h, scale_smul c]
    field_simp

/-- The level of a vector over the plane. -/
theorem level_spaceVec (z : ℍ) (t : ℝ) : level (spaceVec z t) = t := by
  rw [← one_smul ℝ (spaceVec z t), level_smul one_ne_zero]

/-- The point under a vector over the plane. -/
theorem shadow_spaceVec (z : ℍ) (t : ℝ) (h : spaceVec z t ∈ tube) : shadow ⟨_, h⟩ = z := by
  refine Eq.trans (congrArg shadow (Subtype.ext ?_)) (shadow_smul one_ne_zero z t)
  exact (one_smul ℝ _).symm

/-- The first coordinate of a multiple has the sign of the factor. -/
theorem smul_spaceVec_mem_upperSheet_iff {c : ℝ} {z : ℍ} {t : ℝ} :
    c • spaceVec z t ∈ upperSheet 3 ↔ c ^ 2 * (t ^ 2 - 1) = -1 ∧ 0 < c := by
  have h : minkowskiForm (c • spaceVec z t) (c • spaceVec z t) = c ^ 2 * (t ^ 2 - 1) := by
    have h1 := minkowskiForm_spaceVec z z t t
    rw [dist_self, Real.cosh_zero, minkowskiForm_eq] at h1
    rw [minkowskiForm_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c ^ 2 * h1
  show minkowskiForm _ _ = -1 ∧ 0 < c * spaceVec z t 0 ↔ _
  rw [h, mul_pos_iff_of_pos_right (spaceVec_zero_pos z t)]

/-- The points of hyperbolic space lie in the tube. -/
theorem upperSheet_subset_tube : upperSheet 3 ⊆ tube := fun v hv => by
  have h := hv.1
  rw [minkowskiForm_eq] at h
  show v 1 ^ 2 + v 2 ^ 2 < v 0 ^ 2
  nlinarith [sq_nonneg (v 3)]

/-- The matrices that act on space. -/
abbrev Mat4 : Type := Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ

/-- The invertible matrices that act on space. -/
abbrev GL4 : Type := GL (Fin (3 + 1)) ℝ

/-- The matrix acts on the vectors over the plane like the isometry of the plane, and keeps the
levels. -/
def Acts (M : GL4) (g : PGL(2, ℝ)) : Prop := ∀ z t, (M : Mat4) *ᵥ spaceVec z t = spaceVec (g • z) t

/-- The identity acts like the identity. -/
theorem Acts.one : Acts 1 1 := fun z t => by rw [Units.val_one, one_mulVec, one_smul]

/-- Products act like products. -/
theorem Acts.mul {M N : GL4} {g h : PGL(2, ℝ)} (hM : Acts M g) (hN : Acts N h) :
    Acts (M * N) (g * h) := fun z t => by
  rw [Units.val_mul, ← mulVec_mulVec, hN, hM, mul_smul]

/-- Inverses act like inverses. -/
theorem Acts.inv {M : GL4} {g : PGL(2, ℝ)} (hM : Acts M g) : Acts M⁻¹ g⁻¹ := fun z t => by
  have h := hM (g⁻¹ • z) t
  rw [smul_inv_smul] at h
  rw [← h, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

/-- The scalar product in coordinates. -/
theorem dotProduct_eq (v w : Fin (3 + 1) → ℝ) :
    v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := Fin.sum_univ_four _

/-- A matrix is determined by the action. -/
theorem Acts.eq {M N : GL4} {g : PGL(2, ℝ)} (hM : Acts M g) (hN : Acts N g) : M = N := by
  have row : ∀ z t i, (M : Mat4) i 0 * spaceVec z t 0 + (M : Mat4) i 1 * spaceVec z t 1 +
      (M : Mat4) i 2 * spaceVec z t 2 + (M : Mat4) i 3 * spaceVec z t 3 =
      (N : Mat4) i 0 * spaceVec z t 0 + (N : Mat4) i 1 * spaceVec z t 1 +
      (N : Mat4) i 2 * spaceVec z t 2 + (N : Mat4) i 3 * spaceVec z t 3 := fun z t i => by
    have h := congrFun ((hM z t).trans (hN z t).symm) i
    rwa [mulVec, dotProduct_eq, mulVec, dotProduct_eq] at h
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h1 := row (planePoint 0 2 two_pos) 0 i
  have h2 := row (planePoint 0 2 two_pos) 1 i
  have h3 := row (planePoint 0 4 four_pos) 0 i
  have h4 := row (planePoint 2 2 two_pos) 0 i
  simp only [spaceVec, planePoint_re, planePoint_im, cons_val] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  fin_cases j
  · exact h1
  · show (M : Mat4) i 1 = (N : Mat4) i 1
    linarith
  · show (M : Mat4) i 2 = (N : Mat4) i 2
    linarith
  · show (M : Mat4) i 3 = (N : Mat4) i 3
    linarith

/-- The height over a geodesic as a linear form. -/
def heightForm (u : Geodesic) : Fin (3 + 1) → ℝ := ![u.a + u.d / 4, u.a - u.d / 4, u.b, 0]

/-- The vector that a reflection adds. -/
def normalVec (u : Geodesic) : Fin (3 + 1) → ℝ :=
  ![2 * u.a + u.d / 2, u.d / 2 - 2 * u.a, -2 * u.b, 0]

/-- The linear form of a geodesic at its vector. -/
theorem heightForm_dotProduct_normalVec (u : Geodesic) : heightForm u ⬝ᵥ normalVec u = -2 := by
  simp only [heightForm, normalVec, dotProduct_eq, cons_val]
  linear_combination -2 * u.normal

/-- A reflection of space is an involution. -/
theorem one_add_vecMulVec_mul_self (u : Geodesic) :
    (1 + vecMulVec (normalVec u) (heightForm u) : Mat4) *
      (1 + vecMulVec (normalVec u) (heightForm u)) = 1 := by
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, vecMulVec_mul_vecMulVec,
    heightForm_dotProduct_normalVec, vecMulVec_smul]
  module

/-- The reflection in a geodesic, as a reflection of space. -/
def spaceRefl (u : Geodesic) : GL4 :=
  ⟨1 + vecMulVec (normalVec u) (heightForm u), 1 + vecMulVec (normalVec u) (heightForm u),
    one_add_vecMulVec_mul_self u, one_add_vecMulVec_mul_self u⟩

/-- A reflection of space reverses the orientation. -/
theorem det_spaceRefl (u : Geodesic) : (GeneralLinearGroup.det (spaceRefl u) : ℝ) = -1 := by
  show (1 + vecMulVec (normalVec u) (heightForm u) : Mat4).det = -1
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    heightForm_dotProduct_normalVec]
  norm_num

/-- The linear form of a geodesic is its height. -/
theorem heightForm_dotProduct_spaceVec (u : Geodesic) (z : ℍ) (t : ℝ) :
    heightForm u ⬝ᵥ spaceVec z t = u.height z := by
  have hz := z.im_pos.ne'
  simp only [heightForm, spaceVec, Geodesic.height, dotProduct_eq, cons_val]
  field_simp
  ring

/-- **The reflection of space acts like the reflection of the plane.** -/
theorem acts_spaceRefl (u : Geodesic) : Acts (spaceRefl u) u.refl := fun z t => by
  have h0 := (u.one_add_pos z).ne'
  have hz := z.im_pos.ne'
  obtain ⟨s, hs⟩ : ∃ s, s = z.im * u.height z := ⟨_, rfl⟩
  have hs' : u.height z = s / z.im := by rw [hs, mul_div_cancel_left₀ _ hz]
  show (1 + vecMulVec (normalVec u) (heightForm u) : Mat4) *ᵥ _ = _
  rw [add_mulVec, one_mulVec, vecMulVec_mulVec, heightForm_dotProduct_spaceVec]
  rw [← hs] at h0
  ext i
  rw [Pi.add_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  fin_cases i
  · simp only [spaceVec, normalVec, Fin.zero_eta, cons_val]
    rw [u.refl_sq, u.refl_im, ← hs, hs']
    field_simp
    ring
  · simp only [spaceVec, normalVec, Fin.mk_one, cons_val]
    rw [u.refl_sq, u.refl_im, ← hs, hs']
    field_simp
    ring
  · simp only [spaceVec, normalVec, Fin.reduceFinMk, cons_val]
    rw [u.refl_re, u.refl_im, ← hs, hs']
    generalize 1 + 2 * u.a * s = N at h0
    field_simp
    ring
  · simp [spaceVec, normalVec]

/-- Two vectors with the same level are equal only over the same point. -/
theorem spaceVec_injective (t : ℝ) : Function.Injective fun z => spaceVec z t := fun z w h => by
  have h1 := minkowskiForm_spaceVec z w t t
  have h2 := minkowskiForm_spaceVec z z t t
  have h3 : spaceVec z t = spaceVec w t := h
  rw [← h3, h2, dist_self, sub_right_inj, Real.cosh_zero] at h1
  exact dist_eq_zero.1 (not_ne_iff.1 fun h4 => (Real.one_lt_cosh.2 h4).ne h1)

/-- The mirrors are given geodesics. -/
structure DisjointMirrors.AreGeodesics {ι : Type*} (D : DisjointMirrors PGL(2, ℝ) ℍ ι)
    (w : ι → Geodesic) : Prop where
  refl_eq : ∀ i, D.refl i = (w i).refl
  height_eq : ∀ i, D.height i = (w i).height

namespace DisjointMirrors

variable {ι : Type*} (D : DisjointMirrors PGL(2, ℝ) ℍ ι) {w : ι → Geodesic}

/-- The group of isometries of space that extends the group of the mirrors. -/
def spaceGroup : Subgroup GL4 where
  carrier := {M | ∃ g ∈ D.group, Acts M g}
  one_mem' := ⟨1, one_mem _, .one⟩
  mul_mem' := fun ⟨g, hg, hM⟩ ⟨h, hh, hN⟩ => ⟨g * h, mul_mem hg hh, hM.mul hN⟩
  inv_mem' := fun ⟨g, hg, hM⟩ => ⟨g⁻¹, inv_mem hg, hM.inv⟩

variable {D}

/-- Every element of the group of the mirrors extends to space. -/
theorem AreGeodesics.exists_acts (hD : D.AreGeodesics w) {g : PGL(2, ℝ)} (hg : g ∈ D.group) :
    ∃ M, Acts M g := by
  induction hg using Subgroup.closure_induction with
  | one => exact ⟨1, .one⟩
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨spaceRefl (w i), hD.refl_eq i ▸ acts_spaceRefl (w i)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    exact ⟨M * N, hM.mul hN⟩
  | inv x _ hx =>
    obtain ⟨M, hM⟩ := hx
    exact ⟨M⁻¹, hM.inv⟩

/-- **The group of the mirrors** as a group of isometries of space. -/
def AreGeodesics.spaceEquiv (hD : D.AreGeodesics w) : D.group ≃* D.spaceGroup :=
  MulEquiv.ofBijective (MonoidHom.mk' (fun g => ⟨(hD.exists_acts g.2).choose, g, g.2,
      (hD.exists_acts g.2).choose_spec⟩) fun g h => Subtype.ext
    ((hD.exists_acts (g * h).2).choose_spec.eq
      ((hD.exists_acts g.2).choose_spec.mul (hD.exists_acts h.2).choose_spec))) (by
    constructor
    · intro g h hgh
      have h1 := (hD.exists_acts g.2).choose_spec D.base 0
      have h2 := (hD.exists_acts h.2).choose_spec D.base 0
      have h3 : (hD.exists_acts g.2).choose = (hD.exists_acts h.2).choose :=
        congrArg Subtype.val hgh
      rw [h3, h2] at h1
      have h4 : (g.1⁻¹ * h.1) • D.base = D.base := by
        rw [mul_smul, spaceVec_injective 0 h1, inv_smul_smul]
      refine Subtype.ext (inv_mul_eq_one.1 (D.eq_one_of_smul_mem (mul_mem (inv_mem g.2) h.2)
        D.base_mem_openChamber ?_))
      rw [h4]
      exact D.openChamber_subset D.base_mem_openChamber
    · rintro ⟨M, g, hg, hM⟩
      exact ⟨⟨g, hg⟩, Subtype.ext ((hD.exists_acts hg).choose_spec.eq hM)⟩)

/-- The action of the extended isometry. -/
theorem AreGeodesics.acts_spaceEquiv (hD : D.AreGeodesics w) (g : D.group) :
    Acts (hD.spaceEquiv g : GL4) g := (hD.exists_acts g.2).choose_spec

/-- **The extended isometries are isometries of space.** -/
theorem mulVec_mem_upperSheet_iff {M : GL4} (hM : M ∈ D.spaceGroup) (x : Fin (3 + 1) → ℝ) :
    (M : Mat4) *ᵥ x ∈ upperSheet 3 ↔ x ∈ upperSheet 3 := by
  have key : ∀ N ∈ D.spaceGroup, ∀ y ∈ upperSheet 3, (N : Mat4) *ᵥ y ∈ upperSheet 3 := by
    rintro N ⟨g, -, hN⟩ y hy
    have h := scale_smul_spaceVec ⟨y, upperSheet_subset_tube hy⟩
    dsimp only at h
    rw [← h, smul_spaceVec_mem_upperSheet_iff] at hy
    rw [← h, mulVec_smul, hN, smul_spaceVec_mem_upperSheet_iff]
    exact hy
  refine ⟨fun h => ?_, key M hM x⟩
  have h1 := key M⁻¹ (inv_mem hM) _ h
  rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at h1

/-- **The group of isometries of space is discrete.** -/
theorem AreGeodesics.discreteTopology [Finite ι] (hD : D.AreGeodesics w) :
    DiscreteTopology D.spaceGroup := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  have h : {M : D.spaceGroup | ∀ i, 0 < heightForm (w i) ⬝ᵥ (M.1 : Mat4) *ᵥ spaceVec D.base 0} =
      {1} := by
    refine eq_singleton_iff_unique_mem.2 ⟨fun i => ?_, ?_⟩
    · rw [OneMemClass.coe_one, Units.val_one, one_mulVec, heightForm_dotProduct_spaceVec,
        ← hD.height_eq]
      exact D.height_base_pos i
    · rintro ⟨M, g, hg, hM⟩ h
      have h1 : g = 1 := D.eq_one_of_smul_mem hg D.base_mem_openChamber fun i => by
        have h2 := h i
        rw [hM, heightForm_dotProduct_spaceVec, ← hD.height_eq] at h2
        exact h2.le
      subst h1
      exact Subtype.ext (hM.eq .one)
  rw [← h]
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
  have h1 : Continuous fun M : D.spaceGroup => (M.1 : Mat4) :=
    Units.continuous_val.comp continuous_subtype_val
  fun_prop

end DisjointMirrors

end ComplementaryLemmas.Pinching
