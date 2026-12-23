/-
Turning the sphere twice round a circle is isotopic to the identity.
-/
import Canon.Bordism.InducedMap
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# The double twist of `S² × S¹`

Let a diffeomorphism of `S² × S¹` turn the sphere over the point `z` of the circle by `z` about the
third axis.  Its square turns it by `z²`, which is the rotation of the quaternion `a + b k` for
`z = a + b i`.  These quaternions form a circle in the sphere of dimension three, which contracts to
the point `1`: at the time `t` it consists of the products `(c - s j) (c (a + b k) + s j)`, where
`c` and `s` are the sine and the cosine of `π t / 2`.  So the square is isotopic to the identity.

## Main results

* `BordismB.DoubleTwist.isotopic_trans_self`: the isotopy.
* `BordismB.DoubleTwist.inducedMap_comp_self`: the map of the twist in a field theory is an
  involution.
-/

open CategoryTheory Matrix
open scoped Manifold ContDiff Real Quaternion

noncomputable section

universe u

namespace BordismB.DoubleTwist

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### Rotations -/

/-- The rotation of space by a quaternion. -/
def rotate (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Gauge.rotationMatrix q *ᵥ v.ofLp)

/-- The rotation by a product. -/
theorem rotate_mul (p q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    rotate (p * q) v = rotate p (rotate q v) := by
  rw [rotate, rotate, rotate, Matrix.mulVec_mulVec, Gauge.rotationMatrix_mul]

/-- The rotation by one. -/
theorem rotate_one (v : EuclideanSpace ℝ (Fin 3)) : rotate 1 v = v := by
  rw [rotate, ← Quaternion.coe_one, Gauge.rotationMatrix_coe, one_pow, one_smul, Matrix.one_mulVec]

/-- A quaternion of norm one keeps lengths. -/
theorem norm_rotate {q : ℍ[ℝ]} (h : Quaternion.normSq q = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rotate q v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Quaternion.normSq_def'] at h
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp [rotate, Gauge.rotationMatrix, dotProduct, Fin.sum_univ_three]
  linear_combination (1 + (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)) *
    (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * h

/-- Rotations which depend smoothly on a parameter. -/
theorem contDiff_rotate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → ℍ[ℝ]}
    {v : E → EuclideanSpace ℝ (Fin 3)} (h₀ : ContDiff ℝ ∞ fun p => (q p).re)
    (h₁ : ContDiff ℝ ∞ fun p => (q p).imI) (h₂ : ContDiff ℝ ∞ fun p => (q p).imJ)
    (h₃ : ContDiff ℝ ∞ fun p => (q p).imK) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun p => rotate (q p) (v p) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [rotate, Gauge.rotationMatrix, dotProduct, Fin.sum_univ_three] <;> fun_prop

/-- Rotations of the spheres of `S² × S¹` which depend smoothly on the time and the point of the
circle. -/
theorem contMDiff_rotate {q : ℝ × ℝ × ℝ → ℍ[ℝ]} (h₀ : ContDiff ℝ ∞ fun p => (q p).re)
    (h₁ : ContDiff ℝ ∞ fun p => (q p).imI) (h₂ : ContDiff ℝ ∞ fun p => (q p).imJ)
    (h₃ : ContDiff ℝ ∞ fun p => (q p).imK) :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
        rotate (q (p.1, (p.2.2 : ℂ).re, (p.2.2 : ℂ).im)) p.2.1 := by
  have hz : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle => (p.2.2 : ℂ) :=
    Manifold.contMDiff_circle_coe.comp (contMDiff_snd.comp contMDiff_snd)
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
        (p.2.1 : EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_snd)
  have hp := ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := (𝓡 2).prod (𝓡 1)) (M := ℝ)
    (N := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (n := ∞)).prodMk_space
      ((Complex.reCLM.contMDiff.comp hz).prodMk_space
        (Complex.imCLM.contMDiff.comp hz))).prodMk_space hv
  have h := (contDiff_rotate (q := fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => q p.1)
    (h₀.comp contDiff_fst) (h₁.comp contDiff_fst) (h₂.comp contDiff_fst) (h₃.comp contDiff_fst)
    contDiff_snd).contMDiff.comp hp
  exact h

/-! ### The isotopy -/

/-- The quaternion which at the time `t` turns the sphere over the point `a + b i` of the circle. -/
def quaternion (t a b : ℝ) : ℍ[ℝ] where
  re := Real.sin (π / 2 * t) ^ 2 * a + Real.cos (π / 2 * t) ^ 2
  imI := -(Real.sin (π / 2 * t) * Real.cos (π / 2 * t) * b)
  imJ := Real.sin (π / 2 * t) * Real.cos (π / 2 * t) * (1 - a)
  imK := Real.sin (π / 2 * t) ^ 2 * b

/-- Over the circle the quaternions have norm one. -/
theorem normSq_quaternion (t : ℝ) (z : Circle) :
    Quaternion.normSq (quaternion t (z : ℂ).re (z : ℂ).im) = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [Quaternion.normSq_def', quaternion]
  linear_combination (Real.sin (π / 2 * t) ^ 4 +
      Real.sin (π / 2 * t) ^ 2 * Real.cos (π / 2 * t) ^ 2) * h +
    (1 + Real.sin (π / 2 * t) ^ 2 + Real.cos (π / 2 * t) ^ 2) * Real.sin_sq_add_cos_sq (π / 2 * t)

/-- At the time zero the quaternion is one. -/
theorem quaternion_zero (a b : ℝ) : quaternion 0 a b = 1 := by
  ext <;> simp [quaternion]

/-- The isotopy of `S² × S¹` from the identity to the double twist. -/
def isotopy (t : ℝ) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), (𝓡 2).prod (𝓡 1)⟯
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) where
  toFun p := (⟨rotate (quaternion t (p.2 : ℂ).re (p.2 : ℂ).im) p.1, by
    rw [mem_sphere_zero_iff_norm, norm_rotate (normSq_quaternion t p.2),
      norm_eq_of_mem_sphere]⟩, p.2)
  invFun p := (⟨rotate (star (quaternion t (p.2 : ℂ).re (p.2 : ℂ).im)) p.1, by
    rw [mem_sphere_zero_iff_norm, norm_rotate ((Quaternion.normSq_star _).trans
      (normSq_quaternion t p.2)), norm_eq_of_mem_sphere]⟩, p.2)
  left_inv p := Prod.ext (Subtype.ext (by
    simp only [← rotate_mul, Quaternion.star_mul_self, normSq_quaternion,
      Quaternion.coe_one, rotate_one])) rfl
  right_inv p := Prod.ext (Subtype.ext (by
    simp only [← rotate_mul, Quaternion.self_mul_star, normSq_quaternion,
      Quaternion.coe_one, rotate_one])) rfl
  contMDiff_toFun := by
    have h := (contMDiff_rotate (q := fun p => quaternion p.1 p.2.1 p.2.2)
      (by simp only [quaternion]; fun_prop) (by simp only [quaternion]; fun_prop)
      (by simp only [quaternion]; fun_prop) (by simp only [quaternion]; fun_prop)).comp
        ((contMDiff_const (c := t)).prodMk contMDiff_id)
    exact (h.codRestrict_sphere _).prodMk contMDiff_snd
  contMDiff_invFun := by
    have h := (contMDiff_rotate (q := fun p => star (quaternion p.1 p.2.1 p.2.2))
      (by simp [quaternion]; fun_prop) (by simp [quaternion]; fun_prop)
      (by simp [quaternion]; fun_prop) (by simp [quaternion]; fun_prop)).comp
        ((contMDiff_const (c := t)).prodMk contMDiff_id)
    exact (h.codRestrict_sphere _).prodMk contMDiff_snd

/-- The isotopy is smooth in the time. -/
theorem contMDiff_isotopy :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) ((𝓡 2).prod (𝓡 1)) ∞
      fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
        isotopy p.1 p.2 := by
  have h := contMDiff_rotate (q := fun p => quaternion p.1 p.2.1 p.2.2)
    (by simp only [quaternion]; fun_prop) (by simp only [quaternion]; fun_prop)
    (by simp only [quaternion]; fun_prop) (by simp only [quaternion]; fun_prop)
  exact (h.codRestrict_sphere _).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- The isotopy begins at the identity. -/
theorem isotopy_zero (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    isotopy 0 p = p :=
  Prod.ext (Subtype.ext ((congrArg (rotate · _) (quaternion_zero _ _)).trans (rotate_one _)))
    rfl

section Twist

variable {Y : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {τ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier} (h₂ : ∀ y, (e (τ y)).2 = (e y).2)
  (h₁ : ∀ y, ((e (τ y)).1 : EuclideanSpace ℝ (Fin 3)) =
    !₂[((e y).2 : ℂ).re * (e y).1.1 0 - ((e y).2 : ℂ).im * (e y).1.1 1,
      ((e y).2 : ℂ).im * (e y).1.1 0 + ((e y).2 : ℂ).re * (e y).1.1 1, (e y).1.1 2])

include h₁ h₂

/-- The isotopy ends at the double twist. -/
theorem isotopy_one (y : Y.carrier) : isotopy 1 (e y) = e (τ (τ y)) := by
  refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) ((h₂ _).trans (h₂ _)).symm
  have h := Circle.normSq_coe (e y).2
  rw [Complex.normSq_apply] at h
  rw [h₁, h₂, h₁]
  change rotate (quaternion 1 _ _) (e y).1 i = _
  fin_cases i <;>
    simp [rotate, Gauge.rotationMatrix, dotProduct, Fin.sum_univ_three, quaternion]
  · ring
  · ring
  · linear_combination (e y).1.1 2 * h

/-- **The double twist is isotopic to the identity.** -/
theorem isotopic_trans_self (hτ : Y.orientation.Preserves Y.orientation (τ.trans τ)) :
    ClosedOrientedManifold.OrientedDiffeo.Isotopic (M := Y) (N := Y)
      ⟨Diffeomorph.refl _ _ _, Y.orientation.preserves_diffeomorph_refl⟩ ⟨τ.trans τ, hτ⟩ := by
  let F (t : ℝ) : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier := (e.trans (isotopy t)).trans e.symm
  have hs := e.symm.contMDiff.comp (contMDiff_isotopy.comp
    (contMDiff_fst.prodMk (e.contMDiff.comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (M := ℝ) (N := Y.carrier)))))
  have h0 : F 0 = Diffeomorph.refl _ _ _ :=
    Diffeomorph.ext fun y => (congrArg e.symm (isotopy_zero _)).trans (e.symm_apply_apply y)
  exact ⟨fun t => ⟨F t, Y.orientation.preserves_of_diffeomorph_family F hs h0 t⟩, hs,
    Subtype.ext h0, Subtype.ext (Diffeomorph.ext fun y =>
      (congrArg e.symm (isotopy_one h₂ h₁ y)).trans (e.symm_apply_apply _))⟩

/-- **The twist induces an involution in every field theory.** -/
theorem inducedMap_comp_self {k : Type u} [Field k] (Z : TQFT 3 (ModuleCat.{u} k))
    (hτ : Y.orientation.Preserves Y.orientation τ) :
    Z.inducedMap τ hτ ∘ₗ Z.inducedMap τ hτ = LinearMap.id := by
  have h : (Hom.ofDiffeo τ hτ : Y ⟶ Y) ≫ (Hom.ofDiffeo τ hτ : Y ⟶ Y) = 𝟙 Y :=
    (Hom.ofDiffeo_comp_ofDiffeo τ hτ τ hτ).trans
      (isotopic_trans_self h₂ h₁ (hτ.diffeomorph_trans hτ)).ofDiffeo_eq.symm
  have hZ := (Z.map_comp (Hom.ofDiffeo τ hτ : Y ⟶ Y) (Hom.ofDiffeo τ hτ)).symm
  rw [h, Z.map_id] at hZ
  exact congrArg ModuleCat.Hom.hom hZ

end Twist

end BordismB.DoubleTwist
