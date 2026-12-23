/-
Complex coordinates of the 3-sphere.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Filling
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.MoveFibres
import Canon.Lemmas.Knot.TorusKnotGroup

/-!
# Complex coordinates of the 3-sphere

The 3-sphere is the unit sphere of `ℂ²`.  Its points off the circle `z₁ = 0` form an open solid
torus with parameters `(u, w)`, where `u` is the direction of `z₁` and `w` is `z₂ / |z₁|`.  The
exchange of the coordinates carries the solid torus `|w| ≤ 1` to the closure of its complement.

## Main definitions

* `FurtherTheorems.GraphKnot.spherePoint a b h`: the point with coordinates `a` and `b`;
* `FurtherTheorems.GraphKnot.sphereTube`: the open solid torus;
* `FurtherTheorems.GraphKnot.sphereSwap`: the exchange of the coordinates.

## Main results

* `FurtherTheorems.GraphKnot.isOpenEmbedding_sphereTube`
-/

noncomputable section

open Set Topology Metric
open Canon Canon.SphereThree

namespace FurtherTheorems.GraphKnot

/-! ### Coordinates -/

theorem continuous_firstCoord : Continuous firstCoord :=
  continuous_fst.comp (Knot.continuous_complexCoordinates.comp continuous_subtype_val)

theorem continuous_secondCoord : Continuous secondCoord :=
  continuous_snd.comp (Knot.continuous_complexCoordinates.comp continuous_subtype_val)

theorem norm_sq_firstCoord_add (x : SphereThree) :
    ‖firstCoord x‖ ^ 2 + ‖secondCoord x‖ ^ 2 = 1 :=
  Knot.norm_sq_complexCoordinates x

/-- A point of the 3-sphere is determined by its coordinates. -/
theorem eq_of_coord_eq {x y : SphereThree} (h1 : firstCoord x = firstCoord y)
    (h2 : secondCoord x = secondCoord y) : x = y :=
  Knot.sphere_ext_apply (congrArg Complex.re h1) (congrArg Complex.im h1)
    (congrArg Complex.re h2) (congrArg Complex.im h2)

/-- The point of the 3-sphere with coordinates `a` and `b`. -/
def spherePoint (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : SphereThree :=
  Knot.sphereMk a.re a.im b.re b.im (by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
    linarith)

@[simp]
theorem firstCoord_spherePoint (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    firstCoord (spherePoint a b h) = a := rfl

@[simp]
theorem secondCoord_spherePoint (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    secondCoord (spherePoint a b h) = b := rfl

/-- The point with given coordinates depends continuously on them. -/
theorem continuous_spherePoint {A : Type*} [TopologicalSpace A] {f g : A → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x, ‖f x‖ ^ 2 + ‖g x‖ ^ 2 = 1) :
    Continuous fun x => spherePoint (f x) (g x) (h x) :=
  Knot.continuous_sphereMk (Complex.continuous_re.comp hf) (Complex.continuous_im.comp hf)
    (Complex.continuous_re.comp hg) (Complex.continuous_im.comp hg) _

/-- The exchange of the coordinates of the 3-sphere. -/
def sphereSwap : SphereThree ≃ₜ SphereThree :=
  have h (x : SphereThree) : ‖secondCoord x‖ ^ 2 + ‖firstCoord x‖ ^ 2 = 1 :=
    (add_comm _ _).trans (norm_sq_firstCoord_add x)
  have hc : Continuous fun x => spherePoint (secondCoord x) (firstCoord x) (h x) :=
    continuous_spherePoint continuous_secondCoord continuous_firstCoord h
  { toFun x := spherePoint (secondCoord x) (firstCoord x) (h x)
    invFun x := spherePoint (secondCoord x) (firstCoord x) (h x)
    left_inv _ := eq_of_coord_eq rfl rfl
    right_inv _ := eq_of_coord_eq rfl rfl
    continuous_toFun := hc
    continuous_invFun := hc }

@[simp]
theorem firstCoord_sphereSwap (x : SphereThree) : firstCoord (sphereSwap x) = secondCoord x := rfl

@[simp]
theorem secondCoord_sphereSwap (x : SphereThree) : secondCoord (sphereSwap x) = firstCoord x := rfl

/-! ### The standard solid torus -/

/-- The open solid torus of the points of the 3-sphere off the circle `z₁ = 0`. -/
def sphereTube (p : Circle × ℂ) : SphereThree :=
  spherePoint ((√(1 + ‖p.2‖ ^ 2))⁻¹ • (p.1 : ℂ)) ((√(1 + ‖p.2‖ ^ 2))⁻¹ • p.2) (by
    have h : 0 < 1 + ‖p.2‖ ^ 2 := by positivity
    rw [norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add, Circle.norm_coe, one_pow, norm_inv,
      inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne'])

theorem firstCoord_sphereTube (p : Circle × ℂ) :
    firstCoord (sphereTube p) = (√(1 + ‖p.2‖ ^ 2))⁻¹ • (p.1 : ℂ) := rfl

theorem secondCoord_sphereTube (p : Circle × ℂ) :
    secondCoord (sphereTube p) = (√(1 + ‖p.2‖ ^ 2))⁻¹ • p.2 := rfl

theorem norm_firstCoord_sphereTube (p : Circle × ℂ) :
    ‖firstCoord (sphereTube p)‖ = (√(1 + ‖p.2‖ ^ 2))⁻¹ := by
  rw [firstCoord_sphereTube, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by positivity)]

theorem norm_secondCoord_sphereTube (p : Circle × ℂ) :
    ‖secondCoord (sphereTube p)‖ = ‖p.2‖ * ‖firstCoord (sphereTube p)‖ := by
  rw [norm_firstCoord_sphereTube, secondCoord_sphereTube, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_comm]

/-- The solid torus misses the circle `z₁ = 0`. -/
theorem firstCoord_sphereTube_ne_zero (p : Circle × ℂ) : firstCoord (sphereTube p) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_firstCoord_sphereTube]
  positivity

/-- The solid torus consists of all points off the circle `z₁ = 0`. -/
def sphereTubeHomeomorph : Circle × ℂ ≃ₜ {x : SphereThree // firstCoord x ≠ 0} where
  toFun p := ⟨sphereTube p, firstCoord_sphereTube_ne_zero p⟩
  invFun x := (⟨‖firstCoord x‖⁻¹ • firstCoord x, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2)])⟩,
    ‖firstCoord x‖⁻¹ • secondCoord x)
  left_inv p := by
    have h : (√(1 + ‖p.2‖ ^ 2))⁻¹ ≠ 0 := by positivity
    refine Prod.ext (Circle.ext ?_) ?_
    · show ‖firstCoord (sphereTube p)‖⁻¹ • firstCoord (sphereTube p) = p.1
      rw [norm_firstCoord_sphereTube, firstCoord_sphereTube, inv_smul_smul₀ h]
    · show ‖firstCoord (sphereTube p)‖⁻¹ • secondCoord (sphereTube p) = p.2
      rw [norm_firstCoord_sphereTube, secondCoord_sphereTube, inv_smul_smul₀ h]
  right_inv x := by
    have hx : ‖firstCoord x‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    have h : √(1 + ‖‖firstCoord x‖⁻¹ • secondCoord x‖ ^ 2) = ‖firstCoord x‖⁻¹ := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), norm_smul, norm_inv, norm_norm,
        mul_pow, inv_pow]
      field_simp
      linarith [norm_sq_firstCoord_add x]
    refine Subtype.ext (eq_of_coord_eq ?_ ?_)
    · rw [firstCoord_sphereTube, h, inv_inv, smul_inv_smul₀ hx]
    · rw [secondCoord_sphereTube, h, inv_inv, smul_inv_smul₀ hx]
  continuous_toFun := by
    have h : Continuous fun p : Circle × ℂ => (√(1 + ‖p.2‖ ^ 2))⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => by positivity
    exact (continuous_spherePoint (h.smul (by fun_prop)) (h.smul continuous_snd) _).subtype_mk _
  continuous_invFun := by
    have h1 := continuous_firstCoord.comp
      (continuous_subtype_val (p := fun x : SphereThree => firstCoord x ≠ 0))
    have h2 := h1.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2
    exact ((h2.smul h1).subtype_mk _).prodMk
      (h2.smul (continuous_secondCoord.comp continuous_subtype_val))

theorem isOpenEmbedding_sphereTube : IsOpenEmbedding sphereTube :=
  (isOpen_ne_fun continuous_firstCoord continuous_const).isOpenEmbedding_subtypeVal.comp
    sphereTubeHomeomorph.isOpenEmbedding

/-- The solid torus contains every point off the circle `z₁ = 0`. -/
theorem exists_sphereTube_eq {x : SphereThree} (hx : firstCoord x ≠ 0) :
    ∃ (u : Circle) (v : ℂ), sphereTube (u, v) = x :=
  ⟨_, _, congrArg Subtype.val (sphereTubeHomeomorph.apply_symm_apply ⟨x, hx⟩)⟩

/-- The core of the solid torus. -/
theorem range_sphereTube_zero :
    (range fun u => sphereTube (u, 0)) = {y | secondCoord y = 0} := by
  refine Subset.antisymm (range_subset_iff.2 fun u =>
    (secondCoord_sphereTube (u, 0)).trans (smul_zero _)) fun y (hy : secondCoord y = 0) => ?_
  obtain ⟨u, v, rfl⟩ := exists_sphereTube_eq (x := y) fun h => by
    simpa [h, hy] using norm_sq_firstCoord_add y
  rw [secondCoord_sphereTube, smul_eq_zero_iff_right (by positivity)] at hy
  exact ⟨u, congrArg (fun v => sphereTube (u, v)) (Eq.symm hy)⟩

/-- The exchange of the coordinates on the torus `|z₁| = |z₂|`. -/
theorem sphereSwap_sphereTube (u v : Circle) : sphereSwap (sphereTube (u, v)) = sphereTube (v, u) :=
  eq_of_coord_eq (by simp [firstCoord_sphereTube, secondCoord_sphereTube, Circle.norm_coe])
    (by simp [firstCoord_sphereTube, secondCoord_sphereTube, Circle.norm_coe])

/-- The closed solid torus `|z₂| ≤ |z₁|` meets its image under the exchange of the coordinates in
the torus `|z₁| = |z₂|`. -/
theorem range_sphereTube_inter_range :
    (range fun q : SolidTorus => sphereTube (q.1, (q.2 : ℂ))) ∩
        (range fun q : SolidTorus => sphereSwap (sphereTube (q.1, (q.2 : ℂ)))) =
      range fun x : Torus => sphereTube (x.1, (x.2 : ℂ)) := by
  refine Subset.antisymm ?_ (range_subset_iff.2 fun x => ⟨⟨SolidTorus.boundaryMap x, rfl⟩,
    SolidTorus.boundaryMap x.swap, sphereSwap_sphereTube _ _⟩)
  rintro _ ⟨⟨⟨u, w⟩, rfl⟩, ⟨u', w'⟩, h⟩
  have h1 : secondCoord (sphereTube (u', (w' : ℂ))) = firstCoord (sphereTube (u, (w : ℂ))) :=
    congrArg firstCoord h
  have h2 : firstCoord (sphereTube (u', (w' : ℂ))) = secondCoord (sphereTube (u, (w : ℂ))) :=
    congrArg secondCoord h
  have h3 := norm_secondCoord_sphereTube (u', (w' : ℂ))
  rw [h1, h2, norm_secondCoord_sphereTube, ← mul_assoc, eq_comm,
    mul_eq_right₀ (norm_ne_zero_iff.2 (firstCoord_sphereTube_ne_zero _))] at h3
  have hw := mem_closedBall_zero_iff.1 w.2
  have hw' := mem_closedBall_zero_iff.1 w'.2
  have hw1 : ‖(w : ℂ)‖ = 1 := hw.antisymm (by nlinarith [norm_nonneg (w : ℂ)])
  exact ⟨(u, ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩), rfl⟩

/-! ### Closed solid tori -/

theorem isEmbedding_of_isTube {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}
    (hτ : IsTube τ) : IsEmbedding τ := by
  obtain ⟨f, hf, hfτ⟩ := hτ
  rw [funext hfτ]
  exact hf.isEmbedding.comp (IsEmbedding.id.prodMap .subtypeVal)

theorem isEmbedding_boundaryMap : IsEmbedding SolidTorus.boundaryMap :=
  IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.codRestrict (closedBall (0 : ℂ) 1)
    fun v : Circle => mem_closedBall_zero_iff.2 v.norm_coe.le)

end FurtherTheorems.GraphKnot
