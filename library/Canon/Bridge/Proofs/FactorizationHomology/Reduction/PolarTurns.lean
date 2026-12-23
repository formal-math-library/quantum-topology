/-
Embedded planes carried round the origin, turning with their position.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarSectors
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Embedded planes carried round the origin

An embedded plane in the plane without its origin is carried to an angle without being turned: it
is rotated, after the opposite rotation of its source. This gives paths between the angles, natural
in paths of the plane. A smooth map of `ℂ` whose derivatives are `v ↦ a v + b v̄` with `‖b‖ < a` is
an embedding; these maps form a convex set that carrying preserves.

* `FactorizationHomology.Bridge.turned`, `turnPath`, `turnLoop`: the carried planes and their
  paths.
* `FactorizationHomology.Bridge.IsPlaneEmbedding.of_fderiv_eq_realLinear`: the convex criterion.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff ComplexConjugate

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface

/-- A smooth map of `ℂ` with derivatives `v ↦ a v + b v̄`, `‖b‖ < a`, is an embedding. -/
theorem IsPlaneEmbedding.of_fderiv_eq_realLinear {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ z, ∃ (a : ℝ) (b : ℂ), ‖b‖ < a ∧ fderiv ℝ g z = realLinear a b) :
    IsPlaneEmbedding g where
  contDiff := hg
  injective z w hzw := by
    by_contra hne
    set v := w - z with hv
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    let φ : ℝ → ℝ := fun t => (g (z + t • v) * conj v).re
    have hd : ∀ t, HasDerivAt φ (((fderiv ℝ g (z + t • v)) v) * conj v).re t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => z + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add z
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1).mul_const (conj v))
    have hpos : ∀ t, 0 < deriv φ t := fun t => by
      rw [(hd t).deriv]
      obtain ⟨a, b, hab, hL⟩ := h (z + t • v)
      have e : ((a : ℂ) * v + b * conj v) * conj v =
          ((a * ‖v‖ ^ 2 : ℝ) : ℂ) + b * conj v ^ 2 := by
        push_cast
        rw [add_mul, mul_assoc, Complex.mul_conj']
        ring
      rw [hL, realLinear_apply, e, Complex.add_re, Complex.ofReal_re]
      have hb := Complex.abs_re_le_norm (b * conj v ^ 2)
      rw [norm_mul, norm_pow, RCLike.norm_conj] at hb
      nlinarith [(abs_le.1 hb).1, mul_pos (sub_pos.2 hab) (pow_pos hv0 2)]
    exact (strictMono_of_deriv_pos hpos zero_lt_one).ne (by simp [φ, hv, hzw])
  det_pos z := by
    obtain ⟨a, b, hab, hL⟩ := h z
    rw [hL, det_realLinear, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg b]

/-! ### Rotations compose -/

theorem planeRot_comp (θ φ : ℝ) : planeRot.{u} θ ≫ planeRot φ = planeRot (θ + φ) :=
  planeComplexMap_injective (by
    rw [planeComplexMap_comp, planeComplexMap_planeRot, planeComplexMap_planeRot,
      planeComplexMap_planeRot]
    funext z
    simp only [Function.comp_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring)

theorem rotatePunctured_comp (θ φ : ℝ) :
    rotatePunctured.{u} θ ≫ rotatePunctured φ = rotatePunctured (θ + φ) :=
  hom_eq_of_comp_eq puncturedIncl (by
    rw [Category.assoc, rotatePunctured_incl, ← Category.assoc, rotatePunctured_incl,
      Category.assoc, planeRot_comp, rotatePunctured_incl])

/-! ### Carried planes -/

/-- An embedded plane carried by an angle round the origin, without being turned. -/
def turned (g : Surface.plane.{u} false ⟶ puncturedPlane) (c : ℝ) :
    Surface.plane.{u} false ⟶ puncturedPlane :=
  planeRot (-c) ≫ g ≫ rotatePunctured c

variable (g : Surface.plane.{u} false ⟶ puncturedPlane.{u})

theorem turned_zero : turned g 0 = g := by
  rw [turned, neg_zero, planeRot_zero, rotatePunctured_zero, Category.id_comp, Category.comp_id]

theorem turned_turned (a b : ℝ) : turned (turned g a) b = turned g (a + b) := by
  simp only [turned, Category.assoc, rotatePunctured_comp]
  rw [← Category.assoc, planeRot_comp, neg_add, add_comm (-b)]

theorem turned_two_pi : turned g (2 * Real.pi) = g := by
  have h : planeRot.{u} (-(2 * Real.pi)) = 𝟙 _ := by
    have e := planeRot_comp.{u} (2 * Real.pi) (-(2 * Real.pi))
    rwa [planeRot_two_pi, Category.id_comp, add_neg_cancel, planeRot_zero] at e
  rw [turned, h, rotatePunctured_two_pi, Category.id_comp, Category.comp_id]

theorem turned_neg_two_pi : turned g (-(2 * Real.pi)) = g := by
  conv_rhs => rw [← turned_zero g, ← add_neg_cancel (2 * Real.pi), ← turned_turned, turned_two_pi]

theorem turned_incl (c : ℝ) :
    turned g c ≫ puncturedIncl = planeRot (-c) ≫ (g ≫ puncturedIncl) ≫ planeRot c := by
  simp only [turned, Category.assoc, rotatePunctured_incl]

theorem planeComplexMap_turned (c : ℝ) (z : ℂ) :
    planeComplexMap (turned g c ≫ puncturedIncl) z = Complex.exp (c * Complex.I) *
      planeComplexMap (g ≫ puncturedIncl) (Complex.exp (-(c * Complex.I)) * z) := by
  rw [turned_incl, planeComplexMap_comp, planeComplexMap_comp, planeComplexMap_planeRot,
    planeComplexMap_planeRot]
  simp

variable {g}

theorem continuous_turned {T : Type*} [TopologicalSpace T]
    {f : T → (Surface.plane.{u} false ⟶ puncturedPlane)} {c : T → ℝ} (hf : Continuous f)
    (hc : Continuous c) : Continuous fun t => turned (f t) (c t) :=
  (Surface.continuous_comp false _ _ _).comp ((continuous_planeRot.comp hc.neg).prodMk
    ((Surface.continuous_comp false _ _ _).comp (hf.prodMk (continuous_rotatePunctured.comp hc))))

variable (g)

/-- The path that carries a plane from one angle to another. -/
def turnPath (a b : ℝ) : Path (turned g a) (turned g b) where
  toFun t := turned g ((1 - (t : ℝ)) * a + t * b)
  continuous_toFun := continuous_turned continuous_const (by fun_prop)
  source' := by simp
  target' := by simp

theorem turnPath_apply (a b : ℝ) (t : I) :
    turnPath g a b t = turned g ((1 - (t : ℝ)) * a + t * b) :=
  rfl

/-- The loop that carries a plane once round anticlockwise. -/
def turnLoop : Path g g :=
  (turnPath g 0 (2 * Real.pi)).cast (turned_zero g).symm (turned_two_pi g).symm

/-- The loop that carries a plane once round clockwise. -/
def turnLoopBack : Path g g :=
  (turnPath g 0 (-(2 * Real.pi))).cast (turned_zero g).symm (turned_neg_two_pi g).symm

variable {g}

end FactorizationHomology.Bridge

end
