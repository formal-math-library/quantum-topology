/-
Turning the circles about a point of the plane by angles that depend on the radius.
-/
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Isotopy
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Turning the plane about a point

In a coordinate of the plane with a given centre and a given horizontal unit, every circle about the
centre is turned by an angle that depends on its radius.  These maps are diffeomorphisms of the
plane; they fix the circles that are turned by multiples of `2 π`.

## Main results

* `ComparisonTheorems.AnnularIsotopy.Examples.turn`: the turning map.
* `ComparisonTheorems.AnnularIsotopy.Examples.turn_neg_turn`: turning back.
* `ComparisonTheorems.AnnularIsotopy.Examples.isDiffeoRelBoundary_turn`: a turning map that moves only
  interior points of a region is a diffeomorphism of the region that fixes its boundary.
* `ComparisonTheorems.AnnularIsotopy.Examples.isAmbientIsotopyRel_turn`: so is a family of turning maps.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set Complex
open scoped ContDiff

/-- The coordinate of the plane with centre `c` and with the horizontal unit `σ`. -/
noncomputable def ellipticCoord (σ : ℝ) (c z : ℂ) : ℂ := ⟨(z.re - c.re) / σ, z.im - c.im⟩

/-- The map that turns a point with the coordinate `w` by the angle `φ (|w| ^ 2)` about `c`. -/
noncomputable def turn (σ : ℝ) (c : ℂ) (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨c.re + σ * (ellipticCoord σ c z * exp (φ (normSq (ellipticCoord σ c z)) * I)).re,
    c.im + (ellipticCoord σ c z * exp (φ (normSq (ellipticCoord σ c z)) * I)).im⟩

variable {σ : ℝ} {c : ℂ}

/-- In the coordinate `w` with centre `c` the turning map is `w ↦ w exp (i φ (|w| ^ 2))`. -/
theorem ellipticCoord_turn (hσ : σ ≠ 0) (φ : ℝ → ℝ) (z : ℂ) :
    ellipticCoord σ c (turn σ c φ z) =
      ellipticCoord σ c z * exp (φ (normSq (ellipticCoord σ c z)) * I) := by
  apply Complex.ext
  · simp only [turn]
    rw [ellipticCoord]
    simp only
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ]
  · simp only [turn]
    rw [ellipticCoord]
    simp only
    rw [add_sub_cancel_left]

/-- A point is determined by its coordinate. -/
theorem ellipticCoord_injective (hσ : σ ≠ 0) : Function.Injective (ellipticCoord σ c) :=
  fun z w h => by
    have h1 : (z.re - c.re) / σ = (w.re - c.re) / σ := congrArg re h
    have h2 : z.im - c.im = w.im - c.im := congrArg im h
    exact Complex.ext (sub_left_injective ((div_left_inj' hσ).1 h1)) (sub_left_injective h2)

/-- The turning map preserves the norm of the coordinate. -/
theorem normSq_ellipticCoord_turn (hσ : σ ≠ 0) (φ : ℝ → ℝ) (z : ℂ) :
    normSq (ellipticCoord σ c (turn σ c φ z)) = normSq (ellipticCoord σ c z) := by
  rw [ellipticCoord_turn hσ, normSq_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I, one_pow,
    mul_one]

/-- Turning back. -/
theorem turn_neg_turn (hσ : σ ≠ 0) (φ : ℝ → ℝ) (z : ℂ) : turn σ c (-φ) (turn σ c φ z) = z := by
  apply ellipticCoord_injective hσ
  rw [ellipticCoord_turn hσ, normSq_ellipticCoord_turn hσ, ellipticCoord_turn hσ, mul_assoc,
    ← exp_add, ← add_mul, Pi.neg_apply, ofReal_neg, add_neg_cancel, zero_mul, exp_zero, mul_one]

/-- A point that is turned by a multiple of `2 π` is fixed. -/
theorem turn_eq_self (hσ : σ ≠ 0) {φ : ℝ → ℝ} {z : ℂ}
    (h : exp (φ (normSq (ellipticCoord σ c z)) * I) = 1) : turn σ c φ z = z := by
  apply ellipticCoord_injective hσ
  rw [ellipticCoord_turn hσ, h, mul_one]

/-- A complex function is smooth if its real and imaginary parts are. -/
theorem contDiff_complexMk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun z => (⟨f z, g z⟩ : ℂ) := by
  have h : (fun z => (⟨f z, g z⟩ : ℂ)) = fun z => equivRealProdCLM.symm (f z, g z) :=
    funext fun z => by rw [equivRealProdCLM_symm_apply, mk_eq_add_mul_I]
  rw [h]
  exact equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)

/-- The coordinate is a smooth function. -/
theorem contDiff_ellipticCoord (σ : ℝ) (c : ℂ) : ContDiff ℝ ∞ (ellipticCoord σ c) :=
  contDiff_complexMk ((reCLM.contDiff.sub contDiff_const).div_const σ)
    (imCLM.contDiff.sub contDiff_const)

/-- The squared norm is a smooth function on the plane. -/
theorem contDiff_normSq : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
  simp only [normSq_apply]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

/-- The turning map depends smoothly on the time and the point if the angle does. -/
theorem contDiff_turn (σ : ℝ) (c : ℂ) {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) :
    ContDiff ℝ ∞ fun x : ℝ × ℂ => turn σ c (φ x.1) x.2 := by
  have hw : ContDiff ℝ ∞ fun x : ℝ × ℂ => ellipticCoord σ c x.2 :=
    (contDiff_ellipticCoord σ c).comp contDiff_snd
  have hφ' : ContDiff ℝ ∞ fun x : ℝ × ℂ => φ x.1 (normSq (ellipticCoord σ c x.2)) :=
    hφ.comp (contDiff_fst.prodMk (contDiff_normSq.comp hw))
  have h : ContDiff ℝ ∞ fun x : ℝ × ℂ =>
      ellipticCoord σ c x.2 * exp (φ x.1 (normSq (ellipticCoord σ c x.2)) * I) :=
    hw.mul (((ofRealCLM.contDiff.comp hφ').mul contDiff_const).cexp)
  exact contDiff_complexMk (contDiff_const.add (contDiff_const.mul (reCLM.contDiff.comp h)))
    (contDiff_const.add (imCLM.contDiff.comp h))

section Region

variable {A : Set ℂ}

/-- A turning map that moves only interior points of a region maps the region to itself. -/
theorem turn_mapsTo (hσ : σ ≠ 0) {φ : ℝ → ℝ}
    (h : ∀ z, exp (φ (normSq (ellipticCoord σ c z)) * I) = 1 ∨ z ∈ A \ frontier A) :
    MapsTo (turn σ c φ) A A := fun z hz => by
  rcases h z with h1 | h1
  · rwa [turn_eq_self hσ h1]
  · rcases h (turn σ c φ z) with h2 | h2
    · rw [normSq_ellipticCoord_turn hσ] at h2
      rwa [turn_eq_self hσ h2]
    · exact h2.1

/-- A turning map that moves only interior points of a region is a diffeomorphism of the region that
fixes its boundary. -/
theorem isDiffeoRelBoundary_turn (hσ : σ ≠ 0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ z, exp (φ (normSq (ellipticCoord σ c z)) * I) = 1 ∨ z ∈ A \ frontier A) :
    IsDiffeoRelBoundary A (turn σ c φ) (turn σ c (-φ)) where
  contDiff := (contDiff_turn σ c (φ := fun _ => φ) (hφ.comp contDiff_snd)).comp
    (contDiff_prodMk_right (0 : ℝ))
  contDiff_inv := (contDiff_turn σ c (φ := fun _ => -φ) (hφ.neg.comp contDiff_snd)).comp
    (contDiff_prodMk_right (0 : ℝ))
  left_inv := turn_neg_turn hσ φ
  right_inv z := by simpa using turn_neg_turn hσ (-φ) z
  mapsTo := turn_mapsTo hσ h
  mapsTo_inv := turn_mapsTo hσ fun z => (h z).imp_left fun h1 => by
    rw [Pi.neg_apply, ofReal_neg, neg_mul, exp_neg, h1, inv_one]
  eqOn z hz := turn_eq_self hσ ((h z).resolve_right fun h1 => h1.2 hz)

/-- Turning by angles that grow with the time is an isotopy of the plane. -/
theorem isAmbientIsotopyRel_turn (hσ : σ ≠ 0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ z, φ (normSq (ellipticCoord σ c z)) = 0 ∨ z ∈ A \ frontier A) :
    IsotopyExtension.IsAmbientIsotopyRel A fun t => turn σ c fun ρ => t * φ ρ := by
  have h' : ∀ t : ℝ, ∀ z, exp ((t * φ (normSq (ellipticCoord σ c z)) : ℝ) * I) = 1 ∨
      z ∈ A \ frontier A := fun t z => (h z).imp_left fun h1 => by simp [h1]
  refine ⟨contDiff_turn σ c (φ := fun t ρ => t * φ ρ)
    (contDiff_fst.mul (hφ.comp contDiff_snd)), fun z => turn_eq_self hσ (by simp), fun t => ?_⟩
  have hd := isDiffeoRelBoundary_turn hσ (A := A) (contDiff_const.mul hφ) (h' t)
  refine ⟨⟨_, hd.contDiff_inv, hd.left_inv, hd.right_inv⟩, hd.eqOn, hd.mapsTo, fun z hz hz' =>
    hz ?_⟩
  simpa [hd.left_inv z] using hd.mapsTo_inv hz'

end Region

end ComparisonTheorems.AnnularIsotopy.Examples
