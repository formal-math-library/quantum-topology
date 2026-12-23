/-
Homeomorphisms of the plane isotopic to the identity turn circles the positive way.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The angle of a homeomorphism on a rim

A homeomorphism of the plane that ends an isotopy and takes one round disc onto another has on
the rim an angle that increases and gains one turn in one turn: the direction of the image from
the image of a point inside is carried along the isotopy and then along the segment to the centre.

## Main definitions

* `FloerLinks.Transport.polar`: the point with given radius and angle about a centre.

## Main results

* `FloerLinks.Transport.exists_rimAngle`: the angle.
-/

open Set GlFoam FoamCat
open FloerLinks.MorseFlat (discFun mem_frontier_iff_discFun mem_interior_iff_discFun)
open scoped Real

noncomputable section

namespace FloerLinks.Transport

variable {o : ℝ × ℝ} {ρ r : ℝ}

/-- The point with the radius `r` and the angle `θ` about `o`. -/
def polar (o : ℝ × ℝ) (r θ : ℝ) : ℝ × ℝ := (o.1 + r * Real.cos θ, o.2 + r * Real.sin θ)

/-- The point depends continuously on radius and angle. -/
theorem continuous_polar (o : ℝ × ℝ) : Continuous fun q : ℝ × ℝ => polar o q.1 q.2 := by
  unfold polar
  fun_prop

/-- A turn changes nothing. -/
theorem polar_add_two_pi (θ : ℝ) : polar o r (θ + 2 * π) = polar o r θ := by
  simp [polar]

/-- It lies on its rim. -/
theorem polar_mem_frontier (hr : r ≠ 0) (θ : ℝ) : polar o r θ ∈ frontier (roundDisc o r) := by
  rw [mem_frontier_iff_discFun hr]
  simp only [discFun, polar, add_sub_cancel_left]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Points of one rim with one point have angles that differ by turns. -/
theorem exists_int_of_polar_eq (hr : r ≠ 0) {θ θ' : ℝ} (h : polar o r θ = polar o r θ') :
    ∃ k : ℤ, θ = θ' + k * (2 * π) := by
  rw [← Circle.exp_eq_exp]
  simp only [polar, Prod.mk.injEq, add_right_inj, mul_right_inj' hr] at h
  refine Circle.ext (Complex.ext ?_ ?_) <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h.1, h.2]

/-- A vector as a complex number. -/
def toComplex (z : ℝ × ℝ) : ℂ := ⟨z.1, z.2⟩

/-- Vectors are read continuously. -/
theorem continuous_toComplex : Continuous toComplex :=
  Complex.equivRealProdCLM.symm.continuous

/-- Only the zero vector is read as zero. -/
theorem toComplex_ne_zero {z : ℝ × ℝ} (h : z ≠ 0) : toComplex z ≠ 0 := fun e =>
  h (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e))

/-- The direction of a vector, one for the zero vector. -/
def direction (z : ℝ × ℝ) : Circle :=
  if h : z = 0 then 1 else
    ⟨toComplex z / (‖toComplex z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (toComplex_ne_zero h))])⟩

/-- The direction away from zero. -/
theorem coe_direction {z : ℝ × ℝ} (h : z ≠ 0) :
    (direction z : ℂ) = toComplex z / (‖toComplex z‖ : ℂ) := by
  exact congrArg Subtype.val (dif_neg h)

/-- The direction is continuous away from zero. -/
theorem continuous_direction {X : Type*} [TopologicalSpace X] {g : X → ℝ × ℝ} (hg : Continuous g)
    (h0 : ∀ x, g x ≠ 0) : Continuous fun x => direction (g x) := by
  refine continuous_induced_rng.2 ?_
  refine ((continuous_toComplex.comp hg).div (Complex.continuous_ofReal.comp
    (continuous_toComplex.comp hg).norm) fun x => ?_).congr fun x => (coe_direction (h0 x)).symm
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (toComplex_ne_zero (h0 x)))

/-- The vector with radius `r` and angle `θ` points at the angle `θ`. -/
theorem direction_polar (hr : 0 < r) (θ : ℝ) : direction (polar o r θ - o) = Circle.exp θ := by
  have hz : toComplex (polar o r θ - o) = (r : ℂ) * (Circle.exp θ : ℂ) := by
    apply Complex.ext <;>
      simp [toComplex, polar, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hne : polar o r θ - o ≠ 0 := fun e => by
    have h0 := congrArg toComplex e
    rw [hz] at h0
    simp [toComplex, Complex.ext_iff] at h0
    obtain ⟨h1, h2⟩ := h0
    nlinarith [Real.sin_sq_add_cos_sq θ, h1.resolve_left hr.ne', h2.resolve_left hr.ne']
  refine Circle.ext ?_
  rw [coe_direction hne, hz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- A point of a rim is the point of its angle. -/
theorem eq_polar_of_mem_frontier (hr : 0 < r) {z : ℝ × ℝ} (hz : z ∈ frontier (roundDisc o r))
    {θ : ℝ} (hθ : Circle.exp θ = direction (z - o)) : z = polar o r θ := by
  have h : (z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2 = r ^ 2 :=
    sub_eq_zero.1 ((mem_frontier_iff_discFun hr.ne').1 hz)
  have hne : z - o ≠ 0 := fun e => by
    obtain rfl := sub_eq_zero.1 e
    simp only [sub_self] at h
    nlinarith
  have hnorm : ‖toComplex (z - o)‖ = r := by
    rw [Complex.norm_def]
    simp only [Complex.normSq_apply, toComplex, Prod.fst_sub, Prod.snd_sub, ← sq]
    rw [h, Real.sqrt_sq hr.le]
  have e := congrArg (Subtype.val : Circle → ℂ) hθ
  rw [coe_direction hne, hnorm] at e
  have e₁ := congrArg Complex.re e
  have e₂ := congrArg Complex.im e
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, toComplex,
    Complex.div_ofReal_re, Complex.div_ofReal_im] at e₁ e₂
  ext <;> simp [polar, e₁, e₂, mul_div_cancel₀ _ hr.ne']

/-- An angle of a moving family of directions is carried along, keeping its gain in one turn. -/
theorem exists_angle_of_homotopy (H : C(unitInterval × ℝ, Circle))
    (hper : ∀ t θ, H (t, θ + 2 * π) = H (t, θ)) (l : C(ℝ, ℝ))
    (hl : ∀ θ, Circle.exp (l θ) = H (0, θ)) (hshift : ∀ θ, l (θ + 2 * π) = l θ + 2 * π) :
    ∃ l₁ : C(ℝ, ℝ), (∀ θ, Circle.exp (l₁ θ) = H (1, θ)) ∧
      ∀ θ, l₁ (θ + 2 * π) = l₁ θ + 2 * π := by
  have h0 : ∀ θ, H (0, θ) = Circle.exp (l θ) := fun θ => (hl θ).symm
  set Λ := Circle.isCoveringMap_exp.liftHomotopy H l h0
  have hlift : ∀ q, Circle.exp (Λ q) = H q :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H l h0)
  let Λ' : C(unitInterval × ℝ, ℝ) :=
    ⟨fun q => Λ (q.1, q.2 + 2 * π) - 2 * π, (Λ.continuous.comp (by fun_prop)).sub continuous_const⟩
  have heq : Λ' = Λ := by
    refine (Circle.isCoveringMap_exp.eq_liftHomotopy_iff' (H := H) (f := l) (H_0 := h0) Λ').2
      ⟨funext fun q => ?_, fun θ => ?_⟩
    · show Circle.exp (Λ (q.1, q.2 + 2 * π) - 2 * π) = H q
      rw [Circle.exp_sub_two_pi, hlift, hper]
    · show Λ (0, θ + 2 * π) - 2 * π = l θ
      rw [Circle.isCoveringMap_exp.liftHomotopy_zero H l h0, hshift, add_sub_cancel_right]
  refine ⟨⟨fun θ => Λ (1, θ), Λ.continuous.comp (by fun_prop)⟩, fun θ => hlift _, fun θ => ?_⟩
  have e : Λ (1, θ + 2 * π) - 2 * π = Λ (1, θ) := DFunLike.congr_fun heq ((1 : unitInterval), θ)
  show Λ (1, θ + 2 * π) = Λ (1, θ) + 2 * π
  exact le_antisymm (sub_le_iff_le_add.1 e.le) (le_sub_iff_add_le.1 e.ge)

/-- **Angles on rims.**  A homeomorphism ending an isotopy that takes a disc onto a disc turns
the rim the positive way. -/
theorem exists_rimAngle {ρ₀ : ℝ} (h₀ : 0 < ρ₀) (hρ : 0 < ρ) {f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hf : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = f x) {o' : ℝ × ℝ}
    (hfd : f '' roundDisc o ρ₀ = roundDisc o' ρ) :
    ∃ l : ℝ → ℝ, Continuous l ∧ StrictMono l ∧ (∀ θ, l (θ + 2 * π) = l θ + 2 * π) ∧
      ∀ θ, f (polar o ρ₀ θ) = polar o' ρ (l θ) := by
  obtain ⟨ψ, hψ⟩ := hf
  have hψc : Continuous fun q : ℝ × (ℝ × ℝ) => ψ.toFun q.1 q.2 := ψ.2.1
  have hne : ∀ θ, polar o ρ₀ θ ≠ o := fun θ e => by
    have h := polar_mem_frontier h₀.ne' θ (o := o)
    rw [e, mem_frontier_iff_discFun h₀.ne'] at h
    simp [discFun, h₀.ne'] at h
  -- along the isotopy
  have hg₁ : Continuous fun q : unitInterval × ℝ =>
      ψ.toFun q.1 (polar o ρ₀ q.2) - ψ.toFun q.1 o := by
    refine (hψc.comp ((continuous_subtype_val.comp continuous_fst).prodMk ?_)).sub
      (hψc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const))
    exact (continuous_polar o).comp (continuous_const.prodMk continuous_snd)
  have hz₁ : ∀ q : unitInterval × ℝ, ψ.toFun q.1 (polar o ρ₀ q.2) - ψ.toFun q.1 o ≠ 0 :=
    fun q e => hne q.2 ((ψ.toFun q.1).injective (sub_eq_zero.1 e))
  obtain ⟨l₁, hl₁, hs₁⟩ := exists_angle_of_homotopy ⟨_, continuous_direction hg₁ hz₁⟩
    (fun t θ => by simp only [ContinuousMap.coe_mk, polar_add_two_pi]) ⟨id, continuous_id⟩
    (fun θ => by
      simp only [ContinuousMap.coe_mk, id_eq, Icc.coe_zero]
      rw [show ψ.toFun 0 (polar o ρ₀ θ) = _ from ψ.2.2 _, show ψ.toFun 0 o = _ from ψ.2.2 _,
        direction_polar h₀]) fun θ => rfl
  -- along the segment to the centre
  have hrim : ∀ θ, f (polar o ρ₀ θ) ∈ frontier (roundDisc o' ρ) := fun θ => by
    rw [← hfd, ← f.image_frontier]
    exact mem_image_of_mem f (polar_mem_frontier h₀.ne' θ)
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • f o + u • o' ∈ interior (roundDisc o' ρ) :=
    fun u hu => by
    refine (strictConvex_roundDisc o' ρ).convex.interior ?_ ?_ (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 u)
    · rw [← hfd, ← f.image_interior]
      exact mem_image_of_mem f ((mem_interior_iff_discFun h₀.ne').2
        (by simpa [discFun] using pow_pos h₀ 2))
    · exact (mem_interior_iff_discFun hρ.ne').2 (by simpa [discFun] using pow_pos hρ 2)
  have hg₂ : Continuous fun q : unitInterval × ℝ =>
      f (polar o ρ₀ q.2) - ((1 - (q.1 : ℝ)) • f o + (q.1 : ℝ) • o') :=
    (f.continuous.comp ((continuous_polar o).comp (continuous_const.prodMk continuous_snd))).sub
      (by fun_prop)
  have hz₂ : ∀ q : unitInterval × ℝ,
      f (polar o ρ₀ q.2) - ((1 - (q.1 : ℝ)) • f o + (q.1 : ℝ) • o') ≠ 0 := fun q e =>
    disjoint_left.1 disjoint_interior_frontier (hin _ q.1.2) (sub_eq_zero.1 e ▸ hrim q.2)
  obtain ⟨l, hl, hs⟩ := exists_angle_of_homotopy ⟨_, continuous_direction hg₂ hz₂⟩
    (fun t θ => by simp only [ContinuousMap.coe_mk, polar_add_two_pi]) l₁
    (fun θ => by
      rw [hl₁]
      simp only [ContinuousMap.coe_mk, Icc.coe_zero, Icc.coe_one, sub_zero, one_smul, zero_smul,
        add_zero, ← hψ]) hs₁
  have heq : ∀ θ, f (polar o ρ₀ θ) = polar o' ρ (l θ) := fun θ => by
    refine eq_polar_of_mem_frontier hρ (hrim θ) ((hl θ).trans ?_)
    simp
  have hinj : Function.Injective l := fun a b hab => by
    obtain ⟨k, hk⟩ := exists_int_of_polar_eq h₀.ne'
      (f.injective ((heq a).trans ((congrArg _ hab).trans (heq b).symm)))
    have hper : Function.Periodic (fun x => l x - x) (2 * π) := fun x => by
      simp only [hs]
      exact add_sub_add_right_eq_sub _ _ _
    have h1 : l a - a = l b - b := by
      rw [hk]
      exact (Function.Periodic.int_mul hper k) b
    linarith
  have hmono := l.continuous.strictMono_of_inj hinj
  refine ⟨l, l.continuous, hmono.resolve_right fun h => ?_, hs, heq⟩
  have h1 : l (0 + 2 * π) < l 0 := h (show (0 : ℝ) < 0 + 2 * π by positivity)
  rw [hs] at h1
  exact h1.not_ge (le_add_of_nonneg_right (mul_nonneg zero_le_two Real.pi_pos.le))

end FloerLinks.Transport

end
