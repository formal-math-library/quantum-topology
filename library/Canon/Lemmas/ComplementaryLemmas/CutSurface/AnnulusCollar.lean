/-
The two ends of the punctured plane as half-open cylinders.
-/
import Canon.Lemmas.Surface.SpinStructureChart

/-!
# The ends of the annulus

The punctured plane `ℂˣ` is an annulus. Near its end at the origin, and near its end at infinity, it
is a half-open cylinder that the circles around the origin fill up. The two cylinders are disjoint
and closed, and the part of the plane outside them is compact.

## Main definitions

* `ComplementaryLemmas.Annulus.polar`: polar coordinates on the punctured plane.
* `ComplementaryLemmas.Annulus.collar`: the cylinder at an end.

## Main statements

* `ComplementaryLemmas.Annulus.isClosedEmbedding_collar`: the two cylinders are embedded, disjoint, closed.
* `ComplementaryLemmas.Annulus.isCompact_core`: the part outside the open cylinders is compact.
-/

open Set Topology Manifold Manifold.PuncturedTangentBundle
open scoped Manifold ContDiff NNReal

noncomputable section

namespace ComplementaryLemmas.Annulus

/-- The positive number `eᵗ`, as a point of the punctured plane. -/
def radius (t : ℝ) : ℂˣ := Units.mk0 (Real.exp t : ℂ) (by simp)

/-- Polar coordinates `(z, t) ↦ eᵗ z` on the punctured plane. -/
def polar : Circle × ℝ ≃ₜ ℂˣ where
  toFun p := unitsCircleThrough (radius p.2) p.1
  invFun u := (unitsDirection u, Real.log ‖(u : ℂ)‖)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · change unitsDirection _ = _
      rw [unitsDirection_unitsCircleThrough]
      have : unitsDirection (radius p.2) = 1 := by
        apply Circle.ext
        change (Real.exp p.2 : ℂ) / ((‖(Real.exp p.2 : ℂ)‖ : ℝ) : ℂ) = 1
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact div_self (by simp)
      rw [this, mul_one]
    · change Real.log ‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ = p.2
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
  right_inv u := by
    apply Units.ext
    change (Real.exp (Real.log ‖(u : ℂ)‖) : ℂ) * ((u : ℂ) / ((‖(u : ℂ)‖ : ℝ) : ℂ)) = u
    have h : 0 < ‖(u : ℂ)‖ := norm_pos_iff.2 u.ne_zero
    rw [Real.exp_log h, mul_div_cancel₀]
    exact_mod_cast h.ne'
  continuous_toFun := by
    rw [Units.isEmbedding_val₀.continuous_iff]
    change Continuous fun p : Circle × ℝ => (Real.exp p.2 : ℂ) * (p.1 : ℂ)
    fun_prop
  continuous_invFun := by
    refine unitsDirection.continuous.prodMk ?_
    exact Real.continuousOn_log.comp_continuous (continuous_norm.comp Units.continuous_val)
      fun u => (norm_pos_iff.2 u.ne_zero).ne'

/-- Disjoint closed embeddings of finitely many copies of a space form one closed embedding. -/
theorem isClosedEmbedding_sigma {ι X Y : Type*} [Finite ι] [TopologicalSpace X] [TopologicalSpace Y]
    {f : ι → X → Y} (hf : ∀ i, IsClosedEmbedding (f i)) (hd : ∀ i j x y, f i x = f j y → i = j) :
    IsClosedEmbedding fun x : Σ _ : ι, X => f x.1 x.2 := by
  refine .of_continuous_injective_isClosedMap (continuous_sigma fun i => (hf i).continuous) ?_ ?_
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain rfl := hd i j x y h
    exact congrArg _ ((hf i).injective h)
  · intro K hK
    have : (fun x : Σ _ : ι, X => f x.1 x.2) '' K =
        ⋃ i, f i '' ((fun x => (⟨i, x⟩ : Σ _ : ι, X)) ⁻¹' K) := by
      ext y
      simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      (hf i).isClosedMap _ (hK.preimage continuous_sigmaMk)

/-- The logarithm of the radius of the circle `r` in the cylinder at the end `b` of the punctured
plane: the end `true` is at infinity, the end `false` at the origin. -/
def height (b : Bool) (r : ℝ≥0) : ℝ := if b then 1 + r else -(1 + r)

theorem height_inj {b c : Bool} {r s : ℝ≥0} (h : height b r = height c s) : b = c := by
  have hr := r.2
  have hs := s.2
  rcases b <;> rcases c <;> simp only [height, if_true, if_false, Bool.false_eq_true] at h ⊢ <;>
    exfalso <;> change (0 : ℝ) ≤ (r : ℝ) at hr <;> change (0 : ℝ) ≤ (s : ℝ) at hs <;> linarith

theorem isClosedEmbedding_height (b : Bool) : IsClosedEmbedding (height b) := by
  have h : IsClosedEmbedding fun r : ℝ≥0 => 1 + (r : ℝ) :=
    (Homeomorph.addLeft (1 : ℝ)).isClosedEmbedding.comp NNReal.isClosedEmbedding_coe
  cases b
  · exact (Homeomorph.neg ℝ).isClosedEmbedding.comp h
  · exact h

/-- The cylinder at the end `b` of the punctured plane. -/
def collar (b : Bool) (x : Circle × ℝ≥0) : ℂˣ := polar (x.1, height b x.2)

/-- The two cylinders are embedded, disjoint and closed. -/
theorem isClosedEmbedding_collar :
    IsClosedEmbedding fun x : Σ _ : Bool, Circle × ℝ≥0 => collar x.1 x.2 :=
  isClosedEmbedding_sigma
    (fun b => polar.isClosedEmbedding.comp
      (IsClosedEmbedding.id.prodMap (isClosedEmbedding_height b)))
    fun _ _ _ _ h => height_inj (congrArg Prod.snd (polar.injective h))

/-- The part of the punctured plane outside the open cylinders is the closed ring `|log r| ≤ 1`. -/
theorem compl_iUnion_collar :
    (⋃ b, collar b '' {x | 0 < x.2})ᶜ = polar '' (univ ×ˢ Icc (-1) 1) := by
  ext u
  obtain ⟨⟨z, t⟩, rfl⟩ := polar.surjective u
  rw [polar.injective.mem_set_image]
  simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, collar, polar.injective.eq_iff,
    Prod.mk.injEq, mem_prod, mem_univ, true_and, mem_Icc]
  constructor
  · intro h
    by_contra ht
    rw [not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact h ⟨false, (z, ⟨-t - 1, by linarith⟩), by
        rw [← NNReal.coe_pos]; change (0 : ℝ) < -t - 1; linarith, rfl, by
          change -(1 + (-t - 1)) = t; ring⟩
    · exact h ⟨true, (z, ⟨t - 1, by linarith⟩), by
        rw [← NNReal.coe_pos]; change (0 : ℝ) < t - 1; linarith, rfl, by
          change 1 + (t - 1) = t; ring⟩
  · rintro ht ⟨b, x, hx, -, rfl⟩
    rw [← NNReal.coe_pos] at hx
    cases b <;> simp only [height, if_true, if_false, Bool.false_eq_true] at ht <;> linarith

/-- The part of the punctured plane outside the open cylinders is compact. -/
theorem isCompact_core : IsCompact (⋃ b, collar b '' {x | 0 < x.2})ᶜ := by
  rw [compl_iUnion_collar]
  exact (isCompact_univ.prod isCompact_Icc).image polar.continuous

/-- The first circle of each cylinder is smooth. -/
theorem contMDiff_collar (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => collar b (Circle.exp t, 0) :=
  contMDiff_unitsCircleThrough (radius (height b 0))

/-- Its velocity vanishes nowhere. -/
theorem mfderiv_collar_ne_zero (b : Bool) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => collar b (Circle.exp t, 0)) t ≠ 0 :=
  mfderiv_unitsCircleThrough_ne_zero (radius (height b 0)) t

end ComplementaryLemmas.Annulus
