/-
The bands along the parallels of the handles, and the twists along them and along the tubes.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleTube

/-!
# Twists along the tubes and along the parallels

The parallel of each handle is closed through the square between its feet.  The closed curves at
the depths `|v| ≤ 1/24`, each a half circle over the handle with the segment under it, fill a
band.  One turn along the tube, or along the band, gives a homeomorphism of `F_g` fixing the rim.

## Main results

* `FiniteTypeFoundations.handleBand`: the bands.
* `FiniteTypeFoundations.exists_tubeTurn`, `exists_bandTurn`: the two twists.
-/

open Set Topology
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- The depths of the band. -/
abbrev BandDepth : Type :=
  Icc (-(1 / 24) : ℝ) (1 / 24)

/-- Half the length of the segment at depth `v` between the feet. -/
def bandRadius (v : ℝ) : ℝ :=
  1 / 4 - √(1 / 144 - v ^ 2)

theorem sq_le_of_bandDepth (v : BandDepth) : (v : ℝ) ^ 2 ≤ 1 / 576 := by
  nlinarith [v.2.1, v.2.2]

theorem bandRadius_bounds (v : BandDepth) :
    1 / 6 ≤ bandRadius v ∧ bandRadius v < 1 / 4 ∧
      (bandRadius v - 1 / 4) ^ 2 + (v : ℝ) ^ 2 = (1 / 12) ^ 2 := by
  have hv := sq_le_of_bandDepth v
  have h0 : (0 : ℝ) < 1 / 144 - (v : ℝ) ^ 2 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> unfold bandRadius
  · have : √(1 / 144 - (v : ℝ) ^ 2) ≤ 1 / 12 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_nonneg (v : ℝ)]
    linarith
  · linarith [Real.sqrt_pos.2 h0]
  · rw [show (1 / 4 - √(1 / 144 - (v : ℝ) ^ 2) - 1 / 4) ^ 2 = √(1 / 144 - (v : ℝ) ^ 2) ^ 2 by ring,
      Real.sq_sqrt h0.le]
    ring

/-- The point of the band of handle `i` of direction `ζ` at depth `v`. -/
def bandPoint (i : Fin g) (ζ : Circle) (v : ℝ) : Space :=
  handlePoint i (bandRadius v * (ζ : ℂ).re) v (bandRadius v * max 0 (ζ : ℂ).im)

theorem continuous_bandPoint (i : Fin g) :
    Continuous fun p : Circle × BandDepth => bandPoint i p.1 p.2 := by
  unfold bandPoint handlePoint bandRadius; fun_prop

theorem handleCoord_bandPoint (i : Fin g) (ζ : Circle) (v : ℝ) :
    handleCoord g i (bandPoint i ζ v) = bandRadius v * (ζ : ℂ).re := by
  rw [bandPoint, handleCoord_handlePoint, sub_self, add_zero]

theorem abs_handleCoord_bandPoint (i : Fin g) (ζ : Circle) (v : BandDepth) :
    |handleCoord g i (bandPoint i ζ v)| ≤ bandRadius v := by
  rw [handleCoord_bandPoint, abs_mul,
    abs_of_nonneg (by linarith [(bandRadius_bounds v).1] : 0 ≤ bandRadius (v : ℝ))]
  exact mul_le_of_le_one_right (by linarith [(bandRadius_bounds v).1])
    ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe ζ))

theorem circle_sq (ζ : Circle) : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe ζ
  rw [Complex.normSq_apply] at this
  linarith

theorem bandPoint_mem (i : Fin g) (ζ : Circle) (v : BandDepth) :
    bandPoint i ζ v ∈ standardSurface g := by
  obtain ⟨hR, hR', hsq⟩ := bandRadius_bounds v
  have hX := abs_handleCoord_bandPoint i ζ v
  refine ⟨(abs_zero_lt_one (i := i) (by linarith)).le, ?_, ?_, ?_⟩
  · show |(v : ℝ)| ≤ 1
    exact abs_le.2 ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
  · show 0 ≤ bandRadius (v : ℝ) * max 0 (ζ : ℂ).im
    exact mul_nonneg (by linarith) (le_max_left _ _)
  rcases le_or_gt (ζ : ℂ).im 0 with h | h
  · refine Or.inl ⟨by show bandRadius (v : ℝ) * _ = 0; rw [max_eq_left h, mul_zero], fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · rw [coreDistSq, show bandPoint j ζ v 2 = 0 by
        show bandRadius (v : ℝ) * _ = 0; rw [max_eq_left h, mul_zero], zero_pow two_ne_zero,
        add_zero, Real.sqrt_sq_eq_abs]
      show _ ≤ _ + (v : ℝ) ^ 2
      nlinarith
    · exact (lt_coreDistSq_of_ne hji (by linarith)).le
  · refine Or.inr ⟨i, ?_⟩
    rw [coreDistSq, handleCoord_bandPoint, show bandPoint i ζ v 2 = bandRadius v * (ζ : ℂ).im by
      show bandRadius (v : ℝ) * _ = _; rw [max_eq_right h.le], mul_pow, mul_pow, ← mul_add,
      circle_sq, mul_one, Real.sqrt_sq (by linarith)]
    exact hsq

/-- The bands of all the handles. -/
def handleBand (g : ℕ) : C(Fin g × Circle × BandDepth, standardSurface g) where
  toFun p := ⟨bandPoint p.1 p.2.1 p.2.2, bandPoint_mem _ _ _⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_prod_of_discrete_left.2 fun i => continuous_bandPoint i) _

theorem handleBand_injective (g : ℕ) : Function.Injective (handleBand g) := by
  rintro ⟨i, ζ, v⟩ ⟨j, η, w⟩ e
  have e' : bandPoint i ζ v = bandPoint j η w := congrArg Subtype.val e
  have hij : i = j := by
    by_contra hne
    have h1 := one_le_abs_handleCoord_add hne (bandPoint i ζ v)
    have h2 := abs_handleCoord_bandPoint i ζ v
    have h3 := abs_handleCoord_bandPoint j η w
    rw [← e'] at h3
    linarith [(bandRadius_bounds v).2.1, (bandRadius_bounds w).2.1]
  subst hij
  have hv : v = w := Subtype.ext (congrArg (fun q : Space => q 1) e' :)
  subst hv
  have hR : bandRadius (v : ℝ) ≠ 0 := by linarith [(bandRadius_bounds v).1]
  have hre := congrArg (handleCoord g i) e'
  rw [handleCoord_bandPoint, handleCoord_bandPoint] at hre
  have hre := mul_left_cancel₀ hR hre
  have him := mul_left_cancel₀ hR (congrArg (fun q : Space => q 2) e' :)
  refine Prod.ext rfl (Prod.ext (Circle.ext (Complex.ext hre ?_)) rfl)
  have h1 := circle_sq ζ
  have h2 := circle_sq η
  rw [← hre] at h2
  have hsq : (ζ : ℂ).im ^ 2 = (η : ℂ).im ^ 2 := by linarith
  change max 0 (ζ : ℂ).im = max 0 (η : ℂ).im at him
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h
  · rw [h] at him
    rcases le_total 0 (η : ℂ).im with h' | h'
    · rw [max_eq_left (neg_nonpos.2 h'), max_eq_right h'] at him
      rw [h, ← him, neg_zero]
    · rw [max_eq_right (neg_nonneg.2 h'), max_eq_left h'] at him
      rw [h, neg_eq_zero.1 him, neg_zero]

/-- The part of `F_g` outside the open bands. -/
def offBand (g : ℕ) : Set (standardSurface g) :=
  {x | ∀ i, 1 / 24 ≤ |(x : Space) 1| ∨
    1 / 4 ≤ √(handleCoord g i (x : Space) ^ 2 + (x : Space) 2 ^ 2)}

theorem isClosed_offBand (g : ℕ) : IsClosed (offBand g) := by
  have hc : ∀ k, Continuous fun x : standardSurface g => (x : Space) k := fun k =>
    (EuclideanSpace.proj (k : Fin 3)).continuous.comp continuous_subtype_val
  have hh : ∀ i, Continuous fun x : standardSurface g => handleCoord g i (x : Space) := fun i =>
    (continuous_handleCoord i).comp continuous_subtype_val
  rw [offBand, ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (hc 1).abs).union
    (isClosed_le continuous_const (((hh i).pow 2).add ((hc 2).pow 2)).sqrt)

/-- A point of a band is outside the open bands only on its two edges. -/
theorem eq_of_handleBand_mem_offBand {i : Fin g} {ζ : Circle} {v : BandDepth}
    (h : handleBand g (i, ζ, v) ∈ offBand g) : |(v : ℝ)| = 1 / 24 := by
  refine le_antisymm (abs_le.2 v.2) ((h i).resolve_right ?_)
  rw [not_le, Real.sqrt_lt' (by norm_num)]
  show handleCoord g i (bandPoint i ζ v) ^ 2 + (bandRadius (v : ℝ) * max 0 (ζ : ℂ).im) ^ 2 < _
  rw [handleCoord_bandPoint, mul_pow, mul_pow, ← mul_add]
  have h1 : max 0 (ζ : ℂ).im ^ 2 ≤ (ζ : ℂ).im ^ 2 := by
    rcases le_total 0 (ζ : ℂ).im with h | h <;> simp [h, sq_nonneg]
  have hR := bandRadius_bounds v
  calc bandRadius (v : ℝ) ^ 2 * ((ζ : ℂ).re ^ 2 + max 0 (ζ : ℂ).im ^ 2)
      ≤ bandRadius (v : ℝ) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [circle_sq ζ]) (sq_nonneg _)
    _ < (1 / 4) ^ 2 := by rw [mul_one]; exact pow_lt_pow_left₀ hR.2.1 (by linarith) two_ne_zero

theorem range_handleBand_union_offBand (g : ℕ) : range (handleBand g) ∪ offBand g = univ := by
  refine eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun hx => ?_
  simp only [offBand, mem_ofPred_eq, not_forall, not_or, not_le] at hx
  obtain ⟨i, hy, hr⟩ := hx
  set q : Space := (x : Space)
  set v : BandDepth := ⟨q 1, (abs_le.1 hy.le).1, (abs_le.1 hy.le).2⟩
  obtain ⟨hR, hR', hsq⟩ := bandRadius_bounds v
  have hX : |handleCoord g i q| ≤ √(handleCoord g i q ^ 2 + q 2 ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h0 : (0 : ℝ) < bandRadius (q 1) := lt_of_lt_of_le (by norm_num) hR
  have hother : ∀ j, j ≠ i → (1 / 12 : ℝ) ^ 2 < coreDistSq g j q := fun j hj =>
    lt_coreDistSq_of_ne hj (by linarith)
  by_cases hz : q 2 = 0
  · have hfoot : (1 / 12 : ℝ) ^ 2 ≤ coreDistSq g i q := by
      rcases x.2.2.2.2 with ⟨-, h⟩ | ⟨j, hj⟩
      · exact h i
      · rcases eq_or_ne j i with rfl | hji
        · exact hj.ge
        · exact absurd hj (hother j hji).ne'
    have hle : |handleCoord g i q| ≤ bandRadius (q 1) := by
      rw [coreDistSq, hz, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs] at hfoot
      by_contra hc
      push Not at hc
      nlinarith [show (bandRadius (q 1) - 1 / 4) ^ 2 + q 1 ^ 2 = (1 / 12) ^ 2 from hsq]
    set c := handleCoord g i q / bandRadius (q 1) with hc
    have hc1 : |c| ≤ 1 := by rw [hc, abs_div, abs_of_pos h0, div_le_one h0]; exact hle
    have hn : ‖(⟨c, -√(1 - c ^ 2)⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith [sq_abs c, abs_nonneg c])]
    refine ⟨(i, ⟨⟨c, -√(1 - c ^ 2)⟩, by simpa [Submonoid.unitSphere] using hn⟩, v), Subtype.ext ?_⟩
    show bandPoint i _ (q 1) = q
    conv_rhs => rw [← handlePoint_handleCoord i q]
    rw [bandPoint]
    congr 1
    · show bandRadius (q 1) * c = _
      rw [hc, mul_div_cancel₀ _ h0.ne']
    · show bandRadius (q 1) * max 0 (-√(1 - c ^ 2)) = _
      rw [max_eq_left (neg_nonpos.2 (Real.sqrt_nonneg _)), mul_zero, hz]
  · obtain ⟨j, hj⟩ : ∃ j, coreDistSq g j q = (1 / 12) ^ 2 :=
      x.2.2.2.2.resolve_left fun h => hz h.1
    obtain rfl : j = i := not_not.1 fun hji => (hother j hji).ne' hj
    set r := √(handleCoord g j q ^ 2 + q 2 ^ 2) with hr'
    have hrR : r = bandRadius (q 1) := by
      have h1 : (r - 1 / 4) ^ 2 = (bandRadius (q 1) - 1 / 4) ^ 2 := by
        linarith [show (r - 1 / 4) ^ 2 + q 1 ^ 2 = (1 / 12) ^ 2 from hj,
          show (bandRadius (q 1) - 1 / 4) ^ 2 + q 1 ^ 2 = (1 / 12) ^ 2 from hsq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
      · linarith
      · exfalso; linarith [show bandRadius (q 1) < 1 / 4 from hR']
    have hr0 : 0 < r := hrR ▸ h0
    have hsq' : r ^ 2 = handleCoord g j q ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
    have hn : ‖(⟨handleCoord g j q / r, q 2 / r⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      field_simp
      linarith
    refine ⟨(j, ⟨⟨handleCoord g j q / r, q 2 / r⟩, by simpa [Submonoid.unitSphere] using hn⟩, v),
      Subtype.ext ?_⟩
    show bandPoint j _ (q 1) = q
    conv_rhs => rw [← handlePoint_handleCoord j q]
    rw [bandPoint]
    congr 1
    · show bandRadius (q 1) * (handleCoord g j q / r) = _
      rw [← hrR, mul_div_cancel₀ _ hr0.ne']
    · show bandRadius (q 1) * max 0 (q 2 / r) = _
      rw [max_eq_right (div_nonneg x.2.2.2.1 hr0.le), ← hrR, mul_div_cancel₀ _ hr0.ne']

/-- **One turn along every tube**, growing from the right foot to the left one. -/
theorem exists_tubeTurn (g : ℕ) :
    ∃ A : standardSurface g ≃ₜ standardSurface g, (∀ x ∈ flatPart g, A x = x) ∧
      ∀ (i : Fin g) (t : I) (ζ : Circle),
        A (handleTube g (i, t, ζ)) = handleTube g (i, t, ζ * Circle.exp (2 * π * t)) := by
  let e : Fin g × I × Circle ≃ₜ Fin g × I × Circle :=
    { toFun := fun p => (p.1, p.2.1, p.2.2 * Circle.exp (2 * π * p.2.1))
      invFun := fun p => (p.1, p.2.1, p.2.2 * Circle.exp (-(2 * π * p.2.1)))
      left_inv := fun p => by simp [mul_assoc]
      right_inv := fun p => by simp [mul_assoc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨A, hA, hA'⟩ := exists_homeomorph_of_moved (handleTube g).continuous
    (handleTube_injective g) (isClosed_flatPart g) (range_handleTube_union_flatPart g) e
    fun p hp => by
      rcases (handleTube_mem_flatPart_iff p.1 p.2.1 p.2.2).1 hp with h | h <;>
        refine Prod.ext rfl (Prod.ext rfl ?_) <;>
        show p.2.2 * Circle.exp (2 * π * p.2.1) = p.2.2 <;> simp [h]
  exact ⟨A, hA', fun i t ζ => hA (i, t, ζ)⟩

/-- **One turn along every band**, growing from the back edge to the front one. -/
theorem exists_bandTurn (g : ℕ) :
    ∃ B : standardSurface g ≃ₜ standardSurface g, (∀ x ∈ offBand g, B x = x) ∧
      ∀ (i : Fin g) (ζ : Circle) (v : BandDepth), B (handleBand g (i, ζ, v)) =
        handleBand g (i, ζ * Circle.exp (2 * π * (12 * v + 1 / 2)), v) := by
  let e : Fin g × Circle × BandDepth ≃ₜ Fin g × Circle × BandDepth :=
    { toFun := fun p => (p.1, p.2.1 * Circle.exp (2 * π * (12 * p.2.2 + 1 / 2)), p.2.2)
      invFun := fun p => (p.1, p.2.1 * Circle.exp (-(2 * π * (12 * p.2.2 + 1 / 2))), p.2.2)
      left_inv := fun p => by simp [mul_assoc]
      right_inv := fun p => by simp [mul_assoc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨B, hB, hB'⟩ := exists_homeomorph_of_moved (handleBand g).continuous
    (handleBand_injective g) (isClosed_offBand g) (range_handleBand_union_offBand g) e
    fun p hp => by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show p.2.1 * Circle.exp (2 * π * (12 * p.2.2 + 1 / 2)) = p.2.1
      rcases (abs_eq (by norm_num)).1 (eq_of_handleBand_mem_offBand hp) with h | h <;> rw [h] <;>
        norm_num
  exact ⟨B, hB', fun i ζ v => hB (i, ζ, v)⟩

end FiniteTypeFoundations
