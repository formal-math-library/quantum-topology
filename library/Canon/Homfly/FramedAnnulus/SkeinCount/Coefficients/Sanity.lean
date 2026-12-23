/-
Tests for the coefficient ring of skein-valued curve counts.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Coefficients
import Canon.Homfly.ClosedSkein.Sanity
import Canon.Lemmas.FurtherProofs.SkeinCount.CoreClass

/-!
# Tests for the coefficients of skein-valued counts

The ring has series in `z` and polynomials in `a`, `q ^ (1/2)` is determined by its equation and its
constant term, and the relations of the skein are those of the counts.
-/

namespace SkeinCount.CoefficientsSanity

noncomputable section

open Homfly HahnSeries
open scoped LaurentPolynomial LaurentSeries

/-- The series variable `z`. -/
abbrev zVar : ℚ[T;T⁻¹]⸨X⸩ :=
  single 1 1

/-- The powers of the framing variable are constant series in `z`. -/
lemma framingVar_zpow (n : ℤ) :
    (↑(framingVar ^ n) : ℚ[T;T⁻¹]⸨X⸩) = single 0 (LaurentPolynomial.T n) := by
  have h : ∀ n : ℕ, (↑(framingVar ^ (n : ℤ)) : ℚ[T;T⁻¹]⸨X⸩) =
      single 0 (LaurentPolynomial.T n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, zpow_add_one, Units.val_mul, ih]
      show _ * (single 0 (LaurentPolynomial.T 1) : ℚ[T;T⁻¹]⸨X⸩) = _
      rw [single_mul_single, ← LaurentPolynomial.T_add, add_zero]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h n
  · rw [zpow_neg]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, single_mul_single, ← LaurentPolynomial.T_add]
    simp

/-- The variable `z` is invertible and so is the geometric series `1 - z`, as well as each positive
integer; but `1 - a` is not invertible: the elements are polynomials in `a`. -/
theorem isUnit_iff : IsUnit zVar ∧ IsUnit (1 - zVar) ∧
    (∀ n : ℕ, IsUnit ((n + 1 : ℕ) : ℚ[T;T⁻¹]⸨X⸩)) ∧ ¬ IsUnit (1 - (framingVar : ℚ[T;T⁻¹]⸨X⸩)) := by
  refine ⟨IsUnit.of_mul_eq_one (single (-1) 1) (by rw [single_mul_single]; simp), ?_, fun n => ?_,
    fun h => ?_⟩
  · have h : IsUnit (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℚ)) :=
      PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
    simpa using h.map (ofPowerSeries ℤ (LaurentPolynomial ℚ))
  · have h : IsUnit ((n + 1 : ℕ) : ℚ) := isUnit_iff_ne_zero.2 (by positivity)
    have h1 := h.map ((C : LaurentPolynomial ℚ →+* ℚ[T;T⁻¹]⸨X⸩).comp LaurentPolynomial.C)
    rwa [map_natCast] at h1
  · obtain ⟨y, hy⟩ := h.exists_right_inv
    have h1 := congrArg
      (fun w : ℚ[T;T⁻¹]⸨X⸩ => LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (w.coeff 0)) hy
    have h2 := framingVar_zpow 1
    rw [zpow_one] at h2
    simp only [h2, sub_mul, one_mul, coeff_sub, coeff_single_zero_mul, map_sub, map_mul] at h1
    simp at h1

/-- The variable `a` has infinite order and is constant in `z`. -/
theorem coeff_framingVar_zpow (n k : ℤ) :
    (↑(framingVar ^ n) : ℚ[T;T⁻¹]⸨X⸩).coeff k =
      if k = 0 then LaurentPolynomial.T n else 0 := by
  rw [framingVar_zpow, coeff_single]
  congr

/-- The defining equation and the constant term of `q ^ (1/2)`. -/
theorem rootVar_sub_inv :
    (↑rootVar - ↑rootVar⁻¹ : ℚ[T;T⁻¹]⸨X⸩) = zVar ∧ (rootVar : ℚ[T;T⁻¹]⸨X⸩).coeff 0 = 1 := by
  refine ⟨LowDimensionalTopology.OoguriVafa.halfPower_sub_inv _, ?_⟩
  have h := (LowDimensionalTopology.OoguriVafa.coeff_halfPowerSeries_pow (LaurentPolynomial ℚ) 1).1
  rw [pow_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  exact (ofPowerSeries_apply_coeff (Γ := ℤ) _ 0).trans h

/-- No other invertible series has this equation and this constant term. -/
theorem rootVar_unique (s : ℚ[T;T⁻¹]⸨X⸩ˣ) (h : ↑s - ↑s⁻¹ = zVar)
    (h0 : (s : ℚ[T;T⁻¹]⸨X⸩).coeff 0 = 1) : s = rootVar := by
  obtain ⟨h1, h2⟩ := rootVar_sub_inv
  have h3 : ((s : ℚ[T;T⁻¹]⸨X⸩) - rootVar) * (s + ↑rootVar⁻¹) = 0 := by
    have e1 := s.mul_inv
    have e2 := rootVar.mul_inv
    linear_combination (s : ℚ[T;T⁻¹]⸨X⸩) * (h - h1) + e1 - e2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact Units.ext (sub_eq_zero.1 h4)
  · have h5 := congrArg (fun w : ℚ[T;T⁻¹]⸨X⸩ => w.coeff 0) h4
    have h6 := congrArg (fun w : ℚ[T;T⁻¹]⸨X⸩ => w.coeff 0) h1
    simp only [coeff_add, coeff_sub, h0, h2, coeff_zero, zVar,
      coeff_single_of_ne (zero_ne_one' ℤ)] at h5 h6
    rw [← sub_eq_zero.1 h6, one_add_one_eq_two] at h5
    have h7 := congrArg (fun w : LaurentPolynomial ℚ => w.coeff 0) h5
    norm_num at h7

/-- The series begins with `1 + z / 2 + z² / 8`. -/
theorem coeff_rootVar :
    (rootVar : ℚ[T;T⁻¹]⸨X⸩).coeff 1 = LaurentPolynomial.C (1 / 2) ∧
      (rootVar : ℚ[T;T⁻¹]⸨X⸩).coeff 2 = LaurentPolynomial.C (1 / 8) := by
  obtain ⟨p, hp⟩ : ∃ p : PowerSeries ℚ[T;T⁻¹],
      p = LowDimensionalTopology.OoguriVafa.halfPowerSeries ℚ[T;T⁻¹] := ⟨_, rfl⟩
  have hc : ∀ n : ℕ, (rootVar : ℚ[T;T⁻¹]⸨X⸩).coeff n = PowerSeries.coeff n p := fun n =>
    hp ▸ ofPowerSeries_apply_coeff (Γ := ℤ) _ n
  have h0 : PowerSeries.coeff 0 p = 1 := by
    rw [hp, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa using (LowDimensionalTopology.OoguriVafa.coeff_halfPowerSeries_pow ℚ[T;T⁻¹] 1).1
  have h : p * p = 1 + PowerSeries.X * p := by
    have h1 := LowDimensionalTopology.OoguriVafa.halfPowerSeries_sub_inv ℚ[T;T⁻¹]
    have h2 := (LowDimensionalTopology.OoguriVafa.halfPowerSeries ℚ[T;T⁻¹]).mul_inv
    rw [← hp] at h1 h2
    linear_combination p * h1 + h2
  have h1 := congrArg (PowerSeries.coeff 1) h
  have h2 := congrArg (PowerSeries.coeff 2) h
  rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul] at h1 h2
  simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
    Finset.sum_cons, Finset.sum_singleton, Finset.map_cons, h0, zero_add, one_mul, mul_one,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Nat.succ_eq_add_one, Function.Embedding.refl_apply, PowerSeries.coeff_one, one_ne_zero,
    if_false, Nat.reduceAdd, OfNat.ofNat_ne_zero] at h1 h2
  have hu : LaurentPolynomial.C (1 / 2 : ℚ) + LaurentPolynomial.C (1 / 2) = 1 := by
    rw [← map_add, add_halves, map_one]
  have hu3 : LaurentPolynomial.C (1 / 8 : ℚ) = LaurentPolynomial.C (1 / 2 : ℚ) ^ 3 := by
    rw [← map_pow]
    norm_num
  have e1 : PowerSeries.coeff 1 p = LaurentPolynomial.C (1 / 2) := by
    linear_combination LaurentPolynomial.C (1 / 2 : ℚ) * h1 - PowerSeries.coeff 1 p * hu
  refine ⟨(hc 1).trans e1, (hc 2).trans ?_⟩
  rw [hu3]
  rw [e1] at h2
  linear_combination LaurentPolynomial.C (1 / 2 : ℚ) * h2 -
    (PowerSeries.coeff 2 p + LaurentPolynomial.C (1 / 2 : ℚ) ^ 2) * hu

/-- The coefficients of `framingCoeff m x` are those of `a ^ m` in the coefficients of `x`. -/
lemma coeff_framingCoeff (m k : ℤ) (x : ℚ[T;T⁻¹]⸨X⸩) :
    (framingCoeff m x).coeff k = LaurentPolynomial.C ((x.coeff k).coeff m) :=
  rfl

/-- The coefficients of the powers of `a`. -/
theorem framingCoeff_zpow (m n : ℤ) :
    framingCoeff m ↑(framingVar ^ n) = if n = m then 1 else 0 := by
  ext k l
  rw [coeff_framingCoeff, coeff_framingVar_zpow]
  rcases eq_or_ne k 0 with rfl | hk <;> rcases eq_or_ne n m with rfl | hn <;> simp [*]

/-- Multiplication by a power of `a` shifts the coefficients. -/
theorem framingCoeff_zpow_mul (m n : ℤ) (x : ℚ[T;T⁻¹]⸨X⸩) :
    framingCoeff m (↑(framingVar ^ n) * x) = framingCoeff (m - n) x := by
  ext k l
  rw [framingVar_zpow, coeff_framingCoeff, coeff_framingCoeff, coeff_single_zero_mul,
    LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m - n)
      fun a _ => eq_sub_iff_add_eq'.symm, one_mul]

/-- The coefficients of a sum, and of a product with a series in `z` alone. -/
theorem framingCoeff_add_mul (m : ℤ) (x y : ℚ[T;T⁻¹]⸨X⸩) (f : LaurentSeries ℚ) :
    framingCoeff m (x + y) = framingCoeff m x + framingCoeff m y ∧
      framingCoeff m (f.map LaurentPolynomial.C * x) =
        f.map LaurentPolynomial.C * framingCoeff m x := by
  constructor
  · ext k l
    simp [coeff_framingCoeff]
  · ext k : 2
    rw [coeff_framingCoeff, coeff_mul, coeff_mul_right' x.isPWO_support fun i hi h => hi ?_]
    · have hc : ∀ (a : ℚ) (p : LaurentPolynomial ℚ),
          (LaurentPolynomial.C a * p).coeff m = a * p.coeff m := fun a p => by
        rw [← LaurentPolynomial.smul_eq_C_mul]
        rfl
      simp [coeff_framingCoeff, hc]
    · rw [coeff_framingCoeff, h]
      simp

/-- The coefficients determine an element. -/
theorem framingCoeff_ext (x y : ℚ[T;T⁻¹]⸨X⸩) (h : ∀ m, framingCoeff m x = framingCoeff m y) :
    x = y := by
  ext k m
  have h1 := congrArg (fun w : ℚ[T;T⁻¹]⸨X⸩ => (w.coeff k).coeff 0) (h m)
  simpa [coeff_framingCoeff] using h1

/-- The variable of the skein relation is `z`. -/
lemma skeinVar : (↑rootVar - ↑rootVar⁻¹ : ℚ[T;T⁻¹]⸨X⸩) = zVar :=
  rootVar_sub_inv.1

/-- The relation of a small circle: `z` times the circle is `a - a⁻¹` times the empty link. -/
theorem circle_relation :
    zVar • linkClass (F := Set.univ) ⟨PlaneCircle.circle, PlaneCircle.isSurfaceTangle_circle⟩ =
      (↑framingVar - ↑framingVar⁻¹ : ℚ[T;T⁻¹]⸨X⸩) •
        linkClass (ClosedLink.empty Set.univ) := by
  refine (congrArg (· • linkClass _) skeinVar.symm).trans ?_
  exact (ClosedSkeinSanity.circle_relation 1 framingVar⁻¹ _).1

/-- The skein of the plane is free with the empty link as basis. -/
theorem existsUnique_smul_empty (x : CountSkein Set.univ) :
    ∃! c : ℚ[T;T⁻¹]⸨X⸩, x = c • linkClass (ClosedLink.empty Set.univ) := by
  have hz : IsUnit (↑rootVar - ↑rootVar⁻¹ : ℚ[T;T⁻¹]⸨X⸩) :=
    skeinVar ▸ isUnit_iff.1
  obtain ⟨c, hc⟩ := ClosedSkeinSanity.plane_spanned 1 framingVar⁻¹ _ hz x
  obtain ⟨f, hf⟩ := ClosedSkeinSanity.exists_plane_form 1 framingVar⁻¹ _ hz
  refine ⟨c, hc, fun d hd => ?_⟩
  have h := congrArg f (hd.symm.trans hc)
  rwa [map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h

/-- The crossing relation `L₊ - L₋ = z L₀` for the closures of a positive crossing, a negative one
and two strands without crossing. -/
theorem crossing_relation :
    ∃ Tp Tm Tz : ClosedLink Set.univ,
      Quot.mk _ Tp = AnnulusLoop.braidClass (n := 2) (F := Set.univ) (fun _ _ _ => by simp)
        (Braid.BraidGroup.σ (0 : Fin 1)) ∧
      Quot.mk _ Tm = AnnulusLoop.braidClass (n := 2) (F := Set.univ) (fun _ _ _ => by simp)
        (Braid.BraidGroup.σ (0 : Fin 1))⁻¹ ∧
      Quot.mk _ Tz = AnnulusLoop.braidClass (n := 2) (F := Set.univ) (fun _ _ _ => by simp) 1 ∧
      linkClass Tp - linkClass Tm = zVar • linkClass Tz := by
  obtain ⟨Tp, Tm, Tz, ep, em, ez, h⟩ := ClosedSkeinSanity.crossing_relation 1 framingVar⁻¹
    (↑rootVar - ↑rootVar⁻¹ : ℚ[T;T⁻¹]⸨X⸩)
  refine ⟨Tp, Tm, Tz, ep, em, ez, Eq.trans ?_ (h.trans (congrArg (· • linkClass Tz) skeinVar))⟩
  rw [inv_one, Units.val_one, one_smul, one_smul]

/-- **Framings**: each positive turn of the framing of a knot in three-space is the factor `a`. -/
theorem turn_relation (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (k : ℤ) :
    linkClass (ofFramedLink (K.twist fun _ => k)) =
      (↑(framingVar ^ k) : ℚ[T;T⁻¹]⸨X⸩) • linkClass (ofFramedLink K) := by
  have h := mk_ofFramedLink_twist framingVar⁻¹ (skeinVar ▸ isUnit_iff.1) K k
  rwa [inv_inv] at h

/-- **In the annulus** the core circle is no multiple of the empty link. -/
theorem core_ne_smul_empty (c : ℚ[T;T⁻¹]⸨X⸩) :
    linkClass Annulus.coreCircle ≠ c • linkClass (ClosedLink.empty Annulus.region) := by
  refine mk_coreCircle_ne_smul_empty (skeinVar ▸ isUnit_iff.1) (fun h => ?_) c
  have h1 : framingVar ^ (-2 : ℤ) = framingVar ^ (0 : ℤ) := Units.ext (by
    rw [zpow_zero, zpow_neg, ← inv_zpow]
    exact h)
  have h2 := framingCoeff_zpow (-2) (-2)
  rw [h1, framingCoeff_zpow] at h2
  simp at h2

end

end SkeinCount.CoefficientsSanity
