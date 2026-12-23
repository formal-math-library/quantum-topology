/-
The box series of a braid from the values of the traces at dominant weights.
-/
import Canon.Bridge.Proofs.WRT.PerturbativePSU.DiagonalFormula
import Canon.Bridge.Proofs.WRT.PerturbativePSU.WeylPermutation
import Canon.Lemmas.LieSuper.RationalScalars
import Canon.Lemmas.LieSuper.SlTrace.WeylColours
import Canon.Lemmas.WRT.FormalGaussTransport
import Canon.Lemmas.WRT.GaussianShift.Reflection
import Canon.Lemmas.WRT.PSUWeight.SlMoments

/-!
# The box series of a braid

When the Weyl denominator times the traces of a Gaussian series of open diagrams takes, at the
weight of every dual dominant root weight plus `ρ`, the products of quantum dimensions and
coloured numbers of a braid at `q = exp ħ`, the braid has a box series whose moments are the
weight of the Gaussian integral.

Route: on a wall the traces vanish, elsewhere they have the value at the dominant representative;
so the translate to the box has rational coefficients, the Gaussian factor is the twist, and the
reflection `a ↦ -1 - a` takes the dual weights back.

## Main results

* `WRT.hasBoxSeries_of_traceValues`
-/

noncomputable section

open Finset Matrix Canon CartanDatum LusztigSpecialisation OhtsukiGauss Jacobi SlTrace FormalGauss
open scoped Manifold

namespace WRT

/-- The value of the product of the differences at the Weyl vector. -/
def rhoProduct (n : ℕ) : ℕ :=
  ∏ p ∈ orderedPairs n, ((p.2 : ℕ) - (p.1 : ℕ))

/-- The factor of one colour in the moments of the box series. -/
def boxUnit (m : ℕ) : PowerSeries ℂ :=
  PowerSeries.map (algebraMap ℚ ℂ) expQuotient ^ ((m + 1) * m / 2) *
    PowerSeries.C (((m + 1).factorial : ℂ) * (-1) ^ ((m + 1) * m / 2) *
      ((rhoProduct (m + 1) : ℕ) : ℂ)⁻¹)

/-- The value at the Weyl vector is not zero. -/
theorem rhoProduct_ne_zero (n : ℕ) : rhoProduct n ≠ 0 :=
  prod_ne_zero_iff.2 fun p hp => by
    simp only [orderedPairs, mem_filter, mem_univ, true_and] at hp
    have : (p.1 : ℕ) < p.2 := hp
    omega

/-- The factor of one colour begins with a nonzero number. -/
theorem constantCoeff_boxUnit_ne_zero (m : ℕ) : PowerSeries.constantCoeff (boxUnit m) ≠ 0 := by
  have h1 : PowerSeries.constantCoeff
      (PowerSeries.map (algebraMap ℚ ℂ) expQuotient) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expQuotient,
      map_one]
  rw [boxUnit, map_mul, map_pow, h1, one_pow, one_mul, PowerSeries.constantCoeff_C]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
    (inv_ne_zero (Nat.cast_ne_zero.2 (rhoProduct_ne_zero _)))

/-- The negative of a point of the box is the point at the reflected coordinates. -/
theorem boxPoint_reflect {m : ℕ} {J : Type} (a : J × Fin m → ℤ) (j : J) :
    boxPoint m (fun x => -1 - a x) j = -boxPoint m a j := by
  funext i
  simp only [boxPoint, Pi.neg_apply, Pi.add_apply, TypeA.rootHom_boxMatrix_apply,
    CartanDatum.weylVector]
  by_cases h : 0 < (i : ℕ)
  · rw [dif_pos h, dif_pos h]
    ring
  · rw [dif_neg h, dif_neg h, show ((i : ℕ) : ℤ) = 0 by omega]
    ring

/-- Two ring maps of Laurent polynomials over `ℤ` that agree on the variable agree. -/
theorem eval₂_units_map {S : Type*} [CommRing S] (χ : PowerSeries ℚ →+* S)
    (Y : LaurentPolynomial ℤ) :
    χ (KnotPolynomial.expSubst 1 Y) = LaurentPolynomial.eval₂ (Int.castRingHom S)
      (Units.map (χ : PowerSeries ℚ →* S) (KnotPolynomial.expUnit 1)) Y := by
  induction Y using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T k a =>
    simp only [KnotPolynomial.expSubst, map_mul, LaurentPolynomial.eval₂_T,
      eq_intCast, map_intCast, ← map_zpow]
    rfl

/-- The value of the exponential of a quadratic form. -/
theorem map_eval_expQuadratic {σ : Type*} [Fintype σ] {K : Type*} [Field K] [CharZero K]
    (c a : σ → K) : PowerSeries.map (MvPolynomial.eval a) (expQuadratic c) =
      PowerSeries.rescale (∑ x, 1 / (2 * c x) * a x ^ 2) (PowerSeries.exp K) := by
  rw [expQuadratic, ← PowerSeries.rescale_map, PowerSeries.map_exp, map_sum]
  simp

/-- The value of the exponential of a linear form. -/
theorem map_eval_expLinear {σ : Type*} [Fintype σ] {K : Type*} [Field K] [CharZero K]
    (b a : σ → K) : PowerSeries.map (MvPolynomial.eval a) (expLinear b) =
      PowerSeries.rescale (∑ x, b x * a x) (PowerSeries.exp K) := by
  rw [expLinear, ← PowerSeries.rescale_map, PowerSeries.map_exp, map_sum]
  simp

/-- A change of field of the exponential of a quadratic form. -/
theorem map_map_expQuadratic {σ : Type*} [Fintype σ] (c : σ → ℚ) :
    PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℂ)) (expQuadratic c) =
      expQuadratic fun x => (c x : ℂ) := by
  rw [expQuadratic, expQuadratic, ← PowerSeries.rescale_map, PowerSeries.map_exp, map_sum]
  simp

/-- A change of field of the exponential of a linear form. -/
theorem map_map_expLinear {σ : Type*} [Fintype σ] (b : σ → ℚ) :
    PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℂ)) (expLinear b) =
      expLinear fun x => (b x : ℂ) := by
  rw [expLinear, expLinear, ← PowerSeries.rescale_map, PowerSeries.map_exp, map_sum]
  simp

/-- A change of field of a series without variables. -/
theorem map_map_map_C {σ : Type*} (s : PowerSeries ℚ) :
    PowerSeries.map (MvPolynomial.map (σ := σ) (algebraMap ℚ ℂ))
        (PowerSeries.map MvPolynomial.C s) =
      PowerSeries.map MvPolynomial.C (PowerSeries.map (algebraMap ℚ ℂ) s) := by
  ext1 d
  simp

/-- The moments are finite over `ℚ` when they are over `ℂ`. -/
theorem isSummable_of_map {σ : Type*} [Fintype σ] {R : PowerSeries (MvPolynomial σ ℚ)}
    (h : IsSummable (PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℂ)) R)) : IsSummable R := by
  have key : ∀ d (e : σ →₀ ℕ), (PowerSeries.coeff d R).coeff e ≠ 0 →
      (PowerSeries.coeff d
        (PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℂ)) R)).coeff e ≠ 0 := fun d e he => by
    rw [PowerSeries.coeff_map, MvPolynomial.coeff_map]
    exact (map_ne_zero _).2 he
  exact ⟨fun d e he => h.1 d e (key d e he), fun N => (h.2 N).imp fun D hD e he =>
    hD e (key _ e he)⟩

variable {m k r : ℕ} [NeZero m] {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- **The rational series of the traces on the box**: the values at the dual points. -/
theorem exists_ratSeries_dualPoint {ι : Type*} [Fintype ι]
    (E : ι → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (h : ℕ → MvPolynomial (Colour r × ι) ℂ) (e : J ≃ Colour r) {β : BraidGroup k}
    {f : Fin k → J} {P : (J → Fin m → ℤ) → LaurentPolynomial ℤ} (hP : IsFoldedLaurent β f P)
    (c : ℚ)
    (hW : ∀ w : J → Fin m → ℕ, (∀ j, (fun i => (w j i : ℤ)) ∈
        LinearMap.range (typeA m).weightLattice.rootHom) →
      ∀ t : Colour r × Fin (m + 1 - 1) → ℂ,
        (∀ (x : Colour r) (i : Fin m), (∑ j, t (x, j) * MvPolynomial.cartanVector ℂ i.castSucc j) -
            ∑ j, t (x, j) * MvPolynomial.cartanVector ℂ i.succ j =
          (w (e.symm x) i.rev : ℂ) + 1) →
        ∃ (ζ s : (LaurentSeries ℂ)ˣ) (y : LaurentSeries ℂ),
          s ^ (typeA m).weightDenominator = ζ ∧
          (ζ : LaurentSeries ℂ) ^ 2 = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.exp ℂ) ∧
          IsColouredInvariant (typeA m) ζ s (fun j => WeylModule (typeA m) ζ (w j)) β f y ∧
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.map (MvPolynomial.eval t)
              (PowerSeries.mk fun d => MvPolynomial.weylDenominator ℂ (Colour r) (m + 1) *
                traceColours E (Colour r) (h d))) =
            HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (c : ℂ)) *
              ((∏ j, (typeA m).weylQuantumDimension ζ (w j)) * y)) :
    ∃ R : PowerSeries (MvPolynomial (Colour r × Fin (m + 1 - 1)) ℚ),
      PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℂ)) R =
          PowerSeries.map (MvPolynomial.taylorShift fun _ => (2⁻¹ : ℂ)).toRingHom
            (PowerSeries.mk fun d => MvPolynomial.weylDenominator ℂ (Colour r) (m + 1) *
              traceColours E (Colour r) (h d)) ∧
        ∀ a : Colour r × Fin (m + 1 - 1) → ℤ,
          PowerSeries.map (MvPolynomial.eval fun p => (a p : ℚ)) R = PowerSeries.C c *
            KnotPolynomial.expSubst 1
              (P fun j => -boxPoint m (fun x : J × Fin m => a (e x.1, x.2)) j) := by
  obtain ⟨hPval, hPW, hP0⟩ := hP
  refine (exists_ratSeries_traceColours E h (fun _ => (2⁻¹ : ℂ))
    (fun a => PowerSeries.C c * KnotPolynomial.expSubst 1
      (P fun j => -boxPoint m (fun x : J × Fin m => a (e x.1, x.2)) j)) fun a => ?_).imp
    fun R hR => ⟨hR.1, hR.2.1⟩
  set pt := boxPoint m (fun x : J × Fin m => a (e x.1, x.2)) with hpt
  set μ : J → Fin (m + 1) → ℂ := fun j l =>
    ∑ i : Fin m, ((a (e j, i) : ℂ) + 2⁻¹) * MvPolynomial.cartanVector ℂ l i with hμ
  have hdiff : ∀ j (i : Fin m), μ j i.castSucc - μ j i.succ = (pt j i : ℂ) := fun j i =>
    MvPolynomial.cartanCombination_sub_succ_box (fun i : Fin m => a (e j, i)) i
  have hroot : ∀ j, -pt j - (typeA m).weylVector ∈
      LinearMap.range (typeA m).weightLattice.rootHom := fun j => by
    rw [hpt, ← boxPoint_reflect, boxPoint, add_sub_cancel_left]
    exact LinearMap.mem_range_self _ _
  by_cases hwall : ∃ j, ∃ w ∈ (typeA m).weightLattice.weylGroup,
    (LinearEquiv.det w : ℤ) = -1 ∧ w (-pt j) = -pt j
  · obtain ⟨j, w, hw, hdet, hfix⟩ := hwall
    obtain ⟨l, l', hne, heq⟩ := TypeA.exists_eq_of_weylGroup_fixed hw hdet (hdiff j)
      (neg_injective ((map_neg w _).symm.trans hfix))
    refine Or.inl ⟨e j, l, l', hne, ?_, heq⟩
    rw [hP0 _ j w hw hdet hfix, map_zero, mul_zero]
  · choose g hg w hw hy using fun j =>
      ((TypeA.isNormalisedSimple (m := m)).1.1.exists_weyl_representative
        (hroot j)).resolve_left fun ⟨w, hw⟩ => hwall ⟨j, w, hw⟩
    choose τ hτ using fun j => TypeA.exists_perm_of_mem_weylGroup (inv_mem (hw j))
    choose t ht using fun j => MvPolynomial.exists_cartanCoordinates (K := ℂ)
      fun i : Fin m => (g j i.rev : ℂ) + 1
    have hrev : ∀ (j : J) (i : Fin m),
        μ j (τ j i.castSucc.rev) - μ j (τ j i.succ.rev) = (g j i.rev : ℂ) + 1 := fun j i => by
      have h := hτ j (μ j) (pt j) (hdiff j) i.rev
      have hz : (w j)⁻¹ (pt j) = -((fun i => (g j i : ℤ)) + (typeA m).weylVector) := by
        rw [show pt j = -w j ((fun i => (g j i : ℤ)) + (typeA m).weylVector) by
            rw [← hy j, neg_neg], map_neg, ← LinearEquiv.mul_apply, inv_mul_cancel]
        rfl
      rw [hz] at h
      simp only [Fin.rev_castSucc, Fin.rev_succ]
      simp only [Pi.neg_apply, Pi.add_apply, CartanDatum.weylVector, Int.cast_neg, Int.cast_add,
        Int.cast_one, Int.cast_natCast] at h
      linear_combination -h
    have hperm : ∀ (j : J) (l : Fin (m + 1)),
        μ j (τ j l.rev) = ∑ i : Fin m, t j i * MvPolynomial.cartanVector ℂ l i := fun j l => by
      refine congrFun (MvPolynomial.eq_of_sum_eq_of_sub_succ_eq
        (μ := fun l => μ j (τ j l.rev))
        (ν := fun l => ∑ i : Fin m, t j i * MvPolynomial.cartanVector ℂ l i) ?_ fun i => ?_) l
      · exact ((Equiv.sum_comp (Fin.revPerm.trans (τ j)) (μ j)).trans
          (MvPolynomial.sum_cartanCombination _)).trans
          (MvPolynomial.sum_cartanCombination (t j)).symm
      · rw [hrev, ht]
    refine Or.inr ⟨fun p => t (e.symm p.1) p.2,
      fun x => (τ (e.symm x))⁻¹.trans Fin.revPerm, fun x l => ?_, ?_⟩
    · have h := hperm (e.symm x) ((τ (e.symm x))⁻¹ l).rev
      simp only [Fin.rev_rev, Equiv.Perm.inv_def, Equiv.apply_symm_apply, hμ] at h ⊢
      simpa using h
    · obtain ⟨ζ, s, y, hs, hζ, hy', hval⟩ := hW g hg (fun p => t (e.symm p.1) p.2)
        fun x i => ht (e.symm x) i
      have hPy : P (fun j => -pt j) =
          P (fun j => (fun i => (g j i : ℤ)) + (typeA m).weylVector) :=
        hPW _ _ fun j => ⟨w j, hw j, hy j⟩
      refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) (hval.trans ?_)
      rw [map_mul, map_mul, PowerSeries.map_C, eq_ratCast, hPval g hg ζ s y hs hy', hPy]
      congr 1
      let χ : PowerSeries ℚ →+* LaurentSeries ℂ :=
        (HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map (algebraMap ℚ ℂ))
      refine Eq.trans ?_ (eval₂_units_map χ _).symm
      congr 1
      refine congrArg (LaurentPolynomial.eval₂ _) (Units.ext ?_)
      rw [Units.val_pow_eq_pow_val, hζ, Units.coe_map]
      change _ = χ (PowerSeries.rescale 1 (PowerSeries.exp ℚ))
      rw [PowerSeries.rescale_one, RingHom.id_apply, RingHom.comp_apply, PowerSeries.map_exp]

/-- **The box series from the values of the traces.** -/
theorem hasBoxSeries_of_traceValues (e : J ≃ Colour r) (β : BraidGroup k) (f : Fin k → J)
    {g : J → ℤ} (hg : ∀ j, g j ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ (LieAlgebra.SpecialLinear.sl (Fin (m + 1)) ℂ))
    (hb : ∀ i j, slWeightSeries.form ℂ (m + 1) (b i) (b j) = if i = j then 1 else 0)
    {G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds r))}
    (hG : IsGaussian (Matrix.diagonal fun x => (g (e.symm x) : ℂ)) G)
    (hW : ∀ w : J → Fin m → ℕ, (∀ j, (fun i => (w j i : ℤ)) ∈
        LinearMap.range (typeA m).weightLattice.rootHom) →
      ∀ t : Colour r × Fin (m + 1 - 1) → ℂ,
        (∀ (x : Colour r) (i : Fin m), (∑ j, t (x, j) * MvPolynomial.cartanVector ℂ i.castSucc j) -
            ∑ j, t (x, j) * MvPolynomial.cartanVector ℂ i.succ j =
          (w (e.symm x) i.rev : ℂ) + 1) →
        ∃ (ζ s : (LaurentSeries ℂ)ˣ) (y : LaurentSeries ℂ),
          s ^ (typeA m).weightDenominator = ζ ∧
          (ζ : LaurentSeries ℂ) ^ 2 = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.exp ℂ) ∧
          IsColouredInvariant (typeA m) ζ s (fun j => WeylModule (typeA m) ζ (w j)) β f y ∧
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.map (MvPolynomial.eval t)
              (PowerSeries.mk fun d => MvPolynomial.weylDenominator ℂ (Colour r) (m + 1) *
                traceColours (fun a => (b a).1) (Colour r) (tensorPolynomial ℂ r
                  (isStructureTensor_slStructure b hb) (GradedCompletion.component _ d G)))) =
            HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C ((rhoProduct (m + 1) : ℂ) ^ r)) *
              ((∏ j, (typeA m).weylQuantumDimension ζ (w j)) * y)) :
    HasBoxSeries (m := m) β f g (boxUnit m)
      (slWeightSeries ℂ (m + 1)
        (gaussianIntegral (Matrix.diagonal fun x => (g (e.symm x) : ℂ)) G)) := by
  intro P hP
  obtain ⟨R₀, hR₀, hval₀⟩ := exists_ratSeries_dualPoint (fun a => (b a).1) _ e hP
    ((rhoProduct (m + 1) : ℚ) ^ r) (fun w hw t ht => by
      simpa only [Rat.cast_pow, Rat.cast_natCast] using hW w hw t ht)
  set N := (m + 1) * m / 2 with hN
  have hNn : numPositiveRoots (m + 1) = N := numPositiveRoots_eq (m + 1)
  set gc : Colour r → ℂ := fun x => (g (e.symm x) : ℂ)
  set fQ : Colour r × Fin (m + 1 - 1) → ℤ :=
    fun p => g (e.symm p.1) * ((p.2 : ℕ) + 2).choose 2 with hfQ
  set cQ : Colour r × Fin (m + 1 - 1) → ℚ := fun p => -1 / (2 * (fQ p : ℚ)) with hcQ
  have hf0 : ∀ p, (fQ p : ℚ) ≠ 0 := fun p => Int.cast_ne_zero.2
    (mul_ne_zero (hg _) (Int.natCast_ne_zero.2 (Nat.choose_pos (by omega)).ne'))
  have hcv : (fun p => (cQ p : ℂ)) = cartanVariance gc (m + 1) := funext fun p => by
    rw [cartanVariance, hcQ, hfQ]
    have h2 : (((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) = ((p.2 : ℕ) + 2).choose 2 * 2 := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd, mul_comm]
      rfl
    rw [h2]
    push_cast
    simp only [gc]
    rw [neg_div, neg_div, one_div, mul_inv, mul_inv, div_eq_mul_inv, mul_inv]
    ring
  set R₁ : PowerSeries (MvPolynomial (Colour r × Fin (m + 1 - 1)) ℚ) :=
    PowerSeries.map MvPolynomial.C (PowerSeries.C (((rhoProduct (m + 1) : ℚ) ^ r)⁻¹)) *
      (expQuadratic cQ * expLinear (fun p => -(fQ p : ℚ)) * R₀) with hR₁
  set Q₁ := PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ (r * N)) * R₁ with hQ₁
  set u : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) expQuotient ^ (r * N) *
    PowerSeries.C (((rhoProduct (m + 1) : ℂ) ^ r)⁻¹) with hu
  obtain ⟨hS, hS', hmom⟩ := moments_traceColours b hb (Nat.succ_ne_zero m) (g := gc)
    (fun x => Int.cast_ne_zero.2 (hg _)) hG (fun _ => (2⁻¹ : ℂ)) u
  have hlin : (fun p => (2⁻¹ : ℂ) / cartanVariance gc (m + 1) p) =
      fun p => ((-(fQ p : ℚ) : ℚ) : ℂ) := funext fun p => by
    rw [← hcv]
    have := hf0 p
    simp only [hcQ]
    push_cast
    field_simp
  have hmap : PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℂ)) Q₁ =
      PowerSeries.map MvPolynomial.C
          (u * PowerSeries.X ^ (Fintype.card (Colour r) * numPositiveRoots (m + 1))) *
        (expQuadratic (cartanVariance gc (m + 1)) *
          (expLinear (fun p => (2⁻¹ : ℂ) / cartanVariance gc (m + 1) p) *
          PowerSeries.map (MvPolynomial.taylorShift fun _ => (2⁻¹ : ℂ)).toRingHom
            (PowerSeries.C (MvPolynomial.weylDenominator ℂ (Colour r) (m + 1)) *
              PowerSeries.mk fun d => traceColours (fun a => (b a).1) (Colour r)
                (tensorPolynomial ℂ r (isStructureTensor_slStructure b hb)
                  (GradedCompletion.component _ d G))))) := by
    rw [hlin, ← hcv, hQ₁, hR₁, map_mul, map_mul, map_mul, map_mul, map_map_map_C, map_map_map_C,
      map_map_expQuadratic, map_map_expLinear, hR₀, Fintype.card_fin, hNn, hu,
      show (PowerSeries.mk fun d => MvPolynomial.weylDenominator ℂ (Colour r) (m + 1) *
          traceColours (fun a => (b a).1) (Colour r) (tensorPolynomial ℂ r
            (isStructureTensor_slStructure b hb) (GradedCompletion.component _ d G))) =
        PowerSeries.C (MvPolynomial.weylDenominator ℂ (Colour r) (m + 1)) *
          PowerSeries.mk fun d => traceColours (fun a => (b a).1) (Colour r)
            (tensorPolynomial ℂ r (isStructureTensor_slStructure b hb)
              (GradedCompletion.component _ d G)) from PowerSeries.ext fun d => by
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]]
    simp only [map_pow, map_sub, map_one, PowerSeries.map_exp, map_mul, PowerSeries.map_C,
      PowerSeries.map_X, exp_sub_one_eq, mul_pow]
    rw [eq_ratCast]
    push_cast
    ring
  have hQs : IsSummable Q₁ := isSummable_of_map (hmap ▸ hS)
  have hlinQ : ∀ p, (fQ p : ℚ) = -1 / (2 * cQ p) := fun p => by
    have := hf0 p
    simp only [hcQ]
    field_simp
  obtain ⟨hrefl, hmrefl⟩ := moments_expLinear_mul_reflect (c := cQ)
    (e := fun p => (fQ p : ℚ))
    (fun p => div_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero two_ne_zero (hf0 p))) hlinQ hQs
  set ρ : MvPolynomial (Colour r × Fin (m + 1 - 1)) ℚ →+*
      MvPolynomial (Colour r × Fin (m + 1 - 1)) ℚ :=
    (MvPolynomial.aeval (R := ℚ) fun p => (MvPolynomial.C (-1) - MvPolynomial.X p :
      MvPolynomial (Colour r × Fin (m + 1 - 1)) ℚ)).toRingHom with hρ
  set φ : Colour r × Fin (m + 1 - 1) ≃ J × Fin m := e.symm.prodCongr (Equiv.refl _)
  set ren : MvPolynomial (Colour r × Fin (m + 1 - 1)) ℚ →+* MvPolynomial (J × Fin m) ℚ :=
    (MvPolynomial.rename φ : _ →ₐ[ℚ] MvPolynomial (J × Fin m) ℚ).toRingHom with hren
  have hC : ∀ s : PowerSeries ℚ, PowerSeries.map ren (PowerSeries.map ρ
      (PowerSeries.map MvPolynomial.C s)) = PowerSeries.map MvPolynomial.C s := fun s => by
    ext1 d
    simp [hρ, hren]
  have hcard : Fintype.card J = r := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hQ : PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ (Fintype.card J * N)) *
      PowerSeries.map ren (PowerSeries.map ρ R₁) =
        PowerSeries.map ren (PowerSeries.map ρ Q₁) := by
    have h := map_mul ((PowerSeries.map ren).comp (PowerSeries.map ρ))
      (PowerSeries.map MvPolynomial.C ((PowerSeries.exp ℚ - 1) ^ (r * N))) R₁
    simp only [RingHom.comp_apply, hC] at h
    rw [hQ₁, h, hcard]
  refine ⟨PowerSeries.map ren (PowerSeries.map ρ R₁), ?_, fun a => ?_, ?_⟩
  · rw [hQ]
    exact hrefl.rename φ
  · set a' : Colour r × Fin (m + 1 - 1) → ℤ := fun p => -1 - a (φ p) with ha'
    have hev : PowerSeries.map (MvPolynomial.eval fun x => (a x : ℚ))
        (PowerSeries.map ren (PowerSeries.map ρ R₁)) =
        PowerSeries.map (MvPolynomial.eval fun p => (a' p : ℚ)) R₁ := by
      refine PowerSeries.ext fun d => ?_
      simp only [PowerSeries.coeff_map, hren, hρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.eval_rename, ← MvPolynomial.aeval_eq_eval]
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      congr 2
      funext p
      simp [ha']
    have hP' : (fun j => -boxPoint m (fun x : J × Fin m => a' (e x.1, x.2)) j) =
        boxPoint m a := funext fun j => by
      rw [← boxPoint_reflect]
      congr 1
      funext x
      simp [ha', φ]
    have hC' : ∀ q : ℚ, PowerSeries.map (MvPolynomial.eval fun p => (a' p : ℚ))
        (PowerSeries.map MvPolynomial.C (PowerSeries.C q)) = PowerSeries.C q := fun q => by
      rw [PowerSeries.map_C, PowerSeries.map_C, MvPolynomial.eval_C]
    rw [hev, hR₁, map_mul, map_mul, map_mul, hC', map_eval_expQuadratic, map_eval_expLinear,
      PowerSeries.exp_mul_exp_eq_exp_add, hval₀, hP', map_mul,
      KnotPolynomial.expSubst_T, one_mul]
    have hexp : (∑ p, 1 / (2 * cQ p) * (a' p : ℚ) ^ 2) + ∑ p, -(fQ p : ℚ) * (a' p : ℚ) =
        ((-∑ x : J × Fin m, (g x.1 * ((x.2 : ℕ) + 2).choose 2 * a x ^ 2 +
          g x.1 * ((x.2 : ℕ) + 2).choose 2 * a x) : ℤ) : ℚ) := by
      rw [← Fintype.sum_equiv φ (fun p => fQ p * a (φ p) ^ 2 + fQ p * a (φ p)) _ fun p => rfl,
        ← sum_add_distrib, ← sum_neg_distrib, Int.cast_sum]
      refine sum_congr rfl fun p _ => ?_
      have := hf0 p
      simp only [hcQ, ha']
      push_cast
      field_simp
      ring
    rw [hexp]
    have hr0 : ((rhoProduct (m + 1) : ℚ) ^ r) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (rhoProduct_ne_zero _))
    rw [mul_left_comm, ← mul_assoc (PowerSeries.C _), ← map_mul, inv_mul_cancel₀ hr0, map_one,
      one_mul]
    rfl

  · rw [hQ]
    have hE : (expLinear fun x : J × Fin m =>
        ((g x.1 * ((x.2 : ℕ) + 2).choose 2 : ℤ) : ℚ)) =
        PowerSeries.map ren (expLinear fun p => (fQ p : ℚ)) := by
      rw [expLinear, expLinear, ← PowerSeries.rescale_map, PowerSeries.map_exp, map_sum]
      congr 2
      refine (Fintype.sum_equiv φ _ _ fun p => ?_).symm
      simp [hren, hfQ, φ]
    have hfun : ((fun x : J × Fin m =>
        -1 / (2 * ((g x.1 * ((x.2 : ℕ) + 2).choose 2 : ℤ) : ℚ))) ∘ φ) = cQ := rfl
    rw [hE, ← map_mul, moments_rename, hfun, hmrefl, ← moments_map (algebraMap ℚ ℂ), map_mul,
      hmap, map_map_expLinear, show ((algebraMap ℚ ℂ) ∘ cQ) = cartanVariance gc (m + 1) from
        funext fun p => (eq_ratCast _ _).trans (congrFun hcv p),
      show (fun p => ((fQ p : ℚ) : ℂ)) =
          fun p => -((2⁻¹ : ℂ) / cartanVariance gc (m + 1) p) from
        funext fun p => by rw [congrFun hlin p, Rat.cast_neg, neg_neg], hmom]
    congr 1
    rw [hu, hNn, boxUnit, hcard, mul_pow, ← pow_mul, mul_comm ((m + 1) * m / 2) r, ← hN,
      mul_assoc, mul_assoc, ← map_mul, ← map_pow (PowerSeries.C : ℂ →+* PowerSeries ℂ), ← map_mul]
    congr 2
    rw [Int.cast_prod, ← Equiv.prod_comp e.symm, ← prod_pow, ← prod_inv_distrib]
    have hneg : ∀ x, (-(gc x)⁻¹) ^ N = (-1) ^ N * ((gc x) ^ N)⁻¹ := fun x => by
      rw [neg_pow, inv_pow]
    simp only [hneg, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow, inv_pow]
    ring

end WRT

end
