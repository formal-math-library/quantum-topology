import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianRationality
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.RelatorGluing
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.WickPolynomial

/-!
# The integral does not depend on the representative

Symmetrisation followed by the closing of some strands kills only link relators, and these die
when the legs of their colours are glued in pairs with the weight one between equal colours. For
Gaussians with the matrix `L` this vanishing passes to the weight `-L⁻¹`: the gluing of the
remainders with the weight `∑ εⁱ Lⁱ` vanishes as a series in `ε`, and it is rational in `ε`.

## Main results

* `gaussianIntegralAlong_eq_of_forall_wick_eq`: the Gaussian integral is determined by the
  gluings with the weight one.
* `gaussianIntegralAlong_eq_of_symmetrizeClose_eq`: two representatives of one series on a
  skeleton with circles have the same integral along the circles.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi DiagramSpace

variable {C S : Type} [Fintype S] [DecidableEq S]

section weight

variable {L : Matrix S S ℚ}

/-- The series of the powers of a symmetric matrix is symmetric. -/
theorem powerMatrix_isSymm (hL : L.IsSymm) : (powerMatrix L).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => PowerSeries.ext fun i => ?_
  simp only [powerMatrix, Matrix.of_apply, PowerSeries.coeff_mk]
  exact (hL.pow i).apply a b

/-- The series `M = ∑ εⁱ Lⁱ` solves `M' = M L M`. -/
theorem derivative_powerMatrix (hL : L.IsSymm) (z : Sym2 S) :
    PowerSeries.derivative ℚ (pairEntry (powerMatrix L) z) =
      sandwich L (pairEntry (powerMatrix L)) z := by
  induction z using Sym2.ind with
  | _ x y =>
    have hM := powerMatrix_isSymm hL
    rw [sandwich, Sym2.lift_mk]
    simp only [pairEntry_mk hM]
    ext i
    rw [PowerSeries.coeff_derivative]
    simp only [map_sum, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul, map_add]
    simp only [PowerSeries.coeff_mul, powerMatrix, Matrix.of_apply, PowerSeries.coeff_mk]
    have hterm : ∀ p ∈ Finset.antidiagonal i, (L ^ (i + 1)) x y =
        ∑ a, ∑ b, (L ^ p.1) a x * L a b * (L ^ p.2) b y := by
      intro p hp
      rw [← Finset.mem_antidiagonal.mp hp, show p.1 + p.2 + 1 = p.1 + 1 + p.2 by omega, pow_add,
        pow_succ, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Finset.sum_mul, (hL.pow p.1).apply]
      exact Finset.sum_comm
    have hswap : ∀ p ∈ Finset.antidiagonal i, (L ^ (i + 1)) x y =
        ∑ a, ∑ b, (L ^ p.1) a y * L a b * (L ^ p.2) b x := by
      intro p hp
      rw [← (hL.pow (i + 1)).apply x y, ← Finset.mem_antidiagonal.mp hp,
        show p.1 + p.2 + 1 = p.1 + 1 + p.2 by omega, pow_add, pow_succ, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Finset.sum_mul, (hL.pow p.1).apply]
      exact Finset.sum_comm
    have hsum : (L ^ (i + 1)) x y * ((i : ℚ) + 1) =
        ∑ p ∈ Finset.antidiagonal i, ∑ a, ∑ b, L a b / 2 *
          ((L ^ p.1) a x * (L ^ p.2) b y + (L ^ p.1) a y * (L ^ p.2) b x) := by
      rw [show ((i : ℚ) + 1) = ((Finset.antidiagonal i).card : ℚ) by
        rw [Finset.Nat.card_antidiagonal]; push_cast; rfl, mul_comm, ← nsmul_eq_mul,
        ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [show (L ^ (i + 1)) x y = ((L ^ (i + 1)) x y + (L ^ (i + 1)) x y) / 2 by ring]
      conv_lhs =>
        congr
        · congr
          · rw [hterm p hp]
          · rw [hswap p hp]
      simp only [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

/-- The chain rule along `∑ εⁱ Lⁱ`. -/
theorem derivative_aeval_powerMatrix (hL : L.IsSymm) (Q : MvPolynomial (Sym2 S) ℚ) :
    PowerSeries.derivative ℚ (MvPolynomial.aeval (pairEntry (powerMatrix L)) Q) =
      MvPolynomial.aeval (pairEntry (powerMatrix L))
        (MvPolynomial.mkDerivation ℚ
          (sandwich L (MvPolynomial.X : Sym2 S → MvPolynomial (Sym2 S) ℚ)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p z hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, MvPolynomial.mkDerivation_X,
      MvPolynomial.aeval_X, map_add, map_sandwich, hp, derivative_powerMatrix hL]

/-- The coefficients of a functional of the gluing with the weight `∑ εⁱ Lⁱ`. -/
theorem coeff_aeval_wickPoly (hL : L.IsSymm) (ψ : DiagramSpace ℚ C →ₗ[ℚ] ℚ) (i : ℕ)
    (x : DiagramSpace ℚ (C ⊕ S)) :
    PowerSeries.coeff i (MvPolynomial.aeval (pairEntry (powerMatrix L)) (wickPoly ψ x)) =
      ((i.factorial : ℚ)⁻¹) *
        ψ (DiagramSpace.wick 0 (pairEntry (1 : Matrix S S ℚ)) (halfStruts L ^ i * x)) := by
  induction i generalizing x with
  | zero =>
    have h0 : (fun z => PowerSeries.constantCoeff (pairEntry (powerMatrix L) z)) =
        pairEntry (1 : Matrix S S ℚ) := by
      funext z
      simp [pairEntry, powerMatrix]
    rw [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, ← eval_wickPoly,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h0]
    induction wickPoly ψ x using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p z hp => simp [hp]
  | succ i ih =>
    have h1 := ih (halfStruts L * x)
    rw [wickPoly_halfStruts_mul, ← derivative_aeval_powerMatrix hL, PowerSeries.coeff_derivative,
      ← mul_assoc (halfStruts L ^ i), ← pow_succ] at h1
    rw [eq_div_of_mul_eq (Nat.cast_add_one_ne_zero i) h1, Nat.factorial_succ]
    push_cast
    field_simp

/-- The weight of the integral. -/
theorem gaussianWeight_eq_pairEntry (hL : L.IsSymm) :
    gaussianWeight L = pairEntry (-L⁻¹) := by
  have h : (-L⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hL.eq]
  funext z
  induction z using Sym2.ind with
  | _ a b => rw [gaussianWeight_mk hL, pairEntry_mk h]; rfl

end weight

omit [DecidableEq S] in
/-- A term of the Gaussian of a matrix times a series. -/
theorem component_expStruts_half_mul (L : Matrix S S ℚ) (P : JacobiSeries ℚ (C ⊕ S)) (d : ℕ) :
    GradedCompletion.component _ d
      (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L)) * P) =
      ∑ p ∈ Finset.antidiagonal d, ((p.1.factorial : ℚ)⁻¹) •
        (halfStruts L ^ p.1 * GradedCompletion.component _ p.2 P) := by
  rw [GradedCompletion.component_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.expStruts,
    JacobiSeries.component_exp_ofHomogeneous]
  simp only [map_smul, map_pow, halfStruts, smul_mul_assoc, eq_ratCast, Rat.cast_id]

omit [DecidableEq S] in
/-- In a fixed degree of the result the gluing sees only low degrees of a diagram without struts
between glued colours. -/
theorem wickPoly_eq_zero_of_le (φ : DiagramSpace ℚ C →ₗ[ℚ] ℚ) {n j : ℕ} (hj : 4 * n < j)
    {x : DiagramSpace ℚ (C ⊕ S)} (hx : x ∈ DiagramSpace.degreePart ℚ (C ⊕ S) j)
    (hs : x ∈ substantialPart ℚ (Set.range Sum.inr)) :
    wickPoly (φ.comp (degreeProj n)) x = 0 := by
  refine MvPolynomial.funext fun w => ?_
  have htrunc : degreeTrunc ℚ (C ⊕ S) j x = 0 := by
    simp only [degreeTrunc, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i hi =>
      degreeProj_eq_zero (by have := Finset.mem_range.mp hi; omega) hx
  rw [eval_wickPoly, LinearMap.comp_apply, map_zero, ← degreeProj_wick_degreeTrunc w hj hs,
    htrunc, map_zero, map_zero, map_zero]

omit [Fintype S] [DecidableEq S] in
/-- A series whose coefficients are antidiagonal sums, cut off at the vanishing terms. -/
theorem sum_X_pow_mul_eq_zero {F : ℕ → PowerSeries ℚ} {N : ℕ} (hbig : ∀ j, N ≤ j → F j = 0)
    (h : ∀ d, ∑ p ∈ Finset.antidiagonal d, PowerSeries.coeff p.1 (F p.2) = 0) :
    ∑ j ∈ Finset.range N, PowerSeries.X ^ j * F j = 0 := by
  ext d
  rw [map_sum, map_zero, ← h d, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap_prod_mk, PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_subset (s₁ := (Finset.range N).filter (· ≤ d)) (s₂ := Finset.range (d + 1))
    (fun j hj => by simp at hj ⊢; omega) (fun j hj hj' => by
      rw [hbig j (by simp at hj hj'; omega), map_zero]),
    Finset.sum_filter]

/-- The vanishing of the gluings with the weight `∑ εⁱ Lⁱ`. -/
theorem sum_X_pow_mul_aeval_eq_zero {L : Matrix S S ℚ} (hL : L.IsSymm)
    (φ : DiagramSpace ℚ C →ₗ[ℚ] ℚ) {n N : ℕ} (hN : 4 * n < N) {P : JacobiSeries ℚ (C ⊕ S)}
    (hP : P ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (h : ∀ d, DiagramSpace.wick 0 (pairEntry (1 : Matrix S S ℚ)) (GradedCompletion.component _ d
      (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L)) * P)) = 0) :
    ∑ j ∈ Finset.range N, PowerSeries.X ^ j *
      MvPolynomial.aeval (pairEntry (powerMatrix L))
        (wickPoly (φ.comp (degreeProj n)) (GradedCompletion.component _ j P)) = 0 := by
  refine sum_X_pow_mul_eq_zero (fun j hj => ?_) fun d => ?_
  · rw [wickPoly_eq_zero_of_le φ (by omega) (GradedCompletion.component_mem j P)
      (JacobiSeries.mem_substantial.mp hP j), map_zero]
  · have h1 := congrArg (φ.comp (degreeProj n)) (h d)
    rw [component_expStruts_half_mul, map_sum, map_sum, map_zero] at h1
    simp only [map_smul, smul_eq_mul] at h1
    simp only [coeff_aeval_wickPoly hL]
    exact h1

/-- **The integral of a Gaussian is determined by the gluings with the weight one.** -/
theorem gaussianIntegralAlong_eq_of_forall_wick_eq {L : Matrix S S ℚ} (hdet : L.det ≠ 0)
    {G G₁ : JacobiSeries ℚ (C ⊕ S)} (hG : IsGaussianAlong L G) (hG₁ : IsGaussianAlong L G₁)
    (h : ∀ d, DiagramSpace.wick 0 (pairEntry (1 : Matrix S S ℚ))
        (GradedCompletion.component _ d G) =
      DiagramSpace.wick 0 (pairEntry (1 : Matrix S S ℚ)) (GradedCompletion.component _ d G₁)) :
    gaussianIntegralAlong L G = gaussianIntegralAlong L G₁ := by
  refine GradedCompletion.ext fun n => ?_
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun φ => ?_
  have hPs : gaussianRemainder L G - gaussianRemainder L G₁ ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) := sub_mem hG.2 hG₁.2
  have hseries := sum_X_pow_mul_aeval_eq_zero hG.1 φ (Nat.lt_succ_self (4 * n)) hPs fun d => by
    rw [mul_sub, expStruts_mul_gaussianRemainder, expStruts_mul_gaussianRemainder, map_sub,
      map_sub, sub_eq_zero]
    exact h d
  have hhom := fun j => wickPoly_isHomogeneous φ (n := n)
    (GradedCompletion.component_mem j (gaussianRemainder L G - gaussianRemainder L G₁))
  have hzero := sum_eval_neg_inv_eq_zero hdet (fun j => (hhom j).1) (fun j => (hhom j).2) hseries
  rw [← gaussianWeight_eq_pairEntry hG.1] at hzero
  simp only [eval_wickPoly, LinearMap.comp_apply, map_sub, Finset.sum_sub_distrib] at hzero
  rw [gaussianIntegralAlong_eq_wick hG.1, gaussianIntegralAlong_eq_wick hG.1,
    JacobiSeries.component_wick _ hG.2 (Nat.lt_succ_self (4 * n)),
    JacobiSeries.component_wick _ hG₁.2 (Nat.lt_succ_self (4 * n)), map_sub]
  refine Eq.trans ?_ hzero
  simp only [JacobiSeries.truncation, map_sum]

variable [Fintype C] [DecidableEq C]

/-- Symmetrisation followed by the closing of the colours in `S` kills only combinations that
die when the legs of these colours are glued with the weight one between equal colours. -/
theorem wick_ofOpenSpace_eq_zero_of_symmetrizeClose_eq_zero
    {x : TangleSpace ℚ (fun _ : C ⊕ S => SiteKind.asterisk)}
    (hx : symmetrizeClose (Sum.isRight : C ⊕ S → Bool) x = 0) :
    DiagramSpace.wick 0 (pairEntry (1 : Matrix S S ℚ)) (ofOpenSpace (C ⊕ S) x) = 0 := by
  have hker := ker_closeStrands_comp_symmetrization_le (k := ℚ)
    (Finset.univ : Finset (C ⊕ S)).toList (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
    (skeletonKinds (Sum.isRight : C ⊕ S → Bool)) (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
    symmetrization_univ_bijective.1
    (fun z => by cases h : z.isRight <;> simp [skeletonKinds, h])
    (Finset.univ.image Sum.inr)
    (fun z hz => by
      rcases z with c | s
      · simp [skeletonKinds] at hz
      · simp)
    (fun _ _ => rfl) (LinearMap.mem_ker.mpr hx)
  suffices hle : (⨆ z ∈ Finset.univ.image (Sum.inr : S → C ⊕ S),
      allLinkRelators (k := ℚ) (fun _ : C ⊕ S => SiteKind.asterisk) z) ≤
        LinearMap.ker ((DiagramSpace.wick 0 (pairEntry (1 : Matrix S S ℚ))).comp
          (ofOpenSpace (C ⊕ S))) from hle hker
  refine iSup₂_le fun z hz y hy => ?_
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hz
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  refine wick_ofOpenSpace_eq_zero_of_mem_allLinkRelators 0 _ (fun t ht => ?_) hy
  rw [pairEntry_mk Matrix.isSymm_one, Matrix.one_apply_ne ht.symm]

/-- **The integral along closed components does not depend on the representative**: two series of
open diagrams with the same symmetrisation closed along `S`, both Gaussian along `S` with one
invertible matrix, have the same integral. -/
theorem gaussianIntegralAlong_eq_of_symmetrizeClose_eq {L : Matrix S S ℚ} (hdet : L.det ≠ 0)
    {G G₁ : GradedCompletion.space
      (TangleSpace.degreePart ℚ (fun _ : C ⊕ S => SiteKind.asterisk))}
    (hG : IsGaussianAlong L (ofOpenSeries (C ⊕ S) G))
    (hG₁ : IsGaussianAlong L (ofOpenSeries (C ⊕ S) G₁))
    (h : ∀ d, symmetrizeClose (Sum.isRight : C ⊕ S → Bool) (G.1 d) =
      symmetrizeClose (Sum.isRight : C ⊕ S → Bool) (G₁.1 d)) :
    gaussianIntegralAlong L (ofOpenSeries (C ⊕ S) G) =
      gaussianIntegralAlong L (ofOpenSeries (C ⊕ S) G₁) := by
  refine gaussianIntegralAlong_eq_of_forall_wick_eq hdet hG hG₁ fun d => sub_eq_zero.mp ?_
  rw [component_ofOpenSeries, component_ofOpenSeries, ← map_sub, ← map_sub]
  exact wick_ofOpenSpace_eq_zero_of_symmetrizeClose_eq_zero (by rw [map_sub, h d, sub_self])

end FiniteTypeFoundations

end
