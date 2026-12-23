/-
The Witten-Reshetikhin-Turaev invariant of the Poincaré sphere at every root of unity as a finite
sum.
-/
import Canon.Bridge.Proofs.WRT.UnifiedValue
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Braid.FramedMarkov
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ColoredJones.TrefoilCyclotomic
import Canon.Lemmas.HabiroRing.ShiftedPochhammer
import Canon.Lemmas.Kirby.ClosureSurgery
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.WRT.HomologySphereValue
import Canon.Lemmas.WRT.PoincareElement

/-!
# The invariant of the Poincaré sphere at a root of unity

The Poincaré sphere is surgery with framing `-1` on the left-handed trefoil.  The coloured Jones
function of this trefoil has Habiro's cyclotomic expansion, so the unified invariant is the
series `∑_k q^k (q^{k+1}; q)_{k+1} / (1 - q)`, and at a root of unity `ζ` of order `k` the
invariant `τ` satisfies `ζ (ζ - 1) τ = W(ζ)` for the finite sum
`W(ζ) = -ζ ∑_{n < k} ζ^n ∏_{j = n+1}^{2n+1} (1 - ζ^j)`.

## Main results

* `Kirby.IsSurgery.isIntegralHomologySphere`: surgery on a knot with framing `± 1` gives an
  integral homology sphere.
* `EichlerIntegral.hasExpansion_leftTrefoil`: the cyclotomic expansion of the trefoil.
* `EichlerIntegral.isUnifiedSurgeryValue_poincare`: the series is the unified invariant.
* `EichlerIntegral.isHomologySphereValue_leftTrefoil_iff`: the values of the invariant on surgery
  on the standard left-handed trefoil.
-/

noncomputable section

open Metric Finset
open scoped Manifold ContDiff LaurentPolynomial

namespace Kirby

/-- Surgery on a knot with framing `1` or `-1` gives an integral homology sphere. -/
theorem IsSurgery.isIntegralHomologySphere
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (h : IsSurgery L M o)
    (hf : L.framing 0 = 1 ∨ L.framing 0 = -1) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨-, T, hT, e, -⟩ := id h
  have : T2Space M := by
    have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
    exact e.symm.t2Space
  obtain ⟨E⟩ := Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T e
  rw [hT 0, show (L.framing 0).natAbs = 1 by rcases hf with hf | hf <;> rw [hf] <;> rfl] at E
  exact ⟨h.finrank_eq, inferInstance, h.compactSpace, inferInstance, h.connectedSpace,
    E.toEquiv.subsingleton⟩

end Kirby

namespace Braid

/-- The closed braid of a word with the vertical field, a knot, has framing number the exponent
sum of the braid. -/
theorem IsClosedBraid.framingNumber_eq_exponentSum {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : IsClosedBraid w K.toLink)
    (hb : K.IsBlackboard) :
    K.toPeriodOneFramed.framingNumber (0 : Fin 1) =
      Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) := by
  obtain ⟨f, hf⟩ := id hK
  have hD := hf.isProjectionOf_planeDiagram
  rw [hD.framingNumber_eq_finsum hb, ← hK.writhe_eq_exponentSum hD]
  refine finsum_mem_congr (Set.Subset.antisymm
    (Diagram.PlaneDiagram.overCrossings_subset _ _ _) ?_) fun _ _ => rfl
  rintro q ⟨i, j, s, t, hi, hj, hne⟩
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  by_cases ho : hf.planeDiagram.IsOver 0 s
  · exact ⟨s, t, hi, hj, ho, (hf.planeDiagram.isOver_xor (hi.trans hj.symm) hne).1 ho⟩
  · exact ⟨t, s, hj, hi, not_not.1 fun h =>
      ho ((hf.planeDiagram.isOver_xor (hi.trans hj.symm) hne).2 h), ho⟩

end Braid

namespace EichlerIntegral

open Polynomial WRT ColoredJones

/-- The word `σ₀⁻³ σ₁ σ₂ σ₃` on five strands, whose closed braid is a left-handed trefoil with
blackboard framing `0`. -/
abbrev trefoilWord : List (Fin (5 - 1) × Bool) :=
  [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)]

/-- The term of the series of the Poincaré sphere is `q^k` times the shifted product. -/
theorem poincareSphereTerm_eq (k : ℕ) :
    HabiroRingB.poincareSphereTerm k = X ^ k * HabiroRingB.shiftedPochhammer k := by
  rw [HabiroRingB.poincareSphereTerm, HabiroRingB.shiftedPochhammer, mul_assoc]
  congr 2
  exact prod_congr rfl fun j _ => by rw [show k + 1 + j + 1 = k + 2 + j by omega]

/-- The value at a root of unity `ζ` of the series of the Poincaré sphere, times `ζ (ζ - 1)`:
the finite sum `-ζ ∑_n ζ^n ∏_{j = n+1}^{2n+1} (1 - ζ^j)`, cut at any index not below the
order. -/
theorem mul_eval_poincareSphereSeries {ζ : ℂ} (hζ : IsOfFinOrder ζ) {N : ℕ}
    (hN : orderOf ζ ≤ N) :
    ζ * (ζ - 1) * HabiroRingB.eval ζ hζ HabiroRingB.poincareSphereSeries =
      -ζ * ∑ n ∈ range N, ζ ^ n * ∏ j ∈ Icc (n + 1) (2 * n + 1), (1 - ζ ^ j) := by
  rw [HabiroRingB.eval_poincareSphereSeries hζ hN, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h := congrArg (aeval ζ) (HabiroRingB.one_sub_X_mul_poincareSphereTerm k)
  simp only [map_mul, map_sub, map_one, aeval_X, map_prod, map_pow] at h
  have hI : ∏ j ∈ Icc (k + 1) (2 * k + 1), (1 - ζ ^ j) =
      ∏ j ∈ range (k + 1), (1 - ζ ^ (k + j + 1)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    exact prod_congr (by congr 1; omega) fun j _ => by rw [show k + 1 + j = k + j + 1 by omega]
  rw [hI]
  linear_combination (-ζ) * h

/-- The product `{a+k}{a+k-1}⋯{a-k}` is `{a}` times the products `{a+j}{a-j}` for `1 ≤ j ≤ k`. -/
theorem balancedFallingProd_eq_centered {R : Type*} [CommRing R] (v : Rˣ) (a : ℤ) (k : ℕ) :
    balancedFallingProd v (a + k) (2 * k + 1) =
      balancedNum v a * ∏ j ∈ range k,
        (balancedNum v (a + ((j : ℤ) + 1)) * balancedNum v (a - ((j : ℤ) + 1))) := by
  induction k with
  | zero => simp [balancedFallingProd]
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, balancedFallingProd, balancedFallingProd,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ']
    push_cast
    ring_nf

/-- At `T = A⁻¹` the bracket `{j}` of the coloured Jones function is `-{j}` for `v = A²`. -/
theorem eval₂_bracketVariable_inv_brace (j : ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹ (brace j) =
      -balancedNum (bracketVariable ^ 2) j := by
  simp only [brace, map_sub, LaurentPolynomial.eval₂_T, balancedNum, inv_zpow', neg_neg,
    ← zpow_natCast bracketVariable 2, ← zpow_mul, neg_sub]
  push_cast
  ring_nf

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}

/-- The coefficients of the cyclotomic expansion of the left-handed trefoil with framing `0`. -/
def trefoilCoefficient (p : Fin 1 → ℕ) : ℤ[T;T⁻¹] :=
  Canon.quantumSquare (toLaurent (HabiroRingB.poincareSphereTerm (p 0))) *
    LaurentPolynomial.T (-(Canon.twistExponent (p 0) : ℤ))

/-- The closed braid of `σ₀⁻³ σ₁ σ₂ σ₃` with the vertical field has Habiro's cyclotomic
expansion of the left-handed trefoil. -/
theorem hasExpansion_leftTrefoil (hK : Braid.IsClosedBraid trefoilWord K.toLink)
    (hb : K.IsBlackboard) : HasExpansion K trefoilCoefficient := by
  intro N n hn
  have hcyc : ∀ k k', (Braid.strandPerm trefoilWord).SameCycle k k' := by decide
  have hJ : IsColoredJonesFunction K fun n => quantumTraceB trefoilWord fun _ => n 0 := by
    obtain ⟨f, hf⟩ := id hK
    exact ⟨5, trefoilWord, K, fun _ => 0, hK, hb, Knot.FramedLink.IsotopicB.refl K,
      fun k k' => iff_of_true rfl (hcyc k k'),
      fun k => exists_apply_eq_of_isClosedBraidFrom hf (hcyc (f 0) k), fun _ => rfl⟩
  have hlink : linkFunction K = _ :=
    ((IsColoredJonesFunction.existsUnique K).choose_spec.2 _ hJ).symm
  have hq : quantumTraceB trefoilWord (fun _ : Fin 5 => n 0 + 1) =
      QuantumGroup.qInt v ((n 0 + 1 : ℕ) : ℤ) * ∑ k ∈ range (n 0 + 1),
        (-1) ^ k * LaurentPolynomial.T (-(2 * ((k : ℤ) * ((k : ℤ) + 3)))) *
          ∏ j ∈ range k, brace (((n 0 + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
            brace (((n 0 + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) := by
    have h0 : wordExponent trefoilWord = 0 := by decide
    rw [quantumTrace_const_eq_framed,
      ← show unnormalized (n 0 + 1) 5 trefoilWord = framed (n 0 + 1) 5 trefoilWord by
        rw [unnormalized, h0, mul_zero, LaurentPolynomial.T_zero, one_mul],
      unnormalized_succ (n 0 + 1) 4 trefoilWord, normalized_leftTrefoil_zero_writhe_eq_sum_brace]
  have hsum : ∀ G : (Fin 1 → ℕ) → ℤ[T;T⁻¹],
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 1 => range N), G p = ∑ k ∈ range N, G fun _ => k :=
    fun G => Finset.sum_nbij' (fun p => p 0) (fun k _ => k)
      (fun p hp => Fintype.mem_piFinset.1 hp 0) (fun k hk => Fintype.mem_piFinset.2 fun _ => hk)
      (fun p _ => funext fun i => by rw [Subsingleton.elim i 0]) (fun _ _ => rfl)
      fun p _ => congrArg G (funext fun i => by rw [Subsingleton.elim i 0])
  rw [classValue, hlink]
  beta_reduce
  rw [hq, hsum, map_mul]
  simp only [Fin.prod_univ_one]
  rw [← Finset.sum_subset (range_mono (Nat.succ_le_of_lt (hn 0)))
    (fun k _ hk => by rw [Canon.cyclotomicBasis_eq_zero_of_lt _ (by simpa using hk), mul_zero]),
    map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  set v : (RatFunc ℚ)ˣ := bracketVariable ^ 2 with hv
  have hv' : (v : RatFunc ℚ) = (bracketVariable : RatFunc ℚ) ^ 2 :=
    Units.val_pow_eq_pow_val _ _
  have h1 : balancedNum v 1 ≠ 0 :=
    QuantumSl2.balancedNum_ne_zero _ not_isOfFinOrder_bracketVariable_sq one_ne_zero
  have hqInt : LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
      (QuantumGroup.qInt ColoredJones.v ((n 0 + 1 : ℕ) : ℤ)) =
        balancedNum v ((n 0 + 1 : ℕ) : ℤ) / balancedNum v 1 := by
    have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹)
      (brace_eq_qInt ((n 0 + 1 : ℕ) : ℤ))
    rw [map_mul, show (LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) = brace 1 by
      rw [brace]; norm_num, eval₂_bracketVariable_inv_brace,
      eval₂_bracketVariable_inv_brace] at h
    field_simp
    linear_combination h
  set d := k * (3 * k + 5) / 2 with hd
  set e := Canon.twistExponent k with he
  have he2 : 2 * e = k * (k + 3) := Nat.mul_div_cancel' (even_iff_two_dvd.1 (by
    rcases Nat.even_or_odd k with h | h
    · exact h.mul_right _
    · exact (Nat.even_add.2 (iff_of_false (Nat.not_even_iff_odd.2 h) (by decide))).mul_left _))
  have hd2 : 2 * d = k * (3 * k + 5) := Nat.mul_div_cancel' (even_iff_two_dvd.1 (by
    rcases Nat.even_or_odd k with h | h
    · exact h.mul_right _
    · obtain ⟨m, rfl⟩ := h
      exact Even.mul_left ⟨3 * m + 4, by ring⟩ _))
  have he3 : 3 * e = 2 * k + d := by nlinarith
  set S := aeval ((v : RatFunc ℚ) ^ 2) (HabiroRingB.shiftedPochhammer k) with hS
  set cb := Canon.cyclotomicBasis v k (n 0) with hcb
  have hB : balancedFallingProd v (((n 0 + 1 : ℕ) : ℤ) + k) (2 * k + 1) =
      cb * balancedFallingProd v ((2 * k + 1 : ℕ) : ℤ) (k + 1) := by
    have hF : ∀ a j, balancedFallingProd v a j = Canon.qBraceProd v a j := fun _ _ => rfl
    have hadd := Canon.qBraceProd_add v ((2 * k + 1 : ℕ) : ℤ) (k + 1) k
    rw [show k + 1 + k = 2 * k + 1 by ring,
      show ((2 * k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = k by push_cast; ring] at hadd
    rw [hF, hF, hcb, Canon.cyclotomicBasis, show ((n 0 + 1 : ℕ) : ℤ) + k =
      ((n 0 + k + 1 : ℕ) : ℤ) by push_cast; ring, Canon.qBraceProd_eq_qBinom_mul, hadd]
    ring
  have hD := HabiroRingB.balancedFallingProd_mul_pow_eq v k
  rw [← hd] at hD
  have halg : Ring.toIntAlgebra (RatFunc ℚ) = RatFunc.instAlgebraOfPolynomial ℚ ℤ :=
    Subsingleton.elim _ _
  rw [halg, ← hS] at hD
  have hC := balancedFallingProd_eq_centered v ((n 0 + 1 : ℕ) : ℤ) k
  have hT : LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
      (LaurentPolynomial.T (-(2 * ((k : ℤ) * ((k : ℤ) + 3))))) =
        (v : RatFunc ℚ) ^ (2 * e) := by
    rw [LaurentPolynomial.eval₂_T, inv_zpow', neg_neg, hv', ← pow_mul, he2,
      Units.val_zpow_eq_zpow_val, ← zpow_natCast]
    push_cast
    ring_nf
  have hcoef : quantumVariableEval (trefoilCoefficient fun _ => k) =
      (v : RatFunc ℚ) ^ (2 * k) * S / (v : RatFunc ℚ) ^ e := by
    rw [trefoilCoefficient, ← he, map_mul, ← RingHom.comp_apply quantumVariableEval,
      ← quantumQEval, quantumQEval_toLaurent, poincareSphereTerm_eq, map_mul, map_pow, aeval_X,
      quantumVariableEval_T, zpow_neg, zpow_natCast, ← hv, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val v, ← div_eq_mul_inv, hS, hv', ← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  simp only [map_mul, map_pow, map_neg, map_one, map_prod, hT, hqInt, hcoef,
    eval₂_bracketVariable_inv_brace, neg_mul_neg, Canon.map_cyclotomicBasis,
    map_quantumVariableEval, ← hv, ← hcb]
  have hvne : (v : RatFunc ℚ) ≠ 0 := v.ne_zero
  have hX := hC.symm.trans hB
  have hV : (v : RatFunc ℚ) ^ (2 * e) * (v : RatFunc ℚ) ^ e =
      (v : RatFunc ℚ) ^ (2 * k) * (v : RatFunc ℚ) ^ d := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hsgn : ((-1 : RatFunc ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  field_simp
  refine mul_right_cancel₀ (pow_ne_zero d hvne) ?_
  linear_combination ((-1) ^ k * (v : RatFunc ℚ) ^ (2 * e) * (v : RatFunc ℚ) ^ e *
      (v : RatFunc ℚ) ^ d) * hX +
    ((-1) ^ k * (v : RatFunc ℚ) ^ (2 * e) * (v : RatFunc ℚ) ^ e * cb) * hD +
    ((-1) ^ k * (-1) ^ k * balancedNum v 1 * S * cb) * hV +
    (balancedNum v 1 * S * cb * (v : RatFunc ℚ) ^ (2 * k) * (v : RatFunc ℚ) ^ d) * hsgn

/-- On surgery with framing `-1` on the closed braid of `σ₀⁻³ σ₁ σ₂ σ₃`, a left-handed
trefoil, the series of the Poincaré sphere is the value of Habiro's formula. -/
theorem isUnifiedSurgeryValue_poincare (hK : Braid.IsClosedBraid trefoilWord K.toLink)
    (hb : K.IsBlackboard) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    (hs : Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsUnifiedSurgeryValue M o HabiroRingB.poincareSphereSeries := by
  choose Q hQ using HabiroRingB.qPochhammer_dvd_poincareSphereTerm
  refine ⟨hs.isIntegralHomologySphere (Or.inr rfl), 1, _,
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => Or.inr rfl⟩, hs, K, fun _ => 1,
    ⟨Knot.Link.IsotopicB.refl _, fun i => ?_, fun _ => rfl⟩, ?_⟩
  · rw [Subsingleton.elim i 0]
    refine (K.component 0).isSelfLinkingNumber_iff_framingNumber.2 ?_
    rw [Knot.FramedLink.component_zero, hK.framingNumber_eq_exponentSum hb]
    decide
  have hg : ∀ p : Fin 1 → ℕ,
      Canon.quantumSquare (toLaurent (Q (p 0)) * Canon.qPochhammer (LaurentPolynomial.T 1)
        (univ.sup p)) = trefoilCoefficient p *
          ∏ i, Canon.twistCoefficient (-(1 : ℤˣ)) (p i) := fun p => by
    rw [show (univ : Finset (Fin 1)).sup p = p 0 by simp, Fin.prod_univ_one,
      show Canon.qPochhammer (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) (p 0) =
        toLaurent (HabiroRingB.qPochhammer (p 0)) by
          rw [HabiroRingB.qPochhammer_eq_other, Canon.map_qPochhammer, toLaurent_X],
      ← map_mul toLaurent, mul_comm (Q _), ← hQ, trefoilCoefficient, Canon.twistCoefficient,
      mul_assoc]
    rw [Units.val_neg, Units.val_one, neg_neg, one_pow, map_one, one_mul, neg_one_mul, neg_neg,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
  convert isCompletedJonesValue_series (hasExpansion_leftTrefoil hK hb) hg using 1
  refine HabiroRingB.ext fun N => ?_
  rw [← HabiroRingB.proj_toOther N (HabiroRingB.toOther.symm _), RingEquiv.apply_symm_apply,
    Canon.HabiroRing.proj_series]
  refine (HabiroRingB.proj_poincareSphereSeries N).trans ((map_sum _ _ _).trans
    (sum_congr rfl fun k _ => ?_))
  have hfil : (Fintype.piFinset fun _ : Fin 1 => range (k + 1)).filter
      (fun p => univ.sup p = k) = {fun _ => k} := by
    ext p
    simp only [mem_filter, Fintype.mem_piFinset, Finset.mem_range, mem_singleton]
    refine ⟨fun h => funext fun i => by simpa [Subsingleton.elim i 0] using h.2,
      fun h => by subst h; simp⟩
  have hmap : Canon.HabiroRing.mapLaurent (toLaurent (Q k)) =
      HabiroRingB.toOther (HabiroRingB.ofPolynomial (Q k)) := by
    rw [← laurentToHabiro_toLaurent, laurentToHabiro, RingHom.comp_apply]
    exact (RingEquiv.apply_symm_apply _ _).symm
  rw [hfil, sum_singleton, hmap, HabiroRingB.proj_toOther, hQ k, map_mul, mul_comm]
  exact congrArg₂ (· * ·) (HabiroRingB.proj_ofPolynomial N (Q k)).symm
    (congrArg (Ideal.Quotient.mk _) (HabiroRingB.qPochhammer_eq_other k))

section Surgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- On the surgery with framing `-1` on the left-handed trefoil, for a root of unity `ζ ≠ 1` the
values `τ` of the invariant `τ_ζ` are the solution of
`ζ (ζ - 1) τ = -ζ ∑_n ζ^n ∏_{j = n+1}^{2n+1} (1 - ζ^j)`. -/
theorem isHomologySphereValue_poincare_iff
    (hK : Braid.IsClosedBraid trefoilWord K.toLink) (hb : K.IsBlackboard)
    (hs : Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o)
    {ζ : ℂ} (hζ : IsOfFinOrder ζ) (h1 : ζ ≠ 1) (τ : ℂ) :
    IsHomologySphereValue ζ M o τ ↔ ζ * (ζ - 1) * τ =
      -ζ * ∑ n ∈ range (orderOf ζ), ζ ^ n * ∏ j ∈ Icc (n + 1) (2 * n + 1), (1 - ζ ^ j) := by
  have hord : 2 ≤ orderOf ζ := by
    have h0 := orderOf_pos_iff.2 hζ
    have h2 : orderOf ζ ≠ 1 := fun h => h1 (orderOf_eq_one_iff.1 h)
    omega
  have hne : ζ * (ζ - 1) ≠ 0 := mul_ne_zero (hζ.isUnit.ne_zero) (sub_ne_zero.2 h1)
  have hU := isUnifiedSurgeryValue_poincare hK hb hs
  rw [isHomologySphereValue_iff_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf ζ) hord,
    ← mul_eval_poincareSphereSeries hζ le_rfl, mul_right_inj' hne]
  constructor
  · rintro ⟨-, A, hprim, hA, h⟩
    exact (hU.isValue_iff ζ hζ A hA hprim τ).1 h
  · intro h
    obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq hζ
    exact ⟨hU.1, A, hprim, hA, (hU.isValue_iff ζ hζ A hA hprim τ).2 h⟩

/-- A blackboard-framed closed braid of the word `σ₀⁻³ σ₁ σ₂ σ₃`, isotopic to the standard
left-handed trefoil. -/
theorem exists_closedBraid_isotopic_leftTrefoil :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid trefoilWord K.toLink ∧ K.IsBlackboard ∧
        K.toLink.IsotopicB Knot.leftTrefoil := by
  have hex : ∀ k : Fin 5, ∃! _j : Fin 1, (Braid.strandPerm trefoilWord).SameCycle 0 k := fun k =>
    ⟨0, (by decide : ∀ k : Fin 5, (Braid.strandPerm trefoilWord).SameCycle 0 k) k,
      fun j _ => Subsingleton.elim j 0⟩
  have hL := Braid.ClosedBraid.isClosedBraid_closedBraid trefoilWord (fun _ => 0) hex
  refine ⟨Braid.upright _ hL.isBraided, hL, Braid.isBlackboard_upright _ _,
    Knot.Link.equivalent_iff_isotopic.1
      ((Braid.ClosedBraid.isClosure_of_isClosedBraid hL).equivalent ?_)⟩
  have step : ∀ {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) Knot.leftTrefoil →
        Braid.IsClosure (Braid.BraidGroup.mk (m + 2)
          (FreeGroup.mk (ColoredJones.stabWord w true))) Knot.leftTrefoil := fun {m} w h => by
    rw [ColoredJones.mk_stabWord]
    exact h.stabilise (Fin.last m) rfl true
  exact step (m := 3) _ (step (m := 2) _ (step (m := 1) _
    ColoredJones.isClosure_mk_inv_cube_leftTrefoil))

/-- On every result of surgery with framing `-1` on the standard left-handed trefoil, for a root
of unity `ζ ≠ 1` the values `τ` of the invariant `τ_ζ` are the solution of
`ζ (ζ - 1) τ = -ζ ∑_n ζ^n ∏_{j = n+1}^{2n+1} (1 - ζ^j)`. -/
theorem isHomologySphereValue_leftTrefoil_iff
    (hs : Kirby.IsSurgery (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o)
    {ζ : ℂ} (hζ : IsOfFinOrder ζ) (h1 : ζ ≠ 1) (τ : ℂ) :
    IsHomologySphereValue ζ M o τ ↔ ζ * (ζ - 1) * τ =
      -ζ * ∑ n ∈ range (orderOf ζ), ζ ^ n * ∏ j ∈ Icc (n + 1) (2 * n + 1), (1 - ζ ^ j) := by
  obtain ⟨K, hK, hb, hiso⟩ := exists_closedBraid_isotopic_leftTrefoil
  exact isHomologySphereValue_poincare_iff hK hb (hs.of_isotopicB
    (Kirby.isotopicB_of_isotopicB_toLink (Knot.Link.isotopic_toSphere_iff.2 hiso.symm) _)) hζ h1 τ

end Surgery

end EichlerIntegral
