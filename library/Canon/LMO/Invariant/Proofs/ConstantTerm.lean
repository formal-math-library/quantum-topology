import Canon.Aarhus.Proofs.Assembly.Class
import Canon.Aarhus.Proofs.ClosedValue
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Lemmas.FurtherNotions.GraphCoproduct.Omega
import Canon.Lemmas.FurtherNotions.GraphCoproduct.PolynomialMaps
import Canon.Lemmas.FurtherNotions.GraphCoproduct.Truncate
import Canon.Lemmas.Tangle.Closure.Existence
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The constant terms of the elements `Ω_n`

The value of `j_n` beside the exponential of a quadratic with matrix `Λ` begins with `det(-Λ)^n`
times the constant term of the diagram: this is clear for an invertible quadratic, and both sides
are polynomials in the quadratic. Every framed link is the closure of a string link, whose
symmetrised integral is Gaussian with the linking matrix of the link. So `Ω_n(L)` begins with the
`n`-th power of the order of the first homology, or with zero if this is infinite. As the elements
`Ω_n(L)` are group-like, the parts of `Ω_n(L)` of degree less than `n` are multiples of those of the
elements before it.

## Main results

* `FurtherNotions.GraphCoproduct.truncate_sum_closedValue`: the constant term for a series.
* `FurtherNotions.GraphCoproduct.truncate_zero_omega`: the constant term of `Ω_n(L)`.
* `FurtherNotions.GraphCoproduct.truncate_omega`: the parts of lower degree.
-/

open scoped Manifold
open Jacobi Jacobi.GaussianParts

noncomputable section

namespace FurtherNotions.GraphCoproduct

section Value

open Polynomial

variable {K : Type} [Field K] [CharZero K] {p : ℕ}

/-- The class of `j_n` of a diagram beside the exponential of a quadratic, cut off at the power
`N`. -/
def gaussianValue (N n : ℕ) (Λ : Matrix (Colour p) (Colour p) K) :
    TangleSpace K (colourKinds p) →ₗ[K] Space.Truncated K n :=
  ∑ e ∈ Finset.range N, algebraMap ℚ K ((e.factorial : ℚ)⁻¹) •
    (closedValue K p n ∘ₗ LinearMap.mulRight K (quadratic Λ ^ e))

/-- The value as a sum. -/
theorem gaussianValue_apply (N n : ℕ) (Λ : Matrix (Colour p) (Colour p) K)
    (u : TangleSpace K (colourKinds p)) :
    gaussianValue N n Λ u = ∑ e ∈ Finset.range N, algebraMap ℚ K ((e.factorial : ℚ)⁻¹) •
      closedValue K p n (u * quadratic Λ ^ e) := by
  simp [gaussianValue]

omit [CharZero K] in
/-- The quadratic depends linearly on its matrix. -/
theorem quadratic_add_smul_one (Λ : Matrix (Colour p) (Colour p) K) (t : K) :
    quadratic (Λ + t • 1) = quadratic Λ + t • quadratic 1 := by
  simp only [quadratic, Matrix.add_apply, Matrix.smul_apply, add_smul, Finset.sum_add_distrib,
    smul_add, smul_assoc, Finset.smul_sum, smul_comm t]

omit [CharZero K] in
/-- The determinant is a polynomial in the quadratic. -/
theorem eval_charpoly_neg (Λ : Matrix (Colour p) (Colour p) K) (t : K) :
    (-Λ).charpoly.eval t = (Λ + t • 1).det := by
  rw [Matrix.eval_charpoly, sub_neg_eq_add, add_comm, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal]

/-- The value is a polynomial in the quadratic. -/
theorem gaussianValue_mem_polynomialMaps (N n : ℕ) (Λ : Matrix (Colour p) (Colour p) K)
    (u : TangleSpace K (colourKinds p)) :
    (fun t => gaussianValue N n (Λ + t • 1) u) ∈ polynomialMaps K (Space.Truncated K n) := by
  have hq : (fun t : K => quadratic (Λ + t • 1)) ∈ polynomialMaps K _ := by
    have h := add_mem (const_mem_polynomialMaps (k := K) (quadratic Λ))
      (pow_smul_mem_polynomialMaps (k := K) 1 (quadratic (1 : Matrix (Colour p) (Colour p) K)))
    refine Set.mem_of_eq_of_mem (funext fun t => ?_) h
    rw [quadratic_add_smul_one, Pi.add_apply, pow_one]
  have hpow : ∀ e : ℕ, (fun t : K => quadratic (Λ + t • 1) ^ e) ∈ polynomialMaps K _ := fun e => by
    induction e with
    | zero => simpa using const_mem_polynomialMaps (k := K) (1 : TangleSpace K (colourKinds p))
    | succ e ih =>
      refine Set.mem_of_eq_of_mem (funext fun t => ?_)
        (map₂_mem_polynomialMaps (LinearMap.mul K (TangleSpace K (colourKinds p))) ih hq)
      exact pow_succ _ _
  refine Set.mem_of_eq_of_mem (funext fun t => ?_) (sum_mem fun e (_ : e ∈ Finset.range N) =>
    comp_mem_polynomialMaps (algebraMap ℚ K ((e.factorial : ℚ)⁻¹) •
      (closedValue K p n ∘ₗ LinearMap.mulLeft K u)) (hpow e))
  rw [gaussianValue_apply, Finset.sum_apply]
  rfl

variable {Λ : Matrix (Colour p) (Colour p) K}

/-- A formula for the constant term of a value holds for every quadratic if it holds for the
invertible ones. -/
theorem truncate_gaussianValue_eq_of_isUnit {N n : ℕ} {u : TangleSpace K (colourKinds p)} {a : K}
    (h : ∀ Λ : Matrix (Colour p) (Colour p) K, Λ.IsSymm → IsUnit Λ.det →
      truncate K (Nat.zero_le n) (gaussianValue N n Λ u) = ((-Λ).det ^ n * a) • 1)
    (hΛ : Λ.IsSymm) :
    truncate K (Nat.zero_le n) (gaussianValue N n Λ u) = ((-Λ).det ^ n * a) • 1 := by
  have hq : ∀ t : K, ((C ((-1) ^ p) * (-Λ).charpoly) ^ n * C a).eval t =
      (-(Λ + t • 1)).det ^ n * a := fun t => by
    rw [eval_mul, eval_pow, eval_mul, eval_C, eval_C, eval_charpoly_neg, Matrix.det_neg,
      Fintype.card_fin]
  have h0 := apply_eq_zero_of_mem_polynomialMaps (sub_mem
    (comp_mem_polynomialMaps (truncate K (Nat.zero_le n)).toLinearMap
      (gaussianValue_mem_polynomialMaps N n Λ u))
    (eval_smul_mem_polynomialMaps ((C ((-1) ^ p) * (-Λ).charpoly) ^ n * C a)
      (1 : Space.Truncated K 0))) (-Λ).charpoly_monic.ne_zero (fun t ht => ?_) 0
  · have h1 : truncate K (Nat.zero_le n) (gaussianValue N n (Λ + (0 : K) • 1) u) = _ :=
      (sub_eq_zero.1 h0).trans (congrArg (· • (1 : Space.Truncated K 0)) (hq 0))
    rwa [zero_smul, add_zero] at h1
  · rw [eval_charpoly_neg] at ht
    exact sub_eq_zero.2 ((h _ (hΛ.add (Matrix.isSymm_one.smul t)) (isUnit_iff_ne_zero.2 ht)).trans
      (congrArg (· • _) (hq t).symm))

/-- The value on the empty diagram has the constant term `det(-Λ)^n`. -/
theorem truncate_gaussianValue_one {N n : ℕ} (hN : n * p + 1 ≤ N) (hΛ : Λ.IsSymm) :
    truncate K (Nat.zero_le n) (gaussianValue N n Λ 1) = (-Λ).det ^ n • 1 := by
  have h1 : (1 : TangleSpace K (colourKinds p)) ∈ strutFreePart K p :=
    Submodule.subset_span ⟨TangleDiagram.empty (Colour p), fun l => l.elim, rfl⟩
  refine (truncate_gaussianValue_eq_of_isUnit (a := 1) (fun Λ hΛ hdet => ?_) hΛ).trans
    (by rw [mul_one])
  rw [gaussianValue_apply, sum_closedValue_of_mul_pow hΛ hdet hN h1, strutPairing_empty, map_smul,
    map_one, map_one, mul_one]

/-- The value on diagrams of positive degree without struts has no constant term. -/
theorem truncate_gaussianValue_eq_zero {N n d : ℕ} (hN : n * p + 1 ≤ N) (hΛ : Λ.IsSymm)
    (hd : 0 < d) {u : TangleSpace K (colourKinds p)}
    (hu : u ∈ TangleSpace.degreePart K (colourKinds p) d) (hs : u ∈ strutFreePart K p) :
    truncate K (Nat.zero_le n) (gaussianValue N n Λ u) = 0 := by
  refine (truncate_gaussianValue_eq_of_isUnit (a := 0) (fun Λ hΛ hdet => ?_) hΛ).trans
    (by rw [mul_zero, zero_smul])
  rw [gaussianValue_apply, sum_closedValue_of_mul_pow hΛ hdet hN hs, map_smul, truncate_mk,
    (Space.Truncated.mk_eq_zero_iff K 0 _).2 fun i hi => ?_, smul_zero, mul_zero, zero_smul]
  exact vertexProj_strutPairing_eq_zero _ (by omega) hu hs

/-- **The constant term of the values on a Gaussian series.** If the perturbation begins with one,
the value of `j_n` begins with `det(-Λ)^n`. -/
theorem truncate_sum_closedValue
    {G : GradedCompletion (TangleSpace.degreePart K (colourKinds p))} (hG : IsGaussian Λ G)
    (h0 : GradedCompletion.component _ 0 (gaussianPerturbation Λ G) = 1) (n : ℕ) :
    truncate K (Nat.zero_le n) (∑ d ∈ Finset.range (n * (p + 1) + 1),
      closedValue K p n (GradedCompletion.component _ d G)) = (-Λ).det ^ n • 1 := by
  have hN : n * p + 1 ≤ n * (p + 1) + 1 := by nlinarith
  rw [sum_closedValue_eq_sum_mul_pow Λ G le_rfl, map_sum, Finset.sum_eq_single 0]
  · rw [← gaussianValue_apply, h0, truncate_gaussianValue_one hN hG.1]
  · intro d _ hd
    rw [← gaussianValue_apply]
    exact truncate_gaussianValue_eq_zero hN hG.1 (Nat.pos_of_ne_zero hd)
      (GradedCompletion.component_mem d _) (hG.2 d)
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

end Value

section Link

variable {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)

/-- The class `[ι_n(Ž(L))]` begins with `det(-Λ)^n`, for the linking matrix `Λ` of `L`. -/
theorem truncate_iotaClass (n : ℕ) :
    truncate ℂ (Nat.zero_le n) (LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral L)) =
      (-Aarhus.matrixOf L).det ^ n • 1 := by
  obtain ⟨T, hT, hTL⟩ := TangleB.exists_isMorse_closesTo L.toLink
  obtain ⟨D, hD, hDm⟩ := L.toLink.exists_isotopic_isMorse
  rw [FurtherNotions.ModifiedIntegral.eq_of_isotopicB (L' := ⟨D, L.framing⟩) hD rfl,
    Aarhus.iotaClass_modifiedIntegral_eq_sum (L := ⟨D, L.framing⟩) hDm
      (Aarhus.isReducedClosure_of_closesTo hT (Aarhus.closesTo_of_isotopicB hTL hD)) n]
  exact truncate_sum_closedValue
    (Aarhus.isGaussian_of_closesTo Aarhus.isReducedClosure_of_closesTo hT hTL)
    (Aarhus.component_zero_gaussianPerturbation_symmetrizedIntegral _ _ _) n

/-- **Lemma 4.7 of Le, Murakami and Ohtsuki.** The element `Ω_n(L)` begins with `|det Λ|^n`, for
the linking matrix `Λ` of `L`. -/
theorem truncate_zero_omega (n : ℕ) :
    truncate ℂ (Nat.zero_le n) (LMO.omega n L) =
      ((L.toSphere.toLink.linkingMatrix L.framing).det.natAbs : ℂ) ^ n • 1 := by
  set A := L.toSphere.toLink.linkingMatrix L.framing with hA
  have hinv : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → truncate ℂ (Nat.zero_le n) (Ring.inverse
      (LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral (LMO.omega.unknot ε)))) =
        (-(ε : ℂ)) ^ n • 1 := by
    intro ε hε
    have hu := LMO.isUnit_iotaClass_unknot n (ε := ε) (by rcases hε with rfl | rfl <;> decide)
    refine (hu.map (truncate ℂ (Nat.zero_le n))).mul_left_cancel ?_
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one, truncate_iotaClass,
      Aarhus.matrixOf_unknot, smul_mul_smul_comm, ← mul_pow, Matrix.det_unique]
    rcases hε with rfl | rfl <;> simp
  have hD : (-Aarhus.matrixOf L).det = (-1) ^ m * (A.det : ℂ) := by
    rw [Matrix.det_neg, Fintype.card_fin]
    exact congrArg _ (RingHom.map_det (Int.castRingHom ℂ) A).symm
  have hsymm : A.IsSymm := Knot.Link.linkingMatrix_isSymm _ _
  rw [LMO.omega, ← hA, map_mul, map_mul, map_pow, map_pow, hinv 1 (Or.inl rfl),
    hinv (-1) (Or.inr rfl), truncate_iotaClass, hD]
  simp only [smul_pow, one_pow, smul_mul_smul_comm, mul_one, Int.cast_neg, Int.cast_one, neg_neg]
  refine congrArg (· • _) ?_
  rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]
  by_cases hdet : A.det = 0
  · simp [hdet]
  have hk : (A.map (Int.cast : ℤ → ℝ)).posInertia + (A.map (Int.cast : ℤ → ℝ)).negInertia = m :=
    (Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero hsymm hdet).trans
      (Fintype.card_fin m)
  have habs : (A.det.natAbs : ℂ) =
      (-1) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia * (A.det : ℂ) := by
    rw [← Int.cast_natCast, ← Aarhus.neg_one_pow_negInertia_mul_det hsymm hdet]
    push_cast
    rfl
  have hm : (-1 : ℂ) ^ m = (-1) ^ (A.map (Int.cast : ℤ → ℝ)).posInertia *
      (-1) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia := by
    rw [← pow_add, hk]
  rw [habs, hm, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **Lemma 4.6 (1) of Le, Murakami and Ohtsuki.** Up to the degree `d ≤ n` the element `Ω_n(L)` is
`|det Λ|^(n - d)` times `Ω_d(L)`, for the linking matrix `Λ` of `L`. -/
theorem truncate_omega {d n : ℕ} (h : d ≤ n) :
    truncate ℂ h (LMO.omega n L) =
      ((L.toSphere.toLink.linkingMatrix L.framing).det.natAbs : ℂ) ^ (n - d) •
        LMO.omega d L := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel]
  exact truncate_eq_smul_of_truncatedCoproduct_eq (truncatedCoproduct_omega L e d)
    (truncate_zero_omega L e)

end Link

end FurtherNotions.GraphCoproduct

end
