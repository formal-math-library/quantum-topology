/-
The complex conjugate of a charged D-triangulation.
-/
import Canon.Lemmas.Checks.QuantumHyperbolic.Unitarity
import Canon.Lemmas.QuantumHyperbolic.SignPattern
import Canon.QuantumHyperbolic.StateSum.Sanity

/-!
# The complex conjugate of a charged D-triangulation

Complex conjugation of the cocycle makes a charged D-triangulation of `(W, L, ρ)` one of
`(W, L, ρ*)`, with the conjugate idealization.  For the opposite orientation of `W` its state sum
is the complex conjugate of that of the first, up to an `N`-th root of unity.

## Main definitions

* `Checks.QuantumHyperbolic.conjPSL`: complex conjugation on `PSL(2, ℂ)`.
* `Checks.QuantumHyperbolic.conjugate T`: the conjugate of a charged D-triangulation.

## Main results

* `Checks.QuantumHyperbolic.isPositive_neg_iff`: the signs for the opposite orientation.
* `Checks.QuantumHyperbolic.exists_stateSum_conjugate`: the state sum of the conjugate.
-/

noncomputable section

open QuantumHyperbolic SpineCalculus.Dilogarithm ComplexConjugate AlgebraicTopology Matrix

namespace Checks.QuantumHyperbolic

/-- Complex conjugation on `PSL(2, ℂ)`, entry by entry. -/
def conjPSL : PSL2 →* PSL2 :=
  QuotientGroup.map _ _ (Matrix.SpecialLinearGroup.map conj) fun A hA => by
    obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
    refine Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨conj r, by rw [← map_pow, hr, map_one], ?_⟩
    rw [Matrix.SpecialLinearGroup.map_apply_coe, ← h]
    ext i j
    by_cases hij : i = j <;> simp [hij]

/-- The lift of a conjugate element moves `(0, 1)` to the conjugate vector, up to sign. -/
theorem moveVec_conjPSL (g : PSL2) : ∃ ε : ℂ, ε ^ 2 = 1 ∧
    moveVec (conjPSL g) ![0, 1] = ε • fun i => conj (moveVec g ![0, 1] i) := by
  obtain ⟨ε, hε, h⟩ := exists_sq_eq_one_coe_eq_smul
    (A := Matrix.SpecialLinearGroup.map conj (Quotient.out g)) (B := Quotient.out (conjPSL g)) (by
      rw [QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' g]
      rfl)
  refine ⟨ε, hε, funext fun i => ?_⟩
  simp [moveVec, h, mulVec, dotProduct, mul_assoc]

/-- Conjugate elements move `(0, 1)` to vectors with the conjugate squared determinant. -/
theorem det2_moveVec_conjPSL_sq (g h : PSL2) :
    det2 (moveVec (conjPSL g) ![0, 1]) (moveVec (conjPSL h) ![0, 1]) ^ 2 =
      conj (det2 (moveVec g ![0, 1]) (moveVec h ![0, 1])) ^ 2 := by
  obtain ⟨ε, hε, e⟩ := moveVec_conjPSL g
  obtain ⟨η, hη, e'⟩ := moveVec_conjPSL h
  rw [e, e', det2_smul_smul, mul_pow, mul_pow, hε, hη, one_mul, one_mul]
  simp [det2]

/-- The image of `0` by a conjugate element is the conjugate of the image. -/
theorem imageOfZero_conjPSL (g : PSL2) : imageOfZero (conjPSL g) = conj (imageOfZero g) := by
  obtain ⟨ε, hε, e⟩ := moveVec_conjPSL g
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  rw [imageOfZero, e, imageOfZero, map_div₀]
  exact mul_div_mul_left _ _ hε0

universe u

section Conjugate

variable {W : Type u} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ)

/-- **The conjugate of a charged D-triangulation**: the same triangulation, link, branching and
charge with the complex conjugate cocycle, which represents the conjugate character. -/
abbrev conjugate : DTriangulation W L (conjPSL.comp ρ) where
  tri := T.tri
  not_ideal := T.not_ideal
  corner_ne := T.corner_ne
  H := T.H
  link_eq := T.link_eq
  corner_mem := T.corner_mem
  rank := T.rank
  isBranching := T.isBranching
  z t a b := conjPSL (T.z t a b)
  isCocycle := ⟨fun t a b c => by rw [← map_mul, T.isCocycle.1],
    fun f a b ha hb => congrArg conjPSL (T.isCocycle.2 f a b ha hb)⟩
  represents := by
    obtain ⟨F, h1, h2⟩ := T.represents
    exact ⟨fun p ξ => conjPSL (F p ξ),
      fun t a b ξ => (congrArg conjPSL (h1 t a b ξ)).trans (map_mul _ _ _),
      fun p ℓ ξ => (congrArg conjPSL (h2 p ℓ ξ)).trans
        ((map_mul _ _ _).trans (by rw [map_inv]; rfl))⟩
  ne_infty t j h := T.ne_infty t j <| by
    obtain ⟨ε, hε, e⟩ := moveVec_conjPSL (T.z t ((T.rank t).symm 0) ((T.rank t).symm j))
    have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
    simpa [e, hε0] using h
  full t j k hjk h := T.full t j k hjk <| by
    have e := det2_moveVec_conjPSL_sq (T.z t ((T.rank t).symm 0) ((T.rank t).symm j))
      (T.z t ((T.rank t).symm 0) ((T.rank t).symm k))
    rw [h, zero_pow two_ne_zero, eq_comm] at e
    simpa using e
  charge := T.charge
  isIntegralCharge := T.isIntegralCharge

/-- The idealization of the conjugate is the conjugate idealization. -/
theorem numerator_conjugate (t : T.tri.Tet) (i : Fin 3) :
    numerator (conjugate T) t i = conj (numerator T t i) := by
  have h : ∀ k, (conjugate T).idealPoint t k = conj (T.idealPoint t k) := fun k =>
    imageOfZero_conjPSL _
  fin_cases i <;> simp [numerator, h]

end Conjugate

section Sums

variable {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ)

/-- For the opposite orientation every tetrahedron has the opposite sign. -/
theorem isPositive_neg_iff (hW : TopManifold.IsClosedManifold 3 W)
    {μ ν : TopManifold.ROrientation ℤ 3 W} (hν : ∀ x, (ν.toFun x).val = -(μ.toFun x).val)
    (t : T.tri.Tet) : IsPositive T ν t ↔ ¬ IsPositive T μ t := by
  have := hW.t2Space
  obtain ⟨e, he⟩ := hW.exists_chart (SignPattern.centre T t)
  have hne := TopManifold.LocalOrientation.neg_val_ne e he (μ.toFun (SignPattern.centre T t))
  have h1 : IsPositive T ν t ↔
      SignPattern.centreClass T t = (ν.toFun (SignPattern.centre T t)).val := Iff.rfl
  have h2 : IsPositive T μ t ↔
      SignPattern.centreClass T t = (μ.toFun (SignPattern.centre T t)).val := Iff.rfl
  rw [h1, h2, hν]
  rcases SignPattern.ofSimplex_eq_or_neg T μ t with h | h
  · exact iff_of_false (fun h' => hne (h'.symm.trans h)) fun h' => h' h
  · exact iff_of_true h fun h' => hne (h.symm.trans h')

/-- **The state sum of the conjugate.**  For the opposite orientation of the manifold the state sum
of the conjugate D-triangulation is the complex conjugate of that of the given one, up to an
`N`-th root of unity. -/
theorem exists_stateSum_conjugate (hW : TopManifold.IsClosedManifold 3 W)
    {μ ν : TopManifold.ROrientation ℤ 3 W} (hν : ∀ x, (ν.toFun x).val = -(μ.toFun x).val)
    {N : ℕ} [NeZero N] (hN : Odd N) :
    RootEq N (stateSum (conjugate T) N ν) (conj (stateSum T N μ)) := by
  classical
  obtain ⟨r, hr, hq⟩ := StateSumTest.numeratorRoot_common T hN
  have hpow : ∀ t i, conj (numeratorRoot T N t i) ^ N = numerator (conjugate T) t i :=
    fun t i => by rw [← map_pow, numeratorRoot_pow_eq, numerator_conjugate]
  choose q w hqw using fun t => exists_turn_eq (N := N)
    (D := (conjugate T).chargedTetrahedron ν t) (x := fun i => conj (numeratorRoot T N t i))
    (by simp only [hpow]; exact numerator_sum_eq_zero (conjugate T) t)
    fun j => by simp only [hpow]; rfl
  have hr' : ∀ t j k (hjk : j ≠ k),
      conj (r (T.tri.edge t (T.orderedEdge t j k hjk))) ^ (2 * N) =
        (conjugate T).bracket t j k ^ 2 := fun t j k hjk => by
    rw [← map_pow, hr, map_pow]
    exact (det2_moveVec_conjPSL_sq _ _).symm
  have hq' : ∀ t, ∃ c : ℂ, ∀ i, (q t).turn (w t) i ^ 2 = c *
      (![conj (r (T.tri.edge t (T.orderedEdge t 0 1 (by decide)))) *
          conj (r (T.tri.edge t (T.orderedEdge t 2 3 (by decide)))),
        conj (r (T.tri.edge t (T.orderedEdge t 1 2 (by decide)))) *
          conj (r (T.tri.edge t (T.orderedEdge t 0 3 (by decide)))),
        conj (r (T.tri.edge t (T.orderedEdge t 0 2 (by decide)))) *
          conj (r (T.tri.edge t (T.orderedEdge t 1 3 (by decide))))] i) ^ 2 := fun t => by
    obtain ⟨c, hc⟩ := hq t
    refine ⟨conj c, fun i => ?_⟩
    rw [hqw]
    have e := congrArg conj (hc i)
    rw [map_pow, map_mul, map_pow] at e
    refine e.trans ?_
    fin_cases i <;> simp [StateSumTest.oppositeProduct]
  obtain ⟨ξ, hξ, h⟩ := StatementNotions.QuantumHyperbolic.exists_root_mul_stateSum (conjugate T) hW
    hN ν (fun E => conj (r E)) hr' q w hq'
  choose η hη e using fun t => exists_conj_symDilog hN (D := T.chargedTetrahedron μ t)
    (D' := (conjugate T).chargedTetrahedron ν t) (by
      rw [Ne, DTriangulation.index_chargedTetrahedron_eq_one_iff,
        DTriangulation.index_chargedTetrahedron_eq_one_iff]
      exact isPositive_neg_iff T hW hν t) rfl (T.roots N μ t) (q t) (T.turn N μ t) (w t)
      fun i => by rw [hqw, T.turn_roots]
  refine RootEq.symm ⟨(∏ t, η t) * ξ, by
    rw [mul_pow, hξ, mul_one, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun t _ => hη t, ?_⟩
  rw [mul_assoc, ← h, stateSum, map_mul, map_inv₀, map_pow, map_natCast, map_sum,
    ← Equiv.sum_comp (Equiv.neg (T.tri.Face → ZMod N)), mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ => e t _ _ _ _

end Sums

end Checks.QuantumHyperbolic

end
