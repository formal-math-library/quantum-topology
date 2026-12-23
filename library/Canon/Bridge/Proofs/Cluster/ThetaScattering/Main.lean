import Canon.Bridge.Proofs.Cluster.ThetaScattering.Consistency
import Canon.Bridge.Proofs.Cluster.ThetaScattering.Uniqueness
import Canon.Bridge.Proofs.Cluster.ThetaTransport
import Canon.Lemmas.Cluster.Scattering.Cells

/-!
# The quantum scattering diagram of a compatible pair and its theta functions

For a compatible pair with `Λ * B = d • (inclusion)` there is a quantum scattering diagram of the
seed over the integral Laurent polynomials, with parameter `v ^ d`. In every such diagram the
quantum theta function of `m` at a generic point of the positive chamber has at
`z ^ (m + p*(ν))` the coefficient `v ^ Λ(B ν, m) * P ν`, `P` the theta series of `m`, and is
trivial at the other exponents.

## Main statements

* `Cluster.IsScalarCompatible.exists_isQuantumClusterDiagram`;
* `Cluster.IsScalarCompatible.map_quantumTheta_eq`;
* `Cluster.IsScalarCompatible.finite_support_quantumTheta`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open scoped LaurentPolynomial
open Canon.QuantumSeed (qUnit seriesPairing seriesOne IsScatteringSeries IsThetaSeries
  existsUnique_isScatteringSeries existsUnique_isThetaSeries isThetaSeries_one)

/-- The integral Laurent polynomials as rational functions of `v`. -/
abbrev laurentHom : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qUnit

/-- The integral Laurent polynomials embed in the rational functions. -/
theorem laurentHom_injective : Function.Injective laurentHom :=
  Canon.QuantumSeed.eval₂_qUnit_injective

/-- The parameter of the diagram in the rational functions. -/
theorem map_laurentHom_pow {v : ℤ[T;T⁻¹]ˣ} (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (d : ℕ) :
    Units.map laurentHom.toMonoidHom (v ^ d) = qUnit ^ (d : ℤ) := by
  rw [map_pow, zpow_natCast]
  refine congrArg (· ^ d) (Units.ext ?_)
  show laurentHom (v : ℤ[T;T⁻¹]) = _
  rw [hv, laurentHom, LaurentPolynomial.eval₂_T, zpow_one]

variable {ι : Type*} [Fintype ι]

/-- A point with coordinates independent over `ℚ` lies on no rational hyperplane. -/
theorem isGenericOn_zero_of_linearIndependent {Q : ι → ℝ} (hQ : LinearIndependent ℚ Q) :
    IsGenericOn 0 Q :=
  isGenericOn_zero fun c hc h0 => hc (funext fun i => Int.cast_injective (α := ℚ) (by
    have h := Fintype.linearIndependent_iff.1 hQ (fun i => (c i : ℚ))
      (by simpa [intPairing, dotProduct, Rat.smul_def] using h0) i
    simpa using h))

variable [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ} {d : ℤ}
  {k : Type*} [CommRing k] {φ : k →+* RatFunc ℚ} {q : kˣ}

namespace IsScalarCompatible

/-- A compatible pair has a quantum scattering diagram over every ground ring in the rational
functions that contains the parameter. -/
theorem exists_isQuantumClusterDiagram (h : IsScalarCompatible B Λ d)
    (hφ : Function.Injective φ) (hq : Units.map φ.toMonoidHom q = qUnit ^ d) :
    ∃ 𝔇 : ScatteringDiagram B k, 𝔇.IsQuantumClusterDiagram q := by
  classical
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries B Λ h.2.1
  set F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k := fun n y =>
    PowerSeries.mk fun j => Function.invFun φ (PowerSeries.coeff j (scatterSeries B Λ d g n y))
  have hmem : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ j : ℕ,
      φ (PowerSeries.coeff j (F n y)) = PowerSeries.coeff j (scatterSeries B Λ d g n y) := by
    intro n hn y hy j
    rw [PowerSeries.coeff_mk]
    exact Function.invFun_eq (h.coeff_scatterSeries_mem_range hg hφ hq hn hy j)
  refine (exists_scatteringDiagram_of_wallFunctions h.skew
    h.wallExponent_injective F ?_ ?_ ?_ ?_).elim fun 𝔇 ⟨hinit, hout, hwall⟩ => ⟨𝔇,
        h.isQuantumConsistent_of_wallFunctions hg.1 hφ hq (fun n hn y hy N j hj => by
      rw [hwall n hn y hy N j hj, hmem n hn y hy]), hinit, hout⟩
  · intro n hn y hy
    refine hφ ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hmem n hn y hy, map_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_scatterSeries hg.1]
  · intro n hn y y' hy hy' j hs
    refine hφ ?_
    rw [hmem n hn y hy, hmem n hn y' hy', h.coeff_scatterSeries hg.1 n
      (x := samplePoint ex (j * n.degree) y') (y := y)
      (fun ν hν => (isSampleTo_samplePoint _ y' ν hν).trans (hs ν hν)) le_rfl,
      h.coeff_scatterSeries hg.1 n (isSampleTo_samplePoint _ y') le_rfl]
  · intro i y hy
    refine PowerSeries.ext fun j => hφ ?_
    rw [hmem _ (gcd_single_one i) y hy, h.scatterSeries_single hg i hy.1, ← PowerSeries.coeff_map,
      map_add (PowerSeries.map φ), map_one (PowerSeries.map φ), PowerSeries.map_X]
  · intro n hn hunit y hy j hj
    obtain ⟨T₀, hT₀⟩ := h.exists_coeff_scatterSeries_eq_zero hg hn hunit hy.1 hj.ne'
    refine ⟨T₀, fun T hT hgen => hφ ?_⟩
    rw [hmem n hn _ hgen, hT₀ T hT hgen, map_zero]

variable {𝔇 : ScatteringDiagram B k} {m : ι → ℤ}

/-- The quantum theta function of every diagram of the seed has the coefficients of the theta
series on the exponents `m + p*(ν)`. -/
theorem map_quantumTheta_eq (h : IsScalarCompatible B Λ d)
    (hq : Units.map φ.toMonoidHom q = qUnit ^ d) (h𝔇 : 𝔇.IsQuantumClusterDiagram q)
    {P : (ex →₀ ℕ) → RatFunc ℚ} (hP : IsThetaSeries B Λ m P)
    {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (hQpos : ∀ j ∈ ex, 0 < Q j) (ν : ex →₀ ℕ) :
    φ (𝔇.quantumTheta q Q m (m + wallExponent B ν)) =
      ((qUnit ^ seriesPairing B Λ ν m : (RatFunc ℚ)ˣ) : RatFunc ℚ) * P ν := by
  classical
  rcases eq_or_ne m 0 with rfl | hm
  · have hP1 : P = seriesOne := (existsUnique_isThetaSeries B Λ 0 h.2.1).unique hP
      (isThetaSeries_one B Λ h.2.1 fun j => le_of_eq
        (Canon.QuantumSeed.seriesPairing_zero_right B Λ _).symm)
    rw [hP1, ScatteringDiagram.quantumTheta, if_pos rfl, zero_add, seriesOne,
      Canon.QuantumSeed.seriesPairing_zero_right, zpow_zero, Units.val_one, one_mul]
    by_cases hν : ν = 0
    · rw [if_pos hν, if_pos (by rw [hν, wallExponent_zero]), map_one]
    · rw [if_neg hν, if_neg fun e => hν (h.wallExponent_injective
        (e.trans (wallExponent_zero B).symm)), map_zero]
  · obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries B Λ h.2.1
    exact h.map_quantumTheta_eq_thetaSeries hg hP hq
      (fun n hn y hy N j hj => h.map_coeff_wallProductAt hg hq h𝔇 hn hy hj) hm hQ hQpos ν

omit [DecidableEq ι] in
/-- A quantum theta function vanishes off the exponents `m + p*(ν)`. -/
theorem quantumTheta_eq_zero_of_forall_ne {Q : ι → ℝ} {a : ι → ℤ}
    (ha : ∀ ν : ex →₀ ℕ, a ≠ m + wallExponent B ν) : 𝔇.quantumTheta q Q m a = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [ScatteringDiagram.quantumTheta, if_pos rfl, if_neg]
    intro e
    exact ha 0 (by rw [e, wallExponent_zero, add_zero])
  · exact ScatteringDiagram.quantumTheta_eq_zero hm ha

/-- The quantum theta function of an exponent with a polynomial theta series has finitely many
terms. -/
theorem finite_support_quantumTheta (h : IsScalarCompatible B Λ d) (hφ : Function.Injective φ)
    (hq : Units.map φ.toMonoidHom q = qUnit ^ d) (h𝔇 : 𝔇.IsQuantumClusterDiagram q)
    {P : (ex →₀ ℕ) → RatFunc ℚ} (hP : IsThetaSeries B Λ m P) {s : Finset (ex →₀ ℕ)}
    (hs : ∀ n, n ∉ s → P n = 0) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQpos : ∀ j ∈ ex, 0 < Q j) :
    (Function.support (𝔇.quantumTheta q Q m)).Finite := by
  classical
  refine (s.image fun ν => m + wallExponent B ν).finite_toSet.subset fun a ha => ?_
  rw [Function.mem_support] at ha
  obtain ⟨ν, rfl⟩ : ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν := by
    by_contra! hc
    exact ha (quantumTheta_eq_zero_of_forall_ne hc)
  refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by_contra fun hν => ha (hφ ?_)))
  rw [h.map_quantumTheta_eq hq h𝔇 hP hQ hQpos, hs ν hν, mul_zero, map_zero]

end IsScalarCompatible

end Cluster
