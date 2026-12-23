import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicCriterion

/-!
# Symbols in one more variable

The symbols of the differential operators on the product of a base with the line with coordinate `t`
are the polynomials in `t`, the symbols of the base and one more variable, the symbol of the
derivation by `t`. Over each prime of the symbols of the base there is a generic point of the locus
where this variable vanishes.

## Main definitions

* `DifferentialFrame.lineSymbol`: the symbols of the base as symbols on the product.
* `DifferentialFrame.lineRestrict`: restriction to the locus where the last variable vanishes.
* `DifferentialFrame.lineGeneric`: the generic point of this locus over a point of the base.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The symbols of a base as symbols on the product with the line with coordinate `t`. -/
def lineSymbol : MvPolynomial (Fin n) R →+* MvPolynomial (Fin (n + 1)) (Polynomial R) :=
  eval₂Hom (C.comp Polynomial.C) fun i => X i.castSucc

/-- Restriction of symbols to the covectors that vanish along the line. -/
def lineRestrict : MvPolynomial (Fin (n + 1)) (Polynomial R) →+*
    Polynomial (MvPolynomial (Fin n) R) :=
  eval₂Hom (Polynomial.mapRingHom C) (Fin.lastCases 0 fun i => Polynomial.C (X i))

/-- Polynomials in `t` with coefficients in the symbols of the base. -/
def lineExtend : Polynomial (MvPolynomial (Fin n) R) →+*
    MvPolynomial (Fin (n + 1)) (Polynomial R) :=
  Polynomial.eval₂RingHom (lineSymbol R n) (C Polynomial.X)

variable {R n}

theorem lineRestrict_comp_lineExtend :
    (lineRestrict R n).comp (lineExtend R n) = RingHom.id _ := by
  ext <;> simp [lineRestrict, lineExtend, lineSymbol]

theorem exists_eq_lineExtend (s : MvPolynomial (Fin (n + 1)) (Polynomial R)) :
    ∃ u, s = lineExtend R n (lineRestrict R n s) + u * X (Fin.last n) := by
  induction s using MvPolynomial.induction_on with
  | C f =>
    refine ⟨0, ?_⟩
    rw [zero_mul, add_zero]
    have h : ((lineExtend R n).comp ((lineRestrict R n).comp C)) = C := by
      ext <;> simp [lineRestrict, lineExtend, lineSymbol]
    exact (DFunLike.congr_fun h f).symm
  | add p q hp hq =>
    obtain ⟨u, hp⟩ := hp
    obtain ⟨v, hq⟩ := hq
    refine ⟨u + v, ?_⟩
    rw [map_add, map_add, add_mul]
    conv_lhs => rw [hp, hq]
    ring
  | mul_X p i hp =>
    obtain ⟨u, hp⟩ := hp
    refine Fin.lastCases ⟨p, ?_⟩ (fun i => ⟨u * X i.castSucc, ?_⟩) i
    · simp [lineRestrict]
    · rw [map_mul, map_mul]
      conv_lhs => rw [hp]
      simp [lineRestrict, lineExtend, lineSymbol]
      ring

theorem lineRestrict_monomial_coeff (α : Fin (n + 1) →₀ ℕ) (f : Polynomial R) (i : ℕ) :
    ((lineRestrict R n (monomial α f)).coeff i).IsHomogeneous α.degree := by
  rw [lineRestrict, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_castSucc]
  by_cases h : α (Fin.last n) = 0
  · have h1 : α.degree = 0 + ∑ i : Fin n, α i.castSucc := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc, h, add_zero, zero_add]
    have h2 : (∏ i : Fin n, (Polynomial.C (X i : MvPolynomial (Fin n) R)) ^ α i.castSucc) =
        Polynomial.C (∏ i : Fin n, (X i) ^ α i.castSucc) := by
      simp
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, h, pow_zero, mul_one, h2,
      Polynomial.coeff_mul_C, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    rw [h1]
    exact (isHomogeneous_C _ _).mul (IsHomogeneous.prod _ _ _ fun i _ => by
      simpa using (isHomogeneous_X R i).pow (α i.castSucc))
  · simp [h, isHomogeneous_zero]

theorem lineRestrict_coeff_isHomogeneous {s : MvPolynomial (Fin (n + 1)) (Polynomial R)} {a : ℕ}
    (hs : s.IsHomogeneous a) (i : ℕ) : ((lineRestrict R n s).coeff i).IsHomogeneous a := by
  rw [s.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have h := lineRestrict_monomial_coeff α (s.coeff α) i
  have h1 : α.degree = a := by
    rw [Finsupp.degree_eq_weight_one]
    exact hs (mem_support_iff.1 hα)
  rwa [h1] at h

theorem lineRestrict_coeff_mem_polyLT {s : MvPolynomial (Fin (n + 1)) (Polynomial R)} {b : ℕ}
    (hs : s ∈ polyLT (Polynomial R) (n + 1) b) (i : ℕ) :
    (lineRestrict R n s).coeff i ∈ polyLT R n b := by
  refine polyLT_induction (P := fun s => (lineRestrict R n s).coeff i ∈ polyLT R n b)
    (by simp) (fun p q hp hq => by
      rw [map_add, Polynomial.coeff_add]; exact add_mem hp hq) (fun α c hα => ?_) hs
  exact polyLT_mono (Nat.succ_le_of_lt hα)
    (isHomogeneous_mem_polyLT (lineRestrict_monomial_coeff α c i))

theorem lineSymbol_isHomogeneous {s : MvPolynomial (Fin n) R} {a : ℕ} (hs : s.IsHomogeneous a) :
    (lineSymbol R n s).IsHomogeneous a := by
  rw [s.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have h1 : α.degree = a := by
    rw [Finsupp.degree_eq_weight_one]
    exact hs (mem_support_iff.1 hα)
  rw [lineSymbol, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), ← h1,
    Finsupp.degree_eq_sum, ← zero_add (∑ i, α i)]
  exact (isHomogeneous_C _ _).mul (IsHomogeneous.prod _ _ _ fun i _ => by
    simpa using (isHomogeneous_X (Polynomial R) i.castSucc).pow (α i))

theorem lineExtend_isHomogeneous {p : Polynomial (MvPolynomial (Fin n) R)} {a : ℕ}
    (hp : ∀ i, (p.coeff i).IsHomogeneous a) : (lineExtend R n p).IsHomogeneous a := by
  rw [lineExtend, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  beta_reduce
  rw [← map_pow]
  exact (lineSymbol_isHomogeneous (hp i)).mul (isHomogeneous_C _ _)

theorem lineSymbol_mem_polyLT {s : MvPolynomial (Fin n) R} {b : ℕ} (hs : s ∈ polyLT R n b) :
    lineSymbol R n s ∈ polyLT (Polynomial R) (n + 1) b := by
  refine polyLT_induction (P := fun s => lineSymbol R n s ∈ polyLT (Polynomial R) (n + 1) b)
    (by simp) (fun p q hp hq => by rw [map_add]; exact add_mem hp hq) (fun α c hα => ?_) hs
  exact polyLT_mono (Nat.succ_le_of_lt hα)
    (isHomogeneous_mem_polyLT (lineSymbol_isHomogeneous (isHomogeneous_monomial c rfl)))

/-- A point of the base as the generic covector over it that vanishes along the line. -/
def lineGeneric (θ : PrimeSpectrum (MvPolynomial (Fin n) R)) :
    PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial R)) :=
  PrimeSpectrum.comap (lineRestrict R n)
    ⟨θ.asIdeal.map Polynomial.C, inferInstance⟩

theorem mem_lineGeneric {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    {s : MvPolynomial (Fin (n + 1)) (Polynomial R)} :
    s ∈ (lineGeneric θ).asIdeal ↔ lineRestrict R n s ∈ θ.asIdeal.map Polynomial.C := Iff.rfl

theorem X_last_mem_lineGeneric (θ : PrimeSpectrum (MvPolynomial (Fin n) R)) :
    X (Fin.last n) ∈ (lineGeneric θ).asIdeal := by
  rw [mem_lineGeneric, show lineRestrict R n (X (Fin.last n)) = 0 by simp [lineRestrict]]
  exact zero_mem _

theorem comap_lineGeneric (θ : PrimeSpectrum (MvPolynomial (Fin n) R)) :
    (lineGeneric θ).comap (lineSymbol R n) = θ := by
  ext s
  have h : lineRestrict R n (lineSymbol R n s) = Polynomial.C s := by
    rw [show lineSymbol R n s = lineExtend R n (Polynomial.C s) by simp [lineExtend]]
    exact DFunLike.congr_fun lineRestrict_comp_lineExtend _
  change lineRestrict R n (lineSymbol R n s) ∈ θ.asIdeal.map Polynomial.C ↔ _
  rw [h, Ideal.mem_map_C_iff]
  exact ⟨fun h => by simpa using h 0, fun h i => by
    rw [Polynomial.coeff_C]
    split_ifs
    · exact h
    · exact zero_mem _⟩

theorem lineExtend_mem {q : Ideal (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    {p : Polynomial (MvPolynomial (Fin n) R)} (h : ∀ i, lineSymbol R n (p.coeff i) ∈ q) :
    lineExtend R n p ∈ q := by
  rw [lineExtend, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
  exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (h i)

/-- The generic covector over a point specialises to all others that vanish along the line. -/
theorem lineGeneric_le {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    {q : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    (hq : X (Fin.last n) ∈ q.asIdeal) (h : θ ≤ q.comap (lineSymbol R n)) : lineGeneric θ ≤ q := by
  intro s hs
  obtain ⟨u, hu⟩ := exists_eq_lineExtend s
  rw [hu]
  exact add_mem (lineExtend_mem fun i => h (Ideal.mem_map_C_iff.1 hs i))
    (Ideal.mul_mem_left _ _ hq)

end DifferentialFrame
