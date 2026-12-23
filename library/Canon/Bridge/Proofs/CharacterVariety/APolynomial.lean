import Canon.APolynomial
import Canon.Algebra.NewtonPolygon
import Canon.Lemmas.APolynomial.Basic
import Canon.Other.Proofs.CharacterVariety.NewtonPolygon
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Existence

/-!
# A-polynomials and their Newton sides in the two parts of the library

`IsAPolynomial` uses polynomials in `MvPolynomial (Fin 2)` and upper triangular pairs of
matrices, `Canon.CharacterVariety.IsAPolynomialOf` uses `ℂ[X][X]`, the outer variable being the
eigenvalue of the longitude, and common eigenvectors.  The two sets of eigenvalues agree, hence so
do the polynomials up to a constant factor, and so do the sides of their Newton polygons.

## Main results

* `APolynomial.mem_eigenvalueSet_iff_other`: the eigenvalue sets agree.
* `IsAPolynomial.exists_isAPolynomialOf_isNewtonSide`: a side of the Newton polygon of an
  A-polynomial is a side for an A-polynomial of the other part of the library.
-/

noncomputable section

open scoped Polynomial MatrixGroups
open Polynomial (evalEval)

namespace APolynomial

variable {R : Type*} [CommRing R]

/-- Polynomials in two variables as polynomials in the first over polynomials in the second. -/
def toIterated : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      ![Polynomial.X, Polynomial.C Polynomial.X])
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0))
    (Polynomial.ringHom_ext' (Polynomial.ringHom_ext' (RingHom.ext fun a => by simp) (by simp))
      (by simp))
    (MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by fin_cases i <;> simp))

/-- The value of the iterated polynomial at `(l, m)`. -/
theorem evalEval_toIterated (p : MvPolynomial (Fin 2) R) (l m : R) :
    (toIterated p).evalEval m l = MvPolynomial.aeval ![l, m] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [toIterated, Polynomial.evalEval_C]
  | add p q hp hq => simp only [map_add, Polynomial.evalEval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.evalEval_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [toIterated, Polynomial.evalEval_C]

/-- The coefficients of the iterated polynomial are those of the polynomial. -/
theorem coeff_coeff_toIterated (p : MvPolynomial (Fin 2) R) (i j : ℕ) :
    ((toIterated p).coeff i).coeff j = p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial e a =>
    have h : toIterated (MvPolynomial.monomial e a) =
        Polynomial.monomial (e 0) (Polynomial.monomial (e 1) a) := by
      show MvPolynomial.eval₂Hom _ _ (MvPolynomial.monomial e a) = _
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
        Fin.prod_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial (n := e 1)]
      simp [mul_comm, mul_left_comm]
    have he : e = Finsupp.single 0 i + Finsupp.single 1 j ↔ e 0 = i ∧ e 1 = j := by
      refine ⟨fun h => by simp [h], fun ⟨h0, h1⟩ => Finsupp.ext fun k => ?_⟩
      fin_cases k <;> simp [h0, h1]
    rw [h, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h0 : e 0 = i
    · rw [if_pos h0, Polynomial.coeff_monomial]
      simp only [he, h0, true_and]
    · rw [if_neg h0, Polynomial.coeff_zero, if_neg fun hh => h0 (he.1 hh).1]

/-- The exponents of the iterated polynomial are those of the monomials of the polynomial. -/
theorem exponentSupport_toIterated (p : MvPolynomial (Fin 2) R) :
    Canon.CharacterVariety.exponentSupport (toIterated p) =
      (fun e : Fin 2 →₀ ℕ => ((e 0 : ℤ), (e 1 : ℤ))) '' (p.support : Set (Fin 2 →₀ ℕ)) := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨i, j, h, hne⟩
    refine ⟨Finsupp.single 0 i + Finsupp.single 1 j, MvPolynomial.mem_support_iff.2 ?_, ?_⟩
    · rwa [← coeff_coeff_toIterated]
    · simp [h]
  · rintro ⟨e, he, h⟩
    refine ⟨e 0, e 1, h.symm, ?_⟩
    rw [coeff_coeff_toIterated]
    have : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) :=
      Finsupp.ext fun k => by fin_cases k <;> simp
    rw [← this]
    exact MvPolynomial.mem_support_iff.1 he

/-- A matrix of `SL₂(ℂ)` has upper left entry `a` and vanishing lower left entry exactly when the
first basis vector is an eigenvector for `a`. -/
theorem mulVec_one_zero_iff (A : SL(2, ℂ)) (a : ℂ) :
    A.1.mulVec ![1, 0] = a • ![1, 0] ↔ A 1 0 = 0 ∧ A 0 0 = a := by
  simp [funext_iff, Fin.forall_fin_two, and_comm]

/-- The eigenvalue set of upper triangular pairs is that of pairs with a common eigenvector. -/
theorem mem_eigenvalueSet_iff_other {G : Type*} [Group G] (ℓ μ : G) (x : ℂ × ℂ) :
    x ∈ Canon.CharacterVariety.eigenvalueSet μ ℓ ↔ ![x.1, x.2] ∈ eigenvalueSet G ℓ μ := by
  constructor
  · rintro ⟨ρ, v, hv, hl, hm⟩
    obtain ⟨g, hg⟩ : ∃ g : SL(2, ℂ), g.1.mulVec ![1, 0] = v := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 => hv (by funext i; fin_cases i <;> simp [h0, h1])
        refine ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], by simp [Matrix.det_fin_two, h1]⟩, ?_⟩
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
      · refine ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, ?_⟩
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have key : ∀ (h : G) (a : ℂ), (ρ h).1.mulVec v = a • v →
        (((MulAut.conj g⁻¹).toMonoidHom.comp ρ) h).1.mulVec ![1, 0] = a • ![1, 0] := by
      intro h a hh
      show (g⁻¹ * ρ h * g⁻¹⁻¹).1.mulVec ![1, 0] = _
      rw [inv_inv, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hg,
        Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hh, Matrix.mulVec_smul, ← hg,
        Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    obtain ⟨a, b⟩ := (mulVec_one_zero_iff _ _).1 (key ℓ _ hl)
    obtain ⟨c, d⟩ := (mulVec_one_zero_iff _ _).1 (key μ _ hm)
    exact ⟨_, a, c, by simpa using b, by simpa using d⟩
  · rintro ⟨ρ, a, c, b, d⟩
    refine ⟨ρ, ![1, 0], fun h => by simpa using congrFun h 0,
      (mulVec_one_zero_iff _ _).2 ⟨a, by simpa using b⟩,
      (mulVec_one_zero_iff _ _).2 ⟨c, by simpa using d⟩⟩

variable {G : Type*} [Group G] {ℓ μ : G}

/-- The vanishing ideals of the eigenvalue sets correspond. -/
theorem toIterated_mem_planeVanishingIdeal_iff (p : MvPolynomial (Fin 2) ℂ) :
    toIterated p ∈
        Canon.CharacterVariety.planeVanishingIdeal (Canon.CharacterVariety.eigenvalueSet μ ℓ) ↔
      p ∈ MvPolynomial.vanishingIdeal ℂ (eigenvalueSet G ℓ μ) := by
  constructor
  · intro h y hy
    have hy' : y = ![y 0, y 1] := by funext i; fin_cases i <;> rfl
    have h2 := h (y 0, y 1) ((mem_eigenvalueSet_iff_other ℓ μ _).2 (hy' ▸ hy))
    rw [evalEval_toIterated] at h2
    rw [hy']
    exact h2
  · intro h x hx
    rw [evalEval_toIterated]
    exact h _ ((mem_eigenvalueSet_iff_other ℓ μ x).1 hx)

/-- The vanishing ideal of the upper triangular eigenvalue set is the preimage of the other
part of the library's. -/
theorem comap_planeVanishingIdeal :
    (Canon.CharacterVariety.planeVanishingIdeal
        (Canon.CharacterVariety.eigenvalueSet μ ℓ)).comap
      ((toIterated (R := ℂ)).toRingHom) = MvPolynomial.vanishingIdeal ℂ (eigenvalueSet G ℓ μ) :=
  Ideal.ext fun p => toIterated_mem_planeVanishingIdeal_iff p

/-- The one-dimensional parts of the two closures correspond. -/
theorem mem_curvePart_iff_mem_purePart (x : ℂ × ℂ) :
    x ∈ Canon.CharacterVariety.curvePart (Canon.CharacterVariety.eigenvalueSet μ ℓ) ↔
      ![x.1, x.2] ∈ MvPolynomial.purePart ℂ 1 (eigenvalueSet G ℓ μ) := by
  have hs : Function.Surjective (toIterated (R := ℂ)).toRingHom := toIterated.surjective
  have hdim : ∀ P : Ideal ℂ[X][X],
      ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ P.comap (toIterated (R := ℂ)).toRingHom) =
        ringKrullDim (ℂ[X][X] ⧸ P) := fun P =>
    ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv _ _ toIterated (Ideal.map_comap_of_surjective _ hs P).symm)
  have hmin : (MvPolynomial.vanishingIdeal ℂ (eigenvalueSet G ℓ μ)).minimalPrimes =
      Ideal.comap (toIterated (R := ℂ)).toRingHom ''
        (Canon.CharacterVariety.planeVanishingIdeal
          (Canon.CharacterVariety.eigenvalueSet μ ℓ)).minimalPrimes := by
    rw [← comap_planeVanishingIdeal, Ideal.comap_minimalPrimes_eq_of_surjective hs]
  rw [MvPolynomial.mem_purePart, hmin]
  constructor
  · rintro ⟨P, hP, hd, hx⟩
    refine ⟨_, ⟨P, hP, rfl⟩, by rw [hdim, hd]; rfl, fun p hp => ?_⟩
    rw [← evalEval_toIterated]
    exact hx _ hp
  · rintro ⟨_, ⟨P, hP, rfl⟩, hd, hx⟩
    refine ⟨P, hP, by rw [← hdim, hd]; rfl, fun p hp => ?_⟩
    have h := hx (toIterated.symm p) (Ideal.mem_comap.2
      (show toIterated (toIterated.symm p) ∈ P by rwa [RingEquiv.apply_symm_apply]))
    rwa [← evalEval_toIterated, RingEquiv.apply_symm_apply] at h

/-- The end points of an exposed segment of a convex hull belong to the set. -/
theorem mem_of_isExposed_convexHull_segment {s : Set (ℝ × ℝ)} {a b : ℝ × ℝ} (hab : a ≠ b)
    (h : IsExposed ℝ (convexHull ℝ s) (segment ℝ a b)) : a ∈ s := by
  refine extremePoints_convexHull_subset (h.isExtreme.extremePoints_subset_extremePoints ?_)
  refine ⟨left_mem_segment ℝ a b, fun x hx y hy hxy => ?_⟩
  rw [segment_eq_image'] at hx hy
  obtain ⟨s₁, hs₁, rfl⟩ := hx
  obtain ⟨t₁, ht₁, rfl⟩ := hy
  obtain ⟨c, d, hc, hd, hcd, he⟩ := hxy
  have h0 : (c * s₁ + d * t₁) • (b - a) = 0 := by
    have : (c + d) • a + (c * s₁ + d * t₁) • (b - a) = a := by
      refine Eq.trans ?_ he
      dsimp only
      module
    rwa [hcd, one_smul, add_eq_left] at this
  have h1 := (smul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 hab.symm)
  have : s₁ = 0 := by nlinarith [hs₁.1, ht₁.1, mul_nonneg hd.le ht₁.1]
  simp [this]

/-- A lattice point as a point of the real plane, in the other part of the library. -/
theorem realPoint_eq (e : ℤ × ℤ) :
    Canon.CharacterVariety.realPoint e = ((e.1 : ℝ), (e.2 : ℝ)) := rfl

/-- A Newton side of a polynomial is a side in the other part of the library for the same exponents. -/
theorem isNewtonSide_exponentSupport {p : MvPolynomial (Fin 2) R} {u v : ℤ × ℤ}
    (h : p.IsNewtonSide u v) :
    Canon.CharacterVariety.IsNewtonSide
      (Canon.CharacterVariety.exponentSupport (toIterated p)) u v := by
  obtain ⟨huv, hexp⟩ := h
  have hpoly : Canon.CharacterVariety.newtonPolygon
      (Canon.CharacterVariety.exponentSupport (toIterated p)) = p.newtonPolygon := by
    rw [Canon.CharacterVariety.newtonPolygon, exponentSupport_toIterated, Set.image_image,
      MvPolynomial.newtonPolygon]
    congr 1
  have hinj : ∀ a b : ℤ × ℤ, Canon.CharacterVariety.realPoint a =
      Canon.CharacterVariety.realPoint b → a = b := fun a b hab => by
    simp only [realPoint_eq, Prod.mk.injEq, Int.cast_inj] at hab
    exact Prod.ext hab.1 hab.2
  rw [← hpoly, Canon.CharacterVariety.newtonPolygon] at hexp
  have hu := mem_of_isExposed_convexHull_segment (fun e => huv (hinj u v e)) hexp
  have hv := mem_of_isExposed_convexHull_segment (fun e => huv (hinj v u e).symm)
    (segment_symm ℝ (_ : ℝ × ℝ) _ ▸ hexp)
  obtain ⟨u', hu', eu⟩ := hu
  obtain ⟨v', hv', ev⟩ := hv
  exact ⟨hinj u' u eu ▸ hu', hinj v' v ev ▸ hv', huv, hexp⟩

end APolynomial

open APolynomial MvPolynomial in
/-- A side of the Newton polygon of an A-polynomial of a group with two elements is a side of the
Newton polygon of an A-polynomial of the other part of the library, which exists: the two differ by a
constant. -/
theorem IsAPolynomial.exists_isAPolynomialOf_isNewtonSide {G : Type*} [Group G] {ℓ μ : G}
    {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial G ℓ μ A) {u v : ℤ × ℤ}
    (h : A.IsNewtonSide u v) :
    ∃ B : ℂ[X][X], Canon.CharacterVariety.IsAPolynomialOf μ ℓ B ∧
      Canon.CharacterVariety.IsNewtonSide (Canon.CharacterVariety.exponentSupport B) u v := by
  set f := map (Int.castRingHom ℂ) A with hf
  have hzero : zeroLocus ℂ (Ideal.span {f}) = purePart ℂ 1 (eigenvalueSet G ℓ μ) :=
    hA.2.2.trans (purePart_zeroLocus_vanishingIdeal 1 _)
  have hsupp : f.support = A.support :=
    MvPolynomial.support_map_of_injective _ (Int.cast_injective (α := ℂ))
  have hfside : f.IsNewtonSide u v := by
    simpa only [IsNewtonSide, newtonPolygon, hsupp] using h
  by_cases hbot : Canon.CharacterVariety.planeVanishingIdeal
      (Canon.CharacterVariety.eigenvalueSet μ ℓ) = ⊥
  · exfalso
    have hI : vanishingIdeal ℂ (eigenvalueSet G ℓ μ) = ⊥ := by
      rw [← comap_planeVanishingIdeal, hbot]
      exact Ideal.comap_bot_of_injective _ toIterated.injective
    have hempty : zeroLocus ℂ (Ideal.span {f}) = ∅ := by
      rw [hzero]
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨P, hP, hd, -⟩ := mem_purePart.1 hx
      have hP0 : P = ⊥ := by
        rw [hI] at hP
        exact le_antisymm (hP.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le) bot_le
      subst hP0
      rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (MvPolynomial (Fin 2) ℂ)),
        MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin] at hd
      exact absurd hd (by norm_num)
    have hone : zeroLocus ℂ (Ideal.span {(1 : MvPolynomial (Fin 2) ℂ)}) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      simpa using hx 1 (Ideal.mem_span_singleton_self _)
    obtain ⟨c, -, hc⟩ := PlaneLocus.exists_C_mul_eq_of_zeroLocus_eq squarefree_one hA.2.1
      (hone.trans hempty.symm)
    obtain ⟨huv, hexp⟩ := hfside
    have hsub : Set.Subsingleton (f.newtonPolygon) := by
      rw [newtonPolygon, show f = C c from hc.trans (mul_one _)]
      refine Set.Subsingleton.anti ?_ (convexHull_mono (Set.image_mono
        (Finset.coe_subset.2 (support_monomial_subset (s := 0) (a := c)))))
      simp
    refine huv ?_
    have h2 := hsub (hexp.subset (left_mem_segment ℝ _ _))
      (hexp.subset (right_mem_segment ℝ _ _))
    simp only [Prod.mk.injEq, Int.cast_inj] at h2
    exact Prod.ext h2.1 h2.2
  obtain ⟨B, hB⟩ := Canon.CharacterVariety.exists_isAPolynomialOf hbot
  refine ⟨B, hB, ?_⟩
  have hBzero : zeroLocus ℂ (Ideal.span {toIterated.symm B}) =
      purePart ℂ 1 (eigenvalueSet G ℓ μ) := by
    ext x
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [zeroLocus_span, hx, ← mem_curvePart_iff_mem_purePart (x 0, x 1),
      hB.curvePart_eigenvalueSet]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    rw [← evalEval_toIterated, RingEquiv.apply_symm_apply]
  obtain ⟨c, hc, hfc⟩ := PlaneLocus.exists_C_mul_eq_of_zeroLocus_eq
    (PlaneLocus.squarefree_ringEquiv toIterated.symm hB.1) hA.2.1 (hBzero.trans hzero.symm)
  have hB' : Canon.CharacterVariety.exponentSupport (toIterated f) =
      Canon.CharacterVariety.exponentSupport B := by
    ext e
    simp only [Canon.CharacterVariety.exponentSupport, Set.mem_ofPred_eq]
    refine exists_congr fun i => exists_congr fun j => and_congr_right' ?_
    rw [show f = C c * toIterated.symm B from hfc, map_mul, RingEquiv.apply_symm_apply]
    simp [toIterated, Polynomial.coeff_C_mul, hc]
  exact hB' ▸ isNewtonSide_exponentSupport hfside
