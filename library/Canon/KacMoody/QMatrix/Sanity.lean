/-
Tests for the matrices `Q` attached to a Cartan matrix.
-/
import Canon.Algebra.GradedQuiverHeckeAlgebra
import Canon.KacMoody.QMatrix
import Canon.KacMoody.StandardDatum
import Canon.KLR.ParameterPolynomials
import Canon.Lemmas.KacMoody.QMatrix
import Canon.Lemmas.KLR.ParameterPolynomials
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.RepresentationTheory.Categorification.TwoKacMoody.TwoCategory.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Tests for `KacMoody.IsQMatrix`

* The universal matrix of Rouquier over his ring of parameters is of the kind, and a matrix over
  a commutative ring is of the kind exactly when it is the image of the universal matrix under a
  ring morphism: this gives the notion of the source back.
* Examples: the matrix of Khovanov and Lauda of every Cartan datum; in type `A₂` the matrices
  `u + v`, `u - v` and `2 u + v + 5` over a field, the last with a constant term; in type `B₂`
  the pair `u² + v`, `u + v²`.
* Matrices that are not of the kind: a non-zero diagonal; a leading coefficient `2` over `ℤ`;
  the zero matrix; an entry without exchange of the variables; a monomial `u v` for `a_st = -1`;
  the exponents of `B₂` the wrong way round; any matrix for a matrix `a` that is not Cartan.
* The coefficient of `v^{m_ts}` is a unit; for `a_st = 0` the entry is a constant.
* Comparison: with homogeneity the kind is that of parameter polynomials of a Cartan datum; it is
  the kind of `TwoKacMoody.ParameterMatrix` for a Cartan matrix.
-/

namespace KacMoody.QMatrixSanity

universe u w

open MvPolynomial

section Universal

open QuiverHeckeAlgebra

variable {I : Type u} {a : Matrix I I ℤ} {k : Type w} [CommRing k]

/-- The entry `Q_st`, `s ≠ t`, `a_st ≠ 0`, of the image of the universal matrix as a combination
of monomials. -/
theorem map_parameterMatrix_of_ne (f : QuiverHecke.UnivBase a →+* k) {s t : I} (h : s ≠ t)
    (h0 : a s t ≠ 0) :
    MvPolynomial.map f (parameterMatrix a s t) =
      monomial (Finsupp.single 0 (-a s t).toNat) (f (unitParameter a s t h)) +
        monomial (Finsupp.single 1 (-a t s).toNat) (f (unitParameter a t s h.symm)) +
        ∑ r : Fin (-a s t).toNat, ∑ p : Fin (-a t s).toNat,
          monomial (Finsupp.single 0 (r : ℕ) + Finsupp.single 1 (p : ℕ))
            (f (mixedParameter a s t h r p)) := by
  classical
  rw [parameterMatrix, dif_neg h, if_neg h0]
  have e1 : ∀ (c : k) (i : Fin 2) (m : ℕ),
      C c * X i ^ m = monomial (Finsupp.single i m) c :=
    fun c i m => C_mul_X_pow_eq_monomial
  have e3 : ∀ (c : k) (r p : ℕ),
      monomial (Finsupp.single 0 r) c * X (1 : Fin 2) ^ p =
        monomial (Finsupp.single 0 r + Finsupp.single 1 p) c :=
    fun c r p => by rw [X_pow_eq_monomial, monomial_mul, mul_one]
  simp only [map_add, map_mul, map_pow, map_sum, map_C, map_X, e1, e3]
  exact add_right_comm _ _ _

/-- The universal matrix for two colours with `a_st = 0` is the constant `t_st`. -/
theorem map_parameterMatrix_of_eq_zero (f : QuiverHecke.UnivBase a →+* k) {s t : I} (h : s ≠ t)
    (h0 : a s t = 0) :
    MvPolynomial.map f (parameterMatrix a s t) = C (f (unitParameter a s t h)) := by
  classical
  rw [parameterMatrix, dif_neg h, if_pos h0, map_C]

/-- For a Cartan matrix, Rouquier's universal matrix over his ring of parameters is of the kind
attached to it. -/
theorem isQMatrix_parameterMatrix (ha : IsCartanMatrix a) :
    IsQMatrix a (parameterMatrix a) := by
  classical
  have key : ∀ s t, MvPolynomial.map (RingHom.id (QuiverHecke.UnivBase a))
      (parameterMatrix a s t) = parameterMatrix a s t := fun s t => MvPolynomial.map_id _
  have pos : ∀ {s t}, s ≠ t → a s t ≠ 0 → (-a s t).toNat ≠ 0 := fun {s t} h h0 => by
    have := ha.nonpos s t h; omega
  refine ⟨ha, fun s => by simp [parameterMatrix], fun s t => ?_, fun s t h => ?_,
    fun s t h m hm => ?_⟩
  · by_cases h : s = t
    · subst h; simp [parameterMatrix]
    rw [← key t s, ← key s t]
    by_cases h0 : a s t = 0
    · rw [map_parameterMatrix_of_eq_zero _ h h0,
        map_parameterMatrix_of_eq_zero _ (Ne.symm h) ((ha.zero_iff s t).1 h0), rename_C]
      have e : unitParameter a t s (Ne.symm h) = unitParameter a s t h := by
        unfold unitParameter
        rw [show (Quot.mk _ ⟨(t, s), Ne.symm h⟩ : QuiverHecke.UnitVar a) = Quot.mk _ ⟨(s, t), h⟩
          from Quot.sound ⟨(ha.zero_iff s t).1 h0, rfl⟩]
      rw [e]
    · rw [map_parameterMatrix_of_ne _ h h0,
        map_parameterMatrix_of_ne _ (Ne.symm h) fun e => h0 ((ha.zero_iff s t).2 e)]
      simp only [map_add, map_sum, rename_monomial, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [add_comm (monomial (Finsupp.single 0 (-a t s).toNat) _), Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_)
      rw [add_comm]
      congr 2
      exact congrArg X (Subtype.ext Sym2.eq_swap)
  · have hu : ∀ {x y : I} (e : x ≠ y), IsUnit (unitParameter a x y e) := fun {x y} e => by
      refine IsUnit.map C ?_
      refine isUnit_iff_exists_inv.2
        ⟨AddMonoidAlgebra.single (-Finsupp.single (Quot.mk _ ⟨(x, y), e⟩) 1) 1, ?_⟩
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]
    rw [← key s t]
    by_cases h0 : a s t = 0
    · rw [map_parameterMatrix_of_eq_zero _ h h0, h0, neg_zero, Int.toNat_zero,
        Finsupp.single_zero, coeff_zero_C]
      exact hu h
    · rw [map_parameterMatrix_of_ne _ h h0, coeff_add, coeff_add, coeff_monomial,
        coeff_monomial, if_pos rfl, if_neg, add_zero, coeff_sum, Finset.sum_eq_zero, add_zero]
      · exact hu h
      · intro r _
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [coeff_monomial, if_neg]
        intro e
        have := DFunLike.congr_fun e 0
        simp at this
        exact r.2.ne this
      · intro e
        have := DFunLike.congr_fun e 0
        simp at this
        exact pos h h0 (by omega)
  · rw [← key s t] at hm
    rw [mem_support_iff] at hm
    by_cases h0 : a s t = 0
    · rw [map_parameterMatrix_of_eq_zero _ h h0, coeff_C] at hm
      left
      rw [h0, neg_zero, Int.toNat_zero, Finsupp.single_zero]
      by_contra hne
      exact hm (if_neg (Ne.symm hne))
    · rw [map_parameterMatrix_of_ne _ h h0] at hm
      by_contra hn
      simp only [not_or, not_and, not_lt] at hn
      apply hm
      rw [coeff_add, coeff_add, coeff_monomial, coeff_monomial, if_neg (Ne.symm hn.1),
        if_neg (Ne.symm hn.2.1), zero_add, zero_add, coeff_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_monomial, if_neg]
      intro e
      subst e
      refine absurd (hn.2.2 ?_) (not_le.2 ?_)
      · have := r.2; simp; omega
      · have := p.2; simp; omega

/-- A matrix is of the kind attached to a Cartan matrix exactly when it is the image of
Rouquier's universal matrix under a ring morphism from his ring of parameters. -/
theorem isQMatrix_iff_exists_ringHom (ha : IsCartanMatrix a)
    (Q : I → I → MvPolynomial (Fin 2) k) :
    IsQMatrix a Q ↔ ∃ f : QuiverHecke.UnivBase a →+* k,
      ∀ s t, Q s t = MvPolynomial.map f (parameterMatrix a s t) := by
  classical
  constructor
  · intro hQ
    let u : QuiverHecke.UnitVar a → kˣ := Quot.lift
      (fun p => (hQ.isUnit_coeff p.1.1 p.1.2 p.2).unit) (by
        rintro ⟨⟨x, y⟩, hxy⟩ ⟨⟨x', y'⟩, hxy'⟩ ⟨h0, e⟩
        change a x y = 0 at h0
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
        obtain ⟨ex, ey⟩ := e
        subst x' y'
        refine Units.ext ?_
        change coeff (Finsupp.single 0 (-a x y).toNat) (Q x y) =
          coeff (Finsupp.single 0 (-a y x).toNat) (Q y x)
        rw [h0, (ha.zero_iff x y).1 h0, hQ.symm x y, neg_zero, Int.toNat_zero,
          Finsupp.single_zero]
        simpa using (coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
          (Q x y) 0).symm)
    let φ : (QuiverHecke.UnitVar a →₀ ℤ) →+ Additive kˣ :=
      Finsupp.liftAddHom fun v => zmultiplesHom _ (Additive.ofMul (u v))
    let g : AddMonoidAlgebra ℤ (QuiverHecke.UnitVar a →₀ ℤ) →+* k :=
      (AddMonoidAlgebra.lift ℤ k _
        ((Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft φ))).toRingHom
    let c : QuiverHecke.DefVar a → k := fun z => Sym2.lift
      ⟨fun x y => coeff (Finsupp.single 0 x.2 + Finsupp.single 1 y.2) (Q x.1 y.1),
        fun x y => (hQ.coeff_add_single_swap x.1 y.1 x.2 y.2).symm⟩ z.1
    let f : QuiverHecke.UnivBase a →+* k := eval₂Hom g c
    refine ⟨f, fun s t => ?_⟩
    by_cases h : s = t
    · subst h; simp [hQ.diag, parameterMatrix]
    have hft : ∀ {x y : I} (e : x ≠ y),
        f (unitParameter a x y e) = coeff (Finsupp.single 0 (-a x y).toNat) (Q x y) := by
      intro x y e
      simp only [f, unitParameter, eval₂Hom_C]
      change (AddMonoidAlgebra.lift ℤ k _ _) (AddMonoidAlgebra.single _ 1) = _
      rw [AddMonoidAlgebra.lift_single, one_smul]
      simp [φ, u]
    have hfm : ∀ {x y : I} (e : x ≠ y) (r : Fin (-a x y).toNat) (p : Fin (-a y x).toNat),
        f (mixedParameter a x y e r p) =
          coeff (Finsupp.single 0 (r : ℕ) + Finsupp.single 1 (p : ℕ)) (Q x y) := by
      intro x y e r p
      simp only [f, mixedParameter, eval₂Hom_X', c, Sym2.lift_mk]
    by_cases h0 : a s t = 0
    · rw [map_parameterMatrix_of_eq_zero f h h0, hft h, hQ.eq_C_of_eq_zero h h0, h0]
      simp
    rw [map_parameterMatrix_of_ne f h h0]
    have p1 : (-a s t).toNat ≠ 0 := by have := ha.nonpos s t h; omega
    ext m
    rw [coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_sum]
    simp only [coeff_sum, coeff_monomial, hft, hfm]
    by_cases hu : m = Finsupp.single 0 (-a s t).toNat
    · subst hu
      rw [if_pos rfl, if_neg, add_zero, Finset.sum_eq_zero, add_zero]
      · refine fun r _ => Finset.sum_eq_zero fun p _ => if_neg fun e => r.2.ne ?_
        simpa [Finsupp.single_apply] using DFunLike.congr_fun e 0
      · intro e
        have := DFunLike.congr_fun e 0
        simp at this
        exact p1 (by omega)
    rw [if_neg (Ne.symm hu), zero_add]
    by_cases hv : m = Finsupp.single 1 (-a t s).toNat
    · subst hv
      rw [if_pos rfl, Finset.sum_eq_zero, add_zero, hQ.coeff_single_one]
      refine fun r _ => Finset.sum_eq_zero fun p _ => if_neg fun e => p.2.ne ?_
      simpa [Finsupp.single_apply] using DFunLike.congr_fun e 1
    rw [if_neg (Ne.symm hv), zero_add]
    have hm : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) = m := by
      ext i; fin_cases i <;> simp
    by_cases hb : m 0 < (-a s t).toNat ∧ m 1 < (-a t s).toNat
    · rw [Finset.sum_eq_single (⟨m 0, hb.1⟩ : Fin _),
        Finset.sum_eq_single (⟨m 1, hb.2⟩ : Fin _)]
      · rw [if_pos hm, hm]
      · intro p _ hp
        refine if_neg fun e => hp (Fin.ext ?_)
        simpa [Finsupp.single_apply] using DFunLike.congr_fun e 1
      · exact fun e => absurd (Finset.mem_univ _) e
      · intro r _ hr
        refine Finset.sum_eq_zero fun p _ => if_neg fun e => hr (Fin.ext ?_)
        simpa [Finsupp.single_apply] using DFunLike.congr_fun e 0
      · exact fun e => absurd (Finset.mem_univ _) e
    · rw [Finset.sum_eq_zero]
      · by_contra hc
        rcases hQ.support s t h m (mem_support_iff.2 hc) with e | e | e
        exacts [hu e, hv e, hb e]
      · refine fun r _ => Finset.sum_eq_zero fun p _ => if_neg fun e => hb ?_
        subst e
        exact ⟨by simpa using r.2, by simpa using p.2⟩
  · rintro ⟨f, hf⟩
    have e : Q = fun s t => MvPolynomial.map f (parameterMatrix a s t) :=
      funext fun s => funext fun t => hf s t
    rw [e]
    exact (isQMatrix_parameterMatrix ha).map f

end Universal

/-! ### Examples -/

/-- The Cartan matrix of a Cartan datum is a Cartan matrix. -/
theorem isCartanMatrix_cartan {I : Type*} (D : QuantumGroup.CartanDatum I) :
    IsCartanMatrix D.cartan := by
  refine ⟨D.cartan_diag, D.cartan_nonpos, fun i j => ?_⟩
  have h := D.symm i j
  have hi : (D.d i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (D.d_pos i).ne'
  have hj : (D.d j : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (D.d_pos j).ne'
  constructor <;> intro h0 <;> rw [h0, mul_zero] at h
  · exact (mul_eq_zero.mp h.symm).resolve_left hj
  · exact (mul_eq_zero.mp h).resolve_left hi

/-- With homogeneity the kind attached to the Cartan matrix of a Cartan datum is that of its
parameter polynomials. -/
theorem isParameterPolynomials_iff {I : Type*} {k : Type*} [CommRing k]
    (D : QuantumGroup.CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k) :
    KLR.IsParameterPolynomials D Q ↔ IsQMatrix D.cartan Q ∧
      ∀ i j, i ≠ j → IsWeightedHomogeneous ![D.pairing i i, D.pairing j j] (Q i j)
        (-(2 * D.pairing i j)) := by
  have e : ∀ i, D.pairing i i = 2 * (D.d i : ℤ) := fun i => by
    rw [QuantumGroup.CartanDatum.pairing, D.cartan_diag, mul_comm]
  have e' : ∀ i j, -(2 * D.pairing i j) = -(2 * (D.d i : ℤ) * D.cartan i j) := fun i j => by
    rw [QuantumGroup.CartanDatum.pairing, mul_assoc]
  constructor
  · intro h
    refine ⟨⟨isCartanMatrix_cartan D, h.diag, h.symm, h.isUnit_coeff, fun i j hij m hm => ?_⟩,
      fun i j hij => by rw [e, e, e']; exact h.isWeightedHomogeneous i j hij⟩
    have hc := mem_support_iff.1 hm
    have h1 : coeff (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0)) (Q j i) ≠ 0 := by
      have he : (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0) : Fin 2 →₀ ℕ) =
          m.mapDomain (Equiv.swap 0 1) := by
        ext x; fin_cases x <;> simp [Finsupp.mapDomain_equiv_apply]
      rw [h.symm i j, he, coeff_rename_mapDomain _ (Equiv.injective _)]
      exact hc
    have l1 := h.le_of_coeff_ne_zero hc
    have l2 := h.le_of_coeff_ne_zero h1
    simp at l2
    by_cases h0 : (m 0 : ℤ) = -D.cartan i j
    · have := h.eq_zero_of_coeff_ne_zero hc h0
      left; ext x; fin_cases x <;> simp <;> omega
    by_cases h2 : (m 1 : ℤ) = -D.cartan j i
    · have := h.eq_zero_of_coeff_ne_zero h1 (by simpa [Finsupp.single_apply] using h2)
      simp at this
      right; left; ext x; fin_cases x <;> simp <;> omega
    right; right
    omega
  · rintro ⟨h, hh⟩
    refine ⟨h.diag, fun i j hij => ?_, h.isUnit_coeff, h.symm⟩
    have := hh i j hij
    rwa [e, e, e'] at this

/-- For a Cartan matrix, the kind is that of the bundled matrices of parameters. -/
theorem isQMatrix_iff_parameterMatrix {I : Type*} {k : Type*} [CommRing k] {a : Matrix I I ℤ}
    (ha : IsCartanMatrix a) (Q : I → I → MvPolynomial (Fin 2) k) :
    IsQMatrix a Q ↔ ∃ P : TwoKacMoody.ParameterMatrix a k, P.toMatrix = Q := by
  constructor
  · exact fun h => ⟨⟨Q, h.diag, fun i j => h.symm j i, h.isUnit_coeff,
      fun i j hij m hm => h.support i j hij m (mem_support_iff.2 hm)⟩, rfl⟩
  · rintro ⟨P, rfl⟩
    exact ⟨ha, P.self_eq_zero, fun i j => P.swap_eq j i, P.leading_isUnit,
      fun i j hij m hm => P.support_degree i j hij m (mem_support_iff.1 hm)⟩

/-- The matrix of Khovanov and Lauda of a Cartan datum is of the kind. -/
theorem isQMatrix_standardDatum {I : Type*} (k : Type*) [CommRing k]
    (D : QuantumGroup.CartanDatum I) : IsQMatrix D.cartan (standardDatum k D) := by
  classical
  refine ((isParameterPolynomials_iff D _).1 ⟨fun i => by simp [standardDatum],
    fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_⟩).1
  · have h := standardDatum_isWeightedHomogeneous k D i j hij
    simpa [QuantumGroup.CartanDatum.pairing, D.cartan_diag, mul_comm, mul_assoc, mul_left_comm]
      using h
  · rw [coeff_single_standardDatum D k hij]
    exact isUnit_one
  · by_cases h : i = j
    · subst h; simp [standardDatum]
    have hji : ¬ j = i := fun e => h e.symm
    have hz := (isCartanMatrix_cartan D).zero_iff i j
    by_cases h0 : D.cartan i j = 0
    · simp [standardDatum, h, hji, h0, hz.1 h0]
    · simp [standardDatum, h, hji, h0, (not_congr hz).1 h0, add_comm]

/-- In type `A₂` over `ℤ` the matrix `u - v`, `v - u` is of the kind: signs are allowed. -/
theorem isQMatrix_typeA_two_signed :
    IsQMatrix !![2, -1; -1, 2]
      (![![0, X 0 - X 1], ![X 1 - X 0, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  have ha : IsCartanMatrix (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) :=
    ⟨fun i => by fin_cases i <;> rfl, fun i j => by fin_cases i <;> fin_cases j <;> simp,
      fun i j => by fin_cases i <;> fin_cases j <;> simp⟩
  classical
  refine ⟨ha, fun s => ?_, fun s t => ?_, fun s t h => ?_,
    fun s t h m hm => ?_⟩
  · fin_cases s <;> rfl
  · fin_cases s <;> fin_cases t <;> simp
  · fin_cases s <;> fin_cases t <;> first
      | exact absurd rfl h
      | simp [coeff_X, Finsupp.single_eq_single_iff]
  · fin_cases s <;> fin_cases t
    · exact absurd rfl h
    all_goals first
      | exact absurd rfl h
      | (rw [mem_support_iff] at hm
         simp [coeff_X] at hm
         split_ifs at hm <;> simp_all)

/-- In type `A₂` over `ℚ` the matrix `2 u + v + 5` with its transpose is of the kind: the leading
coefficients are any units and a constant term is allowed, though it is not homogeneous. -/
theorem isQMatrix_typeA_two_inhomogeneous :
    IsQMatrix !![2, -1; -1, 2]
      (![![0, C 2 * X 0 + X 1 + C 5], ![X 0 + C 2 * X 1 + C 5, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ) := by
  have ha : IsCartanMatrix (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) :=
    ⟨fun i => by fin_cases i <;> rfl, fun i j => by fin_cases i <;> fin_cases j <;> simp,
      fun i j => by fin_cases i <;> fin_cases j <;> simp⟩
  classical
  refine ⟨ha, fun s => ?_, fun s t => ?_, fun s t h => ?_,
    fun s t h m hm => ?_⟩
  · fin_cases s <;> rfl
  · fin_cases s <;> fin_cases t <;> simp [add_comm]
  · fin_cases s <;> fin_cases t <;> first
      | exact absurd rfl h
      | simp [coeff_X, coeff_C, Finsupp.single_eq_single_iff, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  · fin_cases s <;> fin_cases t
    · exact absurd rfl h
    all_goals first
      | exact absurd rfl h
      | (rw [mem_support_iff] at hm
         simp [coeff_X, coeff_C] at hm
         split_ifs at hm <;> subst_vars <;> simp_all)

/-! ### Matrices that are not of the kind -/

/-- A non-zero diagonal entry is not allowed. -/
theorem not_isQMatrix_diag :
    ¬ IsQMatrix !![2, -1; -1, 2]
      (![![1, X 0 + X 1], ![X 0 + X 1, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) :=
  fun h => by simpa using h.diag 0

/-- The leading coefficient `2` over `ℤ` is not allowed: it is no unit. -/
theorem not_isQMatrix_two :
    ¬ IsQMatrix !![2, -1; -1, 2]
      (![![0, C 2 * X 0 + X 1], ![X 0 + C 2 * X 1, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.isUnit_coeff 0 1 (by decide)
  change IsUnit (coeff (Finsupp.single 0 1) (C 2 * X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) at h0
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_X] at h0
  simp [Finsupp.single_eq_single_iff, Int.isUnit_iff] at h0

/-- The zero matrix is not of the kind for two colours. -/
theorem not_isQMatrix_zero :
    ¬ IsQMatrix !![2, -1; -1, 2] (fun _ _ => (0 : MvPolynomial (Fin 2) ℤ)) := by
  intro h
  simpa using h.isUnit_coeff 0 1 (by decide)

/-- `Q_10` is `Q_01` with the variables exchanged, not the same polynomial. -/
theorem not_isQMatrix_same_variables :
    ¬ IsQMatrix !![2, -1; -1, 2]
      (![![0, X 0 - X 1], ![X 0 - X 1, 0]] : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := congrArg (eval ![(1 : ℤ), 0]) (h.symm 0 1)
  simp at h0

/-- For `a_st = a_ts = -1` the monomial `u v` may not occur. -/
theorem not_isQMatrix_mixed :
    ¬ IsQMatrix !![2, -1; -1, 2]
      (![![0, X 0 + X 1 + X 0 * X 1], ![X 0 + X 1 + X 0 * X 1, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  classical
  intro h
  have h0 := h.support 0 1 (by decide) (Finsupp.single 0 1 + Finsupp.single 1 1) (by
    rw [mem_support_iff]
    simp [X, monomial_mul, coeff_monomial, Finsupp.ext_iff, Finsupp.single_apply])
  simp [Finsupp.ext_iff, Finsupp.single_apply] at h0

/-- In type `B₂` with rows `(2, -2)` and `(-1, 2)` the exponent of `u` in `Q_01` is `2`, not
`1`: `u + v²` is refused as `Q_01`. -/
theorem not_isQMatrix_typeB2_transposed :
    ¬ IsQMatrix !![2, -2; -1, 2]
      (![![0, X 0 + X 1 ^ 2], ![X 0 ^ 2 + X 1, 0]] :
        Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ) := by
  intro h
  have h0 := h.isUnit_coeff 0 1 (by decide)
  simp [coeff_X, coeff_X_pow, Finsupp.single_eq_single_iff] at h0

/-- In type `B₂` the pair `u² + v`, `u + v²` is of the kind. -/
theorem isQMatrix_typeB2 :
    IsQMatrix QuantumGroup.CartanDatum.typeB2.cartan
      (standardDatum ℤ QuantumGroup.CartanDatum.typeB2) ∧
      standardDatum ℤ QuantumGroup.CartanDatum.typeB2 0 1 = X 0 ^ 2 + X 1 := by
  refine ⟨isQMatrix_standardDatum ℤ _, ?_⟩
  simp [standardDatum, QuantumGroup.CartanDatum.typeB2, CartanMatrix.B]

/-- No matrix of polynomials is of the kind for a matrix that is not a Cartan matrix. -/
theorem not_isQMatrix_of_not_isCartanMatrix {I : Type*} {k : Type*} [CommRing k]
    (a : Matrix I I ℤ) (ha : ¬ IsCartanMatrix a) (Q : I → I → MvPolynomial (Fin 2) k) :
    ¬ IsQMatrix a Q :=
  fun h => ha h.isCartanMatrix

/-- The coefficient of `v^{m_ts}` in `Q_st` is a unit, and for `a_st = 0` the entry is a constant
unit. -/
theorem isUnit_coeff_single_one {I : Type*} {k : Type*} [CommRing k] {a : Matrix I I ℤ}
    {Q : I → I → MvPolynomial (Fin 2) k} (h : IsQMatrix a Q) {s t : I} (hst : s ≠ t) :
    IsUnit (coeff (Finsupp.single 1 (-a t s).toNat) (Q s t)) ∧
      (a s t = 0 → IsUnit (Q s t)) := by
  refine ⟨by rw [h.coeff_single_one]; exact h.isUnit_coeff t s hst.symm, fun h0 => ?_⟩
  rw [h.eq_C_of_eq_zero hst h0]
  have := h.isUnit_coeff s t hst
  rw [h0] at this
  simpa using this.map (C : k →+* MvPolynomial (Fin 2) k)

end KacMoody.QMatrixSanity
