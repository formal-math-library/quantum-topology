import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoStableTorus
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Torus

/-!
# The cocharacters of `SL₂`

Over an algebraically closed field every cocharacter of `SL₂` is conjugate to `t ↦ diag(tⁿ, t⁻ⁿ)`
for a natural number `n`. For `n ≠ 0` its centraliser is a maximal torus, and the unipotent radical
of its parabolic subgroup is a root subgroup.

## Main results

* `ComplementaryLemmas.SLTwoFrobenius.exists_conj_of_frobeniusTorus`: the maximal tori of `SL₂` that are
  stable under Frobenius, each with a Borel subgroup.
-/

noncomputable section

open scoped MatrixGroups LaurentPolynomial
open HopfAlgebra HopfAlgebra.SLTwo Matrix

namespace ComplementaryLemmas.SLTwoFrobenius

variable {k : Type} [Field k]

/-- The matrix with the diagonal entries `tⁿ` and `t⁻ⁿ`. -/
def monomialDiag (k : Type) [Field k] (n : ℤ) : SL(2, k[T;T⁻¹]) :=
  ⟨!![LaurentPolynomial.T n, 0; 0, LaurentPolynomial.T (-n)], by
    rw [det_fin_two_of, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    simp⟩

theorem coe_monomialDiag (n : ℤ) :
    (monomialDiag k n).1 = !![LaurentPolynomial.T n, 0; 0, LaurentPolynomial.T (-n)] := rfl

theorem monomialDiag_mul_neg (n : ℤ) : monomialDiag k n * monomialDiag k (-n) = 1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_monomialDiag, coe_monomialDiag, Matrix.mul_fin_two,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, SpecialLinearGroup.coe_one,
    Matrix.one_fin_two]
  simp

theorem coe_monomialDiag_conj (n : ℤ) (g : SL(2, k)) :
    (monomialDiag k n * SpecialLinearGroup.map LaurentPolynomial.C g * monomialDiag k (-n)).1 =
      !![LaurentPolynomial.C (g.1 0 0), LaurentPolynomial.C (g.1 0 1) * LaurentPolynomial.T (2 * n);
        LaurentPolynomial.C (g.1 1 0) * LaurentPolynomial.T (-(2 * n)),
        LaurentPolynomial.C (g.1 1 1)] := by
  have hg : (SpecialLinearGroup.map LaurentPolynomial.C g).1 = !![LaurentPolynomial.C (g.1 0 0),
      LaurentPolynomial.C (g.1 0 1); LaurentPolynomial.C (g.1 1 0),
        LaurentPolynomial.C (g.1 1 1)] := Matrix.eta_fin_two _
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hg, coe_monomialDiag,
    coe_monomialDiag, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [zero_mul, mul_zero, add_zero, zero_add, neg_neg, LaurentPolynomial.T_mul,
    LaurentPolynomial.mul_T_assoc, add_neg_cancel, neg_add_cancel, LaurentPolynomial.T_zero,
    mul_one, two_mul, neg_add]

/-- The diagonal matrices. -/
theorem exists_diagHom_eq_iff (g : SL(2, k)) :
    (∃ a, diagHom a = g) ↔ g.1 0 1 = 0 ∧ g.1 1 0 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h01, h10⟩
    have hdet := g.2
    rw [det_fin_two, h01, zero_mul, sub_zero] at hdet
    refine ⟨⟨g.1 0 0, g.1 1 1, hdet, (mul_comm _ _).trans hdet⟩,
      Subtype.ext (Eq.trans ?_ (Matrix.eta_fin_two g.1).symm)⟩
    rw [h01, h10]
    rfl

/-- The upper unitriangular matrices. -/
theorem exists_upperHom_eq_iff (g : SL(2, k)) :
    (∃ c, upperHom c = g) ↔ g.1 0 0 = 1 ∧ g.1 1 0 = 0 ∧ g.1 1 1 = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h00, h10, h11⟩
    refine ⟨.ofAdd (g.1 0 1), Subtype.ext (Eq.trans ?_ (Matrix.eta_fin_two g.1).symm)⟩
    rw [h00, h10, h11]
    rfl

theorem eq_zero_of_C_mul_T_eq {n : ℕ} (hn : n ≠ 0) {a b : k}
    (h : LaurentPolynomial.C a * LaurentPolynomial.T (2 * n) = LaurentPolynomial.C b) : a = 0 := by
  have h1 : Polynomial.toLaurent (Polynomial.C a * Polynomial.X ^ (2 * n)) =
      Polynomial.toLaurent (Polynomial.C b) := by
    rw [Polynomial.toLaurent_C_mul_X_pow, Polynomial.toLaurent_C, ← h]
    push_cast
    rfl
  have h2 := Polynomial.toLaurent_injective h1
  have h3 := congrArg (Polynomial.eval 0) h2
  have h4 := congrArg (Polynomial.eval 1) h2
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, zero_pow (mul_ne_zero two_ne_zero hn), mul_zero] at h3 h4
  rw [h4, h3]

theorem mul_T_neg_eq_iff (a b : k[T;T⁻¹]) (m : ℤ) :
    a * LaurentPolynomial.T (-m) = b ↔ a = b * LaurentPolynomial.T m := by
  constructor
  · rintro rfl
    rw [LaurentPolynomial.mul_T_assoc, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
  · rintro rfl
    rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

/-- For `n ≠ 0`, the conjugate of a constant matrix by `diag(tⁿ, t⁻ⁿ)` is constant if and only if
the matrix is diagonal. -/
theorem exists_conj_eq_constant_iff {n : ℕ} (hn : n ≠ 0) (g : SL(2, k)) :
    (∃ x : SL(2, k), monomialDiag k n * SpecialLinearGroup.map LaurentPolynomial.C g *
      monomialDiag k (-n) = SpecialLinearGroup.map LaurentPolynomial.C x) ↔
        ∃ a, diagHom a = g := by
  have hC : Function.Injective (LaurentPolynomial.C : k →+* k[T;T⁻¹]) := fun a b h =>
    Polynomial.C_injective (Polynomial.toLaurent_injective (by
      rwa [Polynomial.toLaurent_C, Polynomial.toLaurent_C]))
  rw [exists_diagHom_eq_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hx' := (coe_monomialDiag_conj (n : ℤ) g).symm.trans (congrArg Subtype.val hx)
    have h01 := congrFun (congrFun hx' 0) 1
    have h10 := (mul_T_neg_eq_iff _ _ _).1 (congrFun (congrFun hx' 1) 0)
    refine ⟨eq_zero_of_C_mul_T_eq hn h01, hC ?_⟩
    have h0 : x.1 1 0 = 0 := eq_zero_of_C_mul_T_eq hn h10.symm
    refine h10.trans ?_
    show LaurentPolynomial.C (x.1 1 0) * _ = _
    rw [h0, map_zero, zero_mul]
  · rintro ⟨h01, h10⟩
    refine ⟨g, Subtype.ext ((coe_monomialDiag_conj (n : ℤ) g).trans
      (Eq.trans ?_ (Matrix.eta_fin_two _).symm))⟩
    rw [h01, h10, map_zero, zero_mul, zero_mul]
    show _ = !![LaurentPolynomial.C (g.1 0 0), LaurentPolynomial.C (g.1 0 1);
      LaurentPolynomial.C (g.1 1 0), LaurentPolynomial.C (g.1 1 1)]
    rw [h01, h10, map_zero]

/-- For `n ≠ 0`, the conjugate of a constant matrix by `diag(tⁿ, t⁻ⁿ)` extends to `t = 0` with the
value `1` if and only if the matrix is upper unitriangular. -/
theorem exists_conj_eq_polynomial_iff {n : ℕ} (hn : n ≠ 0) (g : SL(2, k)) :
    (∃ x : SL(2, Polynomial k), SpecialLinearGroup.map (Polynomial.evalRingHom 0) x = 1 ∧
      monomialDiag k n * SpecialLinearGroup.map LaurentPolynomial.C g * monomialDiag k (-n) =
        SpecialLinearGroup.map Polynomial.toLaurent x) ↔ ∃ c, upperHom c = g := by
  rw [exists_upperHom_eq_iff]
  constructor
  · rintro ⟨x, hx0, hx⟩
    have hx' := (coe_monomialDiag_conj (n : ℤ) g).symm.trans (congrArg Subtype.val hx)
    have h00 := congrFun (congrFun hx' 0) 0
    have h11 := congrFun (congrFun hx' 1) 1
    have h10 := (mul_T_neg_eq_iff _ _ _).1 (congrFun (congrFun hx' 1) 0)
    have hx0' := congrArg Subtype.val hx0
    have h1 : ∀ (a : k) (P : Polynomial k), LaurentPolynomial.C a = Polynomial.toLaurent P →
        a = P.eval 0 := fun a P h => by
      rw [← Polynomial.toLaurent_C] at h
      rw [← Polynomial.toLaurent_injective h, Polynomial.eval_C]
    refine ⟨(h1 _ _ h00).trans (congrFun (congrFun hx0' 0) 0), ?_,
      (h1 _ _ h11).trans (congrFun (congrFun hx0' 1) 1)⟩
    have h2 : LaurentPolynomial.C (g.1 1 0) =
        Polynomial.toLaurent (x.1 1 0 * Polynomial.X ^ (2 * n)) := by
      rw [map_mul, Polynomial.toLaurent_X_pow]
      push_cast
      exact h10
    rw [h1 _ _ h2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (mul_ne_zero two_ne_zero hn), mul_zero]
  · rintro ⟨h00, h10, h11⟩
    refine ⟨⟨!![1, Polynomial.C (g.1 0 1) * Polynomial.X ^ (2 * n); 0, 1], by simp⟩, ?_, ?_⟩
    · refine Subtype.ext (Matrix.ext fun i j => ?_)
      show Polynomial.evalRingHom 0 (!![1, Polynomial.C (g.1 0 1) * Polynomial.X ^ (2 * n); 0, 1]
        i j) = (1 : Matrix (Fin 2) (Fin 2) k) i j
      fin_cases i <;> fin_cases j <;> simp [hn]
    · refine Subtype.ext ((coe_monomialDiag_conj (n : ℤ) g).trans (Matrix.ext fun i j => ?_))
      show _ = Polynomial.toLaurent
        (!![1, Polynomial.C (g.1 0 1) * Polynomial.X ^ (2 * n); 0, 1] i j)
      fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]

/-- Every cocharacter of `SL₂` is conjugate to `t ↦ diag(tⁿ, t⁻ⁿ)` for a natural number `n`. -/
theorem exists_cocharacter_eq [IsAlgClosed k] (l : Coord k →ₐc[k] k[T;T⁻¹]) :
    ∃ (h : SL(2, k)) (n : ℕ), Points.ofAlgHom k (Coord k) (l : Coord k →ₐ[k] k[T;T⁻¹]) =
      pointsEquiv k k[T;T⁻¹] (SpecialLinearGroup.map LaurentPolynomial.C h * monomialDiag k n *
        (SpecialLinearGroup.map LaurentPolynomial.C h)⁻¹) := by
  obtain ⟨V, h, -, hdet, hM⟩ := SLTwoSplitting.exists_weightRep_gen l
  have key : Points.ofAlgHom k (Coord k) (l : Coord k →ₐ[k] k[T;T⁻¹]) =
      pointsEquiv k k[T;T⁻¹] (SpecialLinearGroup.map LaurentPolynomial.C h *
        monomialDiag k (V.χ 0) * (SpecialLinearGroup.map LaurentPolynomial.C h)⁻¹) := by
    apply ptMat_injective
    rw [ptMat_pointsEquiv]
    have h' := congrArg (l : Coord k →ₐ[k] k[T;T⁻¹]).mapMatrix hM
    have hmap : ∀ A : Matrix (Fin 2) (Fin 2) k, (l : Coord k →ₐ[k] k[T;T⁻¹]).mapMatrix
        (A.map (algebraMap k (Coord k))) = A.map LaurentPolynomial.C := fun A =>
      Matrix.ext fun i j => (l : Coord k →ₐ[k] k[T;T⁻¹]).commutes (A i j)
    rw [map_mul, map_mul, hmap, hmap] at h'
    have hD : (l : Coord k →ₐ[k] k[T;T⁻¹]).mapMatrix (Matrix.of V.c) =
        (monomialDiag k (V.χ 0)).1 := Matrix.ext fun i j => by
      refine (V.torus_c i j).trans ?_
      fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · exact congrArg LaurentPolynomial.T (SLTwoSplitting.weight_one_eq_neg hdet)
    rw [hD] at h'
    rw [← map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    exact h'
  obtain ⟨n, hn | hn⟩ := (V.χ 0).eq_nat_or_neg
  · exact ⟨h, n, hn ▸ key⟩
  · refine ⟨h * weyl, n, key.trans (congrArg _ ?_)⟩
    have hw : monomialDiag k (V.χ 0) * SpecialLinearGroup.map LaurentPolynomial.C weyl =
        SpecialLinearGroup.map LaurentPolynomial.C weyl * monomialDiag k n := by
      have h0 : (SpecialLinearGroup.map LaurentPolynomial.C (weyl : SL(2, k))).1 =
          !![0, -1; 1, 0] := by
        ext i j : 2
        rw [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply]
        fin_cases i <;> fin_cases j <;> simp [weyl]
      rw [hn]
      apply Subtype.ext
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, h0]
      simp [monomialDiag]
    rw [map_mul, _root_.mul_inv_rev, mul_assoc _ _ (monomialDiag k n), ← hw]
    group

theorem conj_mul_conj {A B : Type*} [Group A] [Group B] (e : A ≃* B) (a b d : A) :
    e (a * d * a⁻¹) * e (a * b * a⁻¹) * (e (a * d * a⁻¹))⁻¹ = e (a * (d * b * d⁻¹) * a⁻¹) := by
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  group

variable {l : Coord k →ₐc[k] k[T;T⁻¹]} {h : SL(2, k)} {n : ℕ}
  (hl : Points.ofAlgHom k (Coord k) (l : Coord k →ₐ[k] k[T;T⁻¹]) =
    pointsEquiv k k[T;T⁻¹] (SpecialLinearGroup.map LaurentPolynomial.C h * monomialDiag k n *
      (SpecialLinearGroup.map LaurentPolynomial.C h)⁻¹))

include hl

/-- The conjugate of a constant matrix by a cocharacter. -/
theorem conjByCocharacter_pointsEquiv (g : SL(2, k)) :
    conjByCocharacter l k (pointsEquiv k k (h * g * h⁻¹)) = pointsEquiv k k[T;T⁻¹]
      (SpecialLinearGroup.map LaurentPolynomial.C h * (monomialDiag k n *
        SpecialLinearGroup.map LaurentPolynomial.C g * monomialDiag k (-n)) *
          (SpecialLinearGroup.map LaurentPolynomial.C h)⁻¹) := by
  have hlift : AddMonoidAlgebra.lift k k[T;T⁻¹] ℤ (AddMonoidAlgebra.of k ℤ) =
      AlgHom.id k k[T;T⁻¹] :=
    (AddMonoidAlgebra.lift k k[T;T⁻¹] ℤ).apply_symm_apply (AlgHom.id k k[T;T⁻¹])
  have hC : SpecialLinearGroup.map ((IsScalarTower.toAlgHom k k k[T;T⁻¹] : k →ₐ[k] k[T;T⁻¹]) :
      k →+* k[T;T⁻¹]) (h * g * h⁻¹) = SpecialLinearGroup.map LaurentPolynomial.C h *
        SpecialLinearGroup.map LaurentPolynomial.C g *
          (SpecialLinearGroup.map LaurentPolynomial.C h)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  have hid : ∀ x : SL(2, k[T;T⁻¹]), SpecialLinearGroup.map
      ((AlgHom.id k k[T;T⁻¹] : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹]) : k[T;T⁻¹] →+* k[T;T⁻¹]) x = x :=
    fun _ => rfl
  rw [conjByCocharacter, hlift, hl, MonoidHom.comp_apply, pointsMap_pointsEquiv,
    pointsMap_pointsEquiv, hC, hid, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    MulAut.conj_apply, ← inv_eq_of_mul_eq_one_right (monomialDiag_mul_neg (k := k) (n : ℤ))]
  exact conj_mul_conj _ _ _ _

/-- The centraliser of a cocharacter. -/
theorem mem_dynamicLevi_iff (g : SL(2, k)) :
    pointsEquiv k k (h * g * h⁻¹) ∈ dynamicLevi l k ↔ ∃ x : SL(2, k), monomialDiag k n *
      SpecialLinearGroup.map LaurentPolynomial.C g * monomialDiag k (-n) =
        SpecialLinearGroup.map LaurentPolynomial.C x := by
  rw [dynamicLevi, Subgroup.mem_comap, conjByCocharacter_pointsEquiv hl, MonoidHom.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (pointsEquiv k k).surjective x
    rw [pointsMap_pointsEquiv, EmbeddingLike.apply_eq_iff_eq] at hx
    refine ⟨h⁻¹ * x * h, ?_⟩
    rw [map_mul, map_mul, map_inv]
    have hx' : SpecialLinearGroup.map LaurentPolynomial.C x = _ := hx
    rw [hx']
    group
  · rintro ⟨x, hx⟩
    refine ⟨pointsEquiv k k (h * x * h⁻¹), ?_⟩
    rw [pointsMap_pointsEquiv, hx, ← map_inv, ← map_mul, ← map_mul]
    rfl

/-- The unipotent radical of the parabolic subgroup of a cocharacter. -/
theorem mem_dynamicRadical_iff (g : SL(2, k)) :
    pointsEquiv k k (h * g * h⁻¹) ∈ dynamicRadical l k ↔ ∃ x : SL(2, Polynomial k),
      SpecialLinearGroup.map (Polynomial.evalRingHom 0) x = 1 ∧ monomialDiag k n *
        SpecialLinearGroup.map LaurentPolynomial.C g * monomialDiag k (-n) =
          SpecialLinearGroup.map Polynomial.toLaurent x := by
  have hC : SpecialLinearGroup.map Polynomial.toLaurent (SpecialLinearGroup.map Polynomial.C h) =
      SpecialLinearGroup.map LaurentPolynomial.C h := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    exact Polynomial.toLaurent_C _
  rw [dynamicRadical, Subgroup.mem_comap, conjByCocharacter_pointsEquiv hl, Subgroup.mem_map]
  have hE : ∀ x : SL(2, Polynomial k), pointsEquiv k (Polynomial k) x ∈
      (pointsMap k (Coord k) ((Polynomial.aeval (0 : k)).restrictScalars k)).ker ↔
        SpecialLinearGroup.map (Polynomial.evalRingHom 0) x = 1 := fun x => by
    rw [MonoidHom.mem_ker, pointsMap_pointsEquiv, EmbeddingLike.map_eq_one_iff]
    rfl
  constructor
  · rintro ⟨x, hx0, hx⟩
    obtain ⟨x, rfl⟩ := (pointsEquiv k (Polynomial k)).surjective x
    rw [pointsMap_pointsEquiv, EmbeddingLike.apply_eq_iff_eq] at hx
    have hx' : SpecialLinearGroup.map Polynomial.toLaurent x = _ := hx
    refine ⟨(SpecialLinearGroup.map Polynomial.C h)⁻¹ * x * SpecialLinearGroup.map Polynomial.C h,
      ?_, ?_⟩
    · rw [map_mul, map_mul, (hE x).1 hx0, map_inv, mul_one, inv_mul_cancel]
    · rw [map_mul, map_mul, map_inv, hC, hx']
      group
  · rintro ⟨x, hx0, hx⟩
    refine ⟨pointsEquiv k (Polynomial k) (SpecialLinearGroup.map Polynomial.C h * x *
      (SpecialLinearGroup.map Polynomial.C h)⁻¹), (hE _).2 ?_, ?_⟩
    · rw [map_mul, map_mul, hx0, map_inv, mul_one, mul_inv_cancel]
    · have h1 : SpecialLinearGroup.map Polynomial.toLaurent (SpecialLinearGroup.map Polynomial.C h *
          x * (SpecialLinearGroup.map Polynomial.C h)⁻¹) =
            SpecialLinearGroup.map LaurentPolynomial.C h *
            SpecialLinearGroup.map Polynomial.toLaurent x *
              (SpecialLinearGroup.map LaurentPolynomial.C h)⁻¹ := by
        rw [map_mul, map_mul, map_inv, hC]
      rw [pointsMap_pointsEquiv, hx, ← h1]
      rfl

omit hl

variable [IsAlgClosed k]

/-- A cocharacter of `SL₂` whose centraliser is commutative is conjugate to `t ↦ diag(tⁿ, t⁻ⁿ)` for
some `n > 0`: its centraliser is conjugate to the diagonal torus, and the unipotent radical of its
parabolic subgroup to the group of the upper unitriangular matrices. -/
theorem exists_conj_of_comm (l : Coord k →ₐc[k] k[T;T⁻¹])
    (hl : ∀ a ∈ dynamicLevi l k, ∀ b ∈ dynamicLevi l k, a * b = b * a) :
    ∃ h : SL(2, k), ∀ g : SL(2, k),
      (pointsEquiv k k (h * g * h⁻¹) ∈ dynamicLevi l k ↔ ∃ a, diagHom a = g) ∧
        (pointsEquiv k k (h * g * h⁻¹) ∈ dynamicRadical l k ↔ ∃ c, upperHom c = g) := by
  obtain ⟨h, n, hn⟩ := exists_cocharacter_eq l
  rcases eq_or_ne n 0 with rfl | hn0
  · exfalso
    have hmem : ∀ g : SL(2, k), pointsEquiv k k (h * g * h⁻¹) ∈ dynamicLevi l k := fun g => by
      rw [mem_dynamicLevi_iff hn]
      refine ⟨g, Subtype.ext ((coe_monomialDiag_conj _ g).trans
        (Eq.trans ?_ (Matrix.eta_fin_two _).symm))⟩
      rw [Nat.cast_zero, mul_zero, neg_zero, LaurentPolynomial.T_zero, mul_one, mul_one]
      rfl
    have h1 := hl _ (hmem weyl) _ (hmem (upperHom (.ofAdd 1)))
    rw [← map_mul, ← map_mul, EmbeddingLike.apply_eq_iff_eq, conj_mul, conj_mul, mul_left_inj,
      mul_right_inj] at h1
    have h2 : (!![0, -1; 1, 0] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) k) 0 0 =
        (!![1, 1; 0, 1] * !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) k) 0 0 :=
      congrFun (congrFun (congrArg Subtype.val h1) 0) 0
    simp at h2
  · exact ⟨h, fun g => ⟨(mem_dynamicLevi_iff hn g).trans (exists_conj_eq_constant_iff hn0 g),
      (mem_dynamicRadical_iff hn g).trans (exists_conj_eq_polynomial_iff hn0 g)⟩⟩

/-- The maximal tori of `SL₂` that are stable under Frobenius, each with a Borel subgroup: the torus
and the unipotent radical of the Borel subgroup are conjugate to the diagonal torus and the group of
the upper unitriangular matrices by a matrix `h` that Frobenius either fixes or multiplies by the
Weyl element. -/
theorem exists_conj_of_frobeniusTorus {p f : ℕ} [Fact p.Prime] [CharP k p] (hf : 1 ≤ f)
    (T : FrobeniusTorus (frobenius k p f)) :
    ∃ h : SL(2, k), (SpecialLinearGroup.map (iterateFrobenius k p f) h = h ∨
        SpecialLinearGroup.map (iterateFrobenius k p f) h = h * weyl) ∧
      T.torus = (diagHom.range.map (MulAut.conj h).toMonoidHom).map (pointsEquiv k k).toMonoidHom ∧
      T.radical =
        (upperHom.range.map (MulAut.conj h).toMonoidHom).map (pointsEquiv k k).toMonoidHom := by
  obtain ⟨h, hh⟩ := exists_conj_of_comm T.cocharacter T.comm
  obtain ⟨a, ha⟩ := exists_mul_diagHom (φ := iterateFrobenius k p f) (q := p ^ f)
    (fun x => iterateFrobenius_def p f x) (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
    (h := h) fun a => by
      have h1 := Subgroup.mem_map_of_mem (pointsEnd (frobenius k p f) k) ((hh _).1.2 ⟨a, rfl⟩)
      rw [T.map_torus, pointsEnd_pointsEquiv] at h1
      obtain ⟨b, hb⟩ := (hh (h⁻¹ * SpecialLinearGroup.map (iterateFrobenius k p f)
        (h * diagHom a * h⁻¹) * h)).1.1 (by convert h1 using 2; group)
      exact ⟨b, by rw [hb]; group⟩
  have key : ∀ {A : Type} [Group A] (x : A →* SL(2, k)) (S : Subgroup (Points k (Coord k) k)),
      (∀ g, pointsEquiv k k (h * g * h⁻¹) ∈ S ↔ ∃ c, x c = g) →
        (∀ g, (∃ c, diagHom a * x c * (diagHom a)⁻¹ = g) ↔ ∃ c, x c = g) →
          S = (x.range.map (MulAut.conj (h * diagHom a)).toMonoidHom).map
            (pointsEquiv k k).toMonoidHom := fun {A} _ x S hS hx => by
    ext y
    obtain ⟨y, rfl⟩ := (pointsEquiv k k).surjective y
    have h1 := hS (h⁻¹ * y * h)
    rw [show h * (h⁻¹ * y * h) * h⁻¹ = y by group, ← hx] at h1
    rw [h1, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨x c, ⟨c, rfl⟩, ?_⟩
      show h * diagHom a * x c * (h * diagHom a)⁻¹ = y
      rw [_root_.mul_inv_rev, ← mul_assoc, mul_assoc h, mul_assoc h, hc]
      group
    · rintro ⟨_, ⟨c, rfl⟩, hc⟩
      refine ⟨c, ?_⟩
      have hc' : h * diagHom a * x c * (h * diagHom a)⁻¹ = y := hc
      rw [← hc']
      group
  refine ⟨h * diagHom a, ha, key _ _ (fun g => (hh g).1) fun g => exists_congr fun c => ?_,
    key _ _ (fun g => (hh g).2) fun g => ?_⟩
  · rw [← map_mul, mul_comm a c, map_mul, mul_inv_cancel_right]
  · have e : ∀ c : k, diagHom a * upperHom (.ofAdd c) * (diagHom a)⁻¹ =
        upperHom (.ofAdd ((a : k) ^ 2 * c)) := fun c => by
      rw [diagHom_mul_upperHom, mul_inv_cancel_right]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, (e c.toAdd).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨.ofAdd (((a : k) ^ 2)⁻¹ * c.toAdd), ?_⟩
      rw [e, mul_inv_cancel_left₀ (pow_ne_zero 2 a.ne_zero), ofAdd_toAdd]

end ComplementaryLemmas.SLTwoFrobenius
