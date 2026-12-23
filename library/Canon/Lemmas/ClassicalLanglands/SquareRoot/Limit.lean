/-
Limits of points of an affine group scheme under a cocharacter.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RootFiltration

/-!
# Limits under a cocharacter

For a cocharacter `n` of a torus in `G = Spec H`, a point `g ∈ G(R)` has the limit `l` if
`λ(z) g λ(z)⁻¹` extends to `z = 0` with value `l`. Limits multiply, are fixed by the cocharacter,
and a point with limits in both directions is fixed.

## Main results

* `HopfAlgebra.HasLimit.isFixed`: a limit is fixed by the cocharacter.
* `HopfAlgebra.HasLimit.eq_of_neg`: a point with limits in both directions is its own limit.
-/

noncomputable section

open WithConv LaurentPolynomial

universe u

namespace HopfAlgebra

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type*} [AddCommGroup X] {R : Type*} [CommRing R] [Algebra k R]
  {S : Type*} [CommRing S] [Algebra k S] {torus : H →ₐc[k] AddMonoidAlgebra k X} {n : X →+ ℤ}

/-- An injective map of algebras gives an injective map of points. -/
theorem pointsMap_injective {φ : R →ₐ[k] S} (hφ : Function.Injective φ) :
    Function.Injective (pointsMap k H φ) := fun _ _ h ↦
  Points.toAlgHom_injective (AlgHom.ext fun x ↦
    hφ (AlgHom.congr_fun (congrArg Points.toAlgHom h) x))

/-- The image of an image of a point. -/
theorem pointsMap_pointsMap {S' : Type*} [CommRing S'] [Algebra k S'] (φ : R →ₐ[k] S)
    (ψ : S →ₐ[k] S') (g : Points k H R) :
    pointsMap k H ψ (pointsMap k H φ g) = pointsMap k H (ψ.comp φ) g :=
  Points.toAlgHom_injective (AlgHom.ext fun _ ↦ rfl)

variable (k R) in
/-- The inclusion of the constants in the Laurent polynomials, over `k`. -/
def laurentConst : R →ₐ[k] R[T;T⁻¹] := IsScalarTower.toAlgHom k R R[T;T⁻¹]

@[simp]
theorem laurentConst_apply (r : R) : laurentConst k R r = C r := rfl

variable (k R) in
/-- The evaluation at zero `R[z] → R`, over `k`. -/
def evalZeroHom : Polynomial R →ₐ[k] R := (Polynomial.aeval (0 : R)).restrictScalars k

@[simp]
theorem evalZeroHom_apply (p : Polynomial R) : evalZeroHom k R p = Polynomial.eval 0 p := by
  simp [evalZeroHom, Polynomial.coe_aeval_eq_eval]

variable (k R) in
/-- The evaluation at one `R[z, z⁻¹] → R`, over `k`. -/
def evalOneHom : R[T;T⁻¹] →ₐ[k] R :=
  (AddMonoidAlgebra.lift R R ℤ 1).restrictScalars k

@[simp]
theorem evalOneHom_T (m : ℤ) : evalOneHom k R (T m : R[T;T⁻¹]) = 1 := by
  rw [evalOneHom, AlgHom.restrictScalars_apply, T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

@[simp]
theorem evalOneHom_C (r : R) : evalOneHom k R (C r) = r := by
  rw [evalOneHom, AlgHom.restrictScalars_apply, ← single_eq_C, AddMonoidAlgebra.lift_single,
    smul_eq_mul]
  exact mul_one r

/-- A map of algebras applied to the coefficients of Laurent polynomials. -/
def laurentMap (φ : R →ₐ[k] S) : R[T;T⁻¹] →ₐ[k] S[T;T⁻¹] := AddMonoidAlgebra.mapAlgHom ℤ φ

@[simp]
theorem laurentMap_T (φ : R →ₐ[k] S) (m : ℤ) :
    laurentMap φ (T m : R[T;T⁻¹]) = T m := by
  rw [laurentMap, T, T, AddMonoidAlgebra.mapAlgHom_single, map_one]

@[simp]
theorem laurentMap_C (φ : R →ₐ[k] S) (r : R) : laurentMap φ (C r) = C (φ r) := by
  rw [laurentMap, ← single_eq_C, ← single_eq_C, AddMonoidAlgebra.mapAlgHom_single]

/-- A map of algebras sends the point of a cocharacter to the point of the cocharacter. -/
theorem laurentMap_comp_laurentCharacter (φ : R →ₐ[k] S) (n : X →+ ℤ) :
    (laurentMap φ : R[T;T⁻¹] →* S[T;T⁻¹]).comp (laurentCharacter n) = laurentCharacter n := by
  ext x
  simp [laurentCharacter]

variable (torus n) in
/-- Conjugation of a point by the cocharacter `n`, over `R[z, z⁻¹]`. -/
def cocharConj : Points k H R →* Points k H R[T;T⁻¹] :=
  (MulAut.conj (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X)
    (laurentCharacter (R := R) n))).toMonoidHom.comp (pointsMap k H (laurentConst k R))

/-- The value of `cocharConj`. -/
theorem cocharConj_apply (g : Points k H R) :
    cocharConj torus n g =
      torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (laurentCharacter n) *
        pointsMap k H (laurentConst k R) g *
        (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (laurentCharacter n))⁻¹ := rfl

/-- Conjugation by a cocharacter is natural in the algebra. -/
theorem pointsMap_laurentMap_cocharConj (φ : R →ₐ[k] S) (g : Points k H R) :
    pointsMap k H (laurentMap φ) (cocharConj torus n g) =
      cocharConj torus n (pointsMap k H φ g) := by
  rw [cocharConj_apply, cocharConj_apply, map_mul, map_mul, map_inv, pointsMap_torusPoint,
    laurentMap_comp_laurentCharacter, pointsMap_pointsMap, pointsMap_pointsMap]
  rw [show (laurentMap φ).comp (laurentConst k R) = (laurentConst k S).comp φ from
    AlgHom.ext fun r ↦ by simp]

/-- Conjugation by the opposite cocharacter. -/
theorem cocharConj_neg (g : Points k H R) :
    cocharConj torus (-n) g =
      pointsMap k H ((invert (R := R)).toAlgHom.restrictScalars k) (cocharConj torus n g) := by
  rw [cocharConj_apply, cocharConj_apply, map_mul, map_mul, map_inv, pointsMap_torusPoint,
    pointsMap_pointsMap,
    show ((invert (R := R)).toAlgHom.restrictScalars k).comp (laurentConst k R) =
      laurentConst k R from AlgHom.ext fun r ↦ by simp,
    show (((invert (R := R)).toAlgHom.restrictScalars k : _ →ₐ[k] _) :
        R[T;T⁻¹] →* R[T;T⁻¹]).comp (laurentCharacter n) = laurentCharacter (-n) from
      MonoidHom.ext fun x ↦ by simp [laurentCharacter]]

/-- Conjugation by a cocharacter at `z = 1` is the identity. -/
theorem pointsMap_evalOneHom_cocharConj (g : Points k H R) :
    pointsMap k H (evalOneHom k R) (cocharConj torus n g) = g := by
  have h1 : (evalOneHom k R : R[T;T⁻¹] →* R).comp (laurentCharacter n) =
      (1 : Multiplicative X →* R) := by ext x; simp [laurentCharacter]
  have h2 : (evalOneHom k R).comp (laurentConst k R) = AlgHom.id k R :=
    AlgHom.ext fun r ↦ by simp
  rw [cocharConj_apply, map_mul, map_mul, map_inv, pointsMap_torusPoint, h1, torusPoint_one,
    pointsMap_pointsMap, h2, one_mul, inv_one, mul_one]
  exact Points.toAlgHom_injective (AlgHom.ext fun _ ↦ rfl)

variable (torus n) in
/-- The point is fixed by the cocharacter. -/
def IsFixed (g : Points k H R) : Prop :=
  cocharConj torus n g = pointsMap k H (laurentConst k R) g

variable (torus n) in
/-- The point `g` has the limit `l` under the cocharacter: `λ(z) g λ(z)⁻¹` extends to `z = 0` with
value `l`. -/
def HasLimit (g l : Points k H R) : Prop :=
  ∃ g' : Points k H (Polynomial R),
    pointsMap k H (toLaurentHom k R) g' = cocharConj torus n g ∧
      pointsMap k H (evalZeroHom k R) g' = l

/-- Extension to zero is unique. -/
theorem toLaurentHom_injective : Function.Injective (toLaurentHom k R) :=
  Polynomial.toLaurent_injective

/-- A limit is unique. -/
theorem HasLimit.unique {g l l' : Points k H R} (h : HasLimit torus n g l)
    (h' : HasLimit torus n g l') : l = l' := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  rw [pointsMap_injective toLaurentHom_injective (ha.trans hb.symm)]

/-- Limits multiply. -/
theorem HasLimit.mul {g l g' l' : Points k H R} (h : HasLimit torus n g l)
    (h' : HasLimit torus n g' l') : HasLimit torus n (g * g') (l * l') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  exact ⟨a * b, by rw [map_mul, map_mul, ha, hb], map_mul _ _ _⟩

/-- Limits invert. -/
theorem HasLimit.inv {g l : Points k H R} (h : HasLimit torus n g l) :
    HasLimit torus n g⁻¹ l⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a⁻¹, by rw [map_inv, map_inv, ha], map_inv _ _⟩

/-- The unit has the unit as limit. -/
theorem hasLimit_one : HasLimit torus n (1 : Points k H R) 1 :=
  ⟨1, by rw [map_one, map_one], map_one _⟩

/-- A product over a list of points with limit one has limit one. -/
theorem hasLimit_list_prod {l : List (Points k H R)} (h : ∀ g ∈ l, HasLimit torus n g 1) :
    HasLimit torus n l.prod 1 := by
  induction l with
  | nil => exact hasLimit_one
  | cons a l ih =>
    rw [List.prod_cons, ← one_mul (1 : Points k H R)]
    exact (h a (by simp)).mul (ih fun g hg ↦ h g (by simp [hg]))

/-- A fixed point is its own limit. -/
theorem IsFixed.hasLimit {g : Points k H R} (h : IsFixed torus n g) : HasLimit torus n g g := by
  refine ⟨pointsMap k H (IsScalarTower.toAlgHom k R (Polynomial R)) g, ?_, ?_⟩
  · rw [h, pointsMap_pointsMap, show (toLaurentHom k R).comp (IsScalarTower.toAlgHom k R
      (Polynomial R)) = laurentConst k R from AlgHom.ext fun r ↦ Polynomial.toLaurent_C r]
  · rw [pointsMap_pointsMap]
    refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ ?_)
    simp [Points.toAlgHom_pointsMap]

/-- A point fixed by `n` is fixed by `-n`. -/
theorem IsFixed.neg {g : Points k H R} (h : IsFixed torus n g) : IsFixed torus (-n) g := by
  rw [IsFixed, cocharConj_neg, h, pointsMap_pointsMap,
    show ((invert (R := R)).toAlgHom.restrictScalars k).comp (laurentConst k R) =
      laurentConst k R from AlgHom.ext fun r ↦ by simp]

/-- Being fixed is natural in the algebra. -/
theorem IsFixed.map {g : Points k H R} (h : IsFixed torus n g) (φ : R →ₐ[k] S) :
    IsFixed torus n (pointsMap k H φ g) := by
  rw [IsFixed, ← pointsMap_laurentMap_cocharConj, h, pointsMap_pointsMap, pointsMap_pointsMap,
    show (laurentMap φ).comp (laurentConst k R) = (laurentConst k S).comp φ from
      AlgHom.ext fun r ↦ by simp]

/-- The points of the torus are fixed. -/
theorem isFixed_torusPoint (t : Multiplicative X →* R) :
    IsFixed torus n (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t) := by
  rw [IsFixed, cocharConj_apply, pointsMap_torusPoint, ← torusPoint_mul,
    mul_comm (laurentCharacter n), torusPoint_mul, mul_inv_cancel_right]

/-- Conjugating a root point by a cocharacter multiplies its parameter by a power of `z`. -/
theorem IsRootHom.cocharConj_rootPoint {α : X} {v : H →ₐ[k] Polynomial k}
    (hv : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α v) (a : R) :
    cocharConj torus n (rootPoint v a) = rootPoint v (T (n α) * C a : R[T;T⁻¹]) := by
  rw [cocharConj_apply, pointsMap_rootPoint, hv.conj_rootPoint]
  simp [laurentCharacter]

/-- A root point of positive weight has limit one. -/
theorem IsRootHom.hasLimit_rootPoint {α : X} {v : H →ₐ[k] Polynomial k}
    (hv : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α v) (hα : 0 < n α) (a : R) :
    HasLimit torus n (rootPoint v a) 1 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hα.le
  refine ⟨rootPoint v (Polynomial.X ^ m * Polynomial.C a), ?_, ?_⟩
  · rw [hv.cocharConj_rootPoint, pointsMap_rootPoint]
    congr 1
    simp [toLaurentHom, hm, Polynomial.toLaurent_X_pow]
  · rw [pointsMap_rootPoint]
    simp only [evalZeroHom_apply, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (show m ≠ 0 by omega), zero_mul]
    exact hv.rootPoint_zero

/-- A polynomial in `z` has no negative coefficient. -/
theorem coeff_toLaurent_of_neg (p : Polynomial R) {m : ℤ} (hm : m < 0) :
    (Polynomial.toLaurent p).coeff m = 0 := by
  rw [coeff_toLaurent]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨j, rfl⟩
  exact (Int.natCast_nonneg j).not_gt hm

/-- A polynomial in `z` equal to one in `z⁻¹` is constant. -/
theorem eq_C_of_toLaurent_eq_invert {p q : Polynomial R}
    (h : Polynomial.toLaurent p = invert (Polynomial.toLaurent q)) :
    Polynomial.toLaurent p = C (Polynomial.eval 0 p) := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
  rw [← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [coeff_toLaurent_of_neg p hm, if_neg hm.ne']
  · rw [if_pos rfl, ← Polynomial.coeff_zero_eq_eval_zero, coeff_toLaurent,
      show (0 : ℤ) = Nat.castEmbedding (R := ℤ) 0 from rfl,
      Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective]
    rfl
  · rw [h, invert_apply, coeff_toLaurent_of_neg q (neg_lt_zero.mpr hm), if_neg hm.ne]

/-- A point with limits in both directions is its own limit. -/
theorem HasLimit.eq_of_neg {g l l' : Points k H R} (h : HasLimit torus n g l)
    (h' : HasLimit torus (-n) g l') : g = l ∧ g = l' ∧ IsFixed torus n g := by
  obtain ⟨a, ha, hla⟩ := h
  obtain ⟨b, hb, hlb⟩ := h'
  rw [cocharConj_neg, ← ha] at hb
  have key : ∀ x, Polynomial.toLaurent (a.toAlgHom x) = C (l.toAlgHom x) := by
    intro x
    have hx := congrArg (fun F : R[T;T⁻¹] ↦ invert F) (AlgHom.congr_fun
      (congrArg Points.toAlgHom hb) x)
    simp only [Points.toAlgHom_pointsMap, AlgHom.comp_apply, toLaurentHom,
      AlgHom.restrictScalars_apply, Polynomial.toLaurentAlg_apply, AlgEquiv.coe_toAlgHom] at hx
    rw [involutive_invert (Polynomial.toLaurent (a.toAlgHom x))] at hx
    rw [eq_C_of_toLaurent_eq_invert hx.symm, ← hla]
    simp [Points.toAlgHom_pointsMap]
  have hfix : cocharConj torus n g = pointsMap k H (laurentConst k R) l := by
    rw [← ha]
    refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ ?_)
    simp [Points.toAlgHom_pointsMap, toLaurentHom, key]
  have hgl : g = l := by
    have h1 := congrArg (pointsMap k H (evalOneHom k R)) hfix
    rw [pointsMap_evalOneHom_cocharConj, pointsMap_pointsMap] at h1
    exact h1.trans (Points.toAlgHom_injective (AlgHom.ext fun x ↦ by
      simp [Points.toAlgHom_pointsMap]))
  have hgfix : IsFixed torus n g := hfix.trans (by rw [hgl])
  refine ⟨hgl, ?_, hgfix⟩
  refine (hgfix.neg.hasLimit).unique ⟨b, ?_, hlb⟩
  rw [cocharConj_neg, ← ha]
  exact hb

/-- The substitution `z ↦ z s` from `R[z]` to `R[z][s, s⁻¹]`. -/
def dilation : Polynomial R →ₐ[k] (Polynomial R)[T;T⁻¹] :=
  (Polynomial.aeval (C Polynomial.X * T 1 : (Polynomial R)[T;T⁻¹]) :
    Polynomial R →ₐ[R] (Polynomial R)[T;T⁻¹]).restrictScalars k

/-- The substitution `z ↦ z s` from `R[z, z⁻¹]` to `R[z, z⁻¹][s, s⁻¹]`. -/
def laurentDilation : R[T;T⁻¹] →ₐ[k] (R[T;T⁻¹])[T;T⁻¹] :=
  AddMonoidAlgebra.liftNCAlgHom ((laurentConst k R[T;T⁻¹]).comp (laurentConst k R))
    { toFun := fun m : Multiplicative ℤ ↦ C (T m.toAdd) * T m.toAdd
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [toAdd_mul, T_add, T_add, map_mul]; ring }
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem laurentDilation_T (m : ℤ) :
    laurentDilation (k := k) (T m : R[T;T⁻¹]) = C (T m) * T m := by
  rw [laurentDilation]
  erw [AddMonoidAlgebra.liftNC_single]
  simp

@[simp]
theorem laurentDilation_C (r : R) : laurentDilation (k := k) (C r) = C (C r) := by
  rw [laurentDilation, ← single_eq_C]
  erw [AddMonoidAlgebra.liftNC_single]
  simp

/-- A limit is fixed by the cocharacter. -/
theorem HasLimit.isFixed {g l : Points k H R} (h : HasLimit torus n g l) :
    IsFixed torus n l := by
  obtain ⟨a, ha, rfl⟩ := h
  -- over `R[z, z⁻¹][s, s⁻¹]`: conjugating by `λ(z s)` is conjugating by `λ(z)`, then by `λ(s)`
  have hdil : pointsMap k H (laurentDilation (k := k)) (cocharConj torus n g) =
      cocharConj torus n (cocharConj torus n g) := by
    have hchar : ((laurentDilation (k := k) (R := R)) : R[T;T⁻¹] →* (R[T;T⁻¹])[T;T⁻¹]).comp
          (laurentCharacter n) =
        laurentCharacter n * (laurentConst k R[T;T⁻¹] : R[T;T⁻¹] →* (R[T;T⁻¹])[T;T⁻¹]).comp
          (laurentCharacter n) := by
      exact MonoidHom.ext fun x ↦ (laurentDilation_T (k := k) (R := R) _).trans (mul_comm _ _)
    have hconst : (laurentDilation (k := k) (R := R)).comp (laurentConst k R) =
        (laurentConst k R[T;T⁻¹]).comp (laurentConst k R) := AlgHom.ext fun r ↦ by simp
    rw [cocharConj_apply (cocharConj torus n g), cocharConj_apply g]
    simp only [map_mul, map_inv, pointsMap_torusPoint, pointsMap_pointsMap, hchar, hconst,
      torusPoint_mul, mul_inv_rev, mul_assoc]
  have hsq : (laurentDilation (k := k)).comp (toLaurentHom k R) =
      (laurentMap (toLaurentHom k R)).comp (dilation (k := k)) := by
    refine AlgHom.ext fun p ↦ ?_
    simp only [AlgHom.comp_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial m r =>
      have h1 : laurentDilation (k := k) (toLaurentHom k R (Polynomial.C r)) =
          laurentMap (toLaurentHom k R) (dilation (k := k) (Polynomial.C r)) := by
        rw [show toLaurentHom k R (Polynomial.C r) = C r from Polynomial.toLaurent_C r,
          laurentDilation_C, show dilation (k := k) (Polynomial.C r) = C (Polynomial.C r) from
            Polynomial.aeval_C _ r, laurentMap_C,
          show toLaurentHom k R (Polynomial.C r) = C r from Polynomial.toLaurent_C r]
      have h2 : laurentDilation (k := k) (toLaurentHom k R Polynomial.X) =
          laurentMap (toLaurentHom k R) (dilation (k := k) Polynomial.X) := by
        rw [show toLaurentHom k R Polynomial.X = T 1 from Polynomial.toLaurent_X,
          laurentDilation_T, show dilation (k := k) (Polynomial.X : Polynomial R) =
            C Polynomial.X * T 1 from Polynomial.aeval_X _, map_mul, laurentMap_C, laurentMap_T,
          show toLaurentHom k R Polynomial.X = T 1 from Polynomial.toLaurent_X]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, h1, h2]
  have hinj : Function.Injective (laurentMap (toLaurentHom k R)) := fun p q hpq ↦ by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ toLaurentHom_injective (k := k) ?_)
    have := congrArg (fun F : (R[T;T⁻¹])[T;T⁻¹] ↦ F.coeff m) hpq
    simpa [laurentMap] using this
  have key : pointsMap k H (dilation (k := k)) a = cocharConj torus n a := by
    apply pointsMap_injective hinj
    rw [pointsMap_laurentMap_cocharConj, pointsMap_pointsMap, ← hsq, ← pointsMap_pointsMap, ha,
      hdil]
  have hzero : (laurentMap (evalZeroHom k R)).comp (dilation (k := k)) =
      (laurentConst k R).comp (evalZeroHom k R) := by
    refine AlgHom.ext fun p ↦ ?_
    simp only [AlgHom.comp_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial m r =>
      simp [dilation, ← Polynomial.C_mul_X_pow_eq_monomial]
  have := congrArg (pointsMap k H (laurentMap (evalZeroHom k R))) key
  rw [pointsMap_laurentMap_cocharConj, pointsMap_pointsMap, hzero, ← pointsMap_pointsMap] at this
  exact this.symm

/-- Conjugating a point with limit one by a fixed point gives a point with limit one. -/
theorem HasLimit.conj_of_isFixed {g z : Points k H R} (h : HasLimit torus n g 1)
    (hz : IsFixed torus n z) : HasLimit torus n (z * g * z⁻¹) 1 := by
  have h' := (hz.hasLimit.mul h).mul hz.hasLimit.inv
  rwa [mul_one, mul_inv_cancel] at h'

end HopfAlgebra
