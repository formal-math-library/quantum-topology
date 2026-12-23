import Canon.AlgebraicGeometry.FunctorOfPoints.AffineRing
import Canon.Lemmas.AffineGroupScheme.Examples
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Coordinate rings of some affine group schemes and their nilpotents

For a field `K`, the coordinate ring of an affine group scheme over `K` is the `K`-algebra that
corepresents its functor of points.  This file computes, for the examples that decide whether a
group is smooth, whether the coordinate ring is finitely generated, whether it is reduced and
whether it stays reduced over an algebraic closure of `K`:

* the additive group and the multiplicative group: finitely generated, reduced over the closure;
* the group `μ_p` of `p`-th roots of unity in characteristic `p`: not reduced;
* in characteristic `2`, the group of pairs `(x, y)` with `x ^ 2 = t * y ^ 2`, for `t` not a
  square in `K`: finitely generated and reduced, but not reduced over the closure;
* the group of sequences: reduced over the closure, but not finitely generated.

Everything is stated for the algebra `ringOfFunctions` that the library chooses, and for an
arbitrary corepresenting algebra.
-/

universe u

open CategoryTheory TensorProduct Polynomial AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.SmoothnessExample

variable (K : Type u) [Field K]

/-! ### Any corepresenting algebra will do -/

section Transport

variable {K}
variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
  {A : CommAlgCat.{u} K}

/-- The chosen coordinate ring of `G` is isomorphic to every algebra that corepresents `G`. -/
def ringEquiv (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    A ≃ₐ[K] ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) :=
  CommAlgCat.algEquivOfIso (e.uniqueUpToIso (G ⋙ forget GrpCat).corepresentableBy)

theorem finiteType_ringOfFunctions_iff (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    Algebra.FiniteType K (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)) ↔
      Algebra.FiniteType K A :=
  ⟨fun h => h.equiv (ringEquiv e).symm, fun h => h.equiv (ringEquiv e)⟩

theorem isReduced_ringOfFunctions_iff (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    IsReduced (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)) ↔ IsReduced A :=
  ⟨fun _ => isReduced_of_injective (ringEquiv e) (ringEquiv e).injective,
    fun _ => isReduced_of_injective (ringEquiv e).symm (ringEquiv e).symm.injective⟩

theorem isGeometricallyReduced_ringOfFunctions_iff
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    Algebra.IsGeometricallyReduced K
        (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)) ↔
      IsReduced (AlgebraicClosure K ⊗[K] A) := by
  rw [← Algebra.isGeometricallyReduced_field_iff]
  exact ⟨fun _ => Algebra.IsGeometricallyReduced.of_injective (ringEquiv e).toAlgHom
      (ringEquiv e).injective,
    fun _ => Algebra.IsGeometricallyReduced.of_injective (ringEquiv e).symm.toAlgHom
      (ringEquiv e).symm.injective⟩

end Transport

/-! ### The additive and the multiplicative group -/

section Classical

/-- Over an algebraic closure the polynomial ring is still a polynomial ring, so it is
reduced. -/
theorem isReduced_tensor_polynomial : IsReduced (AlgebraicClosure K ⊗[K] K[X]) :=
  isReduced_of_injective (polyEquivTensor K (AlgebraicClosure K)).symm
    (polyEquivTensor K (AlgebraicClosure K)).symm.injective

/-- Over an algebraic closure the ring of Laurent polynomials is still one, so it is reduced. -/
theorem isReduced_tensor_laurentPolynomial :
    IsReduced (AlgebraicClosure K ⊗[K] LaurentPolynomial K) :=
  isReduced_of_injective (AddMonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K))
    (AddMonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K)).injective

theorem finiteType_laurentPolynomial : Algebra.FiniteType K (LaurentPolynomial K) :=
  inferInstanceAs (Algebra.FiniteType K (AddMonoidAlgebra K ℤ))

end Classical

/-! ### Roots of unity -/

section RootsOfUnity

variable (n : ℕ)

/-- The group `μ_n` of `n`-th roots of unity over `K`: the functor `R ↦ {x ∈ Rˣ : x ^ n = 1}`. -/
def rootsOfUnityGroup : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (rootsOfUnity n R)
  map φ := GrpCat.ofHom (restrictRootsOfUnity φ.hom n)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem root_pow_eq_one : AdjoinRoot.root (X ^ n - C 1 : K[X]) ^ n = 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ n - C 1 : K[X])
  rwa [eval₂_sub, eval₂_X_pow, eval₂_C, map_one, sub_eq_zero] at h

theorem finiteType_adjoinRoot_X_pow_sub_one :
    Algebra.FiniteType K (AdjoinRoot (X ^ n - C 1 : K[X])) :=
  inferInstance

variable [NeZero n]

/-- `K[X] / (X ^ n - 1)` corepresents `μ_n`: a `K`-algebra map out of it is the image of `X`,
an `n`-th root of unity. -/
def rootsOfUnityGroupCorep :
    (rootsOfUnityGroup K n ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of K (AdjoinRoot (X ^ n - C 1 : K[X]))) where
  homEquiv {Y} :=
    { toFun := fun g => rootsOfUnity.mkOfPowEq (g.hom (AdjoinRoot.root _))
        (by rw [← map_pow, root_pow_eq_one, map_one])
      invFun := fun (ζ : rootsOfUnity n Y) => CommAlgCat.ofHom
        (AdjoinRoot.liftAlgHom _ (Algebra.ofId K Y) ((ζ : Yˣ) : Y)
          (by simp [(mem_rootsOfUnity' n _).mp ζ.2]))
      left_inv := fun g => CommAlgCat.hom_ext (AdjoinRoot.algHom_ext (by simp))
      right_inv := fun (ζ : rootsOfUnity n Y) => Subtype.ext (Units.ext (by simp)) }
  homEquiv_comp _ _ := Subtype.ext (Units.ext rfl)

instance : (rootsOfUnityGroup K n ⋙ forget GrpCat).IsCorepresentable :=
  (rootsOfUnityGroupCorep K n).isCorepresentable

/-- In characteristic `p` the class of `X - 1` in `K[X] / (X ^ p - 1)` is a nilpotent that is
not zero: its `p`-th power is `X ^ p - 1`. -/
theorem not_isReduced_adjoinRoot_X_pow_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] :
    ¬ IsReduced (AdjoinRoot (X ^ p - C 1 : K[X])) := by
  intro hred
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hmonic : Monic (X ^ p - C 1 : K[X]) := monic_X_pow_sub_C 1 (by omega)
  have hne : AdjoinRoot.mk (X ^ p - C 1 : K[X]) (X - C 1) ≠ 0 := by
    refine AdjoinRoot.mk_ne_zero_of_natDegree_lt hmonic (X_sub_C_ne_zero 1) ?_
    rw [natDegree_X_sub_C, natDegree_X_pow_sub_C]
    exact hp
  have : CharP (AdjoinRoot (X ^ p - C 1 : K[X])) p :=
    charP_of_injective_algebraMap (AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [degree_X_pow_sub_C (by omega)]
      exact_mod_cast (by omega : p ≠ 0))) p
  have hpow : AdjoinRoot.mk (X ^ p - C 1 : K[X]) (X - C 1) ^ p = 0 := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, (AdjoinRoot.of (X ^ p - C 1 : K[X])).map_one,
      sub_pow_char, one_pow, root_pow_eq_one, sub_self]
  exact hne (hred.eq_zero _ ⟨p, hpow⟩)

/-- When `2` is not zero in `K`, the ring `K[X] / (X ^ 2 - 1)` embeds in `K × K` through
`X ↦ (1, -1)`, so it stays reduced over an algebraic closure. -/
theorem isReduced_tensor_adjoinRoot_X_sq_sub_one (h2 : (2 : K) ≠ 0) :
    IsReduced (AlgebraicClosure K ⊗[K] AdjoinRoot (X ^ 2 - C 1 : K[X])) := by
  let φ : AdjoinRoot (X ^ 2 - C 1 : K[X]) →ₐ[K] K × K :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId K (K × K)) (1, -1) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C]
      simp)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    have hf : (X ^ 2 - C 1 : K[X]).Monic := monic_X_pow_sub_C 1 two_ne_zero
    have hn' := AdjoinRoot.mk_leftInverse hf n
    have hdeg : (AdjoinRoot.modByMonicHom hf n).natDegree ≤ 1 := by
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective n
      rw [AdjoinRoot.modByMonicHom_mk]
      have h := natDegree_modByMonic_lt q hf (by
        intro h1
        have := natDegree_X_pow_sub_C (R := K) (n := 2) (r := 1)
        rw [h1, natDegree_one] at this
        omega)
      rw [natDegree_X_pow_sub_C] at h
      omega
    obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
    have hnab : n = AdjoinRoot.of _ a * AdjoinRoot.root _ + AdjoinRoot.of _ b := by
      rw [← hn', hab, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    rw [hnab] at hn
    have h1 : a + b = 0 := by simpa [φ] using congrArg Prod.fst hn
    have h2' : -a + b = 0 := by simpa [φ] using congrArg Prod.snd hn
    have ha : a = 0 := by
      have : 2 * a = 0 := by linear_combination h1 - h2'
      exact (mul_eq_zero.mp this).resolve_left h2
    have hb : b = 0 := by
      rw [ha] at h1
      simpa using h1
    rw [hnab, ha, hb, map_zero, zero_mul, add_zero]
  have hK : IsReduced (AlgebraicClosure K ⊗[K] K) :=
    isReduced_of_injective (Algebra.TensorProduct.rid K K (AlgebraicClosure K))
      (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).injective
  have hprod : IsReduced (AlgebraicClosure K ⊗[K] (K × K)) :=
    isReduced_of_injective (Algebra.TensorProduct.prodRight K K (AlgebraicClosure K) K K)
      (Algebra.TensorProduct.prodRight K K (AlgebraicClosure K) K K).injective
  exact isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id K (AlgebraicClosure K)) φ)
    (Module.Flat.lTensor_preserves_injective_linearMap _ hφ)

end RootsOfUnity

/-! ### A reduced group that is not reduced over the closure -/

section Inseparable

variable (t : K)

/-- The polynomial `x ^ 2 - t * y ^ 2`, as a polynomial in `x` over `K[y]`. -/
def conicPolynomial : K[X][X] :=
  X ^ 2 - C (C t * X ^ 2)

theorem monic_conicPolynomial : (conicPolynomial K t).Monic :=
  monic_X_pow_sub_C _ two_ne_zero

theorem natDegree_conicPolynomial : (conicPolynomial K t).natDegree = 2 :=
  natDegree_X_pow_sub_C

/-- In `K[x, y] / (x ^ 2 - t * y ^ 2)` the square of `x` is `t * y ^ 2`. -/
theorem root_conicPolynomial_sq :
    AdjoinRoot.root (conicPolynomial K t) ^ 2 =
      AdjoinRoot.of (conicPolynomial K t) (C t * X ^ 2) := by
  have h := AdjoinRoot.eval₂_root (conicPolynomial K t)
  rwa [conicPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h

theorem finiteType_adjoinRoot_conicPolynomial :
    Algebra.FiniteType K (AdjoinRoot (conicPolynomial K t)) :=
  Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance

theorem of_C_conicPolynomial (a : K) :
    AdjoinRoot.of (conicPolynomial K t) (C a) =
      algebraMap K (AdjoinRoot (conicPolynomial K t)) a := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, ← C_eq_algebraMap]

variable [CharP K 2]

/-- The pairs `(x, y)` of elements of a `K`-algebra with `x ^ 2 = t * y ^ 2`.  In
characteristic `2` they form a subgroup of `R × R`. -/
def conicPoints (R : Type u) [CommRing R] [Algebra K R] : AddSubgroup (R × R) where
  carrier := {p | p.1 ^ 2 = algebraMap K R t * p.2 ^ 2}
  zero_mem' := by simp
  add_mem' := fun {p q} hp hq => by
    have h2 : (2 : R) = 0 := by
      rw [← map_ofNat (algebraMap K R) 2, CharTwo.two_eq_zero, map_zero]
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hp hq ⊢
    linear_combination hp + hq + (p.1 * q.1 - algebraMap K R t * p.2 * q.2) * h2
  neg_mem' := fun {p} hp => by simpa using hp

/-- A map of algebras carries the pairs with `x ^ 2 = t * y ^ 2` to such pairs. -/
def conicPointsMap {R S : Type u} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) : conicPoints K t R →+ conicPoints K t S where
  toFun p := ⟨(φ p.1.1, φ p.1.2), by
    have h := congrArg φ p.2
    simpa [conicPoints, map_mul, map_pow] using h⟩
  map_zero' := Subtype.ext (by simp)
  map_add' p q := Subtype.ext (by simp)

/-- The group of pairs `(x, y)` with `x ^ 2 = t * y ^ 2` under addition, as a functor on
`K`-algebras, for a field `K` of characteristic `2`. -/
def conicGroup : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative (conicPoints K t R))
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative (conicPointsMap K t φ.hom))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `K[x, y] / (x ^ 2 - t * y ^ 2)` corepresents the group of pairs with `x ^ 2 = t * y ^ 2`:
a map of algebras out of it is the pair of the images of `x` and `y`. -/
def conicGroupCorep :
    (conicGroup K t ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of K (AdjoinRoot (conicPolynomial K t))) where
  homEquiv {R} :=
    { toFun := fun g => Multiplicative.ofAdd
        (⟨(g.hom (AdjoinRoot.root _), g.hom (AdjoinRoot.of _ X)), by
          have h := congrArg g.hom (root_conicPolynomial_sq K t)
          rw [map_pow, map_mul, map_pow, of_C_conicPolynomial, map_mul, AlgHom.commutes,
            map_pow] at h
          exact h⟩ : conicPoints K t R)
      invFun := fun p => CommAlgCat.ofHom
        (AdjoinRoot.liftAlgHom _ (aeval (Multiplicative.toAdd p).1.2 : K[X] →ₐ[K] R)
          (Multiplicative.toAdd p).1.1 (by
            have h : (Multiplicative.toAdd p).1.1 ^ 2 =
                algebraMap K R t * (Multiplicative.toAdd p).1.2 ^ 2 := (Multiplicative.toAdd p).2
            rw [conicPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.coe_coe, map_mul,
              aeval_C, map_pow, aeval_X, h, sub_self]))
      left_inv := fun g => CommAlgCat.hom_ext (AdjoinRoot.algHom_ext'
        (Polynomial.algHom_ext (by simp; rfl)) (by simp; rfl))
      right_inv := fun p => by
        refine congrArg Multiplicative.ofAdd (Subtype.ext (Prod.ext ?_ ?_))
        · simp; rfl
        · simp; rfl }
  homEquiv_comp := fun _ _ => rfl

instance : (conicGroup K t ⋙ forget GrpCat).IsCorepresentable :=
  (conicGroupCorep K t).isCorepresentable

/-- If `t` is not a square in `K`, then `K[x, y] / (x ^ 2 - t * y ^ 2)` is reduced: an element
`a * x + b` with square `a ^ 2 * t * y ^ 2 + b ^ 2 = 0` has `a = 0`, since otherwise the leading
coefficients make `t` a square. -/
theorem isReduced_adjoinRoot_conicPolynomial (ht : ¬ IsSquare t) :
    IsReduced (AdjoinRoot (conicPolynomial K t)) := by
  have hf := monic_conicPolynomial K t
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro n hn
  have hn' := AdjoinRoot.mk_leftInverse hf n
  have hdeg : (AdjoinRoot.modByMonicHom hf n).natDegree ≤ 1 := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective n
    rw [AdjoinRoot.modByMonicHom_mk]
    have h := natDegree_modByMonic_lt q hf (by
      intro h1
      have := natDegree_conicPolynomial K t
      rw [h1, natDegree_one] at this
      omega)
    rw [natDegree_conicPolynomial] at h
    omega
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  have hnab : n = AdjoinRoot.of _ a * AdjoinRoot.root _ + AdjoinRoot.of _ b := by
    rw [← hn', hab, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  have h2 : (2 : AdjoinRoot (conicPolynomial K t)) = 0 := by
    rw [← map_ofNat (algebraMap K _) 2, CharTwo.two_eq_zero, map_zero]
  have hsq : n ^ 2 = AdjoinRoot.of _ (a ^ 2 * (C t * X ^ 2) + b ^ 2) := by
    rw [hnab, map_add, map_mul, map_pow, map_pow, ← root_conicPolynomial_sq]
    linear_combination
      (AdjoinRoot.of _ a * AdjoinRoot.root (conicPolynomial K t) * AdjoinRoot.of _ b) * h2
  rw [hsq] at hn
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (f := conicPolynomial K t) (by
    rw [degree_eq_natDegree hf.ne_zero, natDegree_conicPolynomial]
    norm_num)
  have h0 : a ^ 2 * (C t * X ^ 2) + b ^ 2 = 0 := hinj (by rw [hn, map_zero])
  have ha : a = 0 := by
    by_contra ha
    have hlc := congrArg leadingCoeff (add_eq_zero_iff_eq_neg.mp h0)
    rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow,
      leadingCoeff_neg, leadingCoeff_pow, CharTwo.neg_eq, mul_one] at hlc
    have ha' : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
    refine ht ⟨b.leadingCoeff / a.leadingCoeff, ?_⟩
    field_simp
    linear_combination hlc
  have hb : b = 0 := by
    rw [ha] at h0
    simpa using h0
  rw [hnab, ha, hb, map_zero, zero_mul, add_zero]

/-- Over an algebraic closure, where `t` has a square root `s`, the ring
`K[x, y] / (x ^ 2 - t * y ^ 2)` has the nilpotent `x + s * y`, which is not zero: the point
`(ε, 0)` with values in the dual numbers sends it to `ε`. -/
theorem not_isReduced_tensor_adjoinRoot_conicPolynomial :
    ¬ IsReduced (AlgebraicClosure K ⊗[K] AdjoinRoot (conicPolynomial K t)) := by
  intro hred
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) t)
    (n := 2) two_pos
  have h2 : (2 : AlgebraicClosure K ⊗[K] AdjoinRoot (conicPolynomial K t)) = 0 := by
    rw [← map_ofNat (algebraMap K _) 2, CharTwo.two_eq_zero, map_zero]
  have hxy : AdjoinRoot.root (conicPolynomial K t) ^ 2 =
      t • AdjoinRoot.of (conicPolynomial K t) X ^ 2 := by
    rw [root_conicPolynomial_sq, map_mul, of_C_conicPolynomial, map_pow, Algebra.smul_def]
  have e1 : (1 ⊗ₜ[K] AdjoinRoot.root (conicPolynomial K t) :
      AlgebraicClosure K ⊗[K] AdjoinRoot (conicPolynomial K t)) ^ 2 =
      1 ⊗ₜ (AdjoinRoot.root (conicPolynomial K t) ^ 2) := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
  have e2 : (s ⊗ₜ[K] AdjoinRoot.of (conicPolynomial K t) X :
      AlgebraicClosure K ⊗[K] AdjoinRoot (conicPolynomial K t)) ^ 2 =
      1 ⊗ₜ (AdjoinRoot.root (conicPolynomial K t) ^ 2) := by
    rw [Algebra.TensorProduct.tmul_pow, hs, hxy, Algebra.algebraMap_eq_smul_one, smul_tmul]
  have hsq : (1 ⊗ₜ[K] AdjoinRoot.root (conicPolynomial K t) +
      s ⊗ₜ[K] AdjoinRoot.of (conicPolynomial K t) X :
      AlgebraicClosure K ⊗[K] AdjoinRoot (conicPolynomial K t)) ^ 2 = 0 := by
    rw [add_sq, e1, e2, mul_assoc, h2, zero_mul, add_zero, ← two_mul, h2, zero_mul]
  have hn := hred.eq_zero _ ⟨2, hsq⟩
  let ψ : AdjoinRoot (conicPolynomial K t) →ₐ[K] DualNumber (AlgebraicClosure K) :=
    AdjoinRoot.liftAlgHom _ (aeval 0) DualNumber.eps (by
      rw [conicPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.coe_coe, map_mul, aeval_C,
        map_pow, aeval_X, pow_two, DualNumber.eps_mul_eps]
      simp)
  have hΦ := congrArg (Algebra.TensorProduct.productMap
    ((Algebra.ofId (AlgebraicClosure K) (DualNumber (AlgebraicClosure K))).restrictScalars K) ψ) hn
  rw [map_add, map_zero, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul] at hΦ
  have h1 := congrArg TrivSqZeroExt.snd hΦ
  simp [ψ] at h1

end Inseparable

/-- The variable of the field of rational functions is not a square: in `a ^ 2 = X * b ^ 2`
the two sides have degrees of different parity. -/
theorem not_isSquare_ratFunc_X (k : Type u) [Field k] :
    ¬ IsSquare (algebraMap k[X] (RatFunc k) X) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact X_ne_zero (RatFunc.algebraMap_injective k (hr.trans (map_zero _).symm))
  have hb : algebraMap k[X] (RatFunc k) r.denom ≠ 0 := fun h =>
    r.denom_ne_zero (RatFunc.algebraMap_injective k (h.trans (map_zero _).symm))
  have h : algebraMap k[X] (RatFunc k) (X * (r.denom * r.denom)) =
      algebraMap k[X] (RatFunc k) (r.num * r.num) := by
    have h1 : algebraMap k[X] (RatFunc k) r.num = r * algebraMap k[X] (RatFunc k) r.denom :=
      (div_eq_iff hb).mp r.num_div_denom
    rw [map_mul, map_mul, map_mul, hr, h1]
    ring
  have h' := congrArg natDegree (RatFunc.algebraMap_injective k h)
  rw [natDegree_mul X_ne_zero (mul_ne_zero r.denom_ne_zero r.denom_ne_zero), natDegree_X,
    natDegree_mul r.denom_ne_zero r.denom_ne_zero,
    natDegree_mul (RatFunc.num_ne_zero hr0) (RatFunc.num_ne_zero hr0)] at h'
  omega

/-! ### A group whose coordinate ring is not finitely generated -/

section Sequences

/-- The group of sequences: the functor `R ↦ (ℕ → R, +)`, written multiplicatively. -/
def seqGroup : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative (ℕ → R))
  map φ := GrpCat.ofHom
    (AddMonoidHom.toMultiplicative (φ.hom.toRingHom.toAddMonoidHom.compLeft ℕ))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The polynomial ring `K[x_0, x_1, …]` in countably many variables corepresents the group of
sequences: a map of algebras out of it is the sequence of the images of the variables. -/
def seqGroupCorep :
    (seqGroup K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (MvPolynomial ℕ K)) where
  homEquiv {R} :=
    { toFun := fun g => Multiplicative.ofAdd fun i => g.hom (MvPolynomial.X i)
      invFun := fun a => CommAlgCat.ofHom (MvPolynomial.aeval (Multiplicative.toAdd a))
      left_inv := fun g => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => by simp; rfl)
      right_inv := fun a => congrArg Multiplicative.ofAdd (funext fun i => by simp; rfl) }
  homEquiv_comp := fun _ _ => rfl

instance : (seqGroup K ⋙ forget GrpCat).IsCorepresentable :=
  (seqGroupCorep K).isCorepresentable

/-- The polynomial ring in countably many variables is not finitely generated: finitely many
polynomials involve finitely many variables. -/
theorem not_finiteType_mvPolynomial_nat : ¬ Algebra.FiniteType K (MvPolynomial ℕ K) := by
  rintro ⟨S, hS⟩
  have hle : Algebra.adjoin K (S : Set (MvPolynomial ℕ K)) ≤
      MvPolynomial.supported K ((S.biUnion MvPolynomial.vars : Finset ℕ) : Set ℕ) :=
    Algebra.adjoin_le fun p hp => MvPolynomial.mem_supported.2 fun i hi =>
      Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p, hp, hi⟩)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (S.biUnion MvPolynomial.vars)
  have hX : MvPolynomial.X j ∈
      MvPolynomial.supported K ((S.biUnion MvPolynomial.vars : Finset ℕ) : Set ℕ) :=
    hle (hS ▸ Algebra.mem_top)
  exact hj (Finset.mem_coe.1 (MvPolynomial.X_mem_supported.1 hX))

/-- Over an algebraic closure the polynomial ring in countably many variables is still one, so
it is reduced. -/
theorem isReduced_tensor_mvPolynomial_nat :
    IsReduced (AlgebraicClosure K ⊗[K] MvPolynomial ℕ K) :=
  isReduced_of_injective (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K))
    (MvPolynomial.algebraTensorAlgEquiv K (AlgebraicClosure K)).injective

end Sequences

end AlgebraicGeometry.AffineGroupScheme.SmoothnessExample
