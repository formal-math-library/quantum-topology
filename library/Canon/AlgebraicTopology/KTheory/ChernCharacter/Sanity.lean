import Canon.AlgebraicTopology.KTheory.ChernCharacter
import Mathlib.Data.Nat.Choose.Vandermonde
import Canon.AlgebraicTopology.KTheory.AdamsOperations
import Canon.AlgebraicTopology.KTheory.Rank
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

namespace CharacteristicClass

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Unfolding of the coefficients of `ofChernRoots`. -/
theorem coeff_ofChernRoots {n : ℕ} (S : ℕ → symmetricSubalgebra (Fin n) R) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (ofChernRoots S) =
      coeff m ((esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm
        (S (Finsupp.weight (fun i : Fin n => (i : ℕ) + 1) m))) :=
  rfl

/-- The expression of a symmetric polynomial in the elementary symmetric polynomials. -/
theorem symm_eq_of_aeval {n : ℕ} (p : MvPolynomial (Fin n) R) (S : symmetricSubalgebra (Fin n) R)
    (h : aeval (fun i : Fin n => esymm (Fin n) R (i + 1)) p = S.1) :
    (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm S = p := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply, h]

/-- `e₂(x₁, x₂) = x₁ x₂`. -/
theorem esymm_fin_two_two : esymm (Fin 2) R 2 = X 0 * X 1 := by
  have h : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
  simp [esymm, h, Fin.prod_univ_two]

/-- In rank one, the series in `c₁` of the truncations of `f(x₁)` is `f(c₁)`. -/
theorem coeff_ofChernRoots_one (f : PowerSeries R) (S : ℕ → symmetricSubalgebra (Fin 1) R)
    (hS : ∀ w, (S w).1 = Polynomial.aeval (X 0) (PowerSeries.trunc (w + 1) f)) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 k) (ofChernRoots S) = PowerSeries.coeff k f := by
  rw [coeff_ofChernRoots]
  simp only [Finsupp.weight_single, Fin.val_zero, zero_add, smul_eq_mul, mul_one]
  rw [symm_eq_of_aeval (Polynomial.aeval (X 0) (PowerSeries.trunc (k + 1) f)) (S k)
    (by rw [hS, ← Polynomial.aeval_algHom_apply, aeval_X]; simp)]
  rw [Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt f k), coeff_sum,
    Finset.sum_eq_single k]
  · simp [coeff_X_pow, PowerSeries.coeff_trunc]
  · intro j _ hj
    simp [coeff_X_pow, (Finsupp.single_injective (0 : Fin 1)).ne hj]
  · intro hk
    simp at hk

/-- `f̂(L) = f(c₁(L))`: on line bundles the additive class of `f` is `f` in `c₁`. -/
theorem additive_one_coeff (f : PowerSeries R) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 k) (additive f 1) = PowerSeries.coeff k f :=
  coeff_ofChernRoots_one f _ (fun w => by simp [rootSum]) k

/-- Degenerate case: on rank-zero bundles the additive class is `0` (the empty sum). -/
theorem additive_zero_rank (f : PowerSeries R) : additive f 0 = 0 := by
  ext m
  rw [additive, coeff_ofChernRoots, symm_eq_of_aeval 0 _ (by simp [rootSum])]
  simp

/-- Newton's identity in rank two: the additive class of `t²` is `s₂ = c₁² - 2c₂`, so its
`c₂`-coefficient is `-2` (May's example `ψ²(x) = x² - 2λ²(x)`). -/
theorem additive_sq_two_coeff_c₂ :
    MvPowerSeries.coeff (Finsupp.single 1 1) (additive (PowerSeries.X ^ 2 : PowerSeries ℤ) 2) =
      -2 := by
  have hw : Finsupp.weight (fun i : Fin 2 => (i : ℕ) + 1) (Finsupp.single 1 1) = 2 := by
    simp [Finsupp.weight_single]
  rw [additive, coeff_ofChernRoots, hw, symm_eq_of_aeval (X 0 ^ 2 - X 1 - X 1) _ ?_]
  · simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff]
  · simp only [rootSum]
    simp_rw [Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ 2)]
    simp [Fin.sum_univ_two, esymm_fin_two_two, Finset.sum_range_succ,
      PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow]
    ring

/-- In rank one the multiplicative class of `f` is `f(c₁)`. -/
theorem multiplicative_one_coeff (f : PowerSeries R) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 k) (multiplicative f 1) = PowerSeries.coeff k f :=
  coeff_ofChernRoots_one f _ (fun w => by simp [rootProd]) k

/-- Degenerate case: on rank-zero bundles the multiplicative class is `1` (the empty product). -/
theorem multiplicative_zero_rank (f : PowerSeries R) : multiplicative f 0 = 1 := by
  ext m
  have hm : m = 0 := Finsupp.ext fun i => i.elim0
  subst hm
  rw [multiplicative, coeff_ofChernRoots, symm_eq_of_aeval 1 _ (by simp [rootProd])]
  simp

/-- `f = 1 + t` gives the total Chern class; in rank two its `c₂`-coefficient is `1`
(the additive class of `1 + t` has `c₂`-coefficient `0`). -/
theorem multiplicative_one_add_X_coeff_c₂ :
    MvPowerSeries.coeff (Finsupp.single 1 1)
      (multiplicative (1 + PowerSeries.X : PowerSeries ℤ) 2) = 1 := by
  have hw : Finsupp.weight (fun i : Fin 2 => (i : ℕ) + 1) (Finsupp.single 1 1) = 2 := by
    simp [Finsupp.weight_single]
  rw [multiplicative, coeff_ofChernRoots, hw, symm_eq_of_aeval (1 + X 0 + X 1) _ ?_]
  · simp [coeff_X, coeff_one, Finsupp.single_eq_single_iff, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  · simp only [rootProd]
    simp_rw [Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt _ 2)]
    simp [Fin.prod_univ_two, esymm_fin_two_two, Finset.sum_range_succ, Polynomial.coeff_one,
      Polynomial.coeff_X]
    ring

end CharacteristicClass

namespace KTheory

open Algebra PowerSeries

variable {V K : Type*} [CommSemiring V] [CommRing K]

/-- The lift of `f` along the group completion agrees with `f` on classes. -/
theorem lift_of {G : Type*} [AddCommGroup G] (f : V →+ G) (ξ : V) :
    GrothendieckAddGroup.lift f (GrothendieckAddGroup.of ξ) = f ξ :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply f) ξ

/-- The inverse of the group-completion isomorphism sends `cls ξ` to the class of `ξ`. -/
theorem symm_cls (cls : V →+* K)
    (hK : Function.Bijective (GrothendieckAddGroup.lift cls.toAddMonoidHom)) (ξ : V) :
    (AddEquiv.ofBijective _ hK).symm (cls ξ) = GrothendieckAddGroup.of ξ := by
  rw [AddEquiv.symm_apply_eq]
  exact (lift_of cls.toAddMonoidHom ξ).symm

/-- `Λ` extends the fibrewise exterior powers: the coefficient of `tᵏ` in `Λ(ξ)` is `λᵏ ξ`. -/
theorem totalLambda_cls (E : ExteriorPowers V) (cls : V →+* K)
    (hK : Function.Bijective (GrothendieckAddGroup.lift cls.toAddMonoidHom)) (ξ : V) (k : ℕ) :
    coeff k ((totalLambda E cls hK (cls ξ) : K⟦X⟧ˣ) : K⟦X⟧) = cls (E.lam k ξ) := by
  simp only [totalLambda, AddMonoidHom.coe_comp, Function.comp_apply,
    AddEquiv.coe_toAddMonoidHom, symm_cls, lift_of]
  exact coeff_mk k fun k => cls (E.lam k ξ)

/-- The `t`-coefficient of the inverse of a unit `1 + a t + ⋯` is `-a`. -/
theorem coeff_one_inv (u : K⟦X⟧ˣ) (h0 : coeff 0 (u : K⟦X⟧) = 1) :
    coeff 1 (↑u⁻¹ : K⟦X⟧) = -coeff 1 (u : K⟦X⟧) := by
  have c0 := congrArg (coeff 0) u.mul_inv
  have c1 := congrArg (coeff 1) u.mul_inv
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c0
  simp only [h0, one_mul, coeff_one, ↓reduceIte] at c0
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton] at c1
  simp only [zero_add, h0, c0, coeff_one, one_ne_zero, ↓reduceIte, one_mul, mul_one] at c1
  exact eq_neg_of_add_eq_zero_left c1

/-- `λ¹(-ξ) = -ξ` in `K(X)`: `Λ` is extended to the group completion as a homomorphism, so
`Λ(-ξ) = Λ(ξ)⁻¹`, whose `t`-coefficient is `-λ¹ξ`. -/
theorem lambdaOp_one_neg_cls (E : ExteriorPowers V) (cls : V →+* K)
    (hK : Function.Bijective (GrothendieckAddGroup.lift cls.toAddMonoidHom)) (ξ : V) :
    lambdaOp E cls hK 1 (-cls ξ) = -cls ξ := by
  have hneg (f : Lambda K) : ((-f : Lambda K) : K⟦X⟧ˣ) = (f : K⟦X⟧ˣ)⁻¹ := rfl
  rw [lambdaOp, map_neg, hneg, coeff_one_inv, totalLambda_cls, E.lam_one]
  rw [totalLambda_cls, E.lam_zero, map_one]

/-- Two homomorphisms out of a group completion agreeing on classes are equal. -/
theorem grothendieck_hom_ext {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f g : GrothendieckAddGroup M →+ G)
    (h : ∀ x, f (GrothendieckAddGroup.of x) = g (GrothendieckAddGroup.of x)) : f = g := by
  apply GrothendieckAddGroup.lift.symm.injective
  ext x
  exact h x

/-- `ℤ` is the group completion of `ℕ` along `Nat.cast`. -/
theorem bijective_lift_natCast :
    Function.Bijective (GrothendieckAddGroup.lift (Nat.castRingHom ℤ).toAddMonoidHom) := by
  set L := GrothendieckAddGroup.lift (Nat.castRingHom ℤ).toAddMonoidHom
  let ψ : ℤ →+ GrothendieckAddGroup ℕ := zmultiplesHom _ (GrothendieckAddGroup.of 1)
  have h1 : ψ.comp L = AddMonoidHom.id _ := by
    apply grothendieck_hom_ext
    intro n
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, L, ψ, lift_of]
    exact (natCast_zsmul _ n).trans ((map_nsmul _ n 1).symm.trans (by rw [smul_eq_mul, mul_one]))
  have h2 : L.comp ψ = AddMonoidHom.id _ := by
    ext
    simp only [AddMonoidHom.comp_apply, L, ψ, zmultiplesHom_apply, one_smul, lift_of]
    simp
  refine ⟨fun x y hxy => ?_, fun z => ⟨ψ z, by simpa using congrArg (· z) h2⟩⟩
  have hx := congrArg (· x) h1
  have hy := congrArg (· y) h1
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- Degenerate case: the laws of `ExteriorPowers` are satisfiable, by the trivial bundles `ℕ`
(`n` the trivial `n`-plane bundle) with `λᵏ n = n.choose k`, whose group completion is `ℤ`. -/
theorem exists_exteriorPowers_nat :
    ∃ E : ExteriorPowers ℕ, (∀ k n, E.lam k n = n.choose k) ∧
      Function.Bijective (GrothendieckAddGroup.lift (Nat.castRingHom ℤ).toAddMonoidHom) :=
  ⟨{ lam := fun k n => n.choose k
     lam_zero := Nat.choose_zero_right
     lam_one := Nat.choose_one_right
     lam_add := fun k a b => Nat.add_choose_eq a b k
     lam_line := fun L k hk => by
       rw [Nat.units_eq_one L, Units.val_one]
       exact Nat.choose_eq_zero_of_lt hk },
    fun _ _ => rfl, bijective_lift_natCast⟩

/-- Degenerate case: `λᵏ 0 = 0` in `K(X)` for `k ≠ 0`, since `Λ(0) = 1`. -/
theorem lambdaOp_apply_zero (E : ExteriorPowers V) (cls : V →+* K)
    (hK : Function.Bijective (GrothendieckAddGroup.lift cls.toAddMonoidHom)) {k : ℕ}
    (hk : k ≠ 0) : lambdaOp E cls hK k 0 = 0 := by
  have h0 : ((0 : Lambda K) : K⟦X⟧ˣ) = 1 := rfl
  rw [lambdaOp, map_zero, h0, Units.val_one, coeff_one, if_neg hk]

/-- `λ⁰ x = 1` for every `x ∈ K(X)`: `Λ` lands in `G = 1 + tK(X)⟦t⟧`. -/
theorem lambdaOp_zero_apply (E : ExteriorPowers V) (cls : V →+* K)
    (hK : Function.Bijective (GrothendieckAddGroup.lift cls.toAddMonoidHom)) (x : K) :
    lambdaOp E cls hK 0 x = 1 := by
  rw [lambdaOp, coeff_zero_eq_constantCoeff_apply]
  exact (Additive.toMul (totalLambda E cls hK x)).2

end KTheory

namespace KTheory.LineSumsPrep

open Polynomial

variable (G : Type) [CommMonoid G]

/-- The total exterior power `λ_t(ξ) = ∏_L (1 + L t)^{n_L}` of `ξ = ∑ n_L L ∈ ℕ[G]`. -/
noncomputable def lambdaPoly (ξ : MonoidAlgebra ℕ G) : (MonoidAlgebra ℕ G)[X] :=
  ξ.coeff.prod fun g n => (1 + C (MonoidAlgebra.of ℕ G g) * X) ^ n

theorem lambdaPoly_add (ξ η : MonoidAlgebra ℕ G) :
    lambdaPoly G (ξ + η) = lambdaPoly G ξ * lambdaPoly G η :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem lambdaPoly_single (g : G) (n : ℕ) :
    lambdaPoly G (MonoidAlgebra.single g n) = (1 + C (MonoidAlgebra.of ℕ G g) * X) ^ n :=
  Finsupp.prod_single_index (pow_zero _)

theorem coeff_lambdaPoly_zero (ξ : MonoidAlgebra ℕ G) : (lambdaPoly G ξ).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, lambdaPoly, Finsupp.prod, eval_prod]
  simp

theorem coeff_lambdaPoly_single_one (g : G) (k : ℕ) :
    (lambdaPoly G (MonoidAlgebra.single g 1)).coeff k =
      if k = 0 then 1 else if k = 1 then MonoidAlgebra.single g 1 else 0 := by
  rw [lambdaPoly_single, pow_one, coeff_add, coeff_one, coeff_C_mul_X]
  rcases k with _ | _ | k <;> simp [MonoidAlgebra.of_apply]

theorem coeff_lambdaPoly_one (ξ : MonoidAlgebra ℕ G) : (lambdaPoly G ξ).coeff 1 = ξ := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp [lambdaPoly, coeff_one]
  | add ξ η hξ hη =>
    rw [lambdaPoly_add, coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [coeff_lambdaPoly_zero, hξ, hη, add_comm]
  | single g n =>
    induction n with
    | zero => simp [MonoidAlgebra.single_zero, lambdaPoly, coeff_one]
    | succ n ih =>
      rw [MonoidAlgebra.single_add, lambdaPoly_add, coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [coeff_lambdaPoly_zero, ih, coeff_lambdaPoly_single_one, add_comm]

end KTheory.LineSumsPrep

namespace KTheory.NewtonPrep

open MvPolynomial

/-- The Newton polynomial `Q_k ∈ ℤ[σ₁, …, σ_k]` (variable `i` standing for `σ_{i+1}`): the
expression `π_k = Q_k(σ₁, …, σ_k)` of the power sum `π_k = x₁ᵏ + ⋯ + x_kᵏ` in the elementary
symmetric functions. -/
noncomputable def newtonPoly (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  (esymmAlgEquiv (Fin k) ℤ (Fintype.card_fin k)).symm
    ⟨psum (Fin k) ℤ k, psum_isSymmetric (Fin k) ℤ k⟩

/-- `Q_k(σ₁, …, σ_k) = π_k`. -/
theorem aeval_esymm_newtonPoly (k : ℕ) :
    aeval (fun i : Fin k => esymm (Fin k) ℤ (i + 1)) (newtonPoly k) = psum (Fin k) ℤ k := by
  have h := congrArg Subtype.val ((esymmAlgEquiv (Fin k) ℤ (Fintype.card_fin k)).apply_symm_apply
    ⟨psum (Fin k) ℤ k, psum_isSymmetric (Fin k) ℤ k⟩)
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply] at h
  exact h

/-- `Q_k(L, 0, …, 0) = Lᵏ` (`k ≥ 1`): `Q_k ≡ σ₁ᵏ` modulo `σ₂, σ₃, …`, seen by evaluating
`Q_k(σ₁, …, σ_k) = π_k` at the roots `(L, 0, …, 0)`. -/
theorem aeval_newtonPoly_line {S : Type*} [CommRing S] (k : ℕ) (L : S) :
    aeval (fun i : Fin (k + 1) => if i = 0 then L else 0) (newtonPoly (k + 1)) = L ^ (k + 1) := by
  set y : Fin (k + 1) → S := fun i => if i = 0 then L else 0
  have he : ∀ i : Fin (k + 1), aeval y (esymm (Fin (k + 1)) ℤ (i + 1)) = y i := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [y, esymm_one]
    · rw [esymm, map_sum]
      refine (Finset.sum_eq_zero fun t ht => ?_).trans (by simp [y, Fin.succ_ne_zero])
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨b, hb, hb0⟩ :=
        Finset.exists_mem_ne (s := t) (by rw [ht.2, Fin.val_succ]; omega) (0 : Fin (k + 1))
      rw [map_prod]
      exact Finset.prod_eq_zero hb (by simp [y, hb0])
  have h := congrArg (aeval y) (aeval_esymm_newtonPoly (k + 1))
  rw [comp_aeval_apply] at h
  simp only [he] at h
  refine h.trans ?_
  simp [y, psum, ite_pow]

end KTheory.NewtonPrep

namespace KTheory.LineSumsPrep

open Polynomial

/-- The invertible elements of `ℕ[G]` are elements of `G`: their coefficients have the sum `1`. -/
theorem exists_eq_single_of_unit {G : Type} [CommMonoid G] (L : (MonoidAlgebra ℕ G)ˣ) :
    ∃ g, (L : MonoidAlgebra ℕ G) = MonoidAlgebra.single g 1 := by
  have h1 := Nat.isUnit_iff.mp (L.isUnit.map (MonoidAlgebra.lift ℕ ℕ G 1))
  rw [MonoidAlgebra.lift_apply'] at h1
  obtain ⟨g, hg⟩ := (Finsupp.sum_eq_one_iff (L : MonoidAlgebra ℕ G).coeff).mp (by simpa using h1)
  exact ⟨g, MonoidAlgebra.coeff_injective hg⟩

/-- Exterior powers on sums of line bundles with line classes in `G`: `λᵏ ξ` is the
`tᵏ`-coefficient of `∏_L (1 + L t)^{n_L}`, the `k`-th elementary symmetric function of the line
summands of `ξ`. -/
noncomputable def exteriorPowersLineSums (G : Type) [CommMonoid G] :
    ExteriorPowers (MonoidAlgebra ℕ G) where
  lam k ξ := (lambdaPoly G ξ).coeff k
  lam_zero := coeff_lambdaPoly_zero G
  lam_one := coeff_lambdaPoly_one G
  lam_add k ξ η := by rw [lambdaPoly_add, coeff_mul]
  lam_line L k hk := by
    obtain ⟨g, hg⟩ := exists_eq_single_of_unit L
    rw [hg, coeff_lambdaPoly_single_one, if_neg (by omega), if_neg (by omega)]

/-- The exterior powers on the representation semiring `ℕ[C₂]` of the cyclic group of order two
(sums of the trivial and the sign character), `λ_t(a + b σ) = (1 + t)^a (1 + σ t)^b`; its group
completion is `R(C₂) = ℤ[C₂]`. Non-degenerate: `λ²(2σ) = σ² = 1`
(`exteriorPowersRepC2_prepWitness_lam_two`).
Catalogue: ht-con-total-exterior-power-operation-on-k-x. -/
noncomputable def exteriorPowersRepC2_prepWitness :
    ExteriorPowers (MonoidAlgebra ℕ (Multiplicative (ZMod 2))) :=
  exteriorPowersLineSums (Multiplicative (ZMod 2))

/-- Non-degeneracy: `λ²(2σ) = σ² = 1`, the determinant of two copies of the sign character.
Catalogue: ht-con-total-exterior-power-operation-on-k-x. -/
theorem exteriorPowersRepC2_prepWitness_lam_two :
    exteriorPowersRepC2_prepWitness.lam 2
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 2) = 1 := by
  show (lambdaPoly _ _).coeff 2 = 1
  rw [show (2 : ℕ) = 1 + 1 from rfl, MonoidAlgebra.single_add, lambdaPoly_add, coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_lambdaPoly_single_one, MonoidAlgebra.single_mul_single]
  rfl

end KTheory.LineSumsPrep

namespace KTheory

open Algebra CategoryTheory MvPolynomial NewtonPrep

variable {V : Type*} [CommSemiring V]

/-- Agreement of `KTheory.AdamsOperation` with May's definition
`ψ^q(x) = Q_q(λ¹(x), …, λ^q(x))` (`Q_q` the Newton polynomial, `λⁱ = lambdaOp`) on the
instance: for a line bundle `ξ` (`λᵏ ξ = 0` for `k ≥ 2`) whose class is a line class, both sides
are `ξ^q`. Catalogue: ht-con-adams-operations. -/
theorem adamsOperation_agreement {C : Type*} [Category C] {F : Cᵒᵖ ⥤ CommRingCat}
    {line : ∀ X, Set (F.obj X)} {q : ℕ} (A : AdamsOperation F line q) (hq : q ≠ 0) (X : Cᵒᵖ)
    (E : ExteriorPowers V) (cls : V →+* F.obj X)
    (hK : Function.Bijective (GrothendieckAddGroup.lift cls.toAddMonoidHom)) (ξ : V)
    (hξ : ∀ k, 2 ≤ k → E.lam k ξ = 0) (hL : cls ξ ∈ line X) :
    (A.hom.app X).hom (cls ξ) =
      aeval (fun i : Fin q => lambdaOp E cls hK (i + 1) (cls ξ)) (newtonPoly q) := by
  obtain _ | k := q
  · exact absurd rfl hq
  have hlam : (fun i : Fin (k + 1) => lambdaOp E cls hK (i + 1) (cls ξ)) =
      fun i => if i = 0 then cls ξ else 0 := by
    funext i
    rw [lambdaOp, totalLambda_cls]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [E.lam_one]
    · rw [hξ _ (by rw [Fin.val_succ]; omega), map_zero, if_neg (Fin.succ_ne_zero j)]
  rw [A.app_line X _ hL, hlam, aeval_newtonPoly_line]

end KTheory

namespace ComplementaryLemmas.ExteriorPowers

open KTheory

section Laws

variable {V : Type*} [CommSemiring V] (E : ExteriorPowers V)

/-- The exterior powers of the zero bundle vanish. -/
theorem lam_apply_zero {k : ℕ} (hk : k ≠ 0) : E.lam k 0 = 0 := by
  induction k with
  | zero => exact absurd rfl hk
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact E.lam_one 0
    · have h1 := E.lam_line 1 (k + 1) (by omega)
      have h2 := E.lam_add (k + 1) ((1 : Vˣ) : V) 0
      rw [add_zero, h1, Finset.Nat.sum_antidiagonal_succ, E.lam_zero, one_mul,
        Finset.sum_eq_zero, add_zero] at h2
      · exact h2.symm
      · rintro ⟨i, j⟩ hij
        rw [Finset.mem_antidiagonal] at hij
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · have hj : j = k := by simpa using hij
          rw [hj, ih (by omega), mul_zero]
        · rw [E.lam_line 1 (i + 1) (by omega), zero_mul]

/-- The exterior powers of a sum of a line bundle `L` and a bundle `ξ`:
`λᵏ⁺¹ (L ⊕ ξ) = λᵏ⁺¹ ξ ⊕ L ⊗ λᵏ ξ`. -/
theorem lam_line_add (L : Vˣ) (ξ : V) (k : ℕ) :
    E.lam (k + 1) (L + ξ) = E.lam (k + 1) ξ + L * E.lam k ξ := by
  rw [E.lam_add, Finset.Nat.sum_antidiagonal_succ, E.lam_zero, one_mul]
  congr 1
  rw [Finset.sum_eq_single (0, k)]
  · rw [zero_add, E.lam_one]
  · rintro ⟨i, j⟩ hij h0
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hij)
    rw [E.lam_line L (i + 1) (by omega), zero_mul]
  · intro h
    exact absurd (by simp) h

/-- The exterior powers of a sum of line bundles are the elementary symmetric functions of the line
bundles: they are determined by the laws. -/
theorem lam_sum_lines (s : Multiset Vˣ) (k : ℕ) :
    E.lam k (s.map Units.val).sum = (s.map Units.val).esymm k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp [E.lam_zero, Multiset.esymm]
    · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simp)]
      simp [lam_apply_zero E (Nat.succ_ne_zero k)]
  | cons L s ih =>
    rcases k with _ | k
    · simp [E.lam_zero, Multiset.esymm]
    · rw [Multiset.map_cons, Multiset.sum_cons, lam_line_add, ih, ih, Multiset.esymm,
        Multiset.esymm, Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
        Multiset.sum_add, Multiset.map_map, ← Multiset.sum_map_mul_left]
      simp

/-- The `k`-th exterior power of the trivial bundle of rank `n` is the trivial bundle of rank
`n.choose k`. The symmetric powers do not satisfy this. -/
theorem lam_natCast (k n : ℕ) : E.lam k (n : V) = (n.choose k : V) := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [E.lam_zero]
    · simp [lam_apply_zero E (Nat.succ_ne_zero k)]
  | succ n ih =>
    rcases k with _ | k
    · simp [E.lam_zero]
    · have h := lam_line_add E 1 (n : V) k
      rw [Units.val_one, one_mul, ih, ih] at h
      rw [Nat.cast_succ, add_comm (n : V), h, Nat.choose_succ_succ, Nat.cast_add, add_comm]

end Laws

section Bundles

open Algebra Bundle Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The exterior powers of a bundle of rank `n` have the ranks `n.choose k`. -/
theorem dimension_power (x : X) (k : ℕ) (a : Vect X) :
    Vect.dimension x (power k a) = (Vect.dimension x a).choose k :=
  Quotient.inductionOn a fun ξ => finrank_powerBundle k ξ x

variable (X) in
/-- The exterior powers of the vector bundles over any space satisfy the laws, with the tensor
products of the fibres as the product of bundles. -/
theorem exists_exteriorPowers_bundles :
    ∃ (_ : CommSemiring (Vect X)) (E : KTheory.ExteriorPowers (Vect X)), E.lam = power ∧
      ∀ ξ η : ComplexVectorBundle X, Vect.mk ξ * Vect.mk η = Vect.mk (tensorBundle ξ η) :=
  ⟨(tensorProductData X).vectCommSemiring, ofBundles (tensorProductData X), rfl, fun _ _ => rfl⟩

/-- A section of a pullback is continuous if it is so as a family of vectors of the bundle. -/
theorem mem_sectionsAt_pullback_iff {f : C(X, Y)} {ξ : ComplexVectorBundle Y} {x₀ : X}
    {s : ∀ x, (ξ.pullback f).E x} : s ∈ sectionsAt (ξ.pullback f) x₀ ↔
      ContinuousAt (fun x => (⟨f x, s x⟩ : TotalSpace ℂ ξ.E)) x₀ := by
  have h := IsInducing.induced fun p : TotalSpace ℂ (ξ.pullback f).E =>
    (p.proj, (⟨f p.proj, p.snd⟩ : TotalSpace ℂ ξ.E))
  show ContinuousAt (fun x => (⟨x, s x⟩ : TotalSpace ℂ (ξ.pullback f).E)) x₀ ↔ _
  exact h.continuousAt_iff.trans ⟨fun h => h.snd, fun h => continuousAt_id.prodMk h⟩

/-- The exterior powers are natural in the space: they commute with pullbacks. -/
theorem pullback_power (f : C(X, Y)) (k : ℕ) (a : Vect Y) :
    Vect.pullback f (power k a) = power k (Vect.pullback f a) := by
  induction a using Quotient.inductionOn with | _ ξ
  have h : (powerBundle k (ξ.pullback f)).Isomorphic ((powerBundle k ξ).pullback f) :=
    isomorphic_of_ιMulti (fun x => .refl ℂ _) fun x s hs => mem_sectionsAt_pullback_iff.2
      (continuousAt_ιMulti (b := f) f.continuous.continuousAt fun i =>
        mem_sectionsAt_pullback_iff.1 (hs i))
  exact Eq.symm (Quotient.sound h)

/-- The total exterior power of a bundle is the series of its exterior powers. -/
theorem coeff_totalPower_of (T : ComplexVectorBundle.TensorProductData X) (k : ℕ) (a : Vect X) :
    letI := T.commRing
    PowerSeries.coeff k ((totalPower T (GrothendieckAddGroup.of a) :
      (PowerSeries (ComplexKTheory X))ˣ) : PowerSeries (ComplexKTheory X)) =
        GrothendieckAddGroup.of (power k a) :=
  letI := T.vectCommSemiring
  letI := T.commRing
  totalLambda_cls (ofBundles T) GrothendieckAddGroup.ofRingHom _ a k

/-- Continuous sections are constant along a specialization. -/
theorem transport_section {ξ : ComplexVectorBundle X} {x y : X} (h : y ⤳ x) {s : ∀ x, ξ.E x}
    (hs : s ∈ sectionsAt ξ x) : Monodromy.transport ξ h (s x) = s y :=
  ((Monodromy.specializes_iff ξ h _ _).1 (h.map_of_continuousAt
    (f := fun x => (⟨x, s x⟩ : TotalSpace ℂ ξ.E)) hs)).symm

/-- Along a specialization the exterior powers are identified by the exterior powers of the
identification of the fibres. -/
theorem transport_powerBundle (ξ : ComplexVectorBundle X) {x y : X} (h : y ⤳ x) (k : ℕ) :
    Monodromy.transport (powerBundle k ξ) h = powerCongr k (Monodromy.transport ξ h) := by
  refine LinearEquiv.toLinearMap_injective (exteriorPower.linearMap_ext (AlternatingMap.ext
    fun v => ?_))
  choose s hs hv using fun i => exists_section (v i)
  obtain rfl : (fun i => s i x) = v := funext hv
  refine (transport_section h (ιMulti_mem_sectionsAt hs)).trans ?_
  refine Eq.trans ?_ (exteriorPower.map_apply_ιMulti _ _).symm
  exact congrArg _ (funext fun i => (transport_section h (hs i)).symm)

/-- The exterior powers of a composite of isomorphisms. -/
theorem powerCongr_trans (k : ℕ) {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] (e : U ≃ₗ[ℂ] V) (f : V ≃ₗ[ℂ] W) :
    (powerCongr k e).trans (powerCongr k f) = powerCongr k (e.trans f) :=
  LinearEquiv.toLinearMap_injective (exteriorPower.map_comp e.toLinearMap f.toLinearMap).symm

/-- The exterior power of top degree of an endomorphism is the determinant. -/
theorem det_map {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) :
    LinearMap.det (exteriorPower.map (Module.finrank ℂ V) f) = LinearMap.det f := by
  let e := Module.finBasis ℂ V
  let D := exteriorPower.alternatingMapLinearEquiv e.det
  have hD : Function.Surjective D := fun c =>
    ⟨c • exteriorPower.ιMulti ℂ _ e, by simp [D, e.det_self]⟩
  have hi : Function.Injective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [exteriorPower.finrank_eq])).2 hD
  let E := LinearEquiv.ofBijective D ⟨hi, hD⟩
  have h : D ∘ₗ exteriorPower.map (Module.finrank ℂ V) f = LinearMap.det f • D := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp [D, e.det_comp]
  have h' : E.toLinearMap ∘ₗ exteriorPower.map _ f ∘ₗ E.symm.toLinearMap =
      LinearMap.det f • LinearMap.id := LinearMap.ext fun c =>
    (LinearMap.congr_fun h (E.symm c)).trans
      (congrArg (LinearMap.det f • ·) (E.apply_symm_apply c))
  rw [← LinearMap.det_conj _ E, h']
  simp

section Determinant

variable {a b p q : X} (pa : p ⤳ a) (pb : p ⤳ b) (qb : q ⤳ b) (qa : q ⤳ a)

/-- **The exterior power of top degree is the determinant bundle**: round a square of
specializations it is multiplied by the determinant of the automorphism of the fibre. -/
theorem loopDet_powerBundle (ξ : ComplexVectorBundle X) :
    Monodromy.loopDet pa pb qb qa (powerBundle (Module.finrank ℂ (ξ.E a)) ξ) =
      Monodromy.loopDet pa pb qb qa ξ := by
  have := Monodromy.finite_fibre ξ a
  refine Eq.trans (congrArg LinearMap.det ?_) (det_map (Monodromy.loop pa pb qb qa ξ).toLinearMap)
  simp only [Monodromy.loop, transport_powerBundle]
  exact congrArg LinearEquiv.toLinearMap ((congrArg₂ LinearEquiv.trans (powerCongr_trans _ _ _)
    (powerCongr_trans _ _ _)).trans (powerCongr_trans _ _ _))

end Determinant

/-- The second exterior power of the sum of a twisted and a trivial line bundle over the
pseudo-circle is not trivial. -/
theorem exists_powerBundle_not_isomorphic :
    ∃ ξ : ComplexVectorBundle (PseudoCircle × Unit), (∀ x, Module.finrank ℂ (ξ.E x) = 2) ∧
      ¬ (powerBundle 2 ξ).Isomorphic (ComplexVectorBundle.trivial 1) := by
  let ξ : ComplexVectorBundle (PseudoCircle × Unit) :=
    (PseudoCircle.twisted fun _ => -1).whitneySum (ComplexVectorBundle.trivial 1)
  have hr (x : PseudoCircle × Unit) : Module.finrank ℂ (ξ.E x) = 2 := by
    show Module.finrank ℂ (ℂ × (Fin 1 → ℂ)) = 2
    simp
  refine ⟨ξ, hr, fun h => ?_⟩
  have hl := Monodromy.loopDet_eq_of_isomorphic
    (PseudoCircle.p_specializes_a.prod (specializes_rfl (x := ())))
    (PseudoCircle.p_specializes_b.prod specializes_rfl)
    (PseudoCircle.q_specializes_b.prod specializes_rfl)
    (PseudoCircle.q_specializes_a.prod specializes_rfl) h
  rw [← hr (.a, ()), loopDet_powerBundle, Monodromy.loopDet_whitneySum,
    PseudoCircle.loopDet_twisted, Monodromy.loopDet_trivial] at hl
  norm_num at hl

end Bundles

end ComplementaryLemmas.ExteriorPowers
