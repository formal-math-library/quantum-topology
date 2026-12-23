import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Divisibility
import Canon.Lemmas.ComplementaryLemmas.Landweber.Logarithm
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Formal group laws that are multiplicative modulo an ideal

Let `R` be complete for an ideal `I` that contains a prime `p`. A commutative formal group law over
`R` that is congruent to `X + Y + X Y` modulo `I` is isomorphic to `X + Y + X Y`.

A homomorphism from the law `F` to `X + Y + X Y` is a series `u`, less `1`, with
`u(F(X, Y)) = u(X) u(Y)`. Such a series is the limit of series that satisfy the equation modulo the
powers of `I`, the first of them `1 + X`. In the step from `I ^ j` to `I ^ (j + 1)`, the series
`u(X) ^ p - u([p](X))` has its coefficients in `I ^ j` and its derivative in `I ^ (j + 1)`, so that
it is a series in `X ^ p`, and adding that series in `X` to `u` corrects `u`.
-/

noncomputable section

open MvPowerSeries ComplementaryLemmas.FunctionalEquation ComplementaryLemmas.FormalGroup
open ComplementaryLemmas.Landweber (invariantSeries constantCoeff_invariantSeries)

namespace ComplementaryLemmas.FormalDeformation

variable {R : Type*} [CommRing R] {σ τ : Type*} {I J : Ideal R}

/-- Substitution takes series with coefficients in an ideal to such series. -/
theorem subst_mem_coeffIdeal {a : σ → MvPowerSeries τ R} (ha : HasSubst a) {f : MvPowerSeries σ R}
    (hf : f ∈ coeffIdeal σ I) : f.subst a ∈ coeffIdeal τ I := by
  rw [coeffIdeal, RingHom.mem_ker] at hf ⊢
  rw [map_subst ha, hf, ← coe_substAlgHom (ha.map _), map_zero]

/-- If `f` has its coefficients in `J` and `a ≡ b` modulo `I`, then `f(a) ≡ f(b)` modulo `J I`. -/
theorem subst_sub_subst_mem_coeffIdeal {a b : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (hb : HasSubst b) (hab : ∀ i, a i - b i ∈ coeffIdeal τ I) {f : MvPowerSeries σ R}
    (hf : f ∈ coeffIdeal σ J) : f.subst a - f.subst b ∈ coeffIdeal τ (J * I) := by
  refine mem_coeffIdeal.2 fun e ↦ ?_
  rw [map_sub, coeff_subst ha, coeff_subst hb,
    ← finsum_sub_distrib (coeff_subst_finite ha f e) (coeff_subst_finite hb f e)]
  refine finsum_induction (· ∈ J * I) (Ideal.zero_mem _) (fun _ _ ↦ Ideal.add_mem _) fun d ↦ ?_
  rw [← smul_sub, ← map_sub, smul_eq_mul]
  refine Ideal.mul_mem_mul (mem_coeffIdeal.1 hf d) (mem_coeffIdeal.1 ?_ e)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, Finsupp.prod, Finsupp.prod, map_prod,
    map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, map_pow, Ideal.Quotient.eq.2 (hab i)]

/-- Partial derivatives take series with coefficients in an ideal to such series. -/
theorem pderiv_mem_coeffIdeal (i : σ) {f : MvPowerSeries σ R} (hf : f ∈ coeffIdeal σ I) :
    pderiv R i f ∈ coeffIdeal σ I := mem_coeffIdeal.2 fun d ↦ by
  rw [coeff_pderiv]
  exact Ideal.mul_mem_right _ _ (mem_coeffIdeal.1 hf _)

variable (F : FormalGroup R)

/-- The series `u(X) u(Y) - u(F(X, Y))`, which vanishes exactly when `u` is multiplicative for the
formal group law `F`. -/
def defect (u : PowerSeries R) : MvPowerSeries (Fin 2) R :=
  u.subst (X 0 : MvPowerSeries (Fin 2) R) * u.subst (X 1 : MvPowerSeries (Fin 2) R) -
    u.subst F.toPowerSeries

/-- The value of `u(X) u(Y) - u(F(X, Y))` at two points of `F`. -/
theorem defect_subst (u : PowerSeries R) (x y : F.Point τ) :
    (defect F u).subst ![x.val, y.val] =
      u.subst x.val * u.subst y.val - u.subst (x + y).val := by
  have hs := hasSubst_pair F x y
  have hX (i : Fin 2) : (u.subst (X i : MvPowerSeries (Fin 2) R)).subst ![x.val, y.val] =
      u.subst (![x.val, y.val] i) := by
    rw [PowerSeries.subst, subst_comp_subst_apply (PowerSeries.HasSubst.X i).const hs, subst_X hs]
    rfl
  have hF : (u.subst F.toPowerSeries).subst ![x.val, y.val] = u.subst (x + y).val :=
    subst_comp_subst_apply (hasSubst_law F).const hs u
  rw [defect, subst_sub hs, subst_mul hs, hX, hX, hF]
  rfl

/-- If `u` is multiplicative for `F` modulo `J`, then `u(x + y) ≡ u(x) u(y)` modulo `J` for all
points `x` and `y` of `F`. -/
theorem mul_sub_mem_of_defect {u : PowerSeries R} (hu : defect F u ∈ coeffIdeal (Fin 2) J)
    (x y : F.Point τ) : u.subst x.val * u.subst y.val - u.subst (x + y).val ∈ coeffIdeal τ J :=
  defect_subst F u x y ▸ subst_mem_coeffIdeal (hasSubst_pair F x y) hu

/-- If `u` is multiplicative for `F` modulo `J`, then `u(n x) ≡ u(x) ^ n` modulo `J` for every
point `x` of `F` and every `n ≥ 1`. -/
theorem pow_sub_mem_of_defect {u : PowerSeries R} (hu : defect F u ∈ coeffIdeal (Fin 2) J)
    (x : F.Point τ) {n : ℕ} (hn : 1 ≤ n) :
    u.subst x.val ^ n - u.subst (n • x).val ∈ coeffIdeal τ J := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, one_nsmul, sub_self]; exact Ideal.zero_mem _
  | succ n _ ih =>
    rw [succ_nsmul, pow_succ, ← sub_add_sub_cancel _ (u.subst (n • x).val * u.subst x.val),
      ← sub_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ih) (mul_sub_mem_of_defect F hu _ _)

variable {F} {G : FormalGroup R}

/-- The derivative of `u(F(X, Y))` in `Y` at `Y = 0` is `u'(X) ω(X)`, for `ω(X) = F_Y(X, 0)`. -/
theorem pderiv_subst_law (u : PowerSeries R) : (pderiv R 1 (u.subst F.toPowerSeries)).subst
    (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) =
      PowerSeries.derivative R u * invariantSeries F := by
  have hs : HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) := HasSubst.X_zero
  have e1 : F.toPowerSeries.subst ![PowerSeries.X, 0] = PowerSeries.X := F.Xzero_eq_X
  have e2 : ((PowerSeries.derivative R u).subst F.toPowerSeries).subst
      (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) = PowerSeries.derivative R u := by
    rw [PowerSeries.subst, subst_comp_subst_apply (hasSubst_law F).const hs, e1]
    exact PowerSeries.X_subst _
  rw [pderiv_powerSeries_subst (hasSubst_law F), subst_mul hs, e2, invariantSeries]

/-- The value of `g(X)` at `(X, 0)` is `g(X)`, that of `g(Y)` is the constant coefficient of `g`. -/
theorem subst_X_subst (g : PowerSeries R) :
    (g.subst (X 0 : MvPowerSeries (Fin 2) R)).subst
        (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) = g ∧
      (g.subst (X 1 : MvPowerSeries (Fin 2) R)).subst
        (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) = PowerSeries.C g.constantCoeff := by
  have hs : HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) := HasSubst.X_zero
  rw [PowerSeries.subst, PowerSeries.subst,
    subst_comp_subst_apply (PowerSeries.HasSubst.X 0).const hs,
    subst_comp_subst_apply (PowerSeries.HasSubst.X 1).const hs, subst_X hs, subst_X hs]
  exact ⟨PowerSeries.X_subst g, PowerSeries.subst_zero_eq_C_constantCoeff⟩

/-- The derivative at the origin is the linear coefficient. -/
theorem constantCoeff_derivative (g : PowerSeries R) :
    (PowerSeries.derivative R g).constantCoeff = PowerSeries.coeff 1 g := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
  simp

/-- If `u` is multiplicative for `F` modulo `J`, then `u'(X) F_Y(X, 0) ≡ u'(0) u(X)` modulo `J`. -/
theorem derivative_sub_mem_of_defect {u : PowerSeries R}
    (hu : defect F u ∈ coeffIdeal (Fin 2) J) :
    u * PowerSeries.C (PowerSeries.coeff 1 u) - PowerSeries.derivative R u * invariantSeries F ∈
      coeffIdeal Unit J := by
  have hs : HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) := HasSubst.X_zero
  have h := subst_mem_coeffIdeal hs (pderiv_mem_coeffIdeal 1 hu)
  rw [defect, map_sub, subst_sub hs, pderiv_subst_law, Derivation.leibniz,
    pderiv_powerSeries_subst (PowerSeries.HasSubst.X 0),
    pderiv_powerSeries_subst (PowerSeries.HasSubst.X 1), pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, smul_zero, _root_.add_zero,
    mul_one, smul_eq_mul, subst_mul hs, (subst_X_subst _).1, (subst_X_subst _).2,
    constantCoeff_derivative] at h
  exact h

/-- A homomorphism `γ : F → G` satisfies `γ'(X) F_Y(X, 0) = γ'(0) G_Y(γ(X), 0)`. -/
theorem derivative_hom_mul (γ : F.Hom G) :
    PowerSeries.derivative R γ.toPowerSeries * invariantSeries F =
      (invariantSeries G).subst γ.toPowerSeries *
        PowerSeries.C (PowerSeries.coeff 1 γ.toPowerSeries) := by
  have hs : HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) := HasSubst.X_zero
  have hX (i : Fin 2) : constantCoeff
      (γ.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ γ.constantCoeff_eq_zero
  have hγ := hasSubst_of_constantCoeff_zero hX
  have hγ' := PowerSeries.HasSubst.of_constantCoeff_zero' γ.constantCoeff_eq_zero
  rw [← pderiv_subst_law, γ.map_add, pderiv_subst hγ, Fin.sum_univ_two,
    pderiv_powerSeries_subst (PowerSeries.HasSubst.X 0),
    pderiv_powerSeries_subst (PowerSeries.HasSubst.X 1), pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, mul_zero, _root_.zero_add,
    mul_one, subst_mul hs, (subst_X_subst _).2, constantCoeff_derivative,
    subst_comp_subst_apply hγ hs, invariantSeries, PowerSeries.subst,
    subst_comp_subst_apply hs hγ'.const]
  congr 2
  funext i
  fin_cases i
  · exact (subst_X_subst _).1.trans (PowerSeries.subst_X hγ').symm
  · refine (subst_X_subst _).2.trans ?_
    rw [γ.constantCoeff_eq_zero, map_zero]
    exact (map_zero (substAlgHom (R := R) hγ'.const)).symm.trans
      (congrFun (coe_substAlgHom hγ'.const) 0)

/-- Let `d` have its coefficients in `J` and its derivative in `J'`, where `p J ≤ J'` for a prime
`p`. Then `d(X) ≡ e(X ^ p)` modulo `J'` for a series `e` with coefficients in `J`. -/
theorem exists_expand_sub_mem {p : ℕ} (hp : p.Prime) {J' : Ideal R}
    (hJ : ∀ a ∈ J, (p : R) * a ∈ J') {d : PowerSeries R} (hd : d ∈ coeffIdeal Unit J)
    (hd' : PowerSeries.derivative R d ∈ coeffIdeal Unit J') :
    ∃ e : PowerSeries R, e ∈ coeffIdeal Unit J ∧
      PowerSeries.expand p hp.ne_zero e - d ∈ coeffIdeal Unit J' := by
  have h1 (n : ℕ) : PowerSeries.coeff n d ∈ J := mem_coeffIdeal.1 hd _
  refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (p * n) d, mem_coeffIdeal.2 fun n ↦ ?_,
    mem_coeffIdeal.2 fun n ↦ ?_⟩
  · rw [Finsupp.unique_single n]
    change PowerSeries.coeff _ _ ∈ J
    rw [PowerSeries.coeff_mk]
    exact h1 _
  · rw [Finsupp.unique_single n]
    change PowerSeries.coeff (n default) _ ∈ J'
    rw [map_sub, PowerSeries.coeff_expand]
    split_ifs with hn
    · rw [PowerSeries.coeff_mk, Nat.mul_div_cancel' hn, sub_self]
      exact J'.zero_mem
    · obtain ⟨m, hm⟩ : ∃ m, n default = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h ↦ hn (h ▸ dvd_zero p)
      have h2 : PowerSeries.coeff m (PowerSeries.derivative R d) ∈ J' := mem_coeffIdeal.1 hd' _
      rw [PowerSeries.coeff_derivative] at h2
      rw [hm] at hn ⊢
      have h3 := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
      obtain ⟨a, b, hab⟩ := h3
      have h4 : (a : R) * p + b * (m + 1 : ℕ) = 1 := by
        exact_mod_cast congrArg (Int.cast (R := R)) hab
      rw [zero_sub, neg_mem_iff, ← one_mul (PowerSeries.coeff (m + 1) d), ← h4]
      have h5 : ((a : R) * p + b * (m + 1 : ℕ)) * PowerSeries.coeff (m + 1) d =
          a * (p * PowerSeries.coeff (m + 1) d) + b * (PowerSeries.coeff (m + 1) d * (m + 1)) := by
        push_cast
        ring
      rw [h5]
      exact J'.add_mem (J'.mul_mem_left _ (hJ _ (h1 _))) (J'.mul_mem_left _ h2)

/-- The defects of congruent series are congruent. -/
theorem defect_sub_mem {u v : PowerSeries R} (h : v - u ∈ coeffIdeal Unit J) :
    defect F v - defect F u ∈ coeffIdeal (Fin 2) J := by
  have h1 {a : MvPowerSeries (Fin 2) R} (ha : PowerSeries.HasSubst a) :
      Ideal.Quotient.mk (coeffIdeal (Fin 2) J) (v.subst a) =
        Ideal.Quotient.mk (coeffIdeal (Fin 2) J) (u.subst a) := by
    rw [Ideal.Quotient.eq, ← PowerSeries.subst_sub ha]
    exact subst_mem_coeffIdeal ha.const h
  rw [← Ideal.Quotient.eq, defect, defect, map_sub, map_sub, map_mul, map_mul,
    h1 (PowerSeries.HasSubst.X 0), h1 (PowerSeries.HasSubst.X 1), h1 (hasSubst_law F)]

/-- The defect of `v(γ(X))`, for a homomorphism `γ : F → G`, is the value of that of `v` at `γ(X)`
and `γ(Y)`. -/
theorem defect_subst_hom (γ : F.Hom G) (v : PowerSeries R) :
    (defect G v).subst (fun i ↦ γ.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) =
      defect F (v.subst γ.toPowerSeries) := by
  have hX (i : Fin 2) : constantCoeff
      (γ.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ γ.constantCoeff_eq_zero
  have hγ := hasSubst_of_constantCoeff_zero hX
  have hγ' := PowerSeries.HasSubst.of_constantCoeff_zero' γ.constantCoeff_eq_zero
  have h1 {a : MvPowerSeries (Fin 2) R} (ha : PowerSeries.HasSubst a) :
      (v.subst a).subst (fun i ↦ γ.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) =
        v.subst (a.subst fun i ↦ γ.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) :=
    subst_comp_subst_apply ha.const hγ v
  rw [defect, defect, subst_sub hγ, subst_mul hγ, h1 (PowerSeries.HasSubst.X 0),
    h1 (PowerSeries.HasSubst.X 1), h1 (hasSubst_law G), subst_X hγ, subst_X hγ, ← γ.map_add,
    PowerSeries.subst_comp_subst_apply hγ' (PowerSeries.HasSubst.X 0),
    PowerSeries.subst_comp_subst_apply hγ' (PowerSeries.HasSubst.X 1),
    PowerSeries.subst_comp_subst_apply hγ' (hasSubst_law F)]

/-- If `p ∈ I`, then `p` times a series with coefficients in `J` has its coefficients in `I J`. -/
theorem natCast_mul_mem_coeffIdeal {p : ℕ} (hp : (p : R) ∈ I) {f : MvPowerSeries σ R}
    (hf : f ∈ coeffIdeal σ J) : (p : MvPowerSeries σ R) * f ∈ coeffIdeal σ (I * J) :=
  mem_coeffIdeal.2 fun d ↦ by
    rw [← map_natCast (C (σ := σ) (R := R)), coeff_C_mul]
    exact Ideal.mul_mem_mul hp (mem_coeffIdeal.1 hf d)

/-- Let `γ` be an endomorphism of `F` with linear coefficient `p ∈ I`, and let `u` be multiplicative
for `F` modulo `I ^ (j + 1)`. If the coefficients of `u(X) ^ p - u(γ(X))` lie in `I ^ (j + 1)`, then
those of its derivative lie in `I ^ (j + 2)`. -/
theorem derivative_mem_of_defect {p : ℕ} (hp : p ≠ 0) (hpI : (p : R) ∈ I) {j : ℕ} (γ : F.Hom F)
    (hγ : PowerSeries.coeff 1 γ.toPowerSeries = p) {u : PowerSeries R}
    (hu : defect F u ∈ coeffIdeal (Fin 2) (I ^ (j + 1)))
    (hd : u ^ p - u.subst γ.toPowerSeries ∈ coeffIdeal Unit (I ^ (j + 1))) :
    PowerSeries.derivative R (u ^ p - u.subst γ.toPowerSeries) ∈ coeffIdeal Unit (I ^ (j + 2)) := by
  have hγ' := PowerSeries.HasSubst.of_constantCoeff_zero' γ.constantCoeff_eq_zero
  have hr := derivative_sub_mem_of_defect hu
  set r := u * PowerSeries.C (PowerSeries.coeff 1 u) -
    PowerSeries.derivative R u * invariantSeries F with hrdef
  have h1 := derivative_hom_mul γ
  have h2 : r.subst γ.toPowerSeries = u.subst γ.toPowerSeries *
      PowerSeries.C (PowerSeries.coeff 1 u) - (PowerSeries.derivative R u).subst γ.toPowerSeries *
        (invariantSeries F).subst γ.toPowerSeries := by
    rw [hrdef, PowerSeries.subst_sub hγ', PowerSeries.subst_mul hγ', PowerSeries.subst_mul hγ']
    congr 2
    exact subst_C _
  have h3 : PowerSeries.derivative R (u ^ p - u.subst γ.toPowerSeries) * invariantSeries F =
      (p : PowerSeries R) * ((u ^ p - u.subst γ.toPowerSeries) *
        PowerSeries.C (PowerSeries.coeff 1 u) - u ^ (p - 1) * r + r.subst γ.toPowerSeries) := by
    rw [hγ, map_natCast] at h1
    rw [map_sub, PowerSeries.derivative_pow, PowerSeries.derivative_subst hγ', h2]
    linear_combination (-(PowerSeries.derivative R u).subst γ.toPowerSeries) * h1 +
      (p : PowerSeries R) * PowerSeries.C (PowerSeries.coeff 1 u) * pow_sub_one_mul hp u
  have hu' : IsUnit (invariantSeries F) := PowerSeries.isUnit_iff_constantCoeff.2 <| by
    rw [constantCoeff_invariantSeries]
    exact isUnit_one
  rw [← Ideal.mul_unit_mem_iff_mem _ hu', h3, pow_succ']
  refine natCast_mul_mem_coeffIdeal hpI (Ideal.add_mem _ (Ideal.sub_mem _
    (Ideal.mul_mem_right _ _ hd) (Ideal.mul_mem_left _ _ hr)) (subst_mem_coeffIdeal hγ'.const hr))

/-- Let `[p](X) ≡ X ^ p` modulo `I ∋ p` for the commutative law `F`. A series that is multiplicative
for `F` modulo `I ^ (j + 1)` is congruent to one that is multiplicative modulo `I ^ (j + 2)`. -/
theorem exists_defect_step {p : ℕ} (hp : p.Prime) (hpI : (p : R) ∈ I) [F.IsComm]
    (hF : F.nSeries p - PowerSeries.X ^ p ∈ coeffIdeal Unit I) {j : ℕ} {u : PowerSeries R}
    (hu : defect F u ∈ coeffIdeal (Fin 2) (I ^ (j + 1))) :
    ∃ v : PowerSeries R, defect F v ∈ coeffIdeal (Fin 2) (I ^ (j + 2)) ∧
      v - u ∈ coeffIdeal Unit (I ^ (j + 1)) := by
  obtain ⟨γ, hγ⟩ := exists_nsmulHom F p
  have hγ0 := PowerSeries.HasSubst.of_constantCoeff_zero' γ.constantCoeff_eq_zero
  have hγp : γ.toPowerSeries - PowerSeries.X ^ p ∈ coeffIdeal Unit I := by
    rw [nSeries_eq, ← hγ] at hF
    exact hF
  have hγ1 : PowerSeries.coeff 1 γ.toPowerSeries = p := by
    have h := (coeff_nsmul_of_constantCoeff F
      (constantCoeff_pointOfHom (FormalGroup.Hom.id F)) p).2
    rw [← hγ] at h
    refine h.trans ?_
    have h1 : PowerSeries.coeff 1 (pointOfHom (FormalGroup.Hom.id F)).val = 1 :=
      PowerSeries.coeff_one_X
    rw [h1, mul_one]
  have hd : u ^ p - u.subst γ.toPowerSeries ∈ coeffIdeal Unit (I ^ (j + 1)) := by
    have h := pow_sub_mem_of_defect F hu (pointOfHom (FormalGroup.Hom.id F)) hp.one_le
    rw [← hγ] at h
    have h1 : u.subst (pointOfHom (FormalGroup.Hom.id F)).val = u := PowerSeries.X_subst u
    rw [h1] at h
    exact h
  have hJ : ∀ a ∈ I ^ (j + 1), (p : R) * a ∈ I ^ (j + 2) := fun a ha ↦ by
    rw [pow_succ' I (j + 1)]
    exact Ideal.mul_mem_mul hpI ha
  obtain ⟨e, he, hed⟩ := exists_expand_sub_mem hp hJ hd
    (derivative_mem_of_defect hp.ne_zero hpI γ hγ1 hu hd)
  have hv : u + e - u ∈ coeffIdeal Unit (I ^ (j + 1)) := by rwa [add_sub_cancel_left]
  refine ⟨u + e, ?_, hv⟩
  have h1 : (u + e).subst γ.toPowerSeries - u ^ p ∈ coeffIdeal Unit (I ^ (j + 2)) := by
    have h2 : e.subst γ.toPowerSeries - PowerSeries.expand p hp.ne_zero e ∈
        coeffIdeal Unit (I ^ (j + 2)) := by
      rw [PowerSeries.expand_apply, pow_succ I (j + 1)]
      exact subst_sub_subst_mem_coeffIdeal hγ0.const (PowerSeries.HasSubst.X_pow hp.ne_zero).const
        (fun _ ↦ hγp) he
    have h3 := Ideal.add_mem _ h2 hed
    rw [PowerSeries.subst_add hγ0]
    convert h3 using 1
    ring
  have h4 : defect F (u ^ p) ∈ coeffIdeal (Fin 2) (I ^ (j + 2)) := by
    rw [defect, PowerSeries.subst_pow (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_pow (PowerSeries.HasSubst.X 1), PowerSeries.subst_pow (hasSubst_law F),
      ← mul_pow]
    exact pow_sub_pow_mem_coeffIdeal hpI hu
  have h5 : defect F (u + e) ∈ coeffIdeal (Fin 2) (I ^ (j + 1)) := by
    rw [← sub_add_cancel (defect F (u + e)) (defect F u)]
    exact Ideal.add_mem _ (defect_sub_mem hv) hu
  have h6 := Ideal.add_mem _ (defect_sub_mem (F := F) h1) h4
  rw [sub_add_cancel, ← defect_subst_hom] at h6
  have hX (i : Fin 2) : constantCoeff
      (γ.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ γ.constantCoeff_eq_zero
  have h7 : (defect F (u + e)).subst
      (fun i ↦ γ.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) -
        expand p hp.ne_zero (defect F (u + e)) ∈ coeffIdeal (Fin 2) (I ^ (j + 2)) := by
    rw [expand, coe_substAlgHom, pow_succ I (j + 1)]
    refine subst_sub_subst_mem_coeffIdeal (hasSubst_of_constantCoeff_zero hX)
      (HasSubst.X_pow hp.ne_zero) (fun i ↦ ?_) h5
    have hi : PowerSeries.HasSubst (X i : MvPowerSeries (Fin 2) R) := PowerSeries.HasSubst.X i
    have h8 : (γ.toPowerSeries - PowerSeries.X ^ p).subst (X i : MvPowerSeries (Fin 2) R) ∈
        coeffIdeal (Fin 2) I := subst_mem_coeffIdeal hi.const hγp
    rwa [PowerSeries.subst_sub hi, PowerSeries.subst_pow hi, PowerSeries.subst_X hi] at h8
  refine mem_coeffIdeal.2 fun d ↦ ?_
  have h9 := mem_coeffIdeal.1 (Ideal.sub_mem _ h6 h7) (p • d)
  rwa [sub_sub_cancel, coeff_expand_smul] at h9

/-- Over a ring complete for `I`, series whose successive differences have their coefficients in
`I ^ j` converge. -/
theorem exists_limit [IsPrecomplete I R] {s : ℕ → MvPowerSeries σ R}
    (h : ∀ j, s (j + 1) - s j ∈ coeffIdeal σ (I ^ j)) :
    ∃ u, ∀ j, u - s j ∈ coeffIdeal σ (I ^ j) := by
  have h1 (d : σ →₀ ℕ) {m n : ℕ} (hmn : m ≤ n) :
      coeff d (s m) ≡ coeff d (s n) [SMOD I ^ m • (⊤ : Submodule R R)] := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      refine ih.trans (SModEq.symm ?_)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
      exact Ideal.pow_le_pow_right hn (mem_coeffIdeal.1 (h n) d)
  choose L hL using fun d ↦ IsPrecomplete.prec ‹IsPrecomplete I R› fun {_ _} ↦ h1 d
  refine ⟨L, fun j ↦ mem_coeffIdeal.2 fun d ↦ ?_⟩
  have := (hL d j).symm
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this

/-- Substitution of a series without constant term keeps the constant coefficient. -/
theorem constantCoeff_powerSeries_subst {a : MvPowerSeries τ R} (ha : constantCoeff a = 0)
    (u : PowerSeries R) : constantCoeff (u.subst a) = u.constantCoeff :=
  constantCoeff_subst_of_forall (PowerSeries.HasSubst.of_constantCoeff_zero ha).const (fun _ ↦ ha) u

/-- A series `u` without defect is `1` plus a homomorphism to the multiplicative group, if its
constant coefficient is `1`. -/
def homOfDefect {u : PowerSeries R} (hu : defect F u = 0) (h1 : u.constantCoeff = 1) :
    F.Hom FormalGroup.𝔾ₘ where
  toPowerSeries := u - 1
  constantCoeff_eq_zero := by rw [map_sub, h1, map_one, sub_self]
  map_add := by
    have hone {a : MvPowerSeries (Fin 2) R} (ha : PowerSeries.HasSubst a) :
        (u - 1).subst a = u.subst a - 1 := by
      rw [PowerSeries.subst_sub ha, ← PowerSeries.coe_substAlgHom ha, map_one]
    have hs : HasSubst fun i ↦ (u - 1).subst (X i : MvPowerSeries (Fin 2) R) :=
      hasSubst_of_constantCoeff_zero fun i ↦ PowerSeries.constantCoeff_subst_eq_zero
        (constantCoeff_X i) _ (by rw [map_sub, h1, map_one, sub_self])
    rw [FormalGroup.𝔾ₘ_toPowerSeries, subst_add hs, subst_add hs, subst_mul hs, subst_X hs,
      subst_X hs, hone (hasSubst_law F), hone (PowerSeries.HasSubst.X 0),
      hone (PowerSeries.HasSubst.X 1)]
    rw [defect] at hu
    linear_combination -hu

/-- Let `R` be complete for an ideal `I` that contains a prime `p`. A commutative formal group law
that is multiplicative modulo `I` has a homomorphism to the multiplicative group, `X` modulo `I`. -/
theorem exists_hom_multiplicative [IsAdicComplete I R] {p : ℕ} (hp : p.Prime) (hpI : (p : R) ∈ I)
    [F.IsComm] (hF : F.toPowerSeries - (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries ∈
      coeffIdeal (Fin 2) I) :
    ∃ α : F.Hom FormalGroup.𝔾ₘ, α.toPowerSeries - PowerSeries.X ∈ coeffIdeal Unit I := by
  have hone {τ : Type} {a : MvPowerSeries τ R} (ha : PowerSeries.HasSubst a) :
      (1 + PowerSeries.X : PowerSeries R).subst a = 1 + a := by
    rw [PowerSeries.subst_add ha, PowerSeries.subst_X ha, ← PowerSeries.coe_substAlgHom ha, map_one]
  have h0 : defect F (1 + PowerSeries.X) ∈ coeffIdeal (Fin 2) I := by
    rw [defect, hone (PowerSeries.HasSubst.X 0), hone (PowerSeries.HasSubst.X 1),
      hone (hasSubst_law F), ← neg_mem_iff]
    convert hF using 1
    rw [FormalGroup.𝔾ₘ_toPowerSeries]
    ring
  have hFp : F.nSeries p - PowerSeries.X ^ p ∈ coeffIdeal Unit I := by
    have h := pow_sub_mem_of_defect F h0 (pointOfHom (FormalGroup.Hom.id F)) hp.one_le
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : PowerSeries R) PowerSeries.X
    rw [hone (pointOfHom (FormalGroup.Hom.id F)).2, hone (p • pointOfHom (FormalGroup.Hom.id F)).2,
      ← nSeries_eq] at h
    have h1 : (1 + PowerSeries.X : PowerSeries R) ^ p - (1 + F.nSeries p) ∈ coeffIdeal Unit I := h
    have h2 : (p : PowerSeries R) * (PowerSeries.X * r) ∈ coeffIdeal Unit I := by
      rw [← Ideal.mul_top I]
      exact natCast_mul_mem_coeffIdeal hpI (mem_coeffIdeal.2 fun _ ↦ Submodule.mem_top)
    convert Ideal.sub_mem _ h2 h1 using 1
    rw [hr]
    ring
  have hstep (j : ℕ) (u : PowerSeries R) (hu : defect F u ∈ coeffIdeal (Fin 2) (I ^ (j + 1))) :=
    exists_defect_step hp hpI hFp hu
  choose! f hf hfu using hstep
  let s : ℕ → PowerSeries R := fun j ↦ Nat.rec (1 + PowerSeries.X) f j
  have hs (j : ℕ) : defect F (s j) ∈ coeffIdeal (Fin 2) (I ^ (j + 1)) := by
    induction j with
    | zero => rwa [_root_.zero_add, pow_one]
    | succ j ih => exact hf j _ ih
  have hle (j : ℕ) : I ^ (j + 1) ≤ I ^ j := Ideal.pow_le_pow_right j.le_succ
  obtain ⟨u, hu⟩ : ∃ u : PowerSeries R, ∀ j, u - s j ∈ coeffIdeal Unit (I ^ j) :=
    exists_limit fun j ↦ coeffIdeal_mono (hle j) (hfu j _ (hs j))
  have hu0 : defect F u = 0 := MvPowerSeries.ext fun d ↦ by
    refine IsHausdorff.haus (I := I) inferInstance _ fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    refine mem_coeffIdeal.1 ?_ d
    rw [← sub_add_cancel (defect F u) (defect F (s n))]
    exact Ideal.add_mem _ (defect_sub_mem (hu n)) (coeffIdeal_mono (hle n) (hs n))
  have hu1 : u - (1 + PowerSeries.X) ∈ coeffIdeal Unit I := by
    have h1 := hu 1
    have h2 := hfu 0 _ (hs 0)
    rw [pow_one] at h1
    rw [_root_.zero_add, pow_one] at h2
    exact sub_add_sub_cancel u (s 1) (s 0) ▸ Ideal.add_mem _ h1 h2
  have hc0 : u.constantCoeff * u.constantCoeff - u.constantCoeff = 0 := by
    have h1 {a : MvPowerSeries (Fin 2) R} (ha : constantCoeff a = 0) :
        constantCoeff (u.subst a) = u.constantCoeff := constantCoeff_powerSeries_subst ha u
    have h2 := congrArg constantCoeff hu0
    rwa [defect, map_sub, map_mul, h1 (constantCoeff_X 0), h1 (constantCoeff_X 1),
      h1 F.zero_constantCoeff, map_zero] at h2
  have hc1 : u.constantCoeff - 1 ∈ I := by
    have h1 := mem_coeffIdeal.1 hu1 0
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_add, map_one] at h1
    have h2 : constantCoeff (PowerSeries.X : PowerSeries R) = 0 := constantCoeff_X ()
    rwa [h2, _root_.add_zero] at h1
  have hc : u.constantCoeff = 1 := by
    have h1 := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I hc1) 1
    rw [mul_one, sub_add_cancel] at h1
    rw [← sub_eq_zero, ← h1.mul_right_eq_zero, mul_sub, mul_one, hc0]
  refine ⟨homOfDefect hu0 hc, ?_⟩
  change u - 1 - PowerSeries.X ∈ _
  rwa [sub_sub]

end ComplementaryLemmas.FormalDeformation
