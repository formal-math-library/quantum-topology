import Canon.Lemmas.Lie.AdjointSquare
import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.Lie.Cabling.Series
import Canon.Lie.InvariantTensor
import Canon.Lemmas.PowerSeries.Sqrt
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Pinning an invariant R-matrix by its action on vectors of `g ⊗ g`

Let `R` be a series of `U(g)^{⊗ 2}[[ℏ]]` with invariant coefficients and constant term `1`, and
`t` a symmetric invariant tensor of `g`.  Suppose that on each vector `v` of a set `V` of
symmetric vectors of `g ⊗ g` the invariants of `U(g) ⊗ U(g)` act by scalars, `t₁₂` by a scalar
`κ`, and `R₂₁ · R` by `exp(κ ℏ)`.  Then every conjugate `G₂₁ · R · G⁻¹` by an invertible invariant
series acts on `v` by `exp(κ ℏ / 2)`, like `exp(ℏ t / 2)`; so the first difference between the
two series kills `v`.

## Main definitions and results

* `PowerSeries.ActsBy`: a series over an algebra acts on a vector of a representation by a
  series of scalars.
* `LieAlgebra.eq_zero_of_adjointSq`: a difference between coefficients of `G₂₁ · R · G⁻¹` and
  of `exp(ℏ t / 2)` is zero, if it comes from an invariant tensor and an invariant tensor that
  kills the vectors of `V` is zero.
-/

open scoped TensorProduct

namespace PowerSeries

section ActsBy

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {M : Type*} [AddCommGroup M]
  [Module k M] (ρ : A →ₐ[k] Module.End k M) (v : M)

/-- The series `X` over the algebra `A` acts on the vector `v` of the representation `ρ` of `A`
by the series of scalars `c`: every coefficient of `X` sends `v` to its multiple by the
corresponding coefficient of `c`. -/
def ActsBy (X : PowerSeries A) (c : PowerSeries k) : Prop :=
  ∀ n, ρ (coeff n X) v = coeff n c • v

/-- The series `1` acts by `1`. -/
theorem ActsBy.one : ActsBy ρ v 1 1 := by
  intro n
  rw [coeff_one, coeff_one]
  split_ifs
  · rw [map_one, Module.End.one_apply, one_smul]
  · rw [map_zero, LinearMap.zero_apply, zero_smul]

variable {ρ v}

/-- A product of series acts by the product of the series of scalars. -/
theorem ActsBy.mul {X Y : PowerSeries A} {c d : PowerSeries k} (hX : ActsBy ρ v X c)
    (hY : ActsBy ρ v Y d) : ActsBy ρ v (X * Y) (c * d) := by
  intro n
  rw [coeff_mul, coeff_mul, map_sum, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, Module.End.mul_apply, hY p.2, map_smul, hX p.1, smul_smul, mul_comm]

/-- On a vector without torsion, the series of scalars by which a series acts is unique. -/
theorem ActsBy.eq (hv : ∀ c : k, c • v = 0 → c = 0) {X : PowerSeries A} {c d : PowerSeries k}
    (h : ActsBy ρ v X c) (h' : ActsBy ρ v X d) : c = d := by
  ext n
  have e := (h n).symm.trans (h' n)
  exact sub_eq_zero.mp (hv _ (by rw [sub_smul, e, sub_self]))

/-- On a vector without torsion, a series with constant term `1` acts by a series of scalars
with constant term `1`. -/
theorem ActsBy.constantCoeff_eq_one (hv : ∀ c : k, c • v = 0 → c = 0) {X : PowerSeries A}
    {c : PowerSeries k} (h : ActsBy ρ v X c) (h0 : coeff 0 X = 1) : constantCoeff c = 1 := by
  have e := h 0
  rw [h0, map_one, Module.End.one_apply, coeff_zero_eq_constantCoeff_apply] at e
  exact sub_eq_zero.mp (hv _ (by rw [sub_smul, one_smul, ← e, sub_self]))

end ActsBy

end PowerSeries

namespace LieAlgebra

universe u v

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- Let `R` be an invariant series of the tensor square of `U(g)` with constant term `1`, `t` a
tensor of `g` and `V` a set of symmetric vectors of `g ⊗ g` on each of which the invariants of
`U(g) ⊗ U(g)` act by scalars, `t₁₂` by a scalar `κ`, and `R₂₁ · R` by `exp(κ ℏ)`.  Suppose that an
invariant tensor `s` with `s₁₂` killing all the vectors of `V` is zero, and that every invariant
symmetric element of `U(g) ⊗ U(g)` that is primitive in the second factor comes from a symmetric
invariant tensor.  Then, for every invertible invariant series `G`, an invariant symmetric
element that is primitive in the second factor and by which `G₂₁ · R · G⁻¹` differs from
`exp(ℏ t / 2)` in some degree is zero. -/
theorem eq_zero_of_adjointSq {t : g ⊗[k] g}
    {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hRinv : ∀ d, PowerSeries.coeff d R ∈ invariants k g 2)
    (hR0 : PowerSeries.coeff 0 R = 1)
    {V : Set (g ⊗[k] g)}
    (hV : ∀ v ∈ V, TensorProduct.comm k g g v = v ∧ (∀ c : k, c • v = 0 → c = 0) ∧
      (∀ x ∈ invariants k g 2, ∃ c : k, adjointSq k g x v = c • v) ∧
      ∃ κ : k, adjointSq k g (legPair k g 2 0 1 t) v = κ • v ∧
        ∀ n, adjointSq k g (PowerSeries.coeff n (PowerSeries.map
            (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R * R)) v =
          (algebraMap ℚ k (1 / (n.factorial : ℚ)) * κ ^ n) • v)
    (hzero : ∀ s : g ⊗[k] g, (∀ x : g, ⁅x, s⁆ = 0) →
      (∀ v ∈ V, adjointSq k g (legPair k g 2 0 1 s) v = 0) → s = 0)
    (hprim : ∀ ρ ∈ invariants k g 2,
      pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) ρ = ρ →
      pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) ρ =
        pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) ρ +
          pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) ρ →
      ∃ s : g ⊗[k] g, IsSymmInvariantTensor k s ∧ legPair k g 2 0 1 s = ρ)
    (G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hG : ∀ d, PowerSeries.coeff d
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    {n : ℕ} {s : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g}
    (hn : PowerSeries.coeff n
        (PowerSeries.map
            (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
            (G : PowerSeries _) * R * ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) =
      PowerSeries.coeff n (expHalf k g t) + s)
    (hs : s ∈ invariants k g 2)
    (hsw : pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) s = s)
    (hpr : pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) s =
      pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) s +
        pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) s) :
    s = 0 := by
  obtain ⟨σ, hσ, rfl⟩ := hprim s hs hsw hpr
  have hσ0 : σ = 0 := by
    refine hzero σ hσ.2 fun v hv => ?_
    obtain ⟨hvs, hvtf, hvsc, κ, hκ, hκR⟩ := hV v hv
    have hvs' : (TensorProduct.comm k g g).symm v = v := by
      rw [LinearEquiv.symm_apply_eq, hvs]
    -- series with invariant coefficients act on `v` by series of scalars
    have ex : ∀ X : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
        (∀ n, PowerSeries.coeff n X ∈ invariants k g 2) →
        ∃ c : PowerSeries k, PowerSeries.ActsBy (adjointSq k g) v X c := fun X hX =>
      ⟨PowerSeries.mk fun n => (hvsc _ (hX n)).choose, fun n => by
        rw [PowerSeries.coeff_mk]
        exact (hvsc _ (hX n)).choose_spec⟩
    -- the flip does not change the scalars, because `v` is symmetric
    have hswap : ∀ (X : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
        (c : PowerSeries k), PowerSeries.ActsBy (adjointSq k g) v X c →
        PowerSeries.ActsBy (adjointSq k g) v (PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom X) c :=
      fun X c hX n => by
      rw [PowerSeries.coeff_map]
      change adjointSq k g (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))
        (PowerSeries.coeff n X)) v = _
      rw [adjointSq_tensorPowerMap_swap, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, hvs', hX n, map_smul, hvs]
    obtain ⟨cG, hcG⟩ := ex G hG
    obtain ⟨cG', hcG'⟩ := ex _ (coeff_inv_mem_invariantsOn k g hG)
    obtain ⟨cR, hcR⟩ := ex R hRinv
    have h1 : cG * cG' = 1 := by
      have h := hcG.mul hcG'
      rw [Units.mul_inv] at h
      exact PowerSeries.ActsBy.eq hvtf h (PowerSeries.ActsBy.one _ _)
    have hcR0 : PowerSeries.constantCoeff cR = 1 := hcR.constantCoeff_eq_one hvtf hR0
    -- `R₂₁ · R` acts by `exp(κ ℏ)`, so `R` acts by `exp(κ ℏ / 2)`
    have hR2 : cR * cR = PowerSeries.rescale κ (PowerSeries.exp k) :=
      PowerSeries.ActsBy.eq hvtf ((hswap R cR hcR).mul hcR) fun n => by
        rw [hκR n, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_comm]
    have : Invertible (2 : k) := ⟨algebraMap ℚ k (1 / 2),
      by rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]; norm_num,
      by rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]; norm_num⟩
    have hhalf : algebraMap ℚ k (1 / 2) * κ + algebraMap ℚ k (1 / 2) * κ = κ := by
      rw [← add_mul, ← map_add]
      norm_num
    have hcR_eq : cR = PowerSeries.rescale (algebraMap ℚ k (1 / 2) * κ) (PowerSeries.exp k) := by
      rw [PowerSeries.eq_sqrtSeries hR2 hcR0]
      refine (PowerSeries.eq_sqrtSeries ?_ ?_).symm
      · rw [PowerSeries.exp_mul_exp_eq_exp_add, hhalf]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
          PowerSeries.coeff_exp]
        simp
    -- `exp(ℏ t / 2)` acts by `exp(κ ℏ / 2)` as well
    have hpow : ∀ m : ℕ, adjointSq k g (legPair k g 2 0 1 t ^ m) v = κ ^ m • v := by
      intro m
      induction m with
      | zero => rw [pow_zero, pow_zero, map_one, Module.End.one_apply, one_smul]
      | succ m ih =>
        rw [pow_succ, map_mul, Module.End.mul_apply, hκ, map_smul, ih, smul_smul, pow_succ,
          mul_comm]
    have hE : PowerSeries.ActsBy (adjointSq k g) v (expHalf k g t)
        (PowerSeries.rescale (algebraMap ℚ k (1 / 2) * κ) (PowerSeries.exp k)) := fun m => by
      rw [coeff_expHalf, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_smul,
        LinearMap.smul_apply, hpow, smul_smul, mul_pow, ← map_pow, mul_right_comm, ← map_mul]
      congr 3
      rw [one_div, one_div, inv_pow, ← mul_inv]
    have htilde := ((hswap _ cG hcG).mul hcR).mul hcG'
    have hscal : cG * cR * cG' = cR := by rw [mul_right_comm, h1, one_mul]
    have e1 := htilde n
    rw [hn, map_add, LinearMap.add_apply, hE n, hscal, hcR_eq] at e1
    exact add_left_cancel (e1.trans (add_zero _).symm)
  rw [hσ0, map_zero]

end LieAlgebra
