import Canon.Lemmas.DrinfeldCategory.AssociatorTwist
import Canon.Lemmas.DrinfeldCategory.AssociatorBelow
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistSeq

/-!
# Any two associators of a Lie algebra with a symmetric invariant tensor are related by a twist

Twisting a series of the third tensor power of `U(g)` by `1 + f ℏ ^ (n + 1)` adds the coboundary
of `f` to its coefficient of `ℏ ^ (n + 1)` and changes nothing below.  Hence the twists
`LieAlgebra.twistSeq`, built degree by degree from an operator solving the coboundary equation,
relate an associator of `(g, t)` to any series satisfying the axioms of an associator below a
degree, below that degree; in the limit, `LieAlgebra.twistBetween` relates any two associators
of `(g, t)`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The twists of a series by two invertible series that agree below degree `n` agree below
degree `n`. -/
theorem eqBelow_twistedAssociator {n : ℕ}
    {F G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (h : PowerSeries.EqBelow n
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
      (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.EqBelow n (twistedAssociator k g F⁻¹ Φ)
      (twistedAssociator k g G⁻¹ Φ) := by
  have hinv := PowerSeries.EqBelow.inv h
  simp only [UniversalEnvelopingAlgebra.twistedAssociator_inv]
  exact ((((h.map _).mul (h.map _)).mul (PowerSeries.EqBelow.refl n Φ)).mul (hinv.map _)).mul
    (hinv.map _)

/-- Twisting a series by `1 + f ℏ ^ (n + 1)` changes nothing below degree `n + 1`. -/
theorem eqBelow_twistedAssociator_oneAddMonomial (n : ℕ)
    (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.EqBelow (n + 1)
      (twistedAssociator k g (PowerSeries.oneAddMonomial n f)⁻¹ Ψ) Ψ := by
  have h := eqBelow_twistedAssociator k g (F := PowerSeries.oneAddMonomial n f) (G := 1)
    (by rw [Units.val_one]; exact PowerSeries.eqBelow_oneAddMonomial n f) Ψ
  rwa [inv_one, twistedAssociator_one] at h

/-- Twisting a series with constant term `1` by `1 + f ℏ ^ (n + 1)` adds the coboundary of `f`
to the coefficient of `ℏ ^ (n + 1)`. -/
theorem coeff_succ_twistedAssociator_oneAddMonomial (n : ℕ)
    (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    {Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΨ : PowerSeries.coeff 0 Ψ = 1) :
    PowerSeries.coeff (n + 1)
        (twistedAssociator k g (PowerSeries.oneAddMonomial n f)⁻¹ Ψ) =
      PowerSeries.coeff (n + 1) Ψ + coboundary k g f := by
  -- the four factors around `Ψ`: each is `1` below degree `n + 1`
  have hU := PowerSeries.eqBelow_oneAddMonomial n f
  have hV := PowerSeries.eqBelow_inv_oneAddMonomial n f
  have h1 : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)
      {u : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)},
      PowerSeries.EqBelow (n + 1) u 1 →
        PowerSeries.EqBelow (n + 1) (PowerSeries.map φ.toRingHom u) 1 := by
    intro m φ u hu
    have h := hu.map φ.toRingHom
    rwa [map_one] at h
  have hc : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)
      (u : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
      PowerSeries.coeff (n + 1) (PowerSeries.map φ.toRingHom u - 1) =
        φ (PowerSeries.coeff (n + 1) u) := by
    intro m φ u
    rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n),
      sub_zero]
    rfl
  have hz : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)
      {u : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)},
      PowerSeries.coeff 0 u = 1 → PowerSeries.coeff 0 (PowerSeries.map φ.toRingHom u) = 1 := by
    intro m φ u hu
    rw [PowerSeries.coeff_map, hu, map_one]
  have hU0 := PowerSeries.coeff_zero_oneAddMonomial n f
  have hV0 : PowerSeries.coeff 0
      (((PowerSeries.oneAddMonomial n f)⁻¹ :
        (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hU0 ⊢
    exact PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one _ hU0
  have h11 : PowerSeries.coeff 0
      (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1 :=
    PowerSeries.coeff_zero_one
  have hrefl := PowerSeries.EqBelow.refl (n + 1) Ψ
  -- the partial products
  have e2 := PowerSeries.coeff_mul_sub_mul (h1 (legs k g (Fin.succEmb 2)) hU)
    (h1 (comulAt k g 1) hU) h11 (hz (comulAt k g 1) hU0)
  have p2 := (h1 (legs k g (Fin.succEmb 2)) hU).mul (h1 (comulAt k g 1) hU)
  rw [mul_one] at e2 p2
  have e3 := PowerSeries.coeff_mul_sub_mul p2 hrefl h11 hΨ
  have p3 := p2.mul hrefl
  rw [one_mul] at e3 p3
  have e4 := PowerSeries.coeff_mul_sub_mul p3 (h1 (comulAt k g 0) hV) hΨ (hz (comulAt k g 0) hV0)
  have p4 := p3.mul (h1 (comulAt k g 0) hV)
  rw [mul_one] at e4 p4
  have e5 := PowerSeries.coeff_mul_sub_mul p4 (h1 (legs k g Fin.castSuccEmb) hV) hΨ
    (hz (legs k g Fin.castSuccEmb) hV0)
  rw [mul_one] at e5
  rw [e4, e3, e2, sub_self, map_zero, add_zero, hc, hc, hc, hc,
    PowerSeries.coeff_succ_oneAddMonomial, PowerSeries.coeff_succ_inv_oneAddMonomial, map_neg,
    map_neg, map_sub] at e5
  simp only [UniversalEnvelopingAlgebra.twistedAssociator_inv]
  rw [eq_add_of_sub_eq' e5, coboundary, legs_succEmb_two, comulAt_one_two, comulAt_zero_two,
    legs_castSuccEmb_two]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply]
  abel

end UniversalEnvelopingAlgebra

namespace LieAlgebra

universe u v

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The twist of index `n` relates an associator `Φ` of `(g, t)` and a series `Φ'` that satisfies
the axioms below degree `n + 1`, below that degree; it has invariant coefficients and constant
term `1`, it is symmetric, and the counit applied in either factor sends it to `1`. -/
theorem twistSeq_spec {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g} (hP : IsPrimitiveOperator k g P)
    {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : IsAlgAssociator k g t Φ) (n : ℕ) (hΦ' : IsAlgAssociatorBelow k g (n + 1) t Φ') :
    (∀ d, PowerSeries.coeff d
      (twistSeq k g P Φ Φ' n :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
        invariants k g 2) ∧
    PowerSeries.coeff 0
      (twistSeq k g P Φ Φ' n :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
    PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      (twistSeq k g P Φ Φ' n :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        twistSeq k g P Φ Φ' n ∧
    (∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (twistSeq k g P Φ Φ' n :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) ∧
    PowerSeries.EqBelow (n + 1) Φ'
      (UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq k g P Φ Φ' n)⁻¹ Φ) := by
  induction n with
  | zero =>
    have h1 : twistSeq k g P Φ Φ' 0 = 1 := rfl
    rw [h1, Units.val_one, inv_one, twistedAssociator_one]
    refine ⟨fun d => ?_, PowerSeries.coeff_zero_one, map_one _, fun i => map_one _, ?_⟩
    · rw [PowerSeries.coeff_one]
      split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · intro d hd
      obtain rfl : d = 0 := by omega
      rw [hΦ'.coeff_zero, hΦ.coeff_zero]
  | succ n ih =>
    obtain ⟨hinv, h0, hsym, hcounit, hrel⟩ := ih (hΦ'.mono (Nat.le_succ _))
    have hΨ : IsAlgAssociator k g t
        (UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq k g P Φ Φ' n)⁻¹ Φ) :=
      hΦ.twistedAssociator k g ht _ hinv h0 hsym hcounit
    obtain ⟨hcoc, hψinv⟩ :=
      IsAlgAssociatorBelow.linearised (hΨ.isAlgAssociatorBelow (n + 1 + 1)) hΦ' hrel
    have hstep : twistSeq k g P Φ Φ' (n + 1) =
        PowerSeries.oneAddMonomial n (P (PowerSeries.coeff (n + 1)
          (Φ' - UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq k g P Φ Φ' n)⁻¹ Φ))) *
        twistSeq k g P Φ Φ' n := rfl
    have hf := hP.invariant _ hψinv
    have hfsym := hP.symm _ hcoc
    have hfcounit := hP.counit _ hcoc
    have hfcob := hP.coboundary _ hcoc
    generalize P (PowerSeries.coeff (n + 1)
      (Φ' - UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq k g P Φ Φ' n)⁻¹ Φ)) = f
      at hstep hf hfsym hfcounit hfcob
    rw [hstep, Units.val_mul]
    have hUinv : ∀ d, PowerSeries.coeff d
        ((PowerSeries.oneAddMonomial n f :
          (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
        invariants k g 2 := by
      intro d
      rw [PowerSeries.val_oneAddMonomial, map_add, PowerSeries.coeff_one,
        PowerSeries.coeff_monomial]
      refine Subalgebra.add_mem _ ?_ ?_
      · split_ifs
        · exact Subalgebra.one_mem _
        · exact Subalgebra.zero_mem _
      · split_ifs
        · exact hf
        · exact Subalgebra.zero_mem _
    refine ⟨coeff_mul_mem_invariantsOn k g hUinv hinv, ?_, ?_, fun i => ?_, ?_⟩
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 ⊢
      rw [map_mul, h0, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_oneAddMonomial]
    · have e :
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom f = f :=
        hfsym
      rw [map_mul, hsym, PowerSeries.map_oneAddMonomial, e]
    · have e : (counitAt k g i).toRingHom f = 0 := hfcounit i
      rw [map_mul, hcounit i, mul_one, PowerSeries.map_oneAddMonomial, e,
        PowerSeries.val_oneAddMonomial, map_zero, add_zero]
    · rw [twistedAssociator_mul k g _ _ hinv Φ]
      intro d hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd' | rfl
      · rw [hrel d hd', eqBelow_twistedAssociator_oneAddMonomial k g n f _ d hd']
      · rw [coeff_succ_twistedAssociator_oneAddMonomial k g n f hΨ.coeff_zero, hfcob, map_sub]
        abel

/-- Any two associators `Φ`, `Φ'` of `(g, t)` are related by the twist `twistBetween P Φ Φ'`,
for an operator `P` solving the coboundary equation; this twist has invariant coefficients and
constant term `1`, it is symmetric, and the counit applied in either factor sends it to `1`. -/
theorem twistBetween_spec {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g} (hP : IsPrimitiveOperator k g P)
    {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : IsAlgAssociator k g t Φ) (hΦ' : IsAlgAssociator k g t Φ') :
    (∀ d, PowerSeries.coeff d
      (twistBetween k g P Φ Φ' :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
        invariants k g 2) ∧
    PowerSeries.coeff 0
      (twistBetween k g P Φ Φ' :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
    PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      (twistBetween k g P Φ Φ' :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        twistBetween k g P Φ Φ' ∧
    (∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (twistBetween k g P Φ Φ' :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) ∧
    Φ' = UniversalEnvelopingAlgebra.twistedAssociator k g (twistBetween k g P Φ Φ')⁻¹ Φ := by
  have hspec := fun n => twistSeq_spec ht hP hΦ n (hΦ'.isAlgAssociatorBelow (n + 1))
  have hcoeff : ∀ d, PowerSeries.coeff d
      (twistBetween k g P Φ Φ' :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.coeff d
        (twistSeq k g P Φ Φ' d :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
    intro d
    have hval : ((twistBetween k g P Φ Φ' :
        (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        PowerSeries.mk fun d => PowerSeries.coeff d
          (twistSeq k g P Φ Φ' d :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :=
      IsUnit.unit_spec _
    rw [hval, PowerSeries.coeff_mk]
  refine ⟨fun d => ?_, ?_, ?_, fun i => ?_, ?_⟩
  · rw [hcoeff]
    exact (hspec d).1 d
  · rw [hcoeff]
    exact (hspec 0).2.1
  · ext d
    rw [PowerSeries.coeff_map, hcoeff, ← PowerSeries.coeff_map, (hspec d).2.2.1]
  · ext d
    rw [PowerSeries.coeff_map, hcoeff, ← PowerSeries.coeff_map, (hspec d).2.2.2.1 i]
  · refine PowerSeries.eq_of_forall_eqBelow fun n => ?_
    exact (((hspec n).2.2.2.2).trans
      (eqBelow_twistedAssociator k g (twistBetween_eqBelow P Φ Φ' n) Φ).symm).mono (Nat.le_succ n)

end LieAlgebra
