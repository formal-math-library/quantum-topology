import Canon.Lemmas.DrinfeldCategory.HexagonCounit
import Canon.Lemmas.DrinfeldCategory.HexagonTwist
import Canon.Lemmas.DrinfeldCategory.QuasitriangularTwist
import Canon.Lemmas.DrinfeldCategory.RNormalPinning
import Canon.Lemmas.DrinfeldCategory.RNormalPrimitive
import Canon.Lemmas.DrinfeldCategory.RSymmetrize

/-!
# From a braided pair `(Φ, R)` on `U(g)[[ℏ]]` to an associator of `(g, t)`

Let `Φ` be a series of `U(g)^{⊗ 3}[[ℏ]]` and `R` a series of `U(g)^{⊗ 2}[[ℏ]]`, both with invariant
coefficients and constant term `1`, such that `Φ` is sent to `1` by the counits and satisfies the
pentagon relation, and the pairs `(Φ, R)` and `(Φ, R₂₁⁻¹)` satisfy the hexagon relation.  Let `t`
be a symmetric invariant tensor of `g` that has an associator.  This file twists the pair
`(Φ, R)` by an invertible invariant series into a pair `(Φ', exp(ℏ t / 2))` with `Φ'` an
associator of `(g, t)`, under a condition that pins `R` down.

## Main results

* `LieAlgebra.exists_twistedAssociator_eq_expHalf`: the statement with the pinning condition in
  abstract form.
* `LieAlgebra.exists_twistedAssociator_isAlgAssociator_of_hexagon`: the statement with the
  pinning condition given by a set of vectors of `g ⊗ g` on which `R₂₁ · R` acts like
  `exp(ℏ t)`.
* `UniversalEnvelopingAlgebra.IsQuasitriangularTwist.exists_isAlgAssociator`: the same for the
  pair attached to a quasitriangular twist `(F, 𝓡)` of the coproduct of `U(g)[[ℏ]]`: the twist
  `F` can be corrected by an invariant series `J` so that `𝓡 = (F J)₂₁ · exp(ℏ t / 2) · (F J)⁻¹`
  and the series attached to `F J` is an associator of `(g, t)`.
-/

open scoped TensorProduct

namespace LieAlgebra

universe u v

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- Let `Φ` be an invariant series with constant term `1`, sent to `1` by the counits, that
satisfies the pentagon relation, and let `R` be an invariant series with constant term `1` such
that `(Φ, R)` and `(Φ, R₂₁⁻¹)` satisfy the hexagon relation.  Let `t` be a symmetric invariant
tensor with an associator `Φ₀`, and suppose that, for every invertible invariant series `G`, an
invariant symmetric element that is primitive in the second factor and by which `G₂₁ · R · G⁻¹`
differs from `exp(ℏ t / 2)` in some degree is zero.  Then there is an invertible invariant
series `G`, with constant term `1` and sent to `1` by the counits, such that
`G₂₁ · R · G⁻¹ = exp(ℏ t / 2)` and the twist of `Φ` by `G⁻¹` is an associator of `(g, t)`. -/
theorem exists_twistedAssociator_eq_expHalf {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g} (hP : IsPrimitiveOperator k g P)
    {Φ₀ Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    {R R' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hΦ₀ : IsAlgAssociator k g t Φ₀)
    (hΦinv : ∀ d, PowerSeries.coeff d Φ ∈ invariants k g 3)
    (hΦ0 : PowerSeries.coeff 0 Φ = 1)
    (hΦε : ∀ i : Fin 3, PowerSeries.map (counitAt k g i).toRingHom Φ = 1)
    (hpent : PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g 2).toRingHom Φ *
        PowerSeries.map (comulAt k g 0).toRingHom Φ)
    (hRinv : ∀ d, PowerSeries.coeff d R ∈ invariants k g 2)
    (hR0 : PowerSeries.coeff 0 R = 1)
    (hRR' : PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R * R' = 1)
    (hR'R : R' * PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R = 1)
    (hex : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          Φ *
        PowerSeries.map (comulAt k g 1).toRingHom R * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R)
    (hex' : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          Φ *
        PowerSeries.map (comulAt k g 1).toRingHom R' * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R' *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R')
    (hpin : ∀ G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (∀ d, PowerSeries.coeff d
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) →
      ∀ (n : ℕ) (s : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
        PowerSeries.coeff n
            (PowerSeries.map
                (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
                (G : PowerSeries _) * R * ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) =
          PowerSeries.coeff n (expHalf k g t) + s →
        s ∈ invariants k g 2 →
        pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) s = s →
        pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) s =
          pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) s +
            pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) s →
        s = 0) :
    ∃ G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (∀ d, PowerSeries.coeff d
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) ∧
      PowerSeries.coeff 0 (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
      (∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom (G : PowerSeries _) = 1) ∧
      PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (G : PowerSeries _) * R * ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) =
        expHalf k g t ∧
      IsAlgAssociator k g t (UniversalEnvelopingAlgebra.twistedAssociator k g G⁻¹ Φ) := by
  have hsw2 := map_swap_map_swap k g
  -- the inverse of `R` and the counits of `R`
  have hR1 : R * (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      R') = 1 := by
    have h := congrArg (PowerSeries.map
        (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom) hRR'
    rwa [map_mul, hsw2, map_one] at h
  have hε1 : PowerSeries.map (counitAt k g 1).toRingHom R = 1 :=
    map_counitAt_one_of_hexagon hR1 hΦε hex
  have hε1' : PowerSeries.map (counitAt k g 1).toRingHom R' = 1 :=
    map_counitAt_one_of_hexagon hR'R hΦε hex'
  have hε0 : PowerSeries.map (counitAt k g 0).toRingHom R = 1 := by
    have h := congrArg (PowerSeries.map (counitAt k g 1).toRingHom) hRR'
    rw [map_mul, hε1', mul_one, map_one, map_counitAt_map_swap] at h
    exact h
  have hε : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom R = 1 := by
    intro i
    fin_cases i
    · exact hε0
    · exact hε1
  obtain ⟨G, hG, hG0, hGε, hGsym⟩ := exists_map_swap_twistedAssociator_eq k g hRinv hR0 hε
  refine ⟨G, hG, hG0, hGε, ?_⟩
  -- the flip and the inverse keep the invariance of the coefficients
  have hswinv : ∀ {X : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)},
      (∀ d, PowerSeries.coeff d X ∈ invariants k g 2) → ∀ d, PowerSeries.coeff d
        (PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          X) ∈
          invariants k g 2 := fun hX d => by
    rw [← pull_fin]
    exact coeff_map_pull_mem_invariantsOn k g _ hX d
  have hR'inv : ∀ d, PowerSeries.coeff d R' ∈ invariants k g 2 :=
    coeff_inv_mem_invariantsOn k g (F := ⟨_, R', hRR', hR'R⟩) (hswinv hRinv)
  have hGinv := coeff_inv_mem_invariantsOn k g hG
  -- the twisted pair
  have hΦ₁inv := coeff_twistedAssociator_mem_invariants k g hG hΦinv
  have hΦ₁0 := coeff_zero_twistedAssociator k g G hG0 hΦ0
  have hΦ₁ε := map_counitAt_twistedAssociator k g G hGε hΦε
  have hpent₁ := pentagon_twistedAssociator k g G hG hΦinv hpent
  have hex₁ := hexagon_twistedAssociator_of_invariant G hG hRinv hex
  have hex₁' := hexagon_twistedAssociator_of_invariant G hG hR'inv hex'
  have hR₁inv : ∀ d, PowerSeries.coeff d
      (PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (G : PowerSeries _) * R * ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) ∈
        invariants k g 2 :=
    coeff_mul_mem_invariantsOn k g (coeff_mul_mem_invariantsOn k g (hswinv hG) hRinv) hGinv
  have hR₁0 : PowerSeries.coeff 0
      (PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (G : PowerSeries _) * R * ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) = 1 := by
    have h0' := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one G
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0])
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hR0 ⊢
    rw [map_mul, map_mul, hR0, h0', mul_one, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hG0]
    exact map_one _
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ =
      PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (G : PowerSeries _) * R * ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ =
      PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (G : PowerSeries _) * R' * ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) := ⟨_, rfl⟩
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = UniversalEnvelopingAlgebra.twistedAssociator k g G⁻¹ Φ := ⟨_, rfl⟩
  rw [← hR₁] at hGsym hex₁ hR₁inv hR₁0 ⊢
  rw [← hS₁] at hex₁'
  rw [← hΦ₁] at hΦ₁inv hΦ₁0 hΦ₁ε hpent₁ hex₁ hex₁' ⊢
  -- `R₁` is symmetric, so its inverse is `S₁`
  have hR₁' : R₁ = (G : PowerSeries _) * (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      R) *
      (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) := by
    rw [← hGsym, hR₁, map_mul, map_mul, hsw2]
  have hGG : (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) *
      (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      (G : PowerSeries _)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hGG' : (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      (G : PowerSeries _)) *
      (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      ((G⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hRS : R₁ * S₁ = 1 := by
    rw [hR₁', hS₁]
    simp only [mul_assoc]
    rw [← mul_assoc _ _ (R' * _), hGG, one_mul, ← mul_assoc _ R', hRR', one_mul, Units.mul_inv]
  have hSR : S₁ * R₁ = 1 := by
    rw [hR₁', hS₁]
    simp only [mul_assoc]
    rw [Units.inv_mul_cancel_left, ← mul_assoc R', hR'R, one_mul, hGG']
  have hEsym : (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      (expHalf k g t)) = expHalf k g t :=
    map_pull_swap_expHalf k g ht.1
  -- `R₁ = exp(ℏ t / 2)`, degree by degree
  have key : R₁ = expHalf k g t := by
    refine PowerSeries.eq_of_forall_eqBelow fun n => ?_
    induction n with
    | zero => exact PowerSeries.eqBelow_zero _ _
    | succ n ih =>
      rw [PowerSeries.eqBelow_succ_iff]
      refine ⟨ih, ?_⟩
      have hpr := pull_coeff_sub_expHalf_of_hexagon ht hP hΦ₀ hΦ₁inv hΦ₁0 hΦ₁ε hpent₁ hR₁0 hRS
        hSR hex₁ hex₁' ih
      have hs0 := hpin G hG n (PowerSeries.coeff n (R₁ - expHalf k g t)) ?_ ?_ ?_ hpr
      · exact sub_eq_zero.mp (by rw [← map_sub]; exact hs0)
      · rw [← hR₁, map_sub]
        abel
      · rw [map_sub]
        exact Subalgebra.sub_mem _ (hR₁inv n) (coeff_expHalf_mem_invariants k g ht.2 n)
      · have h := congrArg (PowerSeries.coeff n)
          (show (PowerSeries.map
            (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
            (R₁ - expHalf k g t)) = R₁ - expHalf k g t by
            rw [map_sub, hGsym, hEsym])
        rwa [PowerSeries.coeff_map] at h
  subst key
  obtain ⟨hm1, hm2⟩ := mul_map_swap_eq_one_of_hexagon (coeff_zero_expHalf k g t) hRS hSR hΦ₁0
    hex₁ hex₁'
  exact ⟨rfl, ⟨hΦ₁inv, hΦ₁0, hΦ₁ε, hm1, hm2, hpent₁, hex₁⟩⟩

/-- Let `Φ` be an invariant series with constant term `1`, sent to `1` by the counits, that
satisfies the pentagon relation, and let `R` be an invariant series with constant term `1` such
that `(Φ, R)` and `(Φ, R₂₁⁻¹)` satisfy the hexagon relation.  Let `t` be a symmetric invariant
tensor with an associator `Φ₀`, and `V` a set of symmetric vectors of `g ⊗ g` on each of which
the invariants of `U(g) ⊗ U(g)` act by scalars, `t₁₂` by a scalar `κ`, and `R₂₁ · R` by
`exp(κ ℏ)`.  Suppose that an invariant tensor `s` with `s₁₂` killing all the vectors of `V` is
zero, and that every invariant symmetric element of `U(g) ⊗ U(g)` that is primitive in the
second factor comes from a symmetric invariant tensor.  Then there is an invertible series `J`
with invariant coefficients and constant term `1`, sent to `1` by the counits, such that the
twist of `Φ` by `J` is an associator of `(g, t)` and `J₂₁⁻¹ · R · J = exp(ℏ t / 2)`. -/
theorem exists_twistedAssociator_isAlgAssociator_of_hexagon {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t)
    {P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g} (hP : IsPrimitiveOperator k g P)
    {Φ₀ Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    {R R' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hΦ₀ : IsAlgAssociator k g t Φ₀)
    (hΦinv : ∀ d, PowerSeries.coeff d Φ ∈ invariants k g 3)
    (hΦ0 : PowerSeries.coeff 0 Φ = 1)
    (hΦε : ∀ i : Fin 3, PowerSeries.map (counitAt k g i).toRingHom Φ = 1)
    (hpent : PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g 2).toRingHom Φ *
        PowerSeries.map (comulAt k g 0).toRingHom Φ)
    (hRinv : ∀ d, PowerSeries.coeff d R ∈ invariants k g 2)
    (hR0 : PowerSeries.coeff 0 R = 1)
    (hRR' : PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R * R' = 1)
    (hR'R : R' * PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom R = 1)
    (hex : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          Φ *
        PowerSeries.map (comulAt k g 1).toRingHom R * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R)
    (hex' : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          Φ *
        PowerSeries.map (comulAt k g 1).toRingHom R' * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R' *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R')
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
      ∃ s : g ⊗[k] g, IsSymmInvariantTensor k s ∧ legPair k g 2 0 1 s = ρ) :
    ∃ J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (∀ d, PowerSeries.coeff d
        (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) ∧
      PowerSeries.coeff 0 (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
      (∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom (J : PowerSeries _) = 1) ∧
      IsAlgAssociator k g t (UniversalEnvelopingAlgebra.twistedAssociator k g J Φ) ∧
      PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          ((J⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) * R * (J : PowerSeries _) =
        expHalf k g t := by
  obtain ⟨G, hG, hG0, hGε, hGR, hassoc⟩ := exists_twistedAssociator_eq_expHalf ht hP hΦ₀ hΦinv hΦ0
      hΦε hpent
    hRinv hR0 hRR' hR'R hex hex' fun G hG n s hn hs hsw hpr =>
      eq_zero_of_adjointSq hRinv hR0 hV hzero hprim G hG hn hs hsw hpr
  refine ⟨G⁻¹, coeff_inv_mem_invariantsOn k g hG, ?_, fun i => ?_, hassoc, ?_⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hG0 ⊢
    exact PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one G hG0
  · have h := PowerSeries.map_inv_eq_of_map_eq (counitAt k g i).toRingHom (u := G) (v := 1)
      (by rw [hGε i, Units.val_one])
    rwa [inv_one, Units.val_one] at h
  · rw [inv_inv]
    exact hGR

end LieAlgebra

namespace UniversalEnvelopingAlgebra

universe u v

open LieAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- Let `(F, 𝓡)` be a quasitriangular twist of the cocommutative coproduct of `U(g)[[ℏ]]`, `t` a
symmetric invariant tensor with an associator `Φ₀`, and `V` a set of symmetric vectors of
`g ⊗ g` on each of which the invariants of `U(g) ⊗ U(g)` act by scalars, `t₁₂` by a scalar `κ`,
and `R₂₁ · R` by `exp(κ ℏ)`, for `R = F₂₁⁻¹ · 𝓡 · F`.  Suppose that an invariant tensor `s` with
`s₁₂` killing all the vectors of `V` is zero, and that every invariant symmetric element of
`U(g) ⊗ U(g)` that is primitive in the second factor comes from a symmetric invariant tensor.
Then there is an invertible series `J` with invariant coefficients and constant term `1`, sent
to `1` by the counits, such that the series `twistAssociator (F J)` is an associator of `(g, t)`
and `𝓡 = (F J)₂₁ · exp(ℏ t / 2) · (F J)⁻¹`. -/
theorem IsQuasitriangularTwist.exists_isAlgAssociator {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t)
    {P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g} (hP : IsPrimitiveOperator k g P)
    {Φ₀ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ₀ : IsAlgAssociator k g t Φ₀)
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    {𝓡 : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (h : IsQuasitriangularTwist k g F 𝓡)
    {V : Set (g ⊗[k] g)}
    (hV : ∀ v ∈ V, TensorProduct.comm k g g v = v ∧ (∀ c : k, c • v = 0 → c = 0) ∧
      (∀ x ∈ invariants k g 2, ∃ c : k, adjointSq k g x v = c • v) ∧
      ∃ κ : k, adjointSq k g (legPair k g 2 0 1 t) v = κ • v ∧
        ∀ n, adjointSq k g (PowerSeries.coeff n (PowerSeries.map
            (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
              (twistBraiding k g F 𝓡) * twistBraiding k g F 𝓡)) v =
          (algebraMap ℚ k (1 / (n.factorial : ℚ)) * κ ^ n) • v)
    (hzero : ∀ s : g ⊗[k] g, (∀ x : g, ⁅x, s⁆ = 0) →
      (∀ v ∈ V, adjointSq k g (legPair k g 2 0 1 s) v = 0) → s = 0)
    (hprim : ∀ ρ ∈ invariants k g 2,
      pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) ρ = ρ →
      pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) ρ =
        pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) ρ +
          pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) ρ →
      ∃ s : g ⊗[k] g, IsSymmInvariantTensor k s ∧ legPair k g 2 0 1 s = ρ) :
    ∃ J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (∀ d, PowerSeries.coeff d
        (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) ∧
      PowerSeries.coeff 0 (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
      (∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom (J : PowerSeries _) = 1) ∧
      IsAlgAssociator k g t (twistAssociator k g (F * J)) ∧
      PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          ((F * J : (PowerSeries _)ˣ) : PowerSeries _) * expHalf k g t *
        (((F * J : (PowerSeries _)ˣ)⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) = 𝓡 := by
  -- `𝓡` is invertible
  obtain ⟨Ru, rfl⟩ : ∃ Ru : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (Ru : PowerSeries _) = 𝓡 := by
    have hu : IsUnit 𝓡 := PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h.coeff_zero_rMatrix]
      exact isUnit_one)
    exact ⟨hu.unit, rfl⟩
  have hRR' := map_swap_twistBraiding_mul k g F Ru
  have hR'R := twistBraiding_mul_map_swap k g F Ru
  have hswinv : ∀ d, PowerSeries.coeff d (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (twistBraiding k g F (Ru : PowerSeries _))) ∈ invariants k g 2 := fun d => by
    rw [← pull_fin]
    exact coeff_map_pull_mem_invariantsOn k g _ h.invariant_rMatrix d
  have hR'inv : ∀ d, PowerSeries.coeff d (twistBraiding k g F (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        ((Ru⁻¹ : (PowerSeries _)ˣ) : PowerSeries _))) ∈ invariants k g 2 :=
    coeff_inv_mem_invariantsOn k g (F := ⟨_, _, hRR', hR'R⟩) hswinv
  have hR0 : PowerSeries.coeff 0 (twistBraiding k g F (Ru : PowerSeries _)) = 1 := by
    have hF0 : PowerSeries.constantCoeff
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h.coeff_zero]
    have hF0' := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one F hF0
    have hRu0 := h.coeff_zero_rMatrix
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hRu0 ⊢
    rw [twistBraiding, map_mul, map_mul, hRu0, hF0, mul_one, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0']
    exact map_one _
  obtain ⟨J, hJ, hJ0, hJε, hassoc, hJR⟩ := exists_twistedAssociator_isAlgAssociator_of_hexagon ht hP
      hΦ₀
    h.invariant (coeff_zero_twistAssociator F h.coeff_zero)
    (map_counitAt_twistAssociator F h.counit) (pentagon_twistAssociator F h.invariant)
    h.invariant_rMatrix hR0 hRR' hR'R (hexagon_twistAssociator F h.invariant_rMatrix h.comul_snd)
    (hexagon_twistAssociator F hR'inv (comul_snd_map_swap_inv k g F Ru h.comul_fst))
    hV hzero hprim
  refine ⟨J, hJ, hJ0, hJε, ?_, ?_⟩
  · rw [twistAssociator_mul F J hJ]
    exact hassoc
  · rw [← hJR, ← twistBraiding_mul, twistBraiding]
    simp only [mul_assoc]
    rw [PowerSeries.map_mul_map_inv_mul, Units.mul_inv, mul_one]

end UniversalEnvelopingAlgebra
