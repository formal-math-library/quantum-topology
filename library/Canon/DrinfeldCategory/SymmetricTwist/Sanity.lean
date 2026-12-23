/-
Tests for symmetric invariant twists and the twist of a series by such an element.
-/
import Canon.DrinfeldCategory.SymmetricTwist
import Canon.Lie.LegPair.Sanity
import Canon.Lemmas.DrinfeldCategory.AssociatorTwist
import Canon.Lemmas.DrinfeldCategory.TwistFirstOrder
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `LieAlgebra.IsSymmInvariantTwist`, `associatorTwist` and `IsSymmTwistOf`

* Symmetric invariant twists: the series `1`; the series `exp(ℏ t / 2)` of a symmetric invariant
  tensor `t`; they are invertible and form a group under multiplication; invariance is the
  invariance of all coefficients under the diagonal adjoint action; counitality says that every
  coefficient of positive degree vanishes under the counit in either factor.  Not such twists: the
  series `0`; a series that is invariant but not symmetric; a symmetric series of `𝔤𝔩₂` that
  is not invariant; the series `1 + ℏ Δ(x)`, which is not counital.
* The twist: twisting by `1` changes nothing; for an invertible series it is the twisted
  associator of the quasi-bialgebra `U(g)[[ℏ]]` for the inverse series; it is `0` for a series
  that is not invertible; its constant term and its first-order term; a symmetric invariant
  twist of the trivial series that is not trivial; twisting by a product, and by the inverse;
  twisting keeps invariance, the pentagon relation and the hexagon relation.
* Differing by a twist: an equivalence relation, which keeps the constant term; the trivial
  series and a non-trivial series that differ by a twist; a twist of the trivial series by a
  non-symmetric series that is not a twist of it by any symmetric invariant twist.
-/

namespace LieAlgebra

namespace SymmetricTwistSanity

open scoped TensorProduct

open UniversalEnvelopingAlgebra

section Twist

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The exchange of the two tensor factors in leg notation is the homomorphism attached
to the exchange of the two indices. -/
lemma legs_swap_eq :
    legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) :=
  legs_eq_pull k g _ _ (by decide)

/-- A series commutes with the coproducts of the elements of `g` exactly when its
coefficients are invariant. -/
lemma forall_commute_comul_iff
    (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    (∀ x : g, Commute J (PowerSeries.C (comul k g (ι k x)))) ↔
      ∀ n, PowerSeries.coeff n J ∈ invariants k g 2 := by
  simp only [mem_invariants_iff, diag_two]
  exact ⟨fun h n x => (PowerSeries.commute_C_iff_forall_coeff.mp (h x).symm n).eq,
    fun h x => (PowerSeries.commute_C_iff_forall_coeff.mpr fun n => h n x).symm⟩

/-- Example. The series `1` is a symmetric invariant twist. -/
theorem isSymmInvariantTwist_one : IsSymmInvariantTwist k g 1 :=
  ⟨PowerSeries.coeff_zero_one, map_one _, fun _ => Commute.one_left _, fun _ => map_one _⟩

/-- Non-example. The series `0` is not a symmetric invariant twist: its constant term is `0`. -/
theorem not_isSymmInvariantTwist_zero [Nontrivial k] : ¬ IsSymmInvariantTwist k g 0 := by
  intro h
  have h0 := h.1
  rw [map_zero] at h0
  have h1 := congrArg (tensorChar 2 (fun _ => (0 : g →ₗ[k] k)) (fun _ _ _ => rfl)) h0
  rw [map_zero, map_one] at h1
  exact zero_ne_one h1

/-- Property. A series is a symmetric invariant twist exactly when its constant term is `1`, the
exchange of the two tensor factors fixes it, all its coefficients are invariant under the
diagonal adjoint action of `g` on the tensor square of `U(g)`, and those of positive degree
vanish when the counit is applied in either factor. -/
theorem isSymmInvariantTwist_iff_mem_invariants
    (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    IsSymmInvariantTwist k g J ↔
      PowerSeries.coeff 0 J = 1 ∧
      PowerSeries.map
        (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom J = J ∧
      (∀ n, PowerSeries.coeff n J ∈ invariants k g 2) ∧
      ∀ (i : Fin 2) (n : ℕ), 0 < n → counitAt k g i (PowerSeries.coeff n J) = 0 := by
  constructor
  · rintro ⟨h0, hs, hc, he⟩
    refine ⟨h0, by rwa [← legs_swap_eq], (forall_commute_comul_iff k g J).1 hc, fun i n hn => ?_⟩
    have := congrArg (PowerSeries.coeff n) (he i)
    rwa [PowerSeries.coeff_map, PowerSeries.coeff_one, if_neg hn.ne'] at this
  · rintro ⟨h0, hs, hc, he⟩
    refine ⟨h0, by rwa [legs_swap_eq], (forall_commute_comul_iff k g J).2 hc, fun i => ?_⟩
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [if_pos rfl, h0, map_one]
    · rw [if_neg hn.ne']
      exact he i n hn

/-- Property. A symmetric invariant twist is invertible. -/
theorem isUnit_of_isSymmInvariantTwist
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (h : IsSymmInvariantTwist k g J) : IsUnit J := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    h.1]
  exact isUnit_one

/-- Property. The product of two symmetric invariant twists is a symmetric invariant twist. -/
theorem isSymmInvariantTwist_mul
    {J J' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (h : IsSymmInvariantTwist k g J) (h' : IsSymmInvariantTwist k g J') :
    IsSymmInvariantTwist k g (J * J') := by
  refine ⟨?_, ?_, fun x => (h.2.2.1 x).mul_left (h'.2.2.1 x),
    fun i => by rw [map_mul, h.2.2.2 i, h'.2.2.2 i, one_mul]⟩
  · have h0 := h.1
    have h0' := h'.1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 h0' ⊢
    rw [map_mul, h0, h0', mul_one]
  · rw [map_mul, h.2.1, h'.2.1]

/-- Property. The inverse of a symmetric invariant twist is a symmetric invariant twist. -/
theorem isSymmInvariantTwist_inverse
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (h : IsSymmInvariantTwist k g J) : IsSymmInvariantTwist k g (Ring.inverse J) := by
  obtain ⟨u, rfl⟩ := isUnit_of_isSymmInvariantTwist k g h
  rw [Ring.inverse_unit]
  refine ⟨?_, ?_, fun x => (h.2.2.1 x).units_inv_left, fun i => ?_⟩
  · have h0 := h.1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 ⊢
    exact PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one u h0
  · have hu : Units.map (PowerSeries.map
        (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →*
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) u = u :=
      Units.ext h.2.1
    have := congrArg (fun v : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ =>
      ((v⁻¹ : (PowerSeries _)ˣ) : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      hu
    simpa [← map_inv] using this
  · have h1 := congrArg (PowerSeries.map (counitAt k g i).toRingHom) u.mul_inv
    rwa [map_mul, h.2.2.2 i, one_mul, map_one] at h1

/-- Value. Twisting by the series `1` changes nothing. -/
theorem associatorTwist_one
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    associatorTwist k g 1 Φ = Φ := by
  simp [associatorTwist]

/-- Link. For an invertible series `u` the twist by `u` is the twisted associator
`UniversalEnvelopingAlgebra.twistedAssociator` of the quasi-bialgebra `U(g)[[ℏ]]` for the
inverse series `u⁻¹`: the two conventions for the twist differ by inverting the twisting
series. -/
theorem associatorTwist_unit
    (u : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    associatorTwist k g (u : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) Φ =
      twistedAssociator k g u⁻¹ Φ := by
  rw [twistedAssociator_inv_eq, associatorTwist]
  congr 1
  · congr 1
    exact Ring.inverse_unit (Units.map (PowerSeries.map (comulAt k g (0 : Fin 2)).toRingHom :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →*
        PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) u)
  · exact Ring.inverse_unit (Units.map (PowerSeries.map
      (legs k g (Fin.castSuccEmb : Fin 2 ↪ Fin 3)).toRingHom :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →*
        PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) u)

/-- Value outside the source's domain. For a series `J` that is not invertible the twist by `J`
is the series `0`. -/
theorem associatorTwist_of_not_isUnit
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)} (hJ : ¬ IsUnit J)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    associatorTwist k g J Φ = 0 := by
  have hret : (counitAt k g (2 : Fin 3)).comp (legs k g (Fin.castSuccEmb : Fin 2 ↪ Fin 3)) =
      AlgHom.id k _ := by
    refine tensorPower_algHom_ext fun i x => ?_
    have hi : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) i = Fin.succAbove 2 i := by fin_cases i <;> rfl
    rw [AlgHom.comp_apply, legs_apply_legι, AlgHom.id_apply, hi]
    exact counitAt_legι_succAbove k g 2 i x
  have h : ¬ IsUnit (PowerSeries.map (legs k g (Fin.castSuccEmb : Fin 2 ↪ Fin 3)).toRingHom J) := by
    intro hu
    refine hJ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff] at hu ⊢
    have h1 := hu.map (counitAt k g (2 : Fin 3))
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    have h2 := AlgHom.congr_fun hret (PowerSeries.constantCoeff J)
    rw [AlgHom.comp_apply, AlgHom.id_apply] at h2
    rw [← h2]
    exact h1
  rw [associatorTwist, Ring.inverse_non_unit _ h, mul_zero]

/-- Value. The twist of a series by a symmetric invariant twist has the constant term of the
series. -/
theorem coeff_zero_associatorTwist
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hJ : IsSymmInvariantTwist k g J)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.coeff 0 (associatorTwist k g J Φ) = PowerSeries.coeff 0 Φ := by
  obtain ⟨u, rfl⟩ := isUnit_of_isSymmInvariantTwist k g hJ
  have h0 := hJ.1
  have h0' : PowerSeries.coeff 0
      ((u⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 ⊢
    exact PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one u h0
  have hmap : ∀ (φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
      (x : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
      PowerSeries.coeff 0 x = 1 → PowerSeries.constantCoeff (PowerSeries.map φ x) = 1 :=
    fun φ x hx => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hx, map_one]
  rw [associatorTwist_unit, twistedAssociator_inv, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_mul, map_mul,
    hmap _ _ h0, hmap _ _ h0, hmap _ _ h0', hmap _ _ h0', one_mul, one_mul, mul_one, mul_one]

/-- Value. The first-order term of the twist: for series `J = 1 + ℏ j + ⋯` and
`Φ = 1 + ℏ φ + ⋯` the twist of `Φ` by `J` is
`1 + ℏ (φ + j₂₃ + (id ⊗ Δ)(j) - (Δ ⊗ id)(j) - j₁₂) + ⋯`. -/
theorem coeff_one_associatorTwist
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hJ : PowerSeries.coeff 0 J = 1)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : PowerSeries.coeff 0 Φ = 1) :
    PowerSeries.coeff 1 (associatorTwist k g J Φ) =
      PowerSeries.coeff 1 Φ + legs k g (Fin.succEmb 2) (PowerSeries.coeff 1 J) +
        comulAt k g 1 (PowerSeries.coeff 1 J) - comulAt k g 0 (PowerSeries.coeff 1 J) -
        legs k g Fin.castSuccEmb (PowerSeries.coeff 1 J) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hJ hΦ
  rw [associatorTwist, PowerSeries.coeff_one_mul_mul_mul_inverse_mul_inverse
    (PowerSeries.constantCoeff_map_eq_one _ hJ) (PowerSeries.constantCoeff_map_eq_one _ hJ) hΦ
    (PowerSeries.constantCoeff_map_eq_one _ hJ) (PowerSeries.constantCoeff_map_eq_one _ hJ)]
  simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  abel

/-- Property. Twisting by a product of symmetric invariant twists is twisting twice. -/
theorem associatorTwist_mul
    {J J' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hJ : IsSymmInvariantTwist k g J) (hJ' : IsSymmInvariantTwist k g J')
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    associatorTwist k g (J' * J) Φ = associatorTwist k g J' (associatorTwist k g J Φ) := by
  have hinv := ((isSymmInvariantTwist_iff_mem_invariants k g J).1 hJ).2.2.1
  obtain ⟨u, rfl⟩ := isUnit_of_isSymmInvariantTwist k g hJ
  obtain ⟨u', rfl⟩ := isUnit_of_isSymmInvariantTwist k g hJ'
  rw [← Units.val_mul, associatorTwist_unit, associatorTwist_unit, associatorTwist_unit]
  exact twistedAssociator_mul k g u' u hinv Φ

/-- Property. Twisting by the inverse of a symmetric invariant twist undoes twisting by it. -/
theorem associatorTwist_inverse_associatorTwist
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hJ : IsSymmInvariantTwist k g J)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    associatorTwist k g (Ring.inverse J) (associatorTwist k g J Φ) = Φ := by
  rw [← associatorTwist_mul k g hJ (isSymmInvariantTwist_inverse k g hJ),
    Ring.inverse_mul_cancel _ (isUnit_of_isSymmInvariantTwist k g hJ), associatorTwist_one]

/-- Property. The twist of a series with invariant coefficients by a symmetric invariant twist
has invariant coefficients. -/
theorem coeff_associatorTwist_mem_invariants
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hJ : IsSymmInvariantTwist k g J)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : ∀ n, PowerSeries.coeff n Φ ∈ invariants k g 3) (n : ℕ) :
    PowerSeries.coeff n (associatorTwist k g J Φ) ∈ invariants k g 3 := by
  have hinv := ((isSymmInvariantTwist_iff_mem_invariants k g J).1 hJ).2.2.1
  obtain ⟨u, rfl⟩ := isUnit_of_isSymmInvariantTwist k g hJ
  rw [associatorTwist_unit]
  exact coeff_twistedAssociator_mem_invariants k g hinv hΦ n

/-- Property. The twist of an invariant series satisfying the pentagon relation
`Φ₂₃₄ · (id ⊗ Δ ⊗ id)(Φ) · Φ₁₂₃ = (id ⊗ id ⊗ Δ)(Φ) · (Δ ⊗ id ⊗ id)(Φ)` by a symmetric invariant
twist satisfies the pentagon relation. -/
theorem pentagon_associatorTwist
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hJ : IsSymmInvariantTwist k g J)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦinv : ∀ n, PowerSeries.coeff n Φ ∈ invariants k g 3)
    (hΦ : PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g 2).toRingHom Φ *
        PowerSeries.map (comulAt k g 0).toRingHom Φ) :
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom (associatorTwist k g J Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (associatorTwist k g J Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (associatorTwist k g J Φ) =
      PowerSeries.map (comulAt k g 2).toRingHom (associatorTwist k g J Φ) *
        PowerSeries.map (comulAt k g 0).toRingHom (associatorTwist k g J Φ) := by
  have hinv := ((isSymmInvariantTwist_iff_mem_invariants k g J).1 hJ).2.2.1
  obtain ⟨u, rfl⟩ := isUnit_of_isSymmInvariantTwist k g hJ
  rw [associatorTwist_unit]
  exact pentagon_twistedAssociator k g u hinv hΦinv hΦ

/-- Property. For a symmetric invariant tensor `t` and `R = exp(ℏ t / 2)`, the twist of a series
satisfying the hexagon relation `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` by a symmetric
invariant twist satisfies the hexagon relation with the same `R`; here `Φ^{231}` has the first
factor of `Φ` in the second place, the second in the third and the third in the first, and
`Φ^{213}` is `Φ` with its first two factors exchanged. -/
theorem hexagon_associatorTwist [Algebra ℚ k] {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hJ : IsSymmInvariantTwist k g J)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Φ *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t)) :
    PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom (associatorTwist k g J Φ) *
          PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * associatorTwist k g J Φ =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom
            (associatorTwist k g J Φ) *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
  have hJ' := (isSymmInvariantTwist_iff_mem_invariants k g J).1 hJ
  obtain ⟨u, rfl⟩ := isUnit_of_isSymmInvariantTwist k g hJ
  have e₁ : legs k g (finRotate 3).toEmbedding =
      tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) :=
    legs_eq_pull k g _ _ (by decide)
  have e₂ : legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) :=
    legs_eq_pull k g _ _ (by decide)
  rw [e₁, e₂] at hΦ ⊢
  rw [associatorTwist_unit]
  exact hexagon_twistedAssociator k g ht u hJ'.2.2.1 hJ'.2.1 hΦ

/-- Property. Every series differs from itself by a symmetric invariant twist. -/
theorem isSymmTwistOf_refl (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    IsSymmTwistOf k g Φ Φ :=
  ⟨1, isSymmInvariantTwist_one k g, (associatorTwist_one k g Φ).symm⟩

/-- Property. Differing by a symmetric invariant twist is symmetric: if `Φ'` is a twist of `Φ`,
then `Φ` is a twist of `Φ'`, so that "one is the twist of the other" does not depend on the
order. -/
theorem isSymmTwistOf_symm {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsSymmTwistOf k g Φ' Φ) : IsSymmTwistOf k g Φ Φ' := by
  obtain ⟨J, hJ, rfl⟩ := h
  exact ⟨Ring.inverse J, isSymmInvariantTwist_inverse k g hJ,
    (associatorTwist_inverse_associatorTwist k g hJ Φ).symm⟩

/-- Property. Differing by a symmetric invariant twist is transitive. -/
theorem isSymmTwistOf_trans
    {Φ Φ' Φ'' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsSymmTwistOf k g Φ'' Φ') (h' : IsSymmTwistOf k g Φ' Φ) : IsSymmTwistOf k g Φ'' Φ := by
  obtain ⟨J', hJ', rfl⟩ := h
  obtain ⟨J, hJ, rfl⟩ := h'
  exact ⟨J' * J, isSymmInvariantTwist_mul k g hJ' hJ, (associatorTwist_mul k g hJ hJ' Φ).symm⟩

/-- Property. Two series that differ by a symmetric invariant twist have the same constant
term. -/
theorem coeff_zero_of_isSymmTwistOf
    {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsSymmTwistOf k g Φ' Φ) : PowerSeries.coeff 0 Φ' = PowerSeries.coeff 0 Φ := by
  obtain ⟨J, hJ, rfl⟩ := h
  exact coeff_zero_associatorTwist k g hJ Φ

/-- Non-example. The series `0` does not differ from the series `1` by a symmetric invariant
twist, although it is the twist of `1` by the series `0`, which is not invertible. -/
theorem not_isSymmTwistOf_zero_one [Nontrivial k] :
    ¬ IsSymmTwistOf k g 0 1 ∧ associatorTwist k g 0 1 = 0 := by
  refine ⟨fun h => ?_, by simp [associatorTwist]⟩
  have h0 := coeff_zero_of_isSymmTwistOf k g h
  rw [map_zero, PowerSeries.coeff_zero_one] at h0
  have h1 := congrArg (tensorChar 3 (fun _ => (0 : g →ₗ[k] k)) (fun _ _ _ => rfl)) h0
  rw [map_zero, map_one] at h1
  exact zero_ne_one h1

/-- Example. For a symmetric invariant tensor `t` the series `exp(ℏ t / 2)` is a symmetric
invariant twist. -/
theorem isSymmInvariantTwist_expHalf [Algebra ℚ k] {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t) : IsSymmInvariantTwist k g (expHalf k g t) := by
  rw [isSymmInvariantTwist_iff_mem_invariants]
  refine ⟨expHalf_coeff_zero k g t, ?_, coeff_expHalf_mem_invariants k g ht.2, fun i n hn => ?_⟩
  · rw [← legs_swap_eq, map_legs_expHalf]
    exact congrArg (PowerSeries.halfExp k) (legPair_swap_of_comm_eq k g 2 (by decide) ht.1)
  · have hz : counitAt k g i (legPair k g 2 0 1 t) = 0 := by
      clear ht
      induction t with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | tmul a b =>
        rw [legPair_tmul, map_mul]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [counitAt_legι_self k g (0 : Fin 2) a, zero_mul]
        · rw [counitAt_legι_self k g (1 : Fin 2) b, mul_zero]
    rw [expHalf, PowerSeries.coeff_mk, map_smul, map_pow, hz, zero_pow hn.ne', smul_zero]

end Twist

section Examples

attribute [local instance] LieRing.ofAssociativeRing

/-- Value. Over the one-dimensional Lie algebra `ℚ` with generator `x`, the twist of the trivial
series by `1 + ℏ (x ⊗ 1)` is `1 - ℏ (x ⊗ 1 ⊗ 1) + ⋯`: for `j = x ⊗ 1` the terms
`j₂₃ = 1 ⊗ x ⊗ 1` and `(id ⊗ Δ)(j) = x ⊗ 1 ⊗ 1` are added, and the terms
`(Δ ⊗ id)(j) = x ⊗ 1 ⊗ 1 + 1 ⊗ x ⊗ 1` and `j₁₂ = x ⊗ 1 ⊗ 1` are subtracted. -/
theorem coeff_one_associatorTwist_one_add_X_mul_legι :
    PowerSeries.coeff 1
        (associatorTwist ℚ ℚ (1 + PowerSeries.X * PowerSeries.C (legι ℚ ℚ 2 0 (1 : ℚ))) 1) =
      -legι ℚ ℚ 3 0 (1 : ℚ) := by
  have h1 : (Fin.succEmb 2) (0 : Fin 2) = (1 : Fin 3) := rfl
  have h2 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (0 : Fin 2) = (0 : Fin 3) := rfl
  rw [coeff_one_associatorTwist ℚ ℚ (by simp) PowerSeries.coeff_zero_one,
    PowerSeries.coeff_one_one_add_X_mul_C, legs_apply_legι, legs_apply_legι,
    comulAt_one_legι_zero, comulAt_zero_legι_zero, PowerSeries.coeff_one, if_neg one_ne_zero,
    h1, h2]
  abel

/-- Non-example. Over the one-dimensional Lie algebra `ℚ` with generator `x`, the series
`1 + ℏ (x ⊗ 1)` has constant term `1` and commutes with the coproducts of all elements, but it
is not symmetric; so it is not a symmetric invariant twist. -/
theorem not_isSymmInvariantTwist_of_not_symm :
    PowerSeries.coeff 0 (1 + PowerSeries.X * PowerSeries.C (legι ℚ ℚ 2 0 (1 : ℚ))) = 1 ∧
    (∀ x : ℚ, Commute (1 + PowerSeries.X * PowerSeries.C (legι ℚ ℚ 2 0 (1 : ℚ)))
      (PowerSeries.C (comul ℚ ℚ (ι ℚ x)))) ∧
    ¬ IsSymmInvariantTwist ℚ ℚ (1 + PowerSeries.X * PowerSeries.C (legι ℚ ℚ 2 0 (1 : ℚ))) := by
  have : IsLieAbelian ℚ := isMulCommutative_iff_isLieAbelian.1 inferInstance
  refine ⟨by simp, fun x => ?_, fun h => ?_⟩
  · exact (Commute.one_left _).add_left
      ((PowerSeries.commute_X _).symm.mul_left ((commute_of_isLieAbelian _ _).map PowerSeries.C))
  · have h1 := congrArg (PowerSeries.coeff 1) h.2.1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_one_one_add_X_mul_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, legs_apply_legι] at h1
    have h2 := congrArg (tensorChar 2 ![(0 : ℚ →ₗ[ℚ] ℚ), LinearMap.id]
      (fun i x y => by rw [Ring.lie_def, mul_comm, sub_self, map_zero])) h1
    rw [tensorChar_legι, tensorChar_legι] at h2
    simp at h2

/-- Non-example. Over the one-dimensional Lie algebra `ℚ` the constant series `2` is invertible,
symmetric and commutes with the coproducts of all elements, but its constant term is not `1`;
so it is not a symmetric invariant twist. -/
theorem not_isSymmInvariantTwist_C_two :
    IsUnit (PowerSeries.C (2 : ⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ)) ∧
    PowerSeries.map (legs ℚ ℚ (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (PowerSeries.C (2 : ⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ)) =
      PowerSeries.C (2 : ⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ) ∧
    (∀ x : ℚ, Commute (PowerSeries.C (2 : ⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ))
      (PowerSeries.C (comul ℚ ℚ (ι ℚ x)))) ∧
    ¬ IsSymmInvariantTwist ℚ ℚ
      (PowerSeries.C (2 : ⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ)) := by
  refine ⟨?_, ?_, fun x => (Commute.ofNat_left 2 (comul ℚ ℚ (ι ℚ x))).map PowerSeries.C,
    fun h => ?_⟩
  · have h2 := (IsUnit.mk0 (2 : ℚ) two_ne_zero).map
      (algebraMap ℚ (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ))
    rw [map_ofNat] at h2
    exact h2.map PowerSeries.C
  · rw [PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_ofNat]
  · have h0 := h.1
    rw [PowerSeries.coeff_zero_C] at h0
    have h1 := congrArg (tensorChar 2 (fun _ => (0 : ℚ →ₗ[ℚ] ℚ)) (fun _ _ _ => rfl)) h0
    rw [map_ofNat, map_one] at h1
    norm_num at h1

/-- Non-example. Over `ℤ/4`, for the one-dimensional Lie algebra with
generator `x`, the constant series `1 + 2 (x ⊗ x)` is invertible, symmetric, invariant and
counital, but its constant term is not `1`; so it is not a symmetric invariant twist. -/
theorem not_isSymmInvariantTwist_C_one_add_two_smul :
    IsUnit (PowerSeries.C (1 + (2 : ZMod 4) •
      (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) ∧
    PowerSeries.map
        (legs (ZMod 4) (ZMod 4) (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (PowerSeries.C (1 + (2 : ZMod 4) •
          (legι (ZMod 4) (ZMod 4) 2 0 1 *
            legι (ZMod 4) (ZMod 4) 2 1 1))) =
      PowerSeries.C (1 + (2 : ZMod 4) •
        (legι (ZMod 4) (ZMod 4) 2 0 1 *
          legι (ZMod 4) (ZMod 4) 2 1 1)) ∧
    (∀ x : ZMod 4, Commute (PowerSeries.C (1 + (2 : ZMod 4) •
        (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1)))
      (PowerSeries.C (comul (ZMod 4) (ZMod 4) (ι (ZMod 4) x)))) ∧
    (∀ i : Fin 2, PowerSeries.map (counitAt (ZMod 4) (ZMod 4) i).toRingHom
      (PowerSeries.C (1 + (2 : ZMod 4) •
        (legι (ZMod 4) (ZMod 4) 2 0 1 *
          legι (ZMod 4) (ZMod 4) 2 1 1))) = 1) ∧
    ¬ IsSymmInvariantTwist (ZMod 4) (ZMod 4)
      (PowerSeries.C (1 + (2 : ZMod 4) •
        (legι (ZMod 4) (ZMod 4) 2 0 1 *
          legι (ZMod 4) (ZMod 4) 2 1 1))) := by
  have : IsLieAbelian (ZMod 4) := isMulCommutative_iff_isLieAbelian.1 inferInstance
  set j := legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1
    with hj
  refine ⟨?_, ?_, fun x => (commute_of_isLieAbelian _ _).map PowerSeries.C, fun i => ?_,
    fun h => ?_⟩
  · have he : ((2 : ZMod 4) • j) * ((2 : ZMod 4) • j) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, (by decide : (2 : ZMod 4) * 2 = 0), zero_smul]
    exact (IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, he]⟩).map PowerSeries.C
  · have e5 : (Equiv.swap (0 : Fin 2) 1).toEmbedding 0 = 1 := rfl
    have e6 : (Equiv.swap (0 : Fin 2) 1).toEmbedding 1 = 0 := rfl
    rw [PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, map_smul,
      hj, map_mul, legs_apply_legι, legs_apply_legι, e5, e6,
      (commute_of_isLieAbelian (legι (ZMod 4) (ZMod 4) 2 1 1)
        (legι (ZMod 4) (ZMod 4) 2 0 1)).eq]
  · rw [PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, map_smul,
      hj, map_mul]
    fin_cases i <;> simp [counitAt_legι_self]
  · have h0 := h.1
    rw [PowerSeries.coeff_zero_C] at h0
    have h1 := congrArg (tensorChar 2 (fun _ => (LinearMap.id : ZMod 4 →ₗ[ZMod 4] _))
      (fun i x y => by rw [Ring.lie_def, mul_comm, sub_self, map_zero])) h0
    rw [map_add, map_smul, hj, map_mul, tensorChar_legι, tensorChar_legι, map_one] at h1
    simp only [LinearMap.id_apply, mul_one, smul_eq_mul] at h1
    exact absurd h1 (by decide)

/-- Non-example. For `𝔤𝔩₂` the series `1 + ℏ (E₁₁ ⊗ E₁₁)` has constant term `1` and is symmetric,
but it does not commute with the coproduct of `E₁₂`; so it is not a symmetric invariant
twist. -/
theorem not_isSymmInvariantTwist_of_not_invariant :
    PowerSeries.coeff 0 (1 + PowerSeries.X * PowerSeries.C
      (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
        (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ)))) = 1 ∧
    PowerSeries.map
        (legs ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (1 + PowerSeries.X * PowerSeries.C
          (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
            (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ)))) =
      1 + PowerSeries.X * PowerSeries.C
        (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
          (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ))) ∧
    ¬ IsSymmInvariantTwist ℚ (Matrix (Fin 2) (Fin 2) ℚ) (1 + PowerSeries.X * PowerSeries.C
      (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
        (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ)))) := by
  refine ⟨by simp, ?_, fun h => ?_⟩
  · rw [map_add, map_one, map_mul, PowerSeries.map_X, PowerSeries.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, legs_legPair]
    exact congrArg (fun z => 1 + PowerSeries.X * PowerSeries.C z)
      (legPair_swap_of_comm_eq ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 (i := 0) (j := 1) (by decide)
        (TensorProduct.comm_tmul ℚ _ _ _ _))
  · have h1 := PowerSeries.commute_C_iff_forall_coeff.mp
      (h.2.2.1 (Matrix.single 0 1 (1 : ℚ))).symm 1
    rw [PowerSeries.coeff_one_one_add_X_mul_C, comul_ι] at h1
    have h2 : (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 (Matrix.single 0 1 (1 : ℚ)) +
          legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 (Matrix.single 0 1 (1 : ℚ))) *
        legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
          (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ)) =
        legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
          (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ)) *
        (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 (Matrix.single 0 1 (1 : ℚ)) +
          legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 (Matrix.single 0 1 (1 : ℚ))) := by
      have h := congrArg (legs ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin.castSuccEmb : Fin 2 ↪ Fin 3))
        h1.eq
      rw [map_mul, map_mul, map_add, legs_apply_legι, legs_apply_legι, legs_legPair] at h
      exact h
    have h3 := congrArg
      (fun z => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 1)
        (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 0)
          (Matrix.entryLinearMap ℚ ℚ 0 0)))
        (tensorRep₃ (lift ℚ
          (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ)) z)) h2
    have h01 : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ,
        tensorRep₃ (lift ℚ (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ))
          (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1 (a ⊗ₜ[ℚ] b)) = a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] 1) := by
      intro a b
      simpa using (tensorRep₃_legPair_tmul ℚ (Matrix (Fin 2) (Fin 2) ℚ) (lift ℚ LieHom.id) a b).1
    simp only [map_add, map_mul, h01, tensorRep₃_legι_zero, tensorRep₃_legι_one, lift_ι_apply,
      LieHom.id_apply, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      Matrix.entryLinearMap_apply] at h3
    simp [Matrix.mul_apply, Matrix.single_apply] at h3

/-- Non-example. Over the one-dimensional Lie algebra `ℚ` with generator `x`, the series
`1 + ℏ Δ(x) = 1 + ℏ (x ⊗ 1 + 1 ⊗ x)` has constant term `1`, is symmetric and commutes with the
coproducts of all elements, but the counit in the first factor sends it to `1 + ℏ x`; so it is
not a symmetric invariant twist. -/
theorem not_isSymmInvariantTwist_one_add_X_mul_comul :
    PowerSeries.coeff 0 (1 + PowerSeries.X * PowerSeries.C (comul ℚ ℚ (ι ℚ (1 : ℚ)))) = 1 ∧
    PowerSeries.map (legs ℚ ℚ (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (1 + PowerSeries.X * PowerSeries.C (comul ℚ ℚ (ι ℚ (1 : ℚ)))) =
      1 + PowerSeries.X * PowerSeries.C (comul ℚ ℚ (ι ℚ (1 : ℚ))) ∧
    (∀ x : ℚ, Commute (1 + PowerSeries.X * PowerSeries.C (comul ℚ ℚ (ι ℚ (1 : ℚ))))
      (PowerSeries.C (comul ℚ ℚ (ι ℚ x)))) ∧
    ¬ IsSymmInvariantTwist ℚ ℚ
      (1 + PowerSeries.X * PowerSeries.C (comul ℚ ℚ (ι ℚ (1 : ℚ)))) := by
  have : IsLieAbelian ℚ := isMulCommutative_iff_isLieAbelian.1 inferInstance
  refine ⟨by simp, ?_, fun x => ?_, fun h => ?_⟩
  · rw [map_add, map_one, map_mul, PowerSeries.map_X, PowerSeries.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ← AlgHom.comp_apply, legs_swap_comp_comul]
  · exact (Commute.one_left _).add_left
      ((PowerSeries.commute_X _).symm.mul_left ((commute_of_isLieAbelian _ _).map PowerSeries.C))
  · have h1 := congrArg (PowerSeries.coeff 1) (h.2.2.2 0)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_one_one_add_X_mul_C, PowerSeries.coeff_one,
      if_neg one_ne_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, comul_ι, map_add,
      counitAt_legι_self] at h1
    have e : (1 : Fin 2) = (0 : Fin 2).succAbove 0 := rfl
    rw [zero_add, e, counitAt_legι_succAbove] at h1
    have h2 := congrArg (tensorChar 1 ![(LinearMap.id : ℚ →ₗ[ℚ] ℚ)]
      (fun i x y => by rw [Ring.lie_def, mul_comm, sub_self, map_zero])) h1
    rw [tensorChar_legι, map_zero] at h2
    simp at h2

/-- Example. Over the one-dimensional Lie algebra `ℚ` with generator `x`, the series
`1 + ℏ (x² ⊗ x²)` is a symmetric invariant twist. -/
theorem isSymmInvariantTwist_one_add_X_mul_sq :
    IsSymmInvariantTwist ℚ ℚ
      (1 + PowerSeries.X * PowerSeries.C (legι ℚ ℚ 2 0 (1 : ℚ) ^ 2 * legι ℚ ℚ 2 1 1 ^ 2)) := by
  have : IsLieAbelian ℚ := isMulCommutative_iff_isLieAbelian.1 inferInstance
  refine ⟨by simp, ?_, fun x => ?_, fun i => ?_⟩
  · have e5 : (Equiv.swap (0 : Fin 2) 1).toEmbedding 0 = 1 := rfl
    have e6 : (Equiv.swap (0 : Fin 2) 1).toEmbedding 1 = 0 := rfl
    rw [map_add, map_one, map_mul, PowerSeries.map_X, PowerSeries.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, map_pow, map_pow, legs_apply_legι, legs_apply_legι, e5, e6,
      (commute_of_isLieAbelian (legι ℚ ℚ 2 1 (1 : ℚ) ^ 2) (legι ℚ ℚ 2 0 1 ^ 2)).eq]
  · exact (Commute.one_left _).add_left
      ((PowerSeries.commute_X _).symm.mul_left ((commute_of_isLieAbelian _ _).map PowerSeries.C))
  · rw [map_add, map_one, map_mul, PowerSeries.map_X, PowerSeries.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, map_pow, map_pow]
    fin_cases i <;> simp [counitAt_legι_self]

/-- The character of the `n`-th tensor power of `U(ℚ)` that takes the value `w i` at
the generator of `ℚ` placed in the factor `i`. -/
noncomputable def weightChar (n : ℕ) (w : Fin n → ℚ) :
    (⨂[ℚ] (_ : Fin n), UniversalEnvelopingAlgebra ℚ ℚ) →ₐ[ℚ] ℚ :=
  tensorChar n (fun i => w i • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
    (fun i x y => by rw [Ring.lie_def, mul_comm, sub_self, map_zero])

/-- The value of a character at an element of `ℚ` placed in one factor. -/
lemma weightChar_legι (n : ℕ) (w : Fin n → ℚ) (i : Fin n) (x : ℚ) :
    weightChar n w (legι ℚ ℚ n i x) = w i * x := by
  rw [weightChar, tensorChar_legι]
  rfl

/-- A character composed with a homomorphism of tensor powers is the character with
the weights that the composite has at the generator placed in each factor. -/
lemma weightChar_comp {m n : ℕ}
    (F : (⨂[ℚ] (_ : Fin m), UniversalEnvelopingAlgebra ℚ ℚ) →ₐ[ℚ]
      ⨂[ℚ] (_ : Fin n), UniversalEnvelopingAlgebra ℚ ℚ)
    (w : Fin n → ℚ) (v : Fin m → ℚ)
    (h : ∀ i, weightChar n w (F (legι ℚ ℚ m i 1)) = v i)
    (z : ⨂[ℚ] (_ : Fin m), UniversalEnvelopingAlgebra ℚ ℚ) :
    weightChar n w (F z) = weightChar m v z := by
  have hc : (weightChar n w).comp F = weightChar m v :=
    tensorPower_algHom_ext fun i x => by
      have hx : legι ℚ ℚ m i x = x • legι ℚ ℚ m i 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [AlgHom.comp_apply, hx, map_smul, map_smul, map_smul, h, weightChar_legι, mul_one]
  exact AlgHom.congr_fun hc z

/-- Non-example. Over the one-dimensional Lie algebra `ℚ` with generator `x`, the twist of the
trivial series by `1 + ℏ (x ⊗ 1)`, a series with constant term `1` that is invariant but not
symmetric, does not differ from the trivial series by a symmetric invariant twist. -/
theorem not_isSymmTwistOf_associatorTwist_one_add_X_mul_legι :
    ¬ IsSymmTwistOf ℚ ℚ
      (associatorTwist ℚ ℚ (1 + PowerSeries.X * PowerSeries.C (legι ℚ ℚ 2 0 (1 : ℚ))) 1) 1 := by
  rintro ⟨J, hJ, h⟩
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [coeff_one_associatorTwist_one_add_X_mul_legι,
    coeff_one_associatorTwist ℚ ℚ hJ.1 PowerSeries.coeff_zero_one, PowerSeries.coeff_one,
    if_neg one_ne_zero, zero_add] at h1
  have hs := congrArg (PowerSeries.coeff 1) hJ.2.1
  rw [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
  have e1 : (Fin.succEmb 2) (0 : Fin 2) = (1 : Fin 3) := rfl
  have e2 : (Fin.succEmb 2) (1 : Fin 2) = (2 : Fin 3) := rfl
  have e3 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (0 : Fin 2) = (0 : Fin 3) := rfl
  have e4 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (1 : Fin 2) = (1 : Fin 3) := rfl
  have e5 : (Equiv.swap (0 : Fin 2) 1).toEmbedding 0 = 1 := rfl
  have e6 : (Equiv.swap (0 : Fin 2) 1).toEmbedding 1 = 0 := rfl
  -- the character `(1, 0, 0)` of the cube
  have hA := congrArg (weightChar 3 ![1, 0, 0]) h1
  rw [map_neg, weightChar_legι, map_sub, map_sub, map_add,
    weightChar_comp (legs ℚ ℚ (Fin.succEmb 2)) ![1, 0, 0] ![0, 0] (Fin.forall_fin_two.2
      ⟨by rw [legs_apply_legι, e1, weightChar_legι]; simp,
        by rw [legs_apply_legι, e2, weightChar_legι]; simp⟩),
    weightChar_comp (comulAt ℚ ℚ 1) ![1, 0, 0] ![1, 0] (Fin.forall_fin_two.2
      ⟨by rw [comulAt_one_legι_zero, weightChar_legι]; simp,
        by rw [comulAt_one_legι_one, map_add, weightChar_legι, weightChar_legι]; simp⟩),
    weightChar_comp (comulAt ℚ ℚ 0) ![1, 0, 0] ![1, 0] (Fin.forall_fin_two.2
      ⟨by rw [comulAt_zero_legι_zero, map_add, weightChar_legι, weightChar_legι]; simp,
        by rw [comulAt_zero_legι_one, weightChar_legι]; simp⟩),
    weightChar_comp (legs ℚ ℚ Fin.castSuccEmb) ![1, 0, 0] ![1, 0] (Fin.forall_fin_two.2
      ⟨by rw [legs_apply_legι, e3, weightChar_legι]; simp,
        by rw [legs_apply_legι, e4, weightChar_legι]; simp⟩)] at hA
  -- the character `(0, 0, 1)` of the cube
  have hB := congrArg (weightChar 3 ![0, 0, 1]) h1
  rw [map_neg, weightChar_legι, map_sub, map_sub, map_add,
    weightChar_comp (legs ℚ ℚ (Fin.succEmb 2)) ![0, 0, 1] ![0, 1] (Fin.forall_fin_two.2
      ⟨by rw [legs_apply_legι, e1, weightChar_legι]; simp,
        by rw [legs_apply_legι, e2, weightChar_legι]; simp⟩),
    weightChar_comp (comulAt ℚ ℚ 1) ![0, 0, 1] ![0, 1] (Fin.forall_fin_two.2
      ⟨by rw [comulAt_one_legι_zero, weightChar_legι]; simp,
        by rw [comulAt_one_legι_one, map_add, weightChar_legι, weightChar_legι]; simp⟩),
    weightChar_comp (comulAt ℚ ℚ 0) ![0, 0, 1] ![0, 1] (Fin.forall_fin_two.2
      ⟨by rw [comulAt_zero_legι_zero, map_add, weightChar_legι, weightChar_legι]; simp,
        by rw [comulAt_zero_legι_one, weightChar_legι]; simp⟩),
    weightChar_comp (legs ℚ ℚ Fin.castSuccEmb) ![0, 0, 1] ![0, 0] (Fin.forall_fin_two.2
      ⟨by rw [legs_apply_legι, e3, weightChar_legι]; simp,
        by rw [legs_apply_legι, e4, weightChar_legι]; simp⟩)] at hB
  -- the symmetry of the coefficient of `ℏ`
  have hS := congrArg (weightChar 2 ![1, 0]) hs
  rw [weightChar_comp (legs ℚ ℚ (Equiv.swap (0 : Fin 2) 1).toEmbedding) ![1, 0] ![0, 1]
    (Fin.forall_fin_two.2
      ⟨by rw [legs_apply_legι, e5, weightChar_legι]; simp,
        by rw [legs_apply_legι, e6, weightChar_legι]; simp⟩)] at hS
  simp only [Matrix.cons_val_zero, mul_one] at hA hB
  linarith

/-- Value. Over the one-dimensional Lie algebra `ℚ` with generator `x`, the coefficient of `ℏ`
of the twist of the trivial series by the symmetric invariant twist `1 + ℏ (x² ⊗ x²)` is the
polynomial `2 a² b c - 2 a b c²` in the generators `a`, `b`, `c` of the three factors, stated by
its values at all characters. -/
theorem coeff_one_associatorTwist_one_add_X_mul_sq (w : Fin 3 → ℚ) :
    weightChar 3 w (PowerSeries.coeff 1 (associatorTwist ℚ ℚ
        (1 + PowerSeries.X * PowerSeries.C (legι ℚ ℚ 2 0 (1 : ℚ) ^ 2 * legι ℚ ℚ 2 1 1 ^ 2)) 1)) =
      2 * w 0 ^ 2 * w 1 * w 2 - 2 * w 0 * w 1 * w 2 ^ 2 := by
  have h1 : (Fin.succEmb 2) (0 : Fin 2) = (1 : Fin 3) := rfl
  have h2 : (Fin.succEmb 2) (1 : Fin 2) = (2 : Fin 3) := rfl
  have h3 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (0 : Fin 2) = (0 : Fin 3) := rfl
  have h4 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (1 : Fin 2) = (1 : Fin 3) := rfl
  rw [coeff_one_associatorTwist ℚ ℚ (by simp) PowerSeries.coeff_zero_one,
    PowerSeries.coeff_one_one_add_X_mul_C, PowerSeries.coeff_one, if_neg one_ne_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, legs_apply_legι, comulAt_one_legι_zero,
    comulAt_one_legι_one, comulAt_zero_legι_zero, comulAt_zero_legι_one, h1, h2, h3, h4,
    weightChar_legι]
  ring

/-- Example. Over the one-dimensional Lie algebra `ℚ`, the trivial series and its twist by the
symmetric invariant twist `1 + ℏ (x² ⊗ x²)` differ by a symmetric invariant twist, and they are
not equal. -/
theorem isSymmTwistOf_associatorTwist_one_add_X_mul_sq :
    IsSymmTwistOf ℚ ℚ (associatorTwist ℚ ℚ
        (1 + PowerSeries.X * PowerSeries.C (legι ℚ ℚ 2 0 (1 : ℚ) ^ 2 * legι ℚ ℚ 2 1 1 ^ 2)) 1) 1 ∧
      associatorTwist ℚ ℚ
        (1 + PowerSeries.X * PowerSeries.C (legι ℚ ℚ 2 0 (1 : ℚ) ^ 2 * legι ℚ ℚ 2 1 1 ^ 2)) 1 ≠
        1 := by
  refine ⟨⟨_, isSymmInvariantTwist_one_add_X_mul_sq, rfl⟩, fun h => ?_⟩
  have h1 := congrArg (fun Φ => weightChar 3 ![1, 1, 2] (PowerSeries.coeff 1 Φ)) h
  simp only [coeff_one_associatorTwist_one_add_X_mul_sq, PowerSeries.coeff_one, if_neg one_ne_zero,
    map_zero] at h1
  have e : ![(1 : ℚ), 1, 2] 2 = 2 := rfl
  norm_num [e] at h1

/-- Non-example. Over the one-dimensional Lie algebra `ℚ` with generator `x`, the twist of the
trivial series by `1 + ℏ Δ(x)`, which is symmetric and invariant but not counital, is
`1 + ℏ (1 ⊗ 1 ⊗ x - x ⊗ 1 ⊗ 1) + ⋯`; it does not differ from the trivial series by a symmetric
invariant twist, the counit in the second factor of such a twist killing this coefficient. -/
theorem not_isSymmTwistOf_associatorTwist_one_add_X_mul_comul :
    ¬ IsSymmTwistOf ℚ ℚ
      (associatorTwist ℚ ℚ (1 + PowerSeries.X * PowerSeries.C (comul ℚ ℚ (ι ℚ (1 : ℚ)))) 1) 1 := by
  rintro ⟨J, hJ, h⟩
  have e1 : (Fin.succEmb 2) (0 : Fin 2) = (1 : Fin 3) := rfl
  have e2 : (Fin.succEmb 2) (1 : Fin 2) = (2 : Fin 3) := rfl
  have e3 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (0 : Fin 2) = (0 : Fin 3) := rfl
  have e4 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (1 : Fin 2) = (1 : Fin 3) := rfl
  have hc : PowerSeries.coeff 1 (associatorTwist ℚ ℚ
        (1 + PowerSeries.X * PowerSeries.C (comul ℚ ℚ (ι ℚ (1 : ℚ)))) 1) =
      legι ℚ ℚ 3 2 (1 : ℚ) - legι ℚ ℚ 3 0 (1 : ℚ) := by
    rw [coeff_one_associatorTwist ℚ ℚ (by simp) PowerSeries.coeff_zero_one,
      PowerSeries.coeff_one_one_add_X_mul_C, comul_ι, map_add, map_add, map_add, map_add,
      legs_apply_legι, legs_apply_legι, legs_apply_legι, legs_apply_legι,
      comulAt_one_legι_zero, comulAt_one_legι_one, comulAt_zero_legι_zero, comulAt_zero_legι_one,
      PowerSeries.coeff_one, if_neg one_ne_zero, e1, e2, e3, e4]
    abel
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [hc, coeff_one_associatorTwist ℚ ℚ hJ.1 PowerSeries.coeff_zero_one, PowerSeries.coeff_one,
    if_neg one_ne_zero, zero_add] at h1
  replace h1 := congrArg (weightChar 3 ![1, 0, 0]) h1
  rw [map_sub, map_sub, map_sub, map_add, weightChar_legι, weightChar_legι] at h1
  rw [weightChar_comp (legs ℚ ℚ (Fin.succEmb 2)) ![1, 0, 0] ![0, 0] (Fin.forall_fin_two.2
      ⟨by rw [legs_apply_legι, e1, weightChar_legι]; simp,
        by rw [legs_apply_legι, e2, weightChar_legι]; simp⟩),
    weightChar_comp (comulAt ℚ ℚ 1) ![1, 0, 0] ![1, 0] (Fin.forall_fin_two.2
      ⟨by rw [comulAt_one_legι_zero, weightChar_legι]; simp,
        by rw [comulAt_one_legι_one, map_add, weightChar_legι, weightChar_legι]; simp⟩),
    weightChar_comp (comulAt ℚ ℚ 0) ![1, 0, 0] ![1, 0] (Fin.forall_fin_two.2
      ⟨by rw [comulAt_zero_legι_zero, map_add, weightChar_legι, weightChar_legι]; simp,
        by rw [comulAt_zero_legι_one, weightChar_legι]; simp⟩),
    weightChar_comp (legs ℚ ℚ Fin.castSuccEmb) ![1, 0, 0] ![1, 0] (Fin.forall_fin_two.2
      ⟨by rw [legs_apply_legι, e3, weightChar_legι]; simp,
        by rw [legs_apply_legι, e4, weightChar_legι]; simp⟩)] at h1
  -- the counit in the second factor gives the values at `(a, 0)`
  have he : ∀ a : ℚ, weightChar 2 ![a, 0] (PowerSeries.coeff 1 J) = 0 := by
    intro a
    have h2 := congrArg (fun z => weightChar 1 ![a] (PowerSeries.coeff 1 z)) (hJ.2.2.2 1)
    simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      PowerSeries.coeff_one, if_neg one_ne_zero, map_zero] at h2
    have e : (0 : Fin 2) = (1 : Fin 2).succAbove 0 := rfl
    rwa [weightChar_comp (counitAt ℚ ℚ 1) ![a] ![a, 0] (Fin.forall_fin_two.2
      ⟨by rw [e, counitAt_legι_succAbove, weightChar_legι]; simp,
        by rw [counitAt_legι_self, map_zero]; simp⟩)] at h2
  have hA := he 1
  have hB := he 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val, mul_one] at h1
  linarith

/-- Non-example. For `𝔤𝔩₂` the series `1 + ℏ (E₁₁ ⊗ 1 + 1 ⊗ E₁₁)` has constant term `1` and is
symmetric, but it is not invariant, and the twist of the trivial series by it, which is
`1 + ℏ (1 ⊗ 1 ⊗ E₁₁ - E₁₁ ⊗ 1 ⊗ 1) + ⋯`, does not differ from the trivial series by a symmetric
invariant twist: such a twist keeps the coefficients invariant, and the coefficient of `ℏ` does
not commute with the diagonal image of `E₁₂`. -/
theorem not_isSymmTwistOf_associatorTwist_of_not_invariant :
    ¬ IsSymmTwistOf ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (associatorTwist ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (1 + PowerSeries.X * PowerSeries.C
          (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 (Matrix.single 0 0 (1 : ℚ)) +
            legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 1 (Matrix.single 0 0 (1 : ℚ)))) 1) 1 := by
  rintro ⟨J, hJ, h⟩
  have e1 : (Fin.succEmb 2) (0 : Fin 2) = (1 : Fin 3) := rfl
  have e2 : (Fin.succEmb 2) (1 : Fin 2) = (2 : Fin 3) := rfl
  have e3 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (0 : Fin 2) = (0 : Fin 3) := rfl
  have e4 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (1 : Fin 2) = (1 : Fin 3) := rfl
  -- the coefficient of `ℏ` of the twist
  have hc : PowerSeries.coeff 1 (associatorTwist ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (1 + PowerSeries.X * PowerSeries.C
          (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 (Matrix.single 0 0 (1 : ℚ)) +
            legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 1 (Matrix.single 0 0 (1 : ℚ)))) 1) =
      legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 2 (Matrix.single 0 0 (1 : ℚ)) -
        legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 (Matrix.single 0 0 (1 : ℚ)) := by
    rw [coeff_one_associatorTwist ℚ (Matrix (Fin 2) (Fin 2) ℚ) (by simp)
      PowerSeries.coeff_zero_one, PowerSeries.coeff_one_one_add_X_mul_C, map_add, map_add,
      map_add, map_add, legs_apply_legι, legs_apply_legι, legs_apply_legι, legs_apply_legι,
      comulAt_one_legι_zero, comulAt_one_legι_one, comulAt_zero_legι_zero, comulAt_zero_legι_one,
      PowerSeries.coeff_one, if_neg one_ne_zero, e1, e2, e3, e4]
    abel
  -- it is invariant, being a coefficient of a twist of the trivial series
  have hinv := coeff_associatorTwist_mem_invariants ℚ (Matrix (Fin 2) (Fin 2) ℚ) hJ
    (Φ := 1) (fun n => by
      rw [PowerSeries.coeff_one]
      split_ifs
      exacts [one_mem _, zero_mem _]) 1
  rw [← h, hc, mem_invariants_iff] at hinv
  have h1 := hinv (Matrix.single 0 1 (1 : ℚ))
  rw [mul_sub, sub_mul] at h1
  have h2 : legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 2
        ⁅(Matrix.single 0 1 (1 : ℚ) : Matrix (Fin 2) (Fin 2) ℚ), Matrix.single 0 0 (1 : ℚ)⁆ -
      legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0
        ⁅(Matrix.single 0 1 (1 : ℚ) : Matrix (Fin 2) (Fin 2) ℚ), Matrix.single 0 0 (1 : ℚ)⁆ =
      0 := by
    rw [← diag_mul_legι_sub, ← diag_mul_legι_sub, sub_sub_sub_comm, h1, sub_self]
  have h3 := congrArg
    (fun z => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 1)
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 0)
        (Matrix.entryLinearMap ℚ ℚ 0 0)))
      (tensorRep₃ (lift ℚ
        (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ)) z)) h2
  simp only [map_sub, map_zero, tensorRep₃_legι_zero, tensorRep₃_legι_two, lift_ι_apply,
    LieHom.id_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    Matrix.entryLinearMap_apply, Ring.lie_def] at h3
  simp [Matrix.mul_apply, Matrix.single_apply] at h3

/-- Value and non-example. Over the one-dimensional Lie algebra `ℚ` the constant series `2`
twists the trivial series into itself, the scalars cancelling in
`J₂₃ · (id ⊗ Δ)(J) · Φ · (Δ ⊗ id)(J)⁻¹ · J₁₂⁻¹`; but it is not a symmetric invariant twist, its
constant term not being `1`. -/
theorem associatorTwist_C_two :
    associatorTwist ℚ ℚ
        (PowerSeries.C (2 : ⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ)) 1 = 1 ∧
      ¬ IsSymmInvariantTwist ℚ ℚ
        (PowerSeries.C (2 : ⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ)) := by
  refine ⟨?_, not_isSymmInvariantTwist_C_two.2.2.2⟩
  have h2 : IsUnit (2 : PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ ℚ)) := by
    have h := (IsUnit.mk0 (2 : ℚ) two_ne_zero).map
      (algebraMap ℚ (PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ ℚ)))
    rwa [map_ofNat] at h
  rw [associatorTwist, map_ofNat, map_ofNat, map_ofNat, map_ofNat, map_ofNat, mul_one,
    mul_assoc (2 : PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ ℚ)) 2,
    Ring.mul_inverse_cancel _ h2, mul_one, Ring.mul_inverse_cancel _ h2]

end Examples

section Associator

universe u

variable (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- Example of the source's kind. For a symmetric invariant tensor `t` there is an invariant
series `Φ` with constant term `1` that satisfies the pentagon relation and the hexagon relation
with `R = exp(ℏ t / 2)`, a Drinfeld associator of `(g, t)`, and its twist `Φ'` by the symmetric
invariant twist `exp(ℏ t / 2)` is again such a series; the two differ by a symmetric invariant
twist. -/
theorem exists_isSymmTwistOf_pentagon_hexagon {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t) :
    ∃ Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g),
      Φ' = associatorTwist k g (expHalf k g t) Φ ∧ IsSymmTwistOf k g Φ' Φ ∧
      ∀ Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g), Ψ = Φ ∨ Ψ = Φ' →
        PowerSeries.coeff 0 Ψ = 1 ∧ (∀ n, PowerSeries.coeff n Ψ ∈ invariants k g 3) ∧
        PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Ψ *
            PowerSeries.map (comulAt k g 1).toRingHom Ψ *
            PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Ψ =
          PowerSeries.map (comulAt k g 2).toRingHom Ψ *
            PowerSeries.map (comulAt k g 0).toRingHom Ψ ∧
        PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom Ψ *
            PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Ψ =
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
            PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Ψ *
            PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
  obtain ⟨Φ, h0, hinv, hpent, hhex⟩ := exists_pentagon_hexagon_expHalf k g ht
  have hJ := isSymmInvariantTwist_expHalf k g ht
  refine ⟨Φ, _, rfl, ⟨_, hJ, rfl⟩, ?_⟩
  rintro Ψ (rfl | rfl)
  · exact ⟨h0, hinv, hpent, hhex⟩
  · exact ⟨(coeff_zero_associatorTwist k g hJ Φ).trans h0,
      coeff_associatorTwist_mem_invariants k g hJ hinv, pentagon_associatorTwist k g hJ hinv hpent,
      hexagon_associatorTwist k g ht hJ hhex⟩

end Associator

end SymmetricTwistSanity

end LieAlgebra
