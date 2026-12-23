/-
A supercuspidal representation of GL(2) over a local field whose residue field has two elements.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.CharacterLimit
import Canon.Lemmas.ComplementaryLemmas.DepthZero.EllipticElement
import Canon.Lemmas.ComplementaryLemmas.DepthZero.QuotientMeasure

/-!
# A supercuspidal representation of depth zero

Let `F` be a local field whose residue field has two elements. The representation of `GL(2, F)`
induced from the sign character of `GL(2)` over the residue field is irreducible and admissible. For
the invariant measure on `GL(2, F)` modulo the centre that is one on the image of `GL(2, 𝒪_F)`, its
formal degree is one, and its character is one at the integral matrices whose reduction has order
three.

## Main definitions

* `ComplementaryLemmas.DepthZero.supercuspidal F`: the representation.

## Main results

* `ComplementaryLemmas.DepthZero.hasFormalDegree_supercuspidal`
* `ComplementaryLemmas.DepthZero.isCharacterLimit_supercuspidal`
* `ComplementaryLemmas.DepthZero.character_supercuspidal`
-/

noncomputable section

open Matrix ValuativeRel GeneralLinearGroup MeasureTheory Filter Representation
open IsNonarchimedeanLocalField.GLTwo

namespace ComplementaryLemmas.DepthZero

theorem coe_integersMod (F : Type*) [Field F] [ValuativeRel F] :
    (integersMod F : Set (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))) =
      QuotientGroup.mk '' integers F := rfl

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable {F} in
/-- The elements with bounded elementary divisors, by the Cartan decomposition. -/
theorem mem_boundedElementaryDivisorSet {r : ℕ} {g : GL (Fin 2) F} :
    g ∈ boundedElementaryDivisorSet F r ↔ ∃ (c t : Fˣ) (k₁ k₂ : GL (Fin 2) 𝒪[F])
      (ht : (t : F) ∈ 𝒪[F]), 𝓂[F] ^ r ≤ Ideal.span {⟨t, ht⟩} ∧
        g = GeneralLinearGroup.scalar (Fin 2) c * (incl k₁ * diag t * incl k₂) := by
  have e (c t : Fˣ) (k₁ k₂ : GL (Fin 2) 𝒪[F]) (x : 𝒪[F]) (hx : (t : F) = x) :
      ((GeneralLinearGroup.scalar (Fin 2) c * (incl k₁ * diag t * incl k₂) : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) =
      (c : F) • (k₁.val * diagonal ![1, x] * k₂.val).map fun x => (x : F) := by
    have hd : (𝒪[F]).subtype.mapMatrix (diagonal ![1, x]) = diagonal ![1, (t : F)] := by
      ext p q
      fin_cases p <;> fin_cases q <;> simp [hx]
    change _ = (c : F) • (𝒪[F]).subtype.mapMatrix (k₁.val * diagonal ![1, x] * k₂.val)
    rw [map_mul, map_mul, hd, smul_eq_diagonal_mul]
    rfl
  constructor
  · rintro ⟨c, k₁, k₂, t, hr, h⟩
    have ht : (t : F) ≠ 0 := fun h0 => g.det_ne_zero (by
      have hd : (k₁.val * diagonal ![1, t] * k₂.val).det = 0 := by
        simp [show t = 0 from Subtype.ext h0]
      rw [h, det_smul]
      exact mul_eq_zero_of_right _ (((𝒪[F]).subtype.map_det _).symm.trans (congrArg _ hd)))
    exact ⟨c, Units.mk0 _ ht, k₁, k₂, t.2, hr, Units.ext (h.trans (e c _ k₁ k₂ t rfl).symm)⟩
  · rintro ⟨c, t, k₁, k₂, ht, hr, rfl⟩
    exact ⟨c, k₁, k₂, ⟨t, ht⟩, hr, e c t k₁ k₂ _ rfl⟩

variable {F} in
theorem eventually_le_span {γ : ValueGroupWithZero F} (hγ : γ ≠ 0) : ∀ᶠ r in atTop,
    ∀ x : 𝒪[F], γ ≤ valuation F x → 𝓂[F] ^ r ≤ Ideal.span {x} := by
  obtain ⟨y, hy⟩ := valuation_surjective (min γ 1)
  have hy0 : y ≠ 0 := fun h => by
    rw [h, map_zero] at hy
    rcases min_choice γ 1 with h | h <;> rw [h] at hy
    exacts [hγ hy.symm, zero_ne_one hy]
  let y' : 𝒪[F] := ⟨y, hy.le.trans (min_le_right _ _)⟩
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal 𝒪[F] inferInstance (Ideal.span {y'})
    fun h => hy0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 h))
  filter_upwards [eventually_ge_atTop n] with r hr x hx
  refine (Ideal.pow_le_pow_right hr).trans (hn ▸ (Ideal.span_singleton_le_span_singleton.2 ?_))
  exact (Valuation.integer.integers (valuation F)).dvd_iff_le.2
    (hy.le.trans ((min_le_left _ _).trans hx))

open Pointwise in
/-- The elements with bounded elementary divisors are compact modulo the centre. -/
theorem exists_isCompact_superset (r : ℕ) :
    ∃ C : Set (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)),
      IsCompact C ∧ boundedElementaryDivisorSetMod F r ⊆ C := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (pow_ne_zero r (IsDiscreteValuationRing.not_a_field 𝒪[F]))
  have hV : IsOpen {y | (valuation F).restrict y < (valuation F).restrict x} :=
    Valuation.isOpen_ball _
  have h0 : (0 : F) ∈ {y | (valuation F).restrict y < (valuation F).restrict x} := by
    simpa [zero_lt_iff] using hx0
  refine ⟨_, ((((isCompact_range_incl F).mul ((isCompact_units hV h0).image continuous_diag)).mul
    (isCompact_range_incl F)).image QuotientGroup.continuous_mk), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, t, k₁, k₂, ht, hr, rfl⟩ := mem_boundedElementaryDivisorSet.1 hg
  refine ⟨incl k₁ * diag t * incl k₂,
    Set.mul_mem_mul (Set.mul_mem_mul ⟨k₁, rfl⟩ ⟨t, ⟨ht, ?_⟩, rfl⟩) ⟨k₂, rfl⟩, ?_⟩
  · refine fun h => not_le_of_gt h ((valuation F).restrict_le_iff.2 ?_)
    exact (Valuation.integer.integers (valuation F)).dvd_iff_le.1
      (Ideal.mem_span_singleton.1 (hr hx))
  · refine QuotientGroup.eq.2 ?_
    rw [← (commute_scalar F _ c).eq, inv_mul_cancel_left, center_eq_range_scalar]
    exact ⟨c, rfl⟩

variable {F} in
/-- The conjugates of `η` by matrices whose elementary divisors are far apart leave a given
coset. -/
theorem eventually_mem {η : GL (Fin 2) 𝒪[F]} (hk : Nat.card 𝓀[F] = 2) (hη : orderOf (red F η) = 3)
    (a b : GL (Fin 2) F) : ∀ᶠ r in atTop, ∀ g, a * (g⁻¹ * incl η * g) * b ∈ latticeGroup F →
      (g : GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) ∈ boundedElementaryDivisorSetMod F r := by
  obtain ⟨A, hA1, hA⟩ := exists_valuation_le (a⁻¹ : GL (Fin 2) F).val
  obtain ⟨B, hB1, hB⟩ := exists_valuation_le (b⁻¹ : GL (Fin 2) F).val
  have hC : 0 < A * max 1 (valuation F (a.det * b.det : Fˣ)) * B :=
    zero_lt_one.trans_le (one_le_mul (one_le_mul hA1 (le_max_left _ _)) hB1)
  filter_upwards [eventually_le_span (inv_ne_zero hC.ne')] with r hr g hg
  obtain ⟨c, t, k₁, k₂, ht, h⟩ := exists_cartan g
  refine ⟨g, mem_boundedElementaryDivisorSet.2 ⟨c, t, k₁, k₂, ht, hr _ ?_, h⟩, rfl⟩
  exact (inv_le_iff_one_le_mul₀' hC).2 (one_le_of_conj_mem (valuation_conj hk hη) hA hB h hg)

theorem coset_signType (hk : Nat.card 𝓀[F] = 2) : (signType F hk).coset = integersMod F := by
  refine Set.Subset.antisymm ?_ (Set.image_mono (range_incl_le F))
  rintro _ ⟨_, ⟨⟨k, a⟩, rfl⟩, rfl⟩
  refine ⟨incl k, ⟨k, rfl⟩, QuotientGroup.eq.2 ?_⟩
  rw [prodHom_apply, inv_mul_cancel_left, center_eq_range_scalar]
  exact ⟨a, rfl⟩

/-- The representation of `GL(2, F)` induced from the sign character of `GL(2)` over the residue
field, extended to `F^× GL(2, 𝒪_F)`. -/
abbrev supercuspidal (hk : Nat.card 𝓀[F] = 2) :
    Representation ℂ (GL (Fin 2) F) (signType F hk).Space := (signType F hk).rep

variable {F} (hk : Nat.card 𝓀[F] = 2)

theorem isAdmissible_supercuspidal : (supercuspidal F hk).IsAdmissible :=
  (signType F hk).isAdmissible (compactOpenBasis F)

theorem isIrreducible_supercuspidal : (supercuspidal F hk).IsIrreducible :=
  (signType F hk).isIrreducible

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
  (μ : Measure (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))) [μ.IsMulLeftInvariant]

/-- The formal degree is one if the image of `GL(2, 𝒪_F)` has measure one. -/
theorem hasFormalDegree_supercuspidal (hμ : μ (integersMod F) = 1) :
    (supercuspidal F hk).HasFormalDegree μ 1 := by
  have := isMulRightInvariant μ hμ
  rw [← coset_signType F hk] at hμ
  have h := (signType F hk).hasFormalDegree μ (compactOpenBasis F) (by simp [hμ]) (by simp [hμ])
  rwa [Measure.real, hμ, ENNReal.toReal_one, inv_one] at h

/-- The character is one at the integral matrices whose reduction has order three. -/
theorem isCharacterLimit_supercuspidal (hμ : μ (integersMod F) = 1) {η : GL (Fin 2) 𝒪[F]}
    (hη : orderOf (red F η) = 3) :
    IsCharacterLimit μ (supercuspidal F hk) (boundedElementaryDivisorSetMod F) (incl η) 1 := by
  have := isHaarMeasure μ hμ
  have := isMulRightInvariant μ hμ
  have hT := hμ
  rw [← coset_signType F hk] at hT
  have h1 : (signType F hk).ext (incl η) = 1 := by
    rw [(signType F hk).ext_of_mem (incl_mem F η)]
    exact congrArg Units.val ((sgnChar_incl η (g := ⟨_, incl_mem F η⟩) rfl).trans
      (sgn_of_orderOf hη))
  rw [← h1]
  refine (signType F hk).isCharacterLimit μ (compactOpenBasis F) (by simp [hT]) (by simp [hT])
    (fun r => ?_) (mem_of_conj_mem hk hη) (eventually_mem hk hη)
  obtain ⟨C, hC, hr⟩ := exists_isCompact_superset F r
  exact ((measure_mono hr).trans_lt hC.measure_lt_top).ne

theorem character_supercuspidal (hμ : μ (integersMod F) = 1) {η : GL (Fin 2) 𝒪[F]}
    (hη : orderOf (red F η) = 3) : character μ (supercuspidal F hk) (incl η) = 1 :=
  (isCharacterLimit_supercuspidal hk μ hμ hη).characterLimit_eq

end ComplementaryLemmas.DepthZero
