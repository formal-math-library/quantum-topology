/-
The L²-signature of a hermitian matrix over a group algebra by spectral projections.
-/
import Canon.Lemmas.Checks.InnerProductSpace.ProjectionLength
import Canon.Lemmas.TopologicalFour.LTwoSignature.MatrixSignature

/-!
# The L²-signature as a difference of two von Neumann dimensions

A matrix `A` over `ℂ[Γ]` acts on `ℓ²(Γ)ⁿ` by multiplication on the right.  For a hermitian `A` the
measurable functional calculus of this operator has the values `p₊` and `p₋` at the characteristic
functions of the positive and of the negative reals.  They are projections that commute with the
left translations, and the difference of their `Γ`-traces is the number of
`GroupRing.IsL2Signature`.

The value `f(T)` of the calculus is read on its quadratic form: the value at a vector `v` is the
integral of `f` against the spectral measure of `T` at `v`, the one with the moments
`⟪v, T ^ n v⟫`.

## Main results

* `Checks.SpectralSignature.existsUnique_isCharacteristicValue`: the two projections exist and are
  unique, and they commute with the left translations.
* `Checks.SpectralSignature.isL2Signature_iff`: the signature is the difference of their traces.
-/

open MeasureTheory Set GroupVonNeumann TopologicalFour.LTwo

noncomputable section

namespace Checks.SpectralSignature

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `P` is the value at the self-adjoint operator `T` of the characteristic function
of the set `S` of reals: at every vector `v` its quadratic form is the mass that the spectral
measure of `T` at `v` gives to `S`. -/
def IsCharacteristicValue (T : H →L[ℂ] H) (S : Set ℝ) (P : H →L[ℂ] H) : Prop :=
  ∀ (v : H) (μ : Measure ℝ), IsFiniteMeasure μ → (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) →
    (∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = inner ℂ v ((T ^ n) v)) →
    inner ℂ v (P v) = (μ.real S : ℂ)

variable [CompleteSpace H] {T : H →L[ℂ] H}

/-- The value at a characteristic function is unique. -/
theorem IsCharacteristicValue.eq (hT : IsSelfAdjoint T) {S : Set ℝ} {P Q : H →L[ℂ] H}
    (hP : IsCharacteristicValue T S P) (hQ : IsCharacteristicValue T S Q) : P = Q := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map (P : H →ₗ[ℂ] H) Q).1 fun v => ?_)
  obtain ⟨μ, hμ, hR, hm⟩ := exists_moments_eq hT fun _ : Unit => v
  have h : inner ℂ v (P v) = inner ℂ v (Q v) :=
    (hP v μ hμ hR fun n => by simpa using hm n).trans
      (hQ v μ hμ hR fun n => by simpa using hm n).symm
  simpa using congrArg (starRingEnd ℂ) h

/-- For a continuous function `g ≥ 0` the projection off the kernel of `g(T)` is the value at the
characteristic function of the set where `g` is positive. -/
theorem isCharacteristicValue_pos (hT : IsSelfAdjoint T) {g : ℝ → ℝ} (hg : Continuous g)
    (hg₀ : ∀ x, 0 ≤ g x) :
    IsCharacteristicValue T {x | 0 < g x}
      (LinearMap.ker (cfc g T).toLinearMap)ᗮ.starProjection := by
  rintro v μ hμ ⟨R, hR⟩ hm
  rw [real_pos_eq_sum_norm_sq hT (fun _ : Unit => v) hR (fun n => by simpa using hm n) hg hg₀,
    Finset.univ_unique, Finset.sum_singleton, ProjectionLength.inner_starProjection_self]
  rfl

/-- The values of the projection at several vectors add up to the mass of their common measure. -/
theorem IsCharacteristicValue.sum_inner_eq (hT : IsSelfAdjoint T) {ι : Type*} [Fintype ι]
    (e : ι → H) {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0)
    (hm : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) ((T ^ n) (e i)))
    {g : ℝ → ℝ} (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x) {P : H →L[ℂ] H}
    (hP : IsCharacteristicValue T {x | 0 < g x} P) :
    ∑ i, inner ℂ (e i) (P (e i)) = (μ.real {x | 0 < g x} : ℂ) := by
  rw [hP.eq hT (isCharacteristicValue_pos hT hg hg₀), real_pos_eq_sum_norm_sq hT e hR hm hg hg₀,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => ProjectionLength.inner_starProjection_self _ _

end Calculus

variable {Γ : Type} [Group Γ] {n : ℕ}

/-- The standard `Γ`-trace of an operator on `ℓ²(Γ)ⁿ`: the sum over the diagonal entries of the
coefficient at the unit element of the image of the unit element. -/
def groupTrace (P : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n)) : ℂ :=
  ∑ i, inner ℂ (delta ((1 : Γ), i)) (P (delta ((1 : Γ), i)))

/-- The positive and the negative reals are the sets where `max x 0` and `max (-x) 0` are
positive. -/
theorem setOf_pos : {x : ℝ | 0 < max x 0} = Ioi 0 ∧ {x : ℝ | 0 < max (-x) 0} = Iio 0 :=
  ⟨by ext; simp, by ext; simp⟩

variable {A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)}

/-- **The projections `p₊` and `p₋`** of a hermitian matrix over `ℂ[Γ]` exist and are unique, and
they lie in the matrices over the von Neumann algebra of `Γ`, the operators on `ℓ²(Γ)ⁿ` that
commute with the left translations. -/
theorem existsUnique_isCharacteristicValue
    (hA : ∀ i j, A i j = GroupRing.adjointElement (A j i)) {S : Set ℝ}
    (hS : S = Ioi 0 ∨ S = Iio 0) :
    (∃! P, IsCharacteristicValue (regularOperator A) S P) ∧
      ∀ P, IsCharacteristicValue (regularOperator A) S P →
        IsStarProjection P ∧ P ∈ StarSubalgebra.centralizer ℂ (translations Γ n) := by
  have hT := isSelfAdjoint_regularOperator hA
  obtain ⟨g, hg, hg₀, rfl⟩ : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ {x | 0 < g x} = S := by
    rcases hS with rfl | rfl
    · exact ⟨fun x => max x 0, by fun_prop, fun x => le_max_right _ _, setOf_pos.1⟩
    · exact ⟨fun x => max (-x) 0, by fun_prop, fun x => le_max_right _ _, setOf_pos.2⟩
  have h := isCharacteristicValue_pos hT hg hg₀
  refine ⟨⟨_, h, fun P hP => hP.eq hT h⟩, fun P hP => ?_⟩
  rw [hP.eq hT h]
  exact ⟨isStarProjection_starProjection, starProjection_orthogonal_ker_mem
    (cfc_mem_centralizer (regularOperator_mem_centralizer A) g)⟩

/-- **The `L²`-signature is `tr_Γ p₊ - tr_Γ p₋`**, `p₊` and `p₋` the values at the operator of the
matrix on `ℓ²(Γ)ⁿ` of the characteristic functions of the positive and the negative reals. -/
theorem isL2Signature_iff (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (s : ℝ) :
    GroupRing.IsL2Signature A s ↔ (∀ i j, A i j = GroupRing.adjointElement (A j i)) ∧
      ∃ P Q, IsCharacteristicValue (regularOperator A) (Ioi 0) P ∧
        IsCharacteristicValue (regularOperator A) (Iio 0) Q ∧
        (s : ℂ) = groupTrace P - groupTrace Q := by
  have key : ∀ (hA : ∀ i j, A i j = GroupRing.adjointElement (A j i)) (μ : Measure ℝ),
      IsFiniteMeasure μ → (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) →
      (∀ m : ℕ, ((∫ x, x ^ m ∂μ : ℝ) : ℂ) = GroupRing.powerTrace A m) → ∀ P Q,
      IsCharacteristicValue (regularOperator A) (Ioi 0) P →
      IsCharacteristicValue (regularOperator A) (Iio 0) Q →
      groupTrace P - groupTrace Q = ((μ.real (Ioi 0) - μ.real (Iio 0) : ℝ) : ℂ) := by
    rintro hA μ hμ ⟨R, hR⟩ hm P Q hP hQ
    have hT := isSelfAdjoint_regularOperator hA
    have hm' : ∀ m : ℕ, ((∫ x, x ^ m ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (delta ((1 : Γ), i))
        ((regularOperator A ^ m) (delta ((1 : Γ), i))) := fun m =>
      (hm m).trans (sum_inner_pow_eq_powerTrace A m).symm
    rw [← setOf_pos.1] at hP ⊢
    rw [← setOf_pos.2] at hQ ⊢
    rw [groupTrace, groupTrace,
      hP.sum_inner_eq hT _ hR hm' (by fun_prop) fun x => le_max_right _ _,
      hQ.sum_inner_eq hT _ hR hm' (by fun_prop) fun x => le_max_right _ _, Complex.ofReal_sub]
  constructor
  · rintro ⟨hA, μ, hμ, hR, hm, rfl⟩
    obtain ⟨P, hP, -⟩ := (existsUnique_isCharacteristicValue hA (.inl rfl)).1
    obtain ⟨Q, hQ, -⟩ := (existsUnique_isCharacteristicValue hA (.inr rfl)).1
    exact ⟨hA, P, Q, hP, hQ, (key hA μ hμ hR hm P Q hP hQ).symm⟩
  · rintro ⟨hA, P, Q, hP, hQ, hs⟩
    obtain ⟨t, ht⟩ := exists_isL2Signature hA
    obtain ⟨-, μ, hμ, hR, hm, rfl⟩ := id ht
    rwa [Complex.ofReal_injective (hs.trans (key hA μ hμ hR hm P Q hP hQ))]

end Checks.SpectralSignature

end
