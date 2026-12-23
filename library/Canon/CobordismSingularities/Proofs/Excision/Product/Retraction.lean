import Canon.Bridge.Proofs.HigherBord.Smoothing.Idempotent

/-!
# A retraction onto idempotents which respects invariant splittings

The retraction onto the idempotents of a Banach algebra can be asked to commute with everything
that commutes with its argument and to stay within `1/2` of it.  An idempotent near an operator
is then unique among those commuting with it, so on operators which respect a split subspace the
retraction is computed in the subspace: the smoothing equation of a product is the product of
the smoothing equations.

## Main definitions

* `CobordismSingularities.Product.IsSpectralRetraction O Q`: such a retraction.

## Main results

* `CobordismSingularities.Product.exists_isSpectralRetraction`.
* `CobordismSingularities.Product.IsSpectralRetraction.comp_intertwining`: it respects invariant
  split subspaces.
-/

open Set HigherBord
open scoped ContDiff Topology

namespace CobordismSingularities.Product

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- A smooth retraction of an open set onto the idempotents which commutes with everything that
commutes with its argument and moves it by less than `1/2`. -/
structure IsSpectralRetraction (O : Set R) (Q : R → R) : Prop where
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ Q O
  isIdempotentElem : ∀ A ∈ O, IsIdempotentElem (Q A)
  commute : ∀ A ∈ O, ∀ c, Commute c A → Commute c (Q A)
  norm_sub_lt : ∀ A ∈ O, ‖Q A - A‖ < 1 / 2
  fix : ∀ P, IsIdempotentElem P → P ∈ O ∧ Q P = P

omit [NormedAlgebra ℝ R] in
/-- Commuting idempotents at distance less than one are equal. -/
theorem eq_of_commute_of_norm_sub_lt_one {P P' : R} (hP : IsIdempotentElem P)
    (hP' : IsIdempotentElem P') (hc : Commute P P') (h : ‖P - P'‖ < 1) : P = P' := by
  have h3 : (P - P') * ((P - P') * (P - P')) = P - P' := by
    simp only [mul_sub, sub_mul, hP.eq, hP'.eq, ← mul_assoc, ← hc.eq]
    simp only [mul_assoc, hP'.eq]
    abel
  have hle : ‖P - P'‖ ≤ ‖P - P'‖ * (‖P - P'‖ * ‖P - P'‖) := by
    calc ‖P - P'‖ = ‖(P - P') * ((P - P') * (P - P'))‖ := by rw [h3]
      _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  refine sub_eq_zero.1 (norm_eq_zero.1 ?_)
  nlinarith [norm_nonneg (P - P'), mul_le_mul h.le h.le (norm_nonneg _) zero_le_one]

variable (R) [CompleteSpace R]

/-- Spectral retractions exist: `A ↦ (1 + (2A - 1) R⁻¹) / 2` with `R` the square root of
`(2A - 1)²` near `1`, where this moves `A` by less than `1/2`. -/
theorem exists_isSpectralRetraction : ∃ (O : Set R) (Q : R → R), IsSpectralRetraction O Q := by
  obtain ⟨T, root, hT, h1T, hroot1, hroot, hT'⟩ := exists_smoothSqrt R
  let X : R → R := fun A ↦ (2 : ℝ) • A - 1
  have hX : ContDiff ℝ ∞ X := (contDiff_id.const_smul (2 : ℝ)).sub contDiff_const
  have hXX : ContDiff ℝ ∞ fun A ↦ X A * X A := hX.mul hX
  let O : Set R := (fun A ↦ X A * X A) ⁻¹' T
  let Q : R → R := fun A ↦ (1 / 2 : ℝ) • (1 + X A * Ring.inverse (root (X A * X A)))
  have hQ : ContDiffOn ℝ ∞ Q O := fun A hA ↦ by
    obtain ⟨u, hu⟩ := (hT' _ hA).2.1
    have hr : ContDiffAt ℝ ∞ (fun A ↦ root (X A * X A)) A :=
      ContDiffAt.comp (g := root) A (hroot.contDiffAt (hT.mem_nhds hA)) hXX.contDiffAt
    refine ((contDiffAt_const.add (hX.contDiffAt.mul
      (ContDiffAt.comp (g := Ring.inverse) A ?_ hr))).const_smul (1 / 2 : ℝ)).contDiffWithinAt
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hO : IsOpen O := hT.preimage hXX.continuous
  refine ⟨O ∩ {A | ‖Q A - A‖ < 1 / 2}, Q, ?_, hQ.mono inter_subset_left, fun A hA ↦ ?_,
    fun A hA c hc ↦ ?_, fun A hA ↦ hA.2, fun P hP ↦ ?_⟩
  · exact (hQ.continuousOn.sub continuousOn_id).norm.isOpen_inter_preimage hO isOpen_Iio
  · obtain ⟨hsq, hunit, hcomm⟩ := hT' _ hA.1
    obtain ⟨u, hu⟩ := hunit
    set x := X A
    have hxu : Commute x (↑u⁻¹ : R) := by
      refine Commute.units_inv_right ?_
      rw [hu]
      exact hcomm x ((Commute.refl x).mul_right (Commute.refl x))
    have hs : x * ↑u⁻¹ * (x * ↑u⁻¹) = 1 := by
      have hu2 : x * x = ↑u * ↑u := by rw [hu, hsq]
      rw [hxu.symm.mul_mul_mul_comm, hu2]
      simp [mul_assoc]
    have hQA : Q A = (1 / 2 : ℝ) • (1 + x * ↑u⁻¹) := by
      show (1 / 2 : ℝ) • (1 + x * Ring.inverse (root (x * x))) = _
      rw [← hu, Ring.inverse_unit]
    show Q A * Q A = Q A
    rw [hQA, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hs]
    module
  · have hcX : Commute c (X A) := (hc.smul_right _).sub_right (Commute.one_right c)
    have hcr : Commute c (Ring.inverse (root (X A * X A))) := by
      obtain ⟨u, hu⟩ := (hT' _ hA.1).2.1
      have h := (hT' _ hA.1).2.2 c (hcX.mul_right hcX)
      rw [← hu] at h ⊢
      rw [Ring.inverse_unit]
      exact h.units_inv_right
    exact ((Commute.one_right c).add_right (hcX.mul_right hcr)).smul_right _
  · have h : X P * X P = 1 := by
      simp only [X, sub_mul, mul_sub, smul_mul_smul_comm, hP.eq, mul_one, one_mul]
      module
    have hQP : Q P = P := by
      show (1 / 2 : ℝ) • (1 + X P * Ring.inverse (root (X P * X P))) = P
      rw [h, hroot1, Ring.inverse_one, mul_one]
      simp only [X]
      module
    refine ⟨⟨show X P * X P ∈ T from h ▸ h1T, ?_⟩, hQP⟩
    show ‖Q P - P‖ < 1 / 2
    rw [hQP, sub_self, norm_zero]
    norm_num

end Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a subspace split off by an inclusion and a projection of norm at most one, both
intertwining an operator with one of the subspace, the two spectral retractions agree. -/
theorem IsSpectralRetraction.comp_intertwining {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}
    (hQ : IsSpectralRetraction O Q) {O' : Set (F →L[ℝ] F)} {Q' : (F →L[ℝ] F) → F →L[ℝ] F}
    (hQ' : IsSpectralRetraction O' Q') {i : F →L[ℝ] E} {π : E →L[ℝ] F}
    (hπi : π.comp i = 1) (hi : ‖i‖ ≤ 1) (hπ : ‖π‖ ≤ 1) {A : E →L[ℝ] E} {A' : F →L[ℝ] F}
    (hA : A ∈ O) (hA' : A' ∈ O') (hAi : A.comp i = i.comp A') (hπA : π.comp A = A'.comp π) :
    (Q A).comp i = i.comp (Q' A') ∧ π.comp (Q A) = (Q' A').comp π := by
  have hπi' : ∀ x, π (i x) = x := DFunLike.congr_fun hπi
  have hAi' : ∀ x, A (i x) = i (A' x) := DFunLike.congr_fun hAi
  have hπA' : ∀ x, π (A x) = A' (π x) := DFunLike.congr_fun hπA
  have he : Commute (i.comp π) A := by
    ext x
    show i (π (A x)) = A (i (π x))
    rw [hπA', hAi']
  have heQ : ∀ x, i (π (Q A x)) = Q A (i (π x)) := DFunLike.congr_fun (hQ.commute A hA _ he).eq
  have hAQ : ∀ x, A (Q A x) = Q A (A x) :=
    DFunLike.congr_fun (hQ.commute A hA A (Commute.refl A)).eq
  let P : F →L[ℝ] F := π.comp ((Q A).comp i)
  have hiP : ∀ x, i (P x) = Q A (i x) := fun x ↦ (heQ (i x)).trans (by rw [hπi'])
  have hPid : IsIdempotentElem P := by
    ext x
    show π (Q A (i (P x))) = π (Q A (i x))
    rw [hiP]
    exact congrArg π (DFunLike.congr_fun (hQ.isIdempotentElem A hA).eq (i x))
  have hPA : Commute P A' := by
    ext x
    show π (Q A (i (A' x))) = A' (π (Q A (i x)))
    rw [← hAi', ← hAQ, hπA']
  have hPQ : Commute P (Q' A') := hQ'.commute A' hA' P hPA
  have hdist : ‖P - A'‖ < 1 / 2 := by
    have e : P - A' = π.comp ((Q A - A).comp i) := by
      ext x
      show π (Q A (i x)) - A' x = π (Q A (i x) - A (i x))
      rw [map_sub, hAi', hπi']
    rw [e]
    refine lt_of_le_of_lt ?_ (hQ.norm_sub_lt A hA)
    refine (π.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans ?_)
    exact ((Q A - A).opNorm_comp_le i).trans (mul_le_of_le_one_right (norm_nonneg _) hi)
  have hP : P = Q' A' := by
    refine eq_of_commute_of_norm_sub_lt_one hPid (hQ'.isIdempotentElem A' hA') hPQ ?_
    calc ‖P - Q' A'‖ ≤ ‖P - A'‖ + ‖A' - Q' A'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 1 := by linarith [norm_sub_rev A' (Q' A'), hQ'.norm_sub_lt A' hA']
  rw [← hP]
  refine ⟨ContinuousLinearMap.ext fun x ↦ (hiP x).symm, ContinuousLinearMap.ext fun x ↦ ?_⟩
  show π (Q A x) = π (Q A (i (π x)))
  rw [← heQ, hπi']

end CobordismSingularities.Product
