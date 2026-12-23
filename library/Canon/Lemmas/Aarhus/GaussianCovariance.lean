/-
The covariance matrix of a Gaussian series of diagrams is determined by the series.
-/
import Canon.Lemmas.Aarhus.GaussianPerturbation
import Canon.Lemmas.Jacobi.GaussianParts.Presentation

/-!
# The covariance matrix of a Gaussian series

A series of coloured diagrams is Gaussian with a symmetric matrix exactly when the removal of
struts acts on it as on the exponential of the quadratic, by the entries of the matrix. So the
matrix is determined by the series, if this is not zero.

## Main results

* `Jacobi.isGaussian_iff_removeChord`: the action of the removal of struts.
* `Jacobi.IsGaussian.unique`: the covariance matrix is unique.
* `Jacobi.IsGaussian.existsUnique_mul`: the quadratic and the factor without struts are unique.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram colouredOpenAlgebra Aarhus

variable {K : Type*} [Field K] {p : ℕ}

/-- Removing a strut kills the diagrams without strut components. -/
theorem removeChord_eq_zero_of_mem (a b : Colour p) {x : TangleSpace K (colourKinds p)}
    (hx : x ∈ strutFreePart K p) : removeChord (colourKinds_ne_circledAsterisk p) a b x = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker _)).2 ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, removeChord_of, splitSum]
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with h
  · rw [LinearMap.comp_apply, LinearMap.lsmul_apply, chordCount_of, if_neg, zero_smul]
    rintro ⟨hV, hn⟩
    obtain ⟨l⟩ : Nonempty (D.part c h 0).L := Fintype.card_pos_iff.1 (by
      rw [← sum_numLegs_eq_card, hn, sum_chordFeet]
      exact two_pos)
    rcases hp : (D.part c h 0).graph.pair (Sum.inr l) with ⟨v, i⟩ | l'
    · exact (Fintype.card_eq_zero_iff.1 hV).elim v
    · obtain ⟨q, hq⟩ := hD l.1
      exact Sum.inl_ne_inr (hq.symm.trans (pair_val_of_part_pair D h 0 hp))
  · rfl

variable [CharZero K] {Λ Λ' : Matrix (Colour p) (Colour p) K}
  {G : GradedCompletion (TangleSpace.degreePart K (colourKinds p))}

/-- **Gaussian series and the removal of struts.**  A series is Gaussian with a symmetric matrix
exactly when removing a strut lowers its degree by one and multiplies it by the entry of the matrix,
halved on the diagonal. -/
theorem isGaussian_iff_removeChord :
    IsGaussian Λ G ↔ Λ.IsSymm ∧ ∀ a b d,
      removeChord (colourKinds_ne_circledAsterisk p) a b (GradedCompletion.component _ (d + 1) G) =
        strutScalar Λ a b • GradedCompletion.component _ d G := by
  refine ⟨fun h => ⟨h.1, fun a b d => ?_⟩, fun h => isGaussian_of_removeChord h.1 h.2⟩
  obtain ⟨hΛ, P, ⟨hP, rfl⟩, -⟩ := isGaussian_iff_existsUnique.1 h
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum,
    Finset.Nat.sum_antidiagonal_succ]
  simp only [removeChord_mul, removeChord_eq_zero_of_mem a b (hP _), mul_zero, add_zero,
    removeChord_of_degree_zero a b (GradedCompletion.component_mem 0 (quadraticExp Λ)), zero_mul,
    zero_add, removeChord_component_quadraticExp hΛ, smul_mul_assoc, ← Finset.smul_sum]

/-- **The covariance matrix is unique.** -/
theorem IsGaussian.unique (hG : G ≠ 0) (h : IsGaussian Λ G) (h' : IsGaussian Λ' G) : Λ' = Λ := by
  obtain ⟨d, hd⟩ : ∃ d, GradedCompletion.component _ d G ≠ 0 := by
    by_contra! hc
    exact hG (GradedCompletion.ext fun d => by rw [hc d, map_zero])
  ext a b
  have h1 := smul_left_injective K hd (((isGaussian_iff_removeChord.1 h').2 a b d).symm.trans
    ((isGaussian_iff_removeChord.1 h).2 a b d))
  simp only [strutScalar] at h1
  split_ifs at h1 with hab
  · subst hab
    simpa using h1
  · exact h1

/-- **The presentation of a Gaussian series is unique**: a series that is Gaussian and not zero is
the exponential of half a quadratic times a series without strut components in exactly one way. -/
theorem IsGaussian.existsUnique_mul (hG : G ≠ 0) (h : IsGaussian Λ G) :
    ∃! q : Matrix (Colour p) (Colour p) K × GradedCompletion (degreePart K (colourKinds p)),
      q.1.IsSymm ∧ (∀ d, GradedCompletion.component _ d q.2 ∈ strutFreePart K p) ∧
        G = quadraticExp q.1 * q.2 := by
  obtain ⟨hΛ, P, ⟨hP, hG'⟩, hu⟩ := isGaussian_iff_existsUnique.1 h
  refine ⟨(Λ, P), ⟨hΛ, hP, hG'⟩, ?_⟩
  rintro ⟨Λ', P'⟩ ⟨hΛ', hP', rfl⟩
  obtain rfl : Λ' = Λ := h.unique hG ⟨hΛ', fun d =>
    (GaussianParts.gaussianPerturbation_quadraticExp_mul Λ' P').symm ▸ hP' d⟩
  rw [hu P' ⟨hP', rfl⟩]

end Jacobi
