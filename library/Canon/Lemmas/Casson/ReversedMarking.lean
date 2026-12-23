/-
A marking of a Heegaard splitting for the opposite orientation of the manifold.
-/
import Canon.Lemmas.Casson.BasisOrientation
import Canon.Lemmas.Casson.HomologyMatrix
import Canon.Lemmas.Casson.SameChartMarkings
import Canon.Lemmas.Casson.Sign.ReversedSurface
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveConfiguration
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# Markings for the opposite orientation

A marking of a Heegaard splitting becomes one for the opposite orientation of the manifold when the
chart is reflected in a vertical plane, the basis of the punctured surface is listed in the reverse
order, and the basis of the first handlebody is replaced by the inverses.

## Main results

* `Casson.isDiscChart_reflection`, `Casson.puncturedSurface_reflection`: the chart.
* `Casson.commutatorWord_rev`, `Casson.isPositiveBasis_rev`: the bases.
-/

open Matrix Set SU2Rep
open scoped Manifold ContDiff

noncomputable section

namespace Casson

open IsCassonOrientation

section Bases

variable {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]

omit [Group F] in
/-- The first members of the pairs of a family in the reverse order. -/
theorem evenTerms_rev (c : Fin (2 * g) → F) : evenTerms (c ∘ Fin.rev) = oddTerms c ∘ Fin.rev :=
  funext fun i => congrArg c (Fin.ext (by simp [Fin.val_rev]; omega))

omit [Group F] in
/-- The second members of the pairs of a family in the reverse order. -/
theorem oddTerms_rev (c : Fin (2 * g) → F) : oddTerms (c ∘ Fin.rev) = evenTerms c ∘ Fin.rev :=
  funext fun i => congrArg c (Fin.ext (by simp [Fin.val_rev]; omega))

/-- The reverse order inverts the product of commutators. -/
theorem commutatorWord_rev (c : Fin (2 * g) → F) :
    commutatorWord (c ∘ Fin.rev) = (commutatorWord c)⁻¹ := by
  rw [commutatorWord_eq, commutatorWord_eq, ← commutatorProd_rev, evenTerms_rev, oddTerms_rev]

/-- The inverses of the elements of a free basis form a free basis. -/
theorem exists_basis_inv {ι G : Type*} [Group G] (x : FreeGroupBasis ι G) :
    ∃ x' : FreeGroupBasis ι G, ∀ i, x' i = (x i)⁻¹ := by
  let f : FreeGroup ι →* FreeGroup ι := FreeGroup.lift fun i => (FreeGroup.of i)⁻¹
  have hf : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by simp [f]
  exact ⟨.ofRepr (x.repr.trans (f.toMulEquiv f hf hf)), fun i =>
    x.repr.symm_apply_eq.2 (by simp [f])⟩

/-- The determinant of the exponent sums of the inverses of a basis. -/
theorem det_basisMatrix_inv {x x' : FreeGroupBasis (Fin g) G₁} (hx : ∀ i, x' i = (x i)⁻¹) :
    (basisMatrix x x').det = (-1) ^ g := by
  have h : basisMatrix x x' = -1 := by
    ext i k
    simp [basisMatrix, hx, exponentSum_inv, exponentSum_basis, Matrix.one_apply, Pi.single_apply,
      eq_comm]
  rw [h, det_neg, det_one, mul_one, Fintype.card_fin]

/-- Positively related bases stay so when the first one is listed in the reverse order and the
basis of the first handlebody is replaced by the inverses. -/
theorem isPositiveBasis_rev {c : Fin (2 * g) → F} {x₁ x₁' : FreeGroupBasis (Fin g) G₁}
    {x₂ : FreeGroupBasis (Fin g) G₂} {j₁ : F →* G₁} {j₂ : F →* G₂} (hx : ∀ i, x₁' i = (x₁ i)⁻¹)
    (h : IsPositiveBasis c x₁ x₂ j₁ j₂) : IsPositiveBasis (c ∘ Fin.rev) x₁' x₂ j₁ j₂ := by
  have hy : ∀ γ q, exponentSum x₁' γ q = -exponentSum x₁ γ q := fun γ q => by
    refine (exponentSum_map x₁ x₁' (MonoidHom.id _) γ q).trans ?_
    have : ∀ i, exponentSum x₁' (x₁ i) q = -(Pi.single i 1 : Fin g → ℤ) q := fun i => by
      rw [← inv_inv (x₁ i), ← hx, exponentSum_inv, exponentSum_basis, Pi.neg_apply]
    simp [this, Pi.single_apply]
  have hM : homologyMatrix (c ∘ Fin.rev) x₁' x₂ j₁ j₂ = of fun q s : Fin (2 * g) =>
      (if (q : ℕ) < g then -1 else 1) *
        ((homologyMatrix c x₁ x₂ j₁ j₂).submatrix id Fin.revPerm) q s := by
    ext q s
    by_cases hq : (q : ℕ) < g <;> simp [homologyMatrix, hq, hy]
  have hs : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * g))) : ℤˣ) : ℤ) = (-1) ^ g := by
    refine Int.cast_injective (α := ℝ) ?_
    rw [GarsideBaxter.HigherTeichmuller.sign_revPerm, Nat.choose_two_right, mul_assoc,
      Nat.mul_div_cancel_left _ two_pos, Int.cast_pow, Int.cast_neg, Int.cast_one]
    refine neg_one_pow_congr ?_
    rw [Nat.even_mul, or_iff_left_iff_imp]
    intro h
    rcases g.eq_zero_or_pos with rfl | hg
    · exact .zero
    · exact absurd h (Nat.not_even_iff_odd.2 ⟨g - 1, by omega⟩)
  have hp : ∏ q : Fin (2 * g), (if (q : ℕ) < g then -1 else 1 : ℤ) = (-1) ^ g := by
    rw [Fin.prod_univ_eq_prod_range (fun q => (if q < g then -1 else 1 : ℤ)), two_mul,
      Finset.prod_range_add]
    simp +contextual [Finset.prod_ite_of_true]
  rw [IsPositiveBasis, hM, det_mul_column, det_permute', hp, hs, Int.cast_id, ← mul_assoc,
    ← mul_pow]
  simpa [IsPositiveBasis] using h

end Bases

section Chart

/-- The reflection of three-space in the plane `v 1 = 0` reverses the orientation. -/
theorem exists_reflection : ∃ s : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
    (∀ v, s v = !₂[v 0, -v 1, v 2]) ∧
      (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) s := by
  refine ⟨(ℝ ∙ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection, fun v => ?_,
    Manifold.Orientation.euclidean_reverses_reflection _ (by simp)⟩
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left]; ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {s : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- The reflected chart is adapted to the splitting for the opposite orientation. -/
theorem isDiscChart_reflection (hs : ∀ v, s v = !₂[v 0, -v 1, v 2])
    (hs' : (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) s)
    (h : IsDiscChart o H₁ H₂ ψ) : IsDiscChart (-o) H₁ H₂ (ψ ∘ s) := by
  refine ⟨h.1.comp s.toHomeomorph.isOpenEmbedding, fun v => ?_, fun v => ?_, fun v hv => ?_⟩
  · rw [Function.comp_apply, h.2.1, hs]
    simp
  · rw [Function.comp_apply, h.2.2.1, hs]
    simp
  · obtain ⟨h₁, h₂⟩ := h.2.2.2 (s v) (by simpa [hs] using hv)
    have ht : ContMDiffAt (𝓡 3) (𝓡 3) ∞ s v := s.toContinuousLinearEquiv.contDiff.contMDiff v
    exact ⟨h₁.comp v ht, (Manifold.Orientation.preservesAt_neg_neg_iff.2 h₂).comp (hs' v)
      (h₁.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The reflected chart has the same disc. -/
theorem puncturedSurface_reflection (hs : ∀ v, s v = !₂[v 0, -v 1, v 2]) :
    puncturedSurface H₁ H₂ (ψ ∘ s) = puncturedSurface H₁ H₂ ψ := by
  have : s '' {v | v 2 = 0 ∧ ‖v‖ < 1} = {v | v 2 = 0 ∧ ‖v‖ < 1} := by
    have h : ∀ v, v 2 = 0 ∧ ‖v‖ < 1 → s v 2 = 0 ∧ ‖s v‖ < 1 := fun v hv =>
      ⟨by simpa [hs] using hv.1, by rw [s.norm_map]; exact hv.2⟩
    refine Subset.antisymm (image_subset_iff.2 h) fun v hv => ⟨s v, h v hv, ?_⟩
    rw [hs, hs]
    ext i
    fin_cases i <;> simp
  rw [puncturedSurface, puncturedSurface, image_comp, this]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The reflected chart runs the circle of the disc backwards. -/
theorem boundaryLoop_reflection (hs : ∀ v, s v = !₂[v 0, -v 1, v 2]) (z : Circle) :
    boundaryLoop (ψ ∘ s) z = boundaryLoop ψ z⁻¹ := by
  rw [boundaryLoop, boundaryLoop, Function.comp_apply, hs]
  simp

end Chart

end Casson

end
