import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TriangularAtlas

/-!
# The atlas of the double cosets of the unipotent radical with independent parameters

On two charts the double cosets of the unipotent radical have an atlas whose parameters are the
first cohomology of the lines of the generators.  Its fibres are the sections of these lines.

## Main result

* `HopfAlgebra.BorelTorus.hasAtlas_radicalCospan`
-/

noncomputable section

universe u

open TensorProduct PositiveGradedBialgebra BunUnipotent
open Multiplicative (ofAdd)

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X]
  (P : BorelTorus k H X) [P.radical.IsHopfIdeal k]

/-- **The double cosets of the unipotent radical have an atlas with independent parameters**: one
for each class in the first cohomology of the lines of the generators. -/
theorem hasAtlas_radicalCospan {deg : X →+ ℤ} {I : Type u} [Fintype I]
    (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (t : Multiplicative X →* R)
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ (t (ofAdd (G.degree i)))))]
    [∀ i, FiniteDimensional k
      (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t (ofAdd (G.degree i)))))] :
    (P.radicalCospan a₀ a₁ t).HasAtlas
      (∑ i, Module.finrank k (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t (ofAdd (G.degree i))))))
      (∑ i, Module.finrank k (LinearMap.ker (lineDifference a₀ a₁ (t (ofAdd (G.degree i)))))) := by
  classical
  let V (i : I) := LinearMap.range (lineDifference a₀ a₁ (t (ofAdd (G.degree i))))
  let n (i : I) := Module.finrank k (R ⧸ V i)
  let b (i : I) : Module.Basis (Fin (n i)) k (R ⧸ V i) := Module.finBasis k _
  choose c hc using fun x : Σ i, Fin (n i) ↦ (V x.1).mkQ_surjective (b x.1 x.2)
  obtain ⟨r, hr, ⟨e⟩⟩ : ∃ r, ∑ i, n i = r ∧ Nonempty ((Σ i, Fin (n i)) ≃ Fin r) :=
    ⟨_, rfl, ⟨Fintype.equivFinOfCardEq (by simp)⟩⟩
  have h : ∃ N, N + ∑ i, n i = r + ∑ i, Module.finrank k (LinearMap.ker
      (lineDifference a₀ a₁ (t (ofAdd (G.degree i))))) ∧ (P.radicalCospan a₀ a₁ t).IsAtlas
        (fun A v ↦ (G.pointsEquiv (R := R ⊗[k] A) hA).symm fun i ↦
          ∑ j, c ⟨i, j⟩ ⊗ₜ[k] v (e ⟨i, j⟩)) N := by
    refine P.exists_isAtlas_of_triangular G hA a₀ a₁ t (fun j ↦ (e.symm j).1)
      (fun j ↦ c (e.symm j)) (fun i ↦ ?_) _ (fun f v ↦ ?_) fun A v v' i _ ↦ ?_
    · refine top_le_iff.1 ((b i).span_eq.ge.trans (Submodule.span_mono ?_))
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨e ⟨i, j⟩, by simp⟩, (?_ : (V i).mkQ (c (e.symm (e ⟨i, j⟩))) = b i j)⟩
      rw [e.symm_apply_apply]
      exact hc ⟨i, j⟩
    · refine G.ext_coord hA fun i ↦ (G.coord_pointsMap _ _ _).trans ?_
      rw [G.coord_pointsEquiv_symm, G.coord_pointsEquiv_symm]
      exact map_sum _ _ _
    · rw [G.coord_pointsEquiv_symm, G.coord_pointsEquiv_symm, ← Finset.sum_sub_distrib,
        Finset.sum_filter, ← e.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single i]
      · simp only [e.symm_apply_apply, if_true, tmul_sub]
      · intro j hj
        simp [hj]
  obtain ⟨N, hN, h⟩ := h
  rw [hr, add_comm, add_right_inj] at hN
  exact hr ▸ hN ▸ ⟨_, h⟩

end HopfAlgebra.BorelTorus

end
