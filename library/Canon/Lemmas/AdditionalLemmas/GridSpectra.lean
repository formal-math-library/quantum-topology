import Canon.Lemmas.AdditionalLemmas.DelayedSpectrum
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraLimits
import Canon.Lemmas.InfinityCat.Limits.PullbackDiagrams

/-!
# `Ω^∞` keeps cartesian squares

Spectrum objects on the grid have the limits that are taken vertex by vertex, so the value of a
spectrum object at a vertex of the grid, `Ω^∞` among them, takes cartesian squares to cartesian
squares.

See more: Lurie, *Higher algebra*, Section 1.4.2.

## Main results

* `AdditionalLemmas.preservesCartesianSquares_omegaInfty`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace AdditionalLemmas

variable {C : SSet.{u}}

/-- The value of a diagram at a vertex is final if the value of the evaluation there is. -/
theorem isHomTerminal_evalAt_iff {K : SSet.{u}} (F : ((ihom K).obj C) _⦋0⦌) (k : K _⦋0⦌) :
    IsHomTerminal C ((evalAt C k).app _ F) ↔ IsHomTerminal C ((homOfVertex F).app _ k) := by
  rw [evalAt_app_eq_homOfVertex_app]

variable [Quasicategory C]

/-- Spectrum objects, by their final objects and pullback squares. -/
theorem spectrumObjects_eq_pullbackDiagrams : spectrumObjects C = pullbackDiagrams
    {v | ∃ i j : ℤ, i ≠ j ∧ nerveEquiv.symm ⟨(i, j)⟩ = v}
    (Set.range fun i => squareCube ≫ nerveMap (diagSquare i).monotone.functor) C := by
  refine Subfunctor.ext (funext fun n => Set.ext fun s => forall_congr' fun f => ?_)
  change (∀ i j, _) ∧ (∀ i, _) ↔ (∀ t ∈ _, _) ∧ ∀ q ∈ _, _
  simp only [Set.forall_mem_range, isHomTerminal_evalAt_iff, isCartesianCube_iff_isPullbackSquare,
    Category.assoc]
  exact and_congr_left' ⟨fun h _ ⟨i, j, hij, e⟩ => e ▸ h i j hij,
    fun h i j hij => h _ ⟨i, j, hij, rfl⟩⟩

/-- **`Ω^∞` keeps cartesian squares.** -/
theorem preservesCartesianSquares_omegaInfty
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    {t : C _⦋0⦌} (ht : IsHomTerminal C t) : PreservesCartesianSquares (omegaInfty C) := by
  have : Quasicategory (spectrumObjects C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  intro q hq
  rw [isCartesianCube_iff_isPullbackSquare] at hq ⊢
  rw [← Category.assoc, omegaInfty]
  generalize squareCube ≫ q = z at hq ⊢
  revert z
  rw [spectrumObjects_eq_pullbackDiagrams]
  exact fun z hz => (isPullbackSquare_pullbackDiagrams_iff hC ⟨t, ht⟩ z).1 hz _

end AdditionalLemmas
