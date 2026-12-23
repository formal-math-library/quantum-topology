/-
Hyperbolic structures on a closed surface.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov.Proofs.Cocompact
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.BoundaryOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Orientation
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.Positive

/-!
# Hyperbolic structures on a closed surface

For the group of a closed surface of positive genus every discrete faithful representation in
`PSL₂(ℝ)` is cocompact.  Hence positivity does not depend on the hyperbolic structure, positive
representations are reductive, and a discrete faithful representation in `PGL₂(ℝ)` lies in
`PSL₂(ℝ)` as soon as one hyperbolic structure exists.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isCocompactRep_fundamentalGroup`
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_iff_of_isDiscreteFaithful`
* `GarsideBaxter.HigherTeichmuller.isAdReductive_of_isPositiveRep_fundamentalGroup`
* `GarsideBaxter.HigherTeichmuller.exists_pslToPGL_comp_eq_fundamentalGroup`
-/

open FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- A hyperbolic structure on a closed surface is cocompact. -/
theorem isCocompactRep_fundamentalGroup (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x₀ : S)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) :
    IsCocompactRep ρ₀ := by
  obtain ⟨C, hC, hcov⟩ :=
    Fuchsian.exists_isCompact_cover_of_isDiscreteFaithful hS hg x₀ ρ₀ h₀
  refine ⟨C, hC, fun e => ?_⟩
  obtain ⟨γ, M, c, hc, hM, rfl⟩ := hcov e
  exact ⟨γ, M, hM, by rwa [inv_mul_cancel_left]⟩

/-- The group of a closed surface is finitely generated. -/
theorem groupFG_fundamentalGroup (hS : Surface.IsOfType S g 0 0) (x₀ : S) :
    Group.FG (FundamentalGroup S x₀) := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  have : Group.FG (Surface.surfaceGroup g) :=
    Group.fg_iff.2 ⟨_, PresentedGroup.closure_range_of _, Set.finite_range _⟩
  exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

/-- The group of a closed surface of positive genus is not trivial. -/
theorem nontrivial_fundamentalGroup (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x₀ : S) :
    Nontrivial (FundamentalGroup S x₀) := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  let f : Surface.surfaceGroup g →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) fun w hw => by
      rw [Set.mem_singleton_iff.1 hw]
      simp [Surface.surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def]
  refine ⟨e.symm (PresentedGroup.of (Sum.inl ⟨0, hg⟩)), 1, fun h => ?_⟩
  rw [e.symm.map_eq_one_iff] at h
  simpa [f] using congrArg f h

/-- Positivity does not depend on the hyperbolic structure of a closed surface. -/
theorem isPositiveRep_iff_of_isDiscreteFaithful (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (x₀ : S) {ρ₀ ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    (h₁ : IsDiscreteFaithful ρ₁) {m : ℕ} (ρ : FundamentalGroup S x₀ →* RealPGL m) :
    IsPositiveRep ρ₀ ρ ↔ IsPositiveRep ρ₁ ρ :=
  isPositiveRep_congr h₀ (isCocompactRep_fundamentalGroup hS hg x₀ h₀) h₁
    (isCocompactRep_fundamentalGroup hS hg x₀ h₁) ρ

/-- A positive representation of the group of a closed surface is reductive. -/
theorem isAdReductive_of_isPositiveRep_fundamentalGroup (hS : Surface.IsOfType S g 0 0)
    (hg : 1 ≤ g) (x₀ : S) {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {m : ℕ} {ρ : FundamentalGroup S x₀ →* RealPGL m} (hρ : IsPositiveRep ρ₀ ρ) :
    IsAdReductive ρ := by
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_fundamentalGroup hS hg x₀ h₀
  have := Fuchsian.isMulTorsionFree_fundamentalGroup hS x₀
  have := groupFG_fundamentalGroup hS x₀
  have := nontrivial_fundamentalGroup hS hg x₀
  exact isAdReductive_of_isPositiveRep h₀ hC hcov (fun _ h => (isOfFinOrder_iff_eq_one _).1 h) hρ

/-- A discrete faithful representation in `PGL₂(ℝ)` of the group of a closed surface lies in
`PSL₂(ℝ)`, given one hyperbolic structure. -/
theorem exists_pslToPGL_comp_eq_fundamentalGroup (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (x₀ : S) (ρ : FundamentalGroup S x₀ →* RealPGL 2) (h₀ : IsDiscreteFaithful ρ)
    {ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₁ : IsDiscreteFaithful ρ₁) :
    ∃ ρ' : FundamentalGroup S x₀ →* PSL(2, ℝ), pslToPGL.comp ρ' = ρ ∧ IsDiscreteFaithful ρ' := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  have := Fuchsian.isMulTorsionFree_fundamentalGroup hS x₀
  exact exists_pslToPGL_comp_eq_of_mulEquiv hg e ρ h₀ ρ₁ h₁

end GarsideBaxter.HigherTeichmuller
