/-
The positive component of a closed surface is a cell.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive.Proofs.Transport
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.CellContinuity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Coordinates
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.GapCell
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.ModelExists
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Presentation

/-!
# The positive component of a closed surface is a cell

The group of a closed surface of genus at least two is that of a polygon model, which is a
hyperbolic structure.  The coordinates of the polygon identify the positive representations, up to
conjugation, with a Euclidean space; so in every space of conjugacy classes that contains them
their classes form one component, which is a cell.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_isDiscreteFaithful_fundamentalGroup`
* `GarsideBaxter.HigherTeichmuller.connectedComponent_isPositiveRep_fundamentalGroup`
-/

open FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

/-- The group of a closed surface of genus at least two has a discrete faithful representation in
`PSL₂(ℝ)`. -/
theorem exists_isDiscreteFaithful_fundamentalGroup {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S) :
    ∃ ρ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsDiscreteFaithful ρ := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_symmetricWord hS
    (n := 2 * (g - 2) + 3) (by omega) x₀
  obtain ⟨M⟩ := nonempty_polygonModel (g - 2)
  exact ⟨_, isDiscreteFaithful_comp_mulEquiv M.isDiscreteFaithful e⟩

/-- **The component of positive representations is a cell.** -/
theorem connectedComponent_isPositiveRep_fundamentalGroup {S : Type*} [TopologicalSpace S]
    {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S) {m : ℕ} (hm : 2 ≤ m)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {P : (FundamentalGroup S x₀ →* RealPGL m) → Prop} (hP : ∀ ρ, IsPositiveRep ρ₀ ρ → P ρ)
    (ρ : FundamentalGroup S x₀ →* RealPGL m) (hρ : IsPositiveRep ρ₀ ρ) :
    (∀ σ (h : P σ), conjClass σ h ∈ connectedComponent (conjClass (P := P) ρ (hP ρ hρ)) ↔
        IsPositiveRep ρ₀ σ) ∧
      Nonempty (connectedComponent (conjClass (P := P) ρ (hP ρ hρ)) ≃ₜ
        EuclideanSpace ℝ (Fin ((m ^ 2 - 1) * (2 * g - 2)))) := by
  obtain ⟨r, rfl⟩ : ∃ r, g = r + 2 := ⟨g - 2, by omega⟩
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_symmetricWord hS
    (n := 2 * r + 3) (by omega) x₀
  obtain ⟨M⟩ := nonempty_polygonModel r
  obtain ⟨E⟩ := nonempty_cellParam_homeomorph (r := r) hm
  have : ConnectedSpace (CellParam r m) := E.symm.surjective.connectedSpace E.symm.continuous
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_fundamentalGroup hS (by omega) x₀
    (isDiscreteFaithful_comp_mulEquiv M.isDiscreteFaithful e)
  have := Fuchsian.isMulTorsionFree_fundamentalGroup hS x₀
  have htf : ∀ γ : CellGroup r, IsOfFinOrder γ → γ = 1 := fun γ h => e.symm.map_eq_one_iff.1
    ((isOfFinOrder_iff_eq_one _).1 (e.symm.toMonoidHom.isOfFinOrder h))
  obtain ⟨coord, hcoord, hinv, hright, hleft⟩ :=
    exists_cellCoord (M := M) (m := m) (show 0 < m by omega) hC
      (fun a => by obtain ⟨γ, h⟩ := hcov a; exact ⟨e γ, h⟩) htf
  obtain ⟨hmem, ⟨f⟩⟩ := connectedComponent_isPositiveRep_of_mulEquiv hS (by omega) x₀ e
    M.isDiscreteFaithful cellHom (continuous_cellHom (show 0 < m by omega)) coord hcoord hinv hright
    hleft h₀ hP ρ hρ
  rw [show 2 * (r + 2) - 2 = 2 * r + 2 by omega]
  exact ⟨hmem, ⟨f.trans E⟩⟩

end GarsideBaxter.HigherTeichmuller
