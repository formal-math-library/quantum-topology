/-
The group of a closed surface has no torsion, so its discrete faithful representations are
cocompact.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.Surface.PlanarHomotopy
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.GroupTheory.SurfaceGroupPairs

/-!
# A hyperbolic structure on a closed surface is cocompact

The groups of closed orientable surfaces are residually free, hence torsion-free, so cocompactness
from second homology applies to every discrete faithful representation in `PSL(2, ℝ)`.

## Main results

* `GarsideBaxter.Fuchsian.isMulTorsionFree_fundamentalGroup`
* `GarsideBaxter.Fuchsian.exists_isCompact_cover_of_isDiscreteFaithful`
-/

open scoped MatrixGroups

namespace GarsideBaxter.Fuchsian

/-- The fundamental group of a closed surface is torsion-free. -/
theorem isMulTorsionFree_fundamentalGroup {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (x₀ : S) : IsMulTorsionFree (FundamentalGroup S x₀) := by
  have hT : Surface.IsOfType (Surface.standard g) g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  obtain ⟨f⟩ := hS.nonempty_homotopyEquiv hT rfl
  obtain ⟨e⟩ := hT.nonempty_mulEquiv_surfaceGroup (f x₀)
  have : IsMulTorsionFree (Canon.CharacterVariety.CharacterRigidity.SurfaceGroup g) :=
    Canon.isMulTorsionFree_of_residuallyFree fun _ hw =>
      Canon.SurfaceWord.exists_hom_freeGroup_orientableWord g hw
  let e' := (FundamentalGroup.mulEquivOfHomotopyEquiv f x₀).trans e
  exact e'.injective.isMulTorsionFree e'.toMonoidHom

/-- **A hyperbolic structure on a closed surface is cocompact.** -/
theorem exists_isCompact_cover_of_isDiscreteFaithful {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x₀ : S)
    (ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)) (h₀ : FockGoncharov.IsDiscreteFaithful ρ₀) :
    ∃ C : Set SL(2, ℝ), IsCompact C ∧ ∀ e : SL(2, ℝ),
      ∃ (γ : FundamentalGroup S x₀) (M c : SL(2, ℝ)),
        c ∈ C ∧ (M : PSL(2, ℝ)) = ρ₀ γ ∧ e = M * c :=
  have := isMulTorsionFree_fundamentalGroup hS x₀
  exists_isCompact_cover_of_surface hS hg x₀ ρ₀ h₀.1 h₀.2

end GarsideBaxter.Fuchsian
