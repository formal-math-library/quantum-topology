/-
The hat homology of two glued manifolds as morphisms of their type D structures.
-/
import Canon.Lemmas.BorderedFloer.LoopExchange.Twist
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.Invariants
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.Pairing

/-!
# The pairing theorem with morphisms

Let two manifolds be glued along their boundary tori so that the parametrisations of the tori agree.
The second one then has, for the glued manifold, the opposite of the orientation that its
parametrisation gives it.  The hat homology of the glued manifold is the homology of the complex of
morphisms between the two type D structures.

## Main results

* `Checks.MorphismPairing.isHatHomology_morphismDiff`
-/

open scoped Manifold ContDiff
open Set Topology BorderedFloer BorderedFloer.CodeGluing BorderedFloer.CurvePairing
open BorderedFloer.CurveExistence (isHomotopyEquivalent_symm isHomotopyEquivalent_trans)
open BorderedFloer.LoopExchange (isCFD_comp_swap isHomotopyEquivalent_dual_dual)
open FloerTheory.BorderedUniqueness
open FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness

noncomputable section

namespace Checks.MorphismPairing

variable {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanHalfSpace 3) M₁] [IsManifold (𝓡∂ 3) ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [T2Space M₂]
  [ChartedSpace (EuclideanHalfSpace 3) M₂] [IsManifold (𝓡∂ 3) ∞ M₂]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] {φ₁ : ℝ × ℝ → M₁} {φ₂ : ℝ × ℝ → M₂}
  {i₁ : M₁ → Y} {i₂ : M₂ → Y}

/-- **The hat homology of two glued manifolds is that of the morphisms** between their type D
structures, if the gluing matches the parametrisations of the boundaries. -/
theorem isHatHomology_morphismDiff (ho₁ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₁))
    (ho₂ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₂)) (hi₁ : IsEmbedding i₁) (hi₂ : IsEmbedding i₂)
    (hY : range i₁ ∪ range i₂ = univ) (hglue : ∀ x y, i₁ x = i₂ y ↔ ∃ u, x = φ₁ u ∧ y = φ₂ u)
    {n₁ n₂ : ℕ} {N₁ : TypeD (Fin n₁)} {N₂ : TypeD (Fin n₂)}
    (h₁ : IsCFD ((𝓡∂ 3).boundary M₁) φ₁ N₁) (h₂ : IsCFD ((𝓡∂ 3).boundary M₂) φ₂ N₂) :
    HeegaardFloer.IsHatHomology Y (homology (morphismDiff N₂ N₁)) := by
  have h₃ := isCFD_comp_swap h₂
  have := h₃.1.compactSpace
  obtain ⟨H₁, γ₁, m₁, p₁, edge₁, low₁, up₁, P₁, X₁, hr₁, hn₁, ha₁, hi₁', hδ₁, hX₁⟩ :=
    exists_niceRepresentation (exists_niceStructure ho₁ h₁)
  obtain ⟨H₂, γ₂, m₂, p₂, edge₂, low₂, up₂, P₂, X₂, hr₂, hn₂, ha₂, hi₂', hδ₂, hX₂⟩ :=
    exists_niceRepresentation (exists_niceStructure ho₂ h₃)
  have hnice₁ : IsNice X₁ := isNice_of_isLoopCode hr₁.loopCode hr₁.up_edge hδ₁
  have hnice₂ : IsNice X₂ := isNice_of_isLoopCode hr₂.loopCode hr₂.up_edge hδ₂
  refine isHatHomology_of_representations h₁.1 h₃.1 hi₁ hi₂ hY (fun x y => ?_) hr₁ hn₁ ha₁ hr₂ hn₂
    (fun n hn _ => ha₂ n hn) hδ₁ hi₁' hδ₂ hi₂' _ ?_
  · rw [hglue]
    exact ⟨fun ⟨u, hx, hy⟩ => ⟨u.swap, hx, hy⟩, fun ⟨u, hx, hy⟩ => ⟨u.swap, hx, hy⟩⟩
  · rw [finrank_glueHomology_comm hnice₁ hnice₂, finrank_glueHomology_eq_dual_morphisms
      (fun _ _ _ _ h h' => isHomotopyEquivalent_of_isCFD ho₂ h h') hr₂
      (fun N' hδ hi => isCFD_diagonal h₃.1 hr₂ hδ hi) hi₂' hδ₂ h₃ hX₂ hnice₁]
    exact finrank_morphismHomology_eq (isHomotopyEquivalent_trans
      (isHomotopyEquivalent_symm (isHomotopyEquivalent_dual_dual N₂))
      (CurveTwist.isHomotopyEquivalent_dual hX₂)) hX₁

end Checks.MorphismPairing

end
