import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingMonoid
import Canon.Bridge.Proofs.HigherCat.Morita.FamilyTransfer
import Canon.HigherCat.GammaComplete

/-!
# Symmetric monoidal completions of underlying fold Segal spaces

A finite product condition on a diagram of fold Segal spaces passes to every value-by-value
completion of it, not only to the functorial one.  Hence every value-by-value completion of the
fold Segal spaces underlying a functor from `Γ` with Segal maps weak equivalences is a symmetric
monoidal complete fold Segal space.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_pi_lift_of_isCompletion`
* `HigherCat.Bridge.isSymmetricMonoidalComplete_of_isCompletion_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat.Bridge

variable {n : ℕ}

/-- A finite product condition on a diagram of fold Segal spaces passes to every completion of it,
value by value. -/
theorem isWeakEquivalence_pi_lift_of_isCompletion {J : Type*} [Category J]
    {Z B : J ⥤ NUpleSimplicialSpace.{u} (n + 1)} (i : Z ⟶ B) (hi : ∀ j, IsCompletion (i.app j))
    {j₀ j₁ : J} {ι : Type} [Finite ι] (g : ι → (j₀ ⟶ j₁))
    (hg : ∀ k, IsWeakEquivalence (Pi.lift fun c : ι => (Z.map (g c)).app k))
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun c : ι => (B.map (g c)).app k) := by
  obtain ⟨B₀, i₀, hi₀, hp⟩ := exists_completion_of_isNFoldSegal Z fun j => (hi j).1
  refine (iff_of_isCompletion
    (H := fun X : J ⥤ NUpleSimplicialSpace.{u} (n + 1) =>
      ∀ K, IsWeakEquivalence (Pi.lift fun c : ι => (X.map (g c)).app K))
    (fun f kX kY hf => forall_congr' fun K =>
      isWeakEquivalence_piLift_iff_of_levelwise f kX kY hf g K)
    (𝟙 Z) i (𝟙 Z) i₀ (fun _ _ => isWeakEquivalence_id _) hi (fun _ _ => isWeakEquivalence_id _)
    hi₀).2 (hp j₀ j₁ ι g hg) k

/-- A value-by-value completion of the fold Segal spaces underlying a functor from `Γ` with Kan
levels and Segal maps weak equivalences is symmetric monoidal, with complete values. -/
theorem isSymmetricMonoidalComplete_of_isCompletion_underlyingSegal
    {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (i : Y ⋙ underlyingSegal (n + 1) ⟶ B) (hi : ∀ k, IsCompletion (i.app k))
    (kY : ∀ k K, SSet.KanComplex ((Y.obj k).obj K))
    (hY : ∀ (m : ℕ) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ), IsWeakEquivalence
      (Pi.lift fun β : Fin m => (Y.map (SegalGamma.segalMorphism m β)).app K)) :
    IsSymmetricMonoidalComplete B :=
  ⟨⟨fun k => (hi k).2.1.1, fun m K => isWeakEquivalence_pi_lift_of_isCompletion i hi _
    (isWeakEquivalence_pi_lift_underlyingSegal Y kY _ (hY m)) K⟩, fun k => (hi k).2.1⟩

end HigherCat.Bridge
