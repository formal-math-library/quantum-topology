/-
Right adjoints of the arrows between 1-morphisms of a part.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.PartTransfer
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.SimpleBasis
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain

/-!
# Adjoint arrows of a part

In characteristic zero an arrow between 1-morphisms of a part is, along the transfer of semisimple
bimodule functors, the image of a bimodule functor, so it has a right adjoint.

## Main results

* `FusionFieldTheory.Boundary.exists_rightAdjoint_part`: **right adjoints in a part.**
-/

open CategoryTheory Bicategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat
open Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Boundary

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D) {F : Set (EdgeClasses A)}
  (hF : F ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  {x y : (D.obj (1 : ℕ)).Obj} (hX : IsCompleteNFoldSegal ((D.obj (1 : ℕ)).homSpace x y))

include P hD hF hι in
/-- **Right adjoints in a part.** Every arrow between 1-morphisms of the part has a right
adjoint. -/
theorem exists_rightAdjoint_part {c c' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    (f : pt hX c ⟶ pt hX c') :
    ∃ g : pt hX c' ⟶ pt hX c, Nonempty (Bicategory.Adjunction f g) := by
  obtain ⟨C, E, q, hC, hE, hq, ⟨Φ⟩⟩ := exists_transfer_part P hD hF hι hX ![c, c']
  have := fun i => hq i
  have : ∀ i j, Limits.HasKernels (q i ⟶ q j) := fun i j => hasKernels_hom hC hE
  have : ∀ i j, SplitMonoCategory (q i ⟶ q j) := fun i j => splitMonoCategory_hom hC hE
  obtain ⟨r, ⟨adj⟩⟩ := FinBimodCat.exists_rightAdjoint_of_isSemisimple
    ((Φ.equiv 0 1).inverse.obj f)
  obtain ⟨a⟩ := Φ.nonempty_adjunction
    (fun i j => (exists_simpleBasis_functorCategory hC hE).some) (i₀ := 0) (j₀ := 1)
    (fun y a => FinBimodCat.exists_leftAdjoint_of_isSemisimple _) adj
  exact ⟨Φ.obj r, ⟨a.ofIsoLeft ((Φ.equiv 0 1).counitIso.app f)⟩⟩

end FusionFieldTheory.Boundary
