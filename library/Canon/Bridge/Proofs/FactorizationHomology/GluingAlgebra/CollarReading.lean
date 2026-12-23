/-
Every factorization homology is read at the collar of a gluing pattern.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingBalanced
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.PatternReading

/-!
# Every factorization homology is read at the collar

The reading of the disk algebra of a balanced braided category has a balanced multiplication
which, on the labels of the action along a collar, is the tensor product at two strips.  So the
module and the distinguished object of the surface of a gluing pattern in any factorization
homology have their reading at a tidy joint.

## Main results

* `FactorizationHomology.Bridge.jointReading_of_moduleOfPattern`: the reading.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [Field k] {A : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- **The reading of any factorization homology** at the collar of a gluing pattern. -/
theorem jointReading_of_moduleOfPattern [IsLocallyFinitelyPresentable.{w} A.carrier]
    (hθ : TensorCat.IsTwist θ) {n : ℕ} (P : Surface.GluingPattern n) :
    haveI := locallyCompactSpace_surface P
    ∀ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
      (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
      (M : Pr.{w, w, w + 1} k) [MonoidalRightAction A.carrier M.carrier] (O : M.carrier),
      ModuleOfPattern θ P 𝔽 F M O → JointReading hθ P M O := by
  intro 𝔽 F M _ O h
  obtain ⟨-, -, hA, ⟨⟨-, hsym, hLKE⟩, hS, -⟩, -, hO⟩ := h
  have := locallyCompactSpace_surface P
  let := balancedBraided hθ
  obtain ⟨K, eB, Q, η₁, η₂, hQ, ⟨he, hl⟩, hmul⟩ :=
    exists_isBalanced_readingMul hS hA (fun _ => rfl)
  exact jointReading_of_labels hθ hsym.1 hA.1 hLKE hS hO Q hQ eB he hl η₁ η₂ hmul

end FactorizationHomology.Bridge

end
