import Canon.Export.Category.ExistsIsInduced.Statements
import Canon.Bridge.Proofs.Export.Category.CentreInduction
import Canon.Bridge.Proofs.Export.Category.SplittingFamily

/-!
# Existence of induced objects in the Drinfeld centre

The proof of `Export.exists_isInduced`.
-/

open CategoryTheory MonoidalCategory Limits

namespace Export

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [HasFiniteBiproducts C]

/-- Every object has an induced object in the centre, carried by the sum of its conjugates, which
restricts to it bijectively on both sides.

Route: the cited construction of induction on the sum of the conjugates by the simple objects is
`Canon.DrinfeldCenter.isInduced_inductionObj`; its universal property on the left is
`Canon.DrinfeldCenter.incl_comp_average` with `IsInduced.average_incl_comp`, and on the right
`Export.CentreInduction.average_comp_proj` with `Canon.DrinfeldCenter.average_comp`. The
hypotheses pass to a splitting family by `Export.isSplittingFamily_of_isBilimit`, and the right
trace to the left trace of the transpose by `Canon.leftQuantumTrace_rightAdjointMate`.
Departures: the centre object carried by the sum is itself induced, so the idempotent that cuts
out the induced object is the identity and no completeness of the centre is needed. -/
theorem exists_isInduced_proved {ι : Type w} [Fintype ι] (s : ι → C)
    (hsimple : ∀ j, CategoryTheory.IsSimpleObject k (s j))
    (horth : ∀ i j, i ≠ j → ∀ f : s i ⟶ s j, f = 0)
    (hdecomp : ∀ A : C, ∃ (n : ℕ) (idx : Fin n → ι) (b : Bicone fun a => s (idx a)),
      Nonempty b.IsBilimit ∧ Nonempty (A ≅ b.pt))
    (u : ι) (hu : Nonempty (s u ≅ 𝟙_ C)) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (ψ : ∀ j, s j ≅ (((s j)ᘁ)ᘁ : C)) (δ : ι → k)
    (hδ : ∀ j, CategoryTheory.MonoidalCategory.leftQuantumTrace (rightAdjointMate (ψ j).inv) =
      δ j • 𝟙 (𝟙_ C))
    (hδ0 : ∀ j, δ j ≠ 0)
    (hδu : δ u • CategoryTheory.MonoidalCategory.leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C)) (X : C) :
    ∃ (Y : Center C) (i : X ⟶ Y.1) (p : Y.1 ⟶ X), i ≫ p = 𝟙 X ∧
      Center.IsInducedObject Y i ∧ Center.IsCoinducedObject Y p ∧
      Nonempty (Y.1 ≅ ⨁ fun j => (s j ⊗ X) ⊗ ((s j)ᘁ : C)) := by
  obtain ⟨e⟩ := hu
  have hne : ∀ j, 𝟙 (s j) ≠ 0 := fun j h0 => one_ne_zero ((hsimple j).1 (a₁ := (1 : k)) (a₂ := 0)
    (by simp only [map_one, map_zero]; exact h0))
  exact CentreInduction.exists_inducedObject
    (isSplittingFamily_of_isBilimit hne (fun j => exists_smul_of_bijective (hsimple j)) horth
      hdecomp) e ψ δ h1
    (fun j => (Canon.leftQuantumTrace_rightAdjointMate (ψ j).inv).symm.trans (hδ j)) hδ0 hδu X

end Export
