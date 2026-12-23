import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion
import Canon.CraneYetter.Proofs.ConjectureProofs.StrictModel
import Canon.CraneYetter.Statements
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.FramedTheory
import Canon.PrTensor.Presentation.Proofs.CompactFunctors

/-!
# The framed field theory of a pre-modular category

The conjecture of Brochier, Jordan and Snyder is about an oriented upgrade of the framed field
theory of a pre-modular category. These are the clauses of its statement that come before the
upgrade: `BrFus` has a model that is strict at the unit, and in every such model the
ind-completion of a pre-modular category is the value at the point of one framed field theory.

## Main results

* `FurtherProofs.CraneYetter.exists_model`
* `FurtherProofs.CraneYetter.exists_framedTheory`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace FurtherProofs.CraneYetter

variable {k : Type} [Field k]

/-- The fourth clause, first half: the sub-4-category `BrFus` has a model with a presentation
strict at the unit. -/
theorem exists_model [CharZero k] (S : PrTensor.SubBrTens k) (hS : S.IsBrFus) :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4,
      IsSymmetricMonoidalComplete B ∧
        ∃ Q : PrTensor.BrTensPresentation S B,
          PrTensor.BrTensPresentation.IsStrictAtUnit Q := by
  obtain ⟨-, -, h⟩ :=
    PrTensor.exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals_proved k
  obtain ⟨⟨B, hB, ⟨Q⟩⟩, -⟩ := h S hS
  exact ⟨B, hB, exists_isStrictAtUnit Q⟩

/-- The ind-completion of a braided fusion category is an object of `BrFus`. -/
theorem obj_of_isIndCompletion {S : PrTensor.SubBrTens k} (hS : S.IsBrFus) {C : Type 1}
    [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [TensorCat.IsFusion k C] (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) [I.Braided]
    [I.Additive] [I.Linear k] (hI : PrTensor.IsIndCompletion I) : S.obj X :=
  (hS.2.1 X).2 ((BraidedDualizability.Closure.isObj_iff X).2
    (BraidedDualizability.Invertible.isBraidedFusion X I hI))

/-- In every model of `BrFus` the ind-completion of a braided fusion category is the value at the
point of a framed field theory, unique up to a path. -/
theorem exists_framedTheory [CharZero k] {S : PrTensor.SubBrTens k} (hS : S.IsBrFus)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4} (hB : IsSymmetricMonoidalComplete B)
    (Q : PrTensor.BrTensPresentation S B) {C : Type 1}
    [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [TensorCat.IsFusion k C] (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) [I.Braided]
    [I.Additive] [I.Linear k] (hI : PrTensor.IsIndCompletion I) :
    ∃ (hX : S.obj X) (Z₀ : (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).Obj),
      IsEquivalentObj (B.obj (1 : ℕ))
        ((HigherBord.PBordFrGamma.evalPoint 4 B).app (op ⦋0⦌) Z₀) (Q.obj ⟨X, hX⟩) ∧
      ∀ Z₁ : (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).Obj,
        IsEquivalentObj (B.obj (1 : ℕ))
            ((HigherBord.PBordFrGamma.evalPoint 4 B).app (op ⦋0⦌) Z₁) (Q.obj ⟨X, hX⟩) →
          SSet.π₀.mk (X := (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).core) Z₁ =
            SSet.π₀.mk (X := (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).core) Z₀ := by
  obtain ⟨-, -, h⟩ :=
    PrTensor.exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals_proved k
  obtain ⟨-, hd⟩ := h S hS
  have hX := obj_of_isIndCompletion hS X I hI
  have hx : IsFullyDualizable B (Q.obj ⟨X, hX⟩) :=
    ⟨B, 𝟙 B, Q.obj ⟨X, hX⟩, hB.1, hd B hB ⟨Q⟩,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 (1 : ℕ)) _ _).2 rfl⟩
  obtain ⟨Z₀, hZ₀⟩ := FusionFieldTheory.exists_framedTheory_of_isFullyDualizable
    (n := 4) (by norm_num) hB hx
  have hc := isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 (1 : ℕ))
  exact ⟨hX, Z₀, hZ₀, fun Z₁ hZ₁ =>
    FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj (by norm_num) hB Z₁ Z₀
      ((hc _ _).2 (((hc _ _).1 hZ₁).trans ((hc _ _).1 hZ₀).symm))⟩

end FurtherProofs.CraneYetter
