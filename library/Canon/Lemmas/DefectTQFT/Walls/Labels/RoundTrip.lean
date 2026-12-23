/-
Algebras over the pair are read back from their algebras of bimodules.
-/
import Canon.DefectTQFT.Walls.LabelAlgebra
import Canon.Lemmas.DefectTQFT.Walls.Labels.SymmetryCriterion

/-!
# The round trip of labels

* `DefectTQFT.Walls.underlyingAlgebra_labelObj`: an algebra over the pair is the algebra under its
  algebra of bimodules.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

omit [BraidedCategory E] [IsIdempotentComplete E] in
/-- Frobenius structures with the same four maps are equal. -/
theorem frobeniusObj_ext {X : E} {f g : FrobeniusObj X}
    (h1 : f.toMonObj.one = g.toMonObj.one) (h2 : f.toMonObj.mul = g.toMonObj.mul)
    (h3 : f.toComonObj.counit = g.toComonObj.counit)
    (h4 : f.toComonObj.comul = g.toComonObj.comul) : f = g := by
  obtain @⟨@⟨η₁, μ₁, _, _, _⟩, @⟨ε₁, Δ₁, _, _, _⟩, _, _⟩ := f
  obtain @⟨@⟨η₂, μ₂, _, _, _⟩, @⟨ε₂, Δ₂, _, _, _⟩, _, _⟩ := g
  subst h1 h2 h3 h4
  rfl

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- Algebras over the pair on one object with the same Frobenius structure and actions are
equal. -/
theorem frobeniusAlgebraOver_ext {F G : FrobeniusAlgebraOver A B} (h : F.obj = G.obj)
    (h1 : HEq F.frobenius G.frobenius) (h2 : HEq F.bimodule G.bimodule) : F = G := by
  obtain @⟨X, fX, bX, _, _, _, _⟩ := F
  obtain @⟨Y, fY, bY, _, _, _, _⟩ := G
  cases h
  cases h1
  cases h2
  rfl

/-- An algebra over the pair is read back from its algebra of bimodules. -/
theorem underlyingAlgebra_labelObj (F : FrobeniusAlgebraOver A B) :
    letI := labelFrobeniusObj hA hB F
    underlyingAlgebra hA hB (labelObj hA hB F) = F := by
  let := labelFrobeniusObj hA hB F
  refine frobeniusAlgebraOver_ext rfl (heq_of_eq (frobeniusObj_ext ?_ ?_ ?_ ?_)) HEq.rfl
  · exact pairUnitElement_labelUnit F
  · exact proj_labelMul (hA := hA) (hB := hB) F
  · exact labelCounit_comp_pairUnitCounit F
  · exact labelComul_incl hA hB F

end DefectTQFT.Walls
