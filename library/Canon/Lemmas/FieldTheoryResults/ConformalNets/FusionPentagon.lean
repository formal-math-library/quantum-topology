/-
The pentagon of the associator of fusion of defects.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Associator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusedHom

/-!
# The pentagon of the associator of fusion of defects

A normal homomorphism out of a fusion is determined on the images of the fused defects. So there
is at most one associator, and the pentagon holds: the two composites of associators from one
bracketing of four defects to the opposite one agree on the images of the four.

## Main results

* `FieldTheoryResults.ConformalNets.isAssociator_unique`: an associator is unique.
* `FieldTheoryResults.ConformalNets.associator_pentagon`: the pentagon, as an equality of isomorphisms.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B C N M : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {G : BicolouredNet C N}
  {F : BicolouredNet A C} {F' : BicolouredNet B N} {P Q : BicolouredNet A N}

/-- **The associator is unique.** -/
theorem isAssociator_unique {φ : BicolouredNet.Fusion D E F} {a : BicolouredNet.Fusion F G P}
    {ψ : BicolouredNet.Fusion E G F'} {b : BicolouredNet.Fusion D F' Q}
    {α β : DefectIso P Q} (hα : BicolouredNet.IsAssociator φ a ψ b α)
    (hβ : BicolouredNet.IsAssociator φ a ψ b β) : α = β :=
  defectIso_ext fun I => hom_ext_tripleFusion φ a (fun x => ((hα I).1 x).trans ((hβ I).1 x).symm)
    (fun y => ((hα I).2.1 y).trans ((hβ I).2.1 y).symm)
    fun z => ((hα I).2.2 z).trans ((hβ I).2.2 z).symm

section Pentagon

variable {D₁ : BicolouredNet A B} {D₂ : BicolouredNet B C} {D₃ : BicolouredNet C N}
  {D₄ : BicolouredNet N M} {F₁₂ : BicolouredNet A C} {F₂₃ : BicolouredNet B N}
  {F₃₄ : BicolouredNet C M} {L R : BicolouredNet A N} {L' R' : BicolouredNet B M}
  {P₁ P₂ P₃ P₄ P₅ : BicolouredNet A M}
  {φ₁₂ : BicolouredNet.Fusion D₁ D₂ F₁₂} {φ₂₃ : BicolouredNet.Fusion D₂ D₃ F₂₃}
  {φ₃₄ : BicolouredNet.Fusion D₃ D₄ F₃₄} {fL : BicolouredNet.Fusion F₁₂ D₃ L}
  {fR : BicolouredNet.Fusion D₁ F₂₃ R} {gL : BicolouredNet.Fusion F₂₃ D₄ L'}
  {gR : BicolouredNet.Fusion D₂ F₃₄ R'} {p₁ : BicolouredNet.Fusion L D₄ P₁}
  {p₂ : BicolouredNet.Fusion F₁₂ F₃₄ P₂} {p₃ : BicolouredNet.Fusion D₁ R' P₃}
  {p₄ : BicolouredNet.Fusion R D₄ P₄} {p₅ : BicolouredNet.Fusion D₁ L' P₅}
  {α₁₂₃ : DefectIso L R} {α₂₃₄ : DefectIso L' R'}
  {α₁ : DefectIso P₁ P₂} {α₂ : DefectIso P₂ P₃} {α₄ : DefectIso P₄ P₅}
  {κ₁ : DefectIso P₁ P₄} {κ₅ : DefectIso P₅ P₃}

/-- **The pentagon.** For four defects the two associators through `(D₁ ⊛ D₂) ⊛ (D₃ ⊛ D₄)` and
the three through `(D₁ ⊛ (D₂ ⊛ D₃)) ⊛ D₄`, the outer two fused with identities, compose to the
same isomorphism. -/
theorem associator_pentagon (h₁ : BicolouredNet.IsAssociator fL p₁ φ₃₄ p₂ α₁)
    (h₂ : BicolouredNet.IsAssociator φ₁₂ p₂ gR p₃ α₂)
    (h₁₂₃ : BicolouredNet.IsAssociator φ₁₂ fL φ₂₃ fR α₁₂₃)
    (h₄ : BicolouredNet.IsAssociator fR p₄ gL p₅ α₄)
    (h₂₃₄ : BicolouredNet.IsAssociator φ₂₃ gL φ₃₄ gR α₂₃₄)
    (hκ₁ : ∀ I, (∀ x, κ₁.hom I (p₁.left I x) = p₄.left I (α₁₂₃.hom I.leftPart x)) ∧
      ∀ y, κ₁.hom I (p₁.right I y) = p₄.right I y)
    (hκ₅ : ∀ I, (∀ x, κ₅.hom I (p₅.left I x) = p₃.left I x) ∧
      ∀ y, κ₅.hom I (p₅.right I y) = p₃.right I (α₂₃₄.hom I.rightPart y)) :
    α₁.trans α₂ = (κ₁.trans α₄).trans κ₅ := by
  refine defectIso_ext fun I => p₁.hom_ext (fun w => congrArg
    (fun g : NormalStarAlgHom (L.alg I.leftPart).alg (P₃.alg I).alg => g w)
    (hom_ext_tripleFusion φ₁₂ fL (g := ((α₁.trans α₂).hom I).comp (p₁.left I))
      (g' := (((κ₁.trans α₄).trans κ₅).hom I).comp (p₁.left I)) (fun x => ?_) (fun y => ?_)
      fun z => ?_)) fun z => ?_
  · exact ((congrArg (α₂.hom I) ((h₁ I).1 _)).trans ((h₂ I).1 x)).trans
      ((congrArg (fun t => κ₅.hom I (α₄.hom I t)) (((hκ₁ I).1 _).trans
          (congrArg (p₄.left I) ((h₁₂₃ I.leftPart).1 x)))).trans
        ((congrArg (κ₅.hom I) ((h₄ I).1 x)).trans ((hκ₅ I).1 x))).symm
  · exact ((congrArg (α₂.hom I) ((h₁ I).1 _)).trans ((h₂ I).2.1 y)).trans
      ((congrArg (fun t => κ₅.hom I (α₄.hom I t)) (((hκ₁ I).1 _).trans
          (congrArg (p₄.left I) ((h₁₂₃ I.leftPart).2.1 y)))).trans
        ((congrArg (κ₅.hom I) ((h₄ I).2.1 _)).trans (((hκ₅ I).2 _).trans
          (congrArg (p₃.right I) ((h₂₃₄ I.rightPart).1 y))))).symm
  · exact ((congrArg (α₂.hom I) ((h₁ I).2.1 z)).trans ((h₂ I).2.2 _)).trans
      ((congrArg (fun t => κ₅.hom I (α₄.hom I t)) (((hκ₁ I).1 _).trans
          (congrArg (p₄.left I) ((h₁₂₃ I.leftPart).2.2 z)))).trans
        ((congrArg (κ₅.hom I) ((h₄ I).2.1 _)).trans (((hκ₅ I).2 _).trans
          (congrArg (p₃.right I) ((h₂₃₄ I.rightPart).2.1 z))))).symm
  · exact ((congrArg (α₂.hom I) ((h₁ I).2.2 z)).trans ((h₂ I).2.2 _)).trans
      ((congrArg (fun t => κ₅.hom I (α₄.hom I t)) ((hκ₁ I).2 z)).trans
        ((congrArg (κ₅.hom I) ((h₄ I).2.2 z)).trans (((hκ₅ I).2 _).trans
          (congrArg (p₃.right I) ((h₂₃₄ I.rightPart).2.2 z))))).symm

end Pentagon

end FieldTheoryResults.ConformalNets
