import Canon.CobordismLow.Structured.Proofs.Local.Setting
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Special Γ-spaces as targets of locality

A special `Γ`-space with Kan levels, regarded as a `Γ`-object in `n`-uple simplicial spaces
that are constant, is a symmetric monoidal complete `n`-fold Segal space, and so a target of
locality. In this way locality of maps of diagrams on `Γ × (Δᵒᵖ)ⁿ` says something about maps of
`Γ`-spaces.

## Main definitions

* `CobordismProgram.IsSegalSpecial D`: Kan levels and Segal maps weak equivalences.
* `CobordismProgram.constantTarget n D`: the constant diagrams on the levels of `D`.

## Main results

* `CobordismProgram.isSymmetricMonoidalComplete_constantTarget`
* `CobordismProgram.isTarget_constantTarget`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow

namespace CobordismProgram

/-- A functor from Segal's category to spaces with Kan levels whose Segal maps are weak
equivalences. -/
structure IsSegalSpecial (D : SegalGamma ⥤ SSet.{0}) : Prop where
  /-- The levels are Kan complexes. -/
  kan : ∀ m, SSet.KanComplex (D.obj m)
  /-- The Segal maps are weak equivalences. -/
  segal : ∀ m : ℕ,
    HigherCat.IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m => D.map (SegalGamma.segalMorphism m β))

/-- A functor from Segal's category to spaces as one to constant `n`-uple simplicial spaces. -/
abbrev constantTarget (n : ℕ) (D : SegalGamma ⥤ SSet.{0}) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  D ⋙ Functor.const _

variable {D : SegalGamma ⥤ SSet.{0}}

/-- A special `Γ`-space is a symmetric monoidal complete `n`-fold Segal space. -/
theorem isSymmetricMonoidalComplete_constantTarget (hD : IsSegalSpecial D) (n : ℕ) :
    IsSymmetricMonoidalComplete (constantTarget n D) :=
  have := hD.kan
  ⟨⟨fun m => isNFoldSegal_const n (D.obj m), fun m _ => hD.segal m⟩,
    fun m => isCompleteNFoldSegal_const_of_kanComplex n (D.obj m)⟩

/-- A special `Γ`-space is a target of locality in every dimension. -/
theorem isTarget_constantTarget (hD : IsSegalSpecial D) (n : ℕ) :
    Local.IsTarget (constantTarget n D) :=
  Local.isTarget_of_isSymmetricMonoidalComplete
    (isSymmetricMonoidalComplete_constantTarget hD n)

end CobordismProgram
