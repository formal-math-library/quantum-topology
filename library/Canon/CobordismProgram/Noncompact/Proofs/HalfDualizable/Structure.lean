import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Adjunctions
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Pairings
import Canon.Lemmas.CobordismProgram.HalfDualizable.Structure

/-!
# Half dualizability in any induced symmetric monoidal structure

In a symmetric monoidal complete 2-fold Segal space right adjoints may be conjugated by
isomorphisms of their ends, so half dualizability reads the same in every symmetric monoidal
structure that the `Γ`-object induces on the homotopy category.

## Main results

* `CobordismProgram.Noncompact.isHalfDualizable_iff_inducedComparisons`
-/

open CategoryTheory MonoidalCategory Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram.Noncompact

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The choice of the symmetric monoidal structure is harmless**: for every symmetric monoidal
complete 2-fold Segal space, half dualizability is the condition of its definition read in any
induced structure. -/
theorem isHalfDualizable_iff_inducedComparisons (hC : IsSymmetricMonoidalComplete C)
    [m : MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [s : SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S.hom ▷ y) :=
  isHalfDualizable_iff_of_inducedComparisons hC
    (fun {_ _ _ _} i j {f g} hfg => (isRightAdjointHom_iff (hasCompleteCells hC (1 : ℕ)) _ _).2
      (AdjHom.of_iso (hC := hC) ((isRightAdjointHom_iff (hasCompleteCells hC (1 : ℕ)) f g).1 hfg)
        i j rfl rfl)) h x

end CobordismProgram.Noncompact
