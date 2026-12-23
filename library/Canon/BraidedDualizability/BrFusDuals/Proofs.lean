/-
Every presentation of the Morita 4-category of braided fusion categories has duals: the proof.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.AllAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Fixing
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.UpperLevels
import Canon.BraidedDualizability.BrFusDuals.Statements

/-!
# Every presented BrFus has duals: proof

The sub-4-category consists of the cells of `BrFus`, which are closed under the product and the
compositions. In a space presented by it the duals of objects and the adjoints of 1-, 2- and
3-morphisms are found in the homotopy categories and bicategories of labelled cells.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 1.10.
-/

namespace BraidedDualizability

open CategoryTheory HigherCat PrTensor Reading

universe v u

/-- **Every presented `BrFus` has duals** (Brochier, Jordan and Snyder, Theorem 1.10).

Route: Theorem 1.10 is Theorems 5.16 and 5.21 of the same paper over the closure of
Definition-Proposition 4.8, which cites Douglas, Schommer-Pries and Snyder and Etingof, Nikshych
and Ostrik for finite abelian categories. Departure: the closure is proved on ind-completed
categories (`BraidedDualizability.Closure.isBrFus_brFus`). For parts (1) and (2) of Theorem 5.16
the paper cites Lurie, Calaque and Scheimbauer, and Gwilliam and Scheimbauer. Departure: these are
not used, and nothing about the coherence of the presented space is assumed. An object has the
dual given by its braiding reverse, as the zigzags fix its point and copoint and are then
invertible (`BraidedDualizability.Objects.admitsAdjoints_one`). A 1-morphism is reduced by these
duals to those with an end at the vector spaces
(`BraidedDualizability.LevelOne.admitsAdjointCells_one_of_labelEnds`), whose adjoints are the
opposite central algebras: for a loop the zigzags have generators on both sides
(`BraidedDualizability.LevelOne.isLeftAdjoint_loop`); a base 1-morphism has invertible zigzags,
by universality of its unit and counit and the case of loops
(`BraidedDualizability.LevelOne.exists_basePair_isIso_zigzags`); in general the zigzags are
compared with those of the base (`BraidedDualizability.ThreeCells.nonempty_adjunction_of_base`),
and the other order comes from adjoints of 2-morphisms
(`BraidedDualizability.LevelOne.nonempty_adjunction_swap`). For part (3) of Theorem 5.16 the paper
cites Theorem 5.13 for the dual of a mere bimodule and Propositions 5.17 and 5.18, Corollary 3.15
and Lemma 5.19 for the centred structures: these are `Canon.CenteredBimodule.dual`,
`Canon.CenteredBimodule.endomorphisms`, `Canon.CenteredBimodule.dualComposition` and, for the
counit and the unit, `Canon.VerticalComposition.exists_dualCounit` and
`Canon.CenteredBimodule.toEndomorphisms`, assembled in
`BraidedDualizability.exists_bimoduleAdjunctions_of_isBrFus`. Departures: Theorem 5.13 is not
used, the dual of a finite semisimple bimodule being computed directly
(`Canon.CenteredBimodule.IsFiniteSemisimple.exists_left_adjoint`), and right adjoints coming by
reversal (`Canon.BraidedMoritaCells.bimodule_adjoints_of_left`); the split pairs so obtained are
carried to the constraints of the space by detection on simple objects
(`BraidedDualizability.admitsAdjointCells_two`). Theorem 5.21 cites Proposition 3.4.1 of Douglas,
Schommer-Pries and Snyder for adjoints of functors (`Canon.IsIndFiniteSemisimple.exists_adjoints`)
and Corollary 4.3 for their centred structures (`Canon.exists_bicategoryAdjunction_left`,
`Canon.exists_bicategoryAdjunction_right`), together
`BraidedDualizability.FunctorAdjoints.exists_adjoints_three`; departure: they are carried to the
space by rigidity of the braided endomorphisms of a regular bimodule category and transposition
(`BraidedDualizability.admitsAdjointCells_three`). -/
theorem exists_isBrFus_and_forall_hasDuals_proved (k : Type u) [Field k] [CharZero k] :
    ∃ S : SubBrTens k, S.IsBrFus ∧
      ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4, IsSymmetricMonoidalComplete B →
        Nonempty (BrTensPresentation S B) → HasDuals B := by
  have hS := Closure.isBrFus_brFus k
  refine ⟨Closure.brFus k, hS, fun B _ ⟨P⟩ => ?_⟩
  have kan : ∀ m, SSet.KanComplex ((B.obj (1 : ℕ)).obj m) := fun m => P.complete.2.1 m.unop
  refine ⟨Objects.admitsAdjoints_one P hS, fun j hj hj' => ?_⟩
  interval_cases j
  · exact (LevelOne.admitsAdjointCells_one_of_labelEnds P hS (LevelOne.exists_adjunctions_point hS)
      (LevelOne.exists_adjunctions_copoint hS)).admitsAdjoints kan
  · exact (admitsAdjointCells_two hS P).admitsAdjoints kan
  · exact (admitsAdjointCells_three hS P).admitsAdjoints kan

end BraidedDualizability
