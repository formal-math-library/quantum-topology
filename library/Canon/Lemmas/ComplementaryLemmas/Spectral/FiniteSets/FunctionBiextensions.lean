import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveFullSubcategory
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.CategoryMonoids
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.CategoryStacks
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Functions
import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Matrices
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.FunctionsPicard
import Canon.Lemmas.ComplementaryLemmas.Spectral.SpectralPoints

/-!
# Line bundles over a small category

In the geometry of a small category, with the functions on its objects as sheaves, all stacks are
spectra, and all line bundles are trivial.
-/

universe u

open CategoryTheory Limits Simplicial SSet ComplementaryLemmas.Spectral.CategoryStacks

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets.Functions

variable (K : Type (u + 1)) [Field K] {D : Type (u + 1)} [Category.{u + 1} D]
  (F : D ⥤ Type (u + 1))

/-- All line bundles are trivial. -/
theorem areEquivalent_structureSheaf {X : (functions K F).dmStacks _⦋0⦌}
    (L : ((functions K F).lineBundles X : SSet.{u + 1}) _⦋0⦌) :
    AreEquivalent L.1 ((functions K F).structureSheaf X) := by
  obtain ⟨t, ht⟩ := (mem_equivalenceCore_iff (fun _ => isLineBundle_iff _) L.1).1 L.2
  rw [ht]
  exact areEquivalent_of_eq (value_ext fun x =>
    congrArg Units.val (Subgroup.mem_bot.1 (t 0 x).toMul.2))

end ComplementaryLemmas.Spectral.FiniteSets.Functions
