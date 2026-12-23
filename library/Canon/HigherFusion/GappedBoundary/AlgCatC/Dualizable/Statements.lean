/-
The characterisation of fusion categories by dualizability.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Dualizable
import Canon.TensorCat.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Fusion categories among tensor categories

* `HigherFusion.isMultifusion_iff_fullDualizability_and_isTwoDualizable`: Theorem B of Freed
  and Teleman.
-/

namespace HigherFusion

open CategoryTheory TensorCat

/-- The dualizability characterisation of fusion categories of Freed and Teleman: a tensor
category `Ψ` over `ℂ`, an object of `Alg₁(Cat_ℂ)`, is a fusion category, its unit not required
to be simple, if and only if it is 3-dualizable in `Alg₁(Cat_ℂ)` and the regular left
`Ψ`-module, as a 1-morphism from the unit object to `Ψ`, is 2-dualizable: it has a left and a
right adjoint, the units and counits of which have left and right adjoints.

First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories (fusion implies dualizable); Freed, Teleman (2021), Gapped boundary theories in three dimensions (converse).
See more: freed-teleman-gapped-boundary-3d p.9

Catalogue: qt-thm-w-freedteleman-dualizability-characterisation-of-f -/
theorem isMultifusion_iff_fullDualizability_and_isTwoDualizable (Ψ : TensorCatC ℂ) :
    IsMultifusion ℂ Ψ.carrier ↔ Nonempty Ψ.FullDualizability ∧
      ∃ M : BimodCatC ℂ (TensorCatC.vect ℂ) Ψ, M.IsLeftRegular ∧ M.IsTwoDualizable :=
  sorry

end HigherFusion
