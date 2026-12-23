/-
Duality in the category of Moore and Tachikawa.
-/
import Canon.FurtherTheorems.MooreTachikawa.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duality in the category of Moore and Tachikawa

Statement that every group is its own dual, through its cotangent bundle.
-/

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.MooreTachikawa.HS

/-- The symmetric monoidal category `HS` has duality: every group `G` is its own dual.  The
evaluation and the coevaluation are both the cotangent bundle `T*G` with its action of `G × G`, they
satisfy the zig-zag identities, and the evaluation is symmetric.

Catalogue: qt-thm-w-part-moore-tachikawa-conjecture-1
See more: moore-tachikawa-2d-tqfts-whose p.6 -/
theorem exists_exactPairing (G : HS) : ∃ P : ExactPairing G G,
    P.evaluation' = evaluation G ∧ P.coevaluation' = coevaluation G ∧
      (β_ G G).hom ≫ evaluation G = evaluation G :=
  sorry

end FurtherTheorems.MooreTachikawa.HS
