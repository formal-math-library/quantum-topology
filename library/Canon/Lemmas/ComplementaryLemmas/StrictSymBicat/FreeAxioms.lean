/-
The formal composites of generating cells form a symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.FreeModifications

/-!
# The free symmetric monoidal bicategory

The classes of formal composites satisfy the axioms of a symmetric monoidal bicategory, because
their values do. So they form a symmetric monoidal bicategory, `ComplementaryLemmas.CellTypes.free`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

namespace CellTypes

variable (X : CellTypes)

set_option maxHeartbeats 4000000 in
/-- The associahedron axiom. -/
theorem freeOps_associahedron :
    (SymOps.pentagonator X.freeOps_laws₄).Associahedron := by
  intro A B C D E
  refine Quot.sound fun N φ => ?_
  have e := N.associahedron (φ.val₀ A) (φ.val₀ B) (φ.val₀ C) (φ.val₀ D) (φ.val₀ E)
  exact e

set_option maxHeartbeats 4000000 in
/-- The first unit axiom. -/
theorem freeOps_unitPrism₂ :
    (SymOps.twoUnitors X.freeOps_laws₄).UnitPrism₂ (SymOps.pentagonator X.freeOps_laws₄) := by
  intro A B C
  refine Quot.sound fun N φ => ?_
  have e := N.unitPrism₂ (φ.val₀ A) (φ.val₀ B) (φ.val₀ C)
  exact e

set_option maxHeartbeats 4000000 in
/-- The second unit axiom. -/
theorem freeOps_unitPrism₃ :
    (SymOps.twoUnitors X.freeOps_laws₄).UnitPrism₃ (SymOps.pentagonator X.freeOps_laws₄) := by
  intro A B C
  refine Quot.sound fun N φ => ?_
  have e := N.unitPrism₃ (φ.val₀ A) (φ.val₀ B) (φ.val₀ C)
  exact e

set_option maxHeartbeats 4000000 in
/-- The axiom of the (1, 3)-shuffle polytope. -/
theorem freeOps_shuffleOneThree :
    (SymOps.hexagonators X.freeOps_laws₄).ShuffleOneThree
      (SymOps.pentagonator X.freeOps_laws₄) := by
  intro A B C D
  refine Quot.sound fun N φ => ?_
  have e := N.str.shuffleOneThree (φ.val₀ A) (φ.val₀ B) (φ.val₀ C) (φ.val₀ D)
  exact e

set_option maxHeartbeats 4000000 in
/-- The axiom of the (3, 1)-shuffle polytope. -/
theorem freeOps_shuffleThreeOne :
    (SymOps.hexagonators X.freeOps_laws₄).ShuffleThreeOne
      (SymOps.pentagonator X.freeOps_laws₄) := by
  intro A B C D
  refine Quot.sound fun N φ => ?_
  have e := N.str.shuffleThreeOne (φ.val₀ A) (φ.val₀ B) (φ.val₀ C) (φ.val₀ D)
  exact e

set_option maxHeartbeats 4000000 in
/-- The axiom of the (2, 2)-shuffle polytope. -/
theorem freeOps_shuffleTwoTwo :
    (SymOps.hexagonators X.freeOps_laws₄).ShuffleTwoTwo (SymOps.pentagonator X.freeOps_laws₄) := by
  intro A B C D
  refine Quot.sound fun N φ => ?_
  have e := N.str.shuffleTwoTwo (φ.val₀ A) (φ.val₀ B) (φ.val₀ C) (φ.val₀ D)
  exact e

set_option maxHeartbeats 4000000 in
/-- The axiom of the Breen polytope. -/
theorem freeOps_breenPolytope :
    (SymOps.hexagonators X.freeOps_laws₄).BreenPolytope := by
  intro A B C
  refine Quot.sound fun N φ => ?_
  have e := N.str.breenPolytope (φ.val₀ A) (φ.val₀ B) (φ.val₀ C)
  exact e

set_option maxHeartbeats 4000000 in
/-- The compatibility of the syllepsis with the hexagonator `R`. -/
theorem freeOps_compatR :
    (SymOps.syllepsis X.freeOps_laws₄).CompatR (SymOps.hexagonators X.freeOps_laws₄) := by
  intro A B C
  refine Quot.sound fun N φ => ?_
  have e := N.str.compatR (φ.val₀ A) (φ.val₀ B) (φ.val₀ C)
  exact e

set_option maxHeartbeats 4000000 in
/-- The compatibility of the syllepsis with the hexagonator `S`. -/
theorem freeOps_compatS :
    (SymOps.syllepsis X.freeOps_laws₄).CompatS (SymOps.hexagonators X.freeOps_laws₄) := by
  intro A B C
  refine Quot.sound fun N φ => ?_
  have e := N.str.compatS (φ.val₀ A) (φ.val₀ B) (φ.val₀ C)
  exact e

set_option maxHeartbeats 4000000 in
/-- The symmetry of the syllepsis. -/
theorem freeOps_symmetric :
    (SymOps.syllepsis X.freeOps_laws₄).Symmetric := by
  intro A B
  refine Quot.sound fun N φ => ?_
  have e := N.str.symmetric (φ.val₀ A) (φ.val₀ B)
  exact e

/-- The classes of formal composites satisfy the laws of a symmetric monoidal bicategory. -/
theorem freeOps_isLawful : X.freeOps.IsLawful :=
  ⟨X.freeOps_laws₁, X.freeOps_laws₂, X.freeOps_laws₃, X.freeOps_laws₄, X.freeOps_associahedron,
    X.freeOps_unitPrism₂, X.freeOps_unitPrism₃, X.freeOps_shuffleOneThree,
    X.freeOps_shuffleThreeOne, X.freeOps_shuffleTwoTwo, X.freeOps_breenPolytope, X.freeOps_compatR,
    X.freeOps_compatS, X.freeOps_symmetric⟩

/-- The free symmetric monoidal bicategory on given types of cells. -/
def free : SymmetricMonoidalBicat.{0, 0, 0} := X.freeOps.toBicat X.freeOps_isLawful

end CellTypes

end ComplementaryLemmas
