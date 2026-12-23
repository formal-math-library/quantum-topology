/-
Sound operations satisfy the axioms of a symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.SoundLaws

/-!
# The axioms of sound operations

Operations that satisfy every equation that holds in all symmetric monoidal bicategories give a
symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.SymOps.IsSound

open CellTypes

variable {D : SymOps} (h : D.IsSound)

include h

set_option maxHeartbeats 2000000 in
/-- Sound operations satisfy the fourth layer of laws. -/
theorem laws₄ : Laws₄ h.laws₃ := by
  let N := D.cellTypes.free
  refine ⟨⟨⟨_, @fun _ _ _ _ _ _ _ _ f g i j => ?_⟩, rfl⟩,
    ⟨⟨_, @fun _ _ _ _ f g => ?_, _, @fun _ _ _ _ f g => ?_, _, @fun _ _ _ _ f g => ?_⟩,
      rfl, rfl, rfl⟩,
    ⟨⟨_, @fun _ _ _ _ _ _ f g i => ?_, _, @fun _ _ _ _ _ _ f g i => ?_⟩, rfl, rfl⟩,
    ⟨_, @fun _ _ _ _ f g => ?_⟩, rfl⟩
  · have e := congrArg h.value (N.pentagonator.naturality (l₁ f) (l₁ g) (l₁ i) (l₁ j))
    exact e
  · have e := congrArg h.value (N.unitors.lambda_naturality (l₁ f) (l₁ g))
    exact e
  · have e := congrArg h.value (N.unitors.mu_naturality (l₁ f) (l₁ g))
    exact e
  · have e := congrArg h.value (N.unitors.rho_naturality (l₁ f) (l₁ g))
    exact e
  · have e := congrArg h.value (N.str.hexagonators.hexR_naturality (l₁ f) (l₁ g) (l₁ i))
    exact e
  · have e := congrArg h.value (N.str.hexagonators.hexS_naturality (l₁ f) (l₁ g) (l₁ i))
    exact e
  · have e := congrArg h.value (N.str.syllepsis.naturality (l₁ f) (l₁ g))
    exact e

set_option maxHeartbeats 4000000 in
/-- Sound operations satisfy the fifth layer of laws. -/
theorem laws₅ : Laws₅ h.laws₄ := by
  let X := D.cellTypes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d i
    have e := congrArg h.value (X.freeOps_associahedron (l₀ a) (l₀ b) (l₀ c) (l₀ d) (l₀ i))
    exact e
  · intro a b c
    have e := congrArg h.value (X.freeOps_unitPrism₂ (l₀ a) (l₀ b) (l₀ c))
    exact e
  · intro a b c
    have e := congrArg h.value (X.freeOps_unitPrism₃ (l₀ a) (l₀ b) (l₀ c))
    exact e
  · intro a b c d
    have e := congrArg h.value (X.freeOps_shuffleOneThree (l₀ a) (l₀ b) (l₀ c) (l₀ d))
    exact e
  · intro a b c d
    have e := congrArg h.value (X.freeOps_shuffleThreeOne (l₀ a) (l₀ b) (l₀ c) (l₀ d))
    exact e
  · intro a b c d
    have e := congrArg h.value (X.freeOps_shuffleTwoTwo (l₀ a) (l₀ b) (l₀ c) (l₀ d))
    exact e
  · intro a b c
    have e := congrArg h.value (X.freeOps_breenPolytope (l₀ a) (l₀ b) (l₀ c))
    exact e
  · intro a b c
    have e := congrArg h.value (X.freeOps_compatR (l₀ a) (l₀ b) (l₀ c))
    exact e
  · intro a b c
    have e := congrArg h.value (X.freeOps_compatS (l₀ a) (l₀ b) (l₀ c))
    exact e
  · intro a b
    have e := congrArg h.value (X.freeOps_symmetric (l₀ a) (l₀ b))
    exact e

/-- **Operations that satisfy every equation that holds in all symmetric monoidal bicategories
satisfy the laws of a symmetric monoidal bicategory.** -/
theorem isLawful : D.IsLawful :=
  ⟨h.laws₁, h.laws₂, h.laws₃, h.laws₄, h.laws₅⟩

end ComplementaryLemmas.SymOps.IsSound
