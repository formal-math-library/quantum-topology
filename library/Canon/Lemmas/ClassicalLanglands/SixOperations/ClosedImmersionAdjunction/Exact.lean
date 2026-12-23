import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferData

/-!
# The pushforward of D-modules along a closed immersion is exact

For a closed immersion of smooth schemes the transfer bimodule is flat from the right and the
direct image along a closed embedding is exact, so the pushforward of sheaves of D-modules is.

## Main results

* `ClassicalLanglands.preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion`
* `ClassicalLanglands.preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) [IsClosedImmersion f.left]

/-- Along a closed immersion the pushforward of D-modules preserves finite limits. -/
theorem preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion :
    PreservesFiniteLimits (pushforwardDModule f) :=
  ((isStalkFlat_transferBimoduleLeft_of_isClosedImmersion f
    ).preservesFiniteLimits_colimits_embeddingImage f.left.isClosedEmbedding).1

/-- Along a closed immersion the pushforward of D-modules preserves finite colimits. -/
theorem preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion :
    PreservesFiniteColimits (pushforwardDModule f) :=
  ((isStalkFlat_transferBimoduleLeft_of_isClosedImmersion f
    ).preservesFiniteLimits_colimits_embeddingImage f.left.isClosedEmbedding).2

end ClassicalLanglands

end
