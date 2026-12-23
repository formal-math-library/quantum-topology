/-
The regular algebra as the composite of the two factors of a zigzag.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.ChainUniversal
import Canon.Lemmas.BraidedDualizability.BopDual.PairBalanced

/-!
# The composite of a zigzag frame

A chain on a zigzag frame presents the regular algebra of `A` as the composite of the two
central algebras of the frame: the balanced functor of its crossed middle isomorphism is
universal.

* `BraidedDualizability.BrDual.ZigzagChain.balanced`: that balanced functor.
* `BraidedDualizability.BrDual.nonempty_composite_of_chain`: the composite.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor

universe u

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal regularPairMonoidal

variable {k : Type u} [Field k] {A X : BrTensCat k} {I : CentralAlg A X} {J : CentralAlg X A}
  {fr : ZigzagFrame A X I J}

/-- The balanced functor of the crossed middle isomorphism of a chain on a zigzag frame. -/
noncomputable abbrev ZigzagChain.balanced (ch : ZigzagChain fr) :
    TensorCat.BalancedFunctor k X.carrier I.carrier J.carrier A.carrier :=
  pairBalancedFunctor ch.isCocontinuousBilinear ch.middleIso ch.middleIso_isCrossed

/-- A chain on a zigzag frame presents the regular central algebra of `A` as the composite of
the two factors of the frame: its balanced functor is universal, and the tensor products are
respected because the middle isomorphism is crossed. -/
theorem nonempty_composite_of_chain (ch : ZigzagChain fr) :
    Nonempty (CentralAlg.Composite I J (CentralAlg.regular A)) :=
  ⟨@CentralAlg.Composite.mk k _ A X A I J (CentralAlg.regular A) ch.balanced
    (ch.isRelativeDeligneKellyProduct _ rfl) ch.monoidal
    (fun c₁ c₂ a d₁ d₂ => ch.middleIso_isCrossed.balancing_tensor_left c₁ c₂ a d₁ d₂)
    (fun c₁ c₂ a d₁ d₂ => ch.middleIso_isCrossed.balancing_tensor_right c₁ c₂ a d₁ d₂)
    ch.centralIso ch.centralIso_isMonoidal ch.centralIso_halfBraiding⟩

end BraidedDualizability.BrDual
