/-
Harish-Chandra pairs of trivial central extensions.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.AbelianPair
import Mathlib.Algebra.Lie.Prod

/-!
# Trivial central extensions of Harish-Chandra pairs

A group `K` that acts on `𝔤` acts on the trivial central extension `𝔤 × k` too.  A module over
`(𝔤, K)` becomes one over `(𝔤 × k, K)` on which `(0, 1)` acts as the identity.

## Main definitions

All names are in `ComplementaryLemmas`.

* `trivialExtension`: the pair `(𝔤 × k, K)`.
-/

noncomputable section

open HopfAlgebra LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  (P : HarishChandraPair k g K)

/-- The pair of the trivial central extension `𝔤 × k` and the group `K`. -/
def trivialExtension : HarishChandraPair k (g × k) K where
  regular := P.regular
  Ad := (Representation.prod ((Units.coeHom _).comp P.Ad) (1 : Representation k K k)).toHomUnits
  map_lie κ x y := Prod.ext (P.map_lie κ x.1 y.1) rfl
  lieAlgebra := ((LieHom.inl k g k).comp P.lieAlgebra.incl).range
  lieEquiv := P.lieEquiv.trans (LieEquiv.ofInjective _
    (LieHom.inl_injective.comp Subtype.val_injective))
  lieEquiv_adjoint κ ξ := Prod.ext (P.lieEquiv_adjoint κ ξ) rfl
  exists_hasDerivative x hx := by
    by_cases h : x.1 = 0
    · exact ⟨LinearMap.snd k g k, fun h' => hx (Prod.ext h h'), fun y =>
        ⟨algebraMap k _ y.2, fun κ => AlgHom.commutes _ _, fun ξ => by
          rw [RegularFunctions.toForm_algebraMap]
          exact (zero_lie (L := k) y.2).symm⟩⟩
    · obtain ⟨l, hl, hd⟩ := P.exists_hasDerivative x.1 h
      exact ⟨l ∘ₗ LinearMap.fst k g k, hl, fun y => hd y.1⟩

end ComplementaryLemmas
