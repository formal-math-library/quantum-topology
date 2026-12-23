/-
Harish-Chandra pairs of groups that act trivially.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.AbelianPair

/-!
# Harish-Chandra pairs of groups that act trivially

A commutative affine group `K` whose Lie algebra is identified with a central subalgebra of `𝔤` is a
Harish-Chandra pair with `𝔤`, for the trivial action.

## Main definitions

* `ComplementaryLemmas.centralPair`: the pair of a Lie algebra and a commutative group with central Lie
  algebra.
-/

noncomputable section

open HopfAlgebra LieAlgebra

namespace ComplementaryLemmas

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g]

/-- The Harish-Chandra pair of a Lie algebra `𝔤` and a commutative group `K` that acts trivially on
it, for an identification of the Lie algebra of `K` with a central subalgebra of `𝔤`. -/
def centralPair [CommGroup K] (S : RegularFunctions k K) {𝔨 : LieSubalgebra k g}
    (e : PointDerivation k S.Ring ≃ₗ⁅k⁆ 𝔨) (h : ∀ x ∈ 𝔨, ∀ y : g, ⁅x, y⁆ = 0) :
    HarishChandraPair k g K where
  regular := S
  Ad := 1
  map_lie _ _ _ := rfl
  lieAlgebra := 𝔨
  lieEquiv := e
  lieEquiv_adjoint κ ξ := by
    rw [S.adjoint_eq_self]
    rfl
  exists_hasDerivative x hx := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
    exact ⟨l, hl, S.hasDerivative_of_trivial (fun _ _ => rfl) (fun ξ y => h _ (e ξ).2 y) l⟩

end ComplementaryLemmas
