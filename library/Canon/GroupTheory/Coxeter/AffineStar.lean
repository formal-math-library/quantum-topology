import Canon.GroupTheory.Coxeter.HodgeCombinatorics
import Canon.GroupTheory.Coxeter.ReducedWord

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The star automorphism `w ↦ w*` of an affine Weyl group `(W, S)` (`W` infinite, tame and
irreducible) attached to `I ⊆ S` with `W_I` finite of maximum possible order, `T` the normal
subgroup of §1.16 (`Subgroup.fcCenter W`, the union of the finite conjugacy classes): an
automorphism of `W` with `x* = w₀^I x w₀^I` for `x ∈ W_I` and `y* = w₀^I y⁻¹ w₀^I` for `y ∈ T`.
The assumptions on `W` and `I` are binders; the laws are those of `StarAutomorphism`.
See more: lusztig-hecke-unequal-parameters, §18.17, unnumbered, p. 89.
Catalogue: rt-con-automorphism-w-w-attached-maximal-finite-parabolic-affine-we. -/
abbrev AffineStarAutomorphism (I : Set B) (hI : Finite (cs.parabolicSubgroup I))
    (_hW : Infinite W) (_hTame : M.IsTame) (_hIrr : M.IsIrreducible)
    (_hmax : ∀ J : Set B, Finite (cs.parabolicSubgroup J) →
      Nat.card (cs.parabolicSubgroup J) ≤ Nat.card (cs.parabolicSubgroup I)) : Type _ :=
  cs.StarAutomorphism I hI (Subgroup.fcCenter W)

end CoxeterSystem
