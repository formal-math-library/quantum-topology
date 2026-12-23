import Canon.Algebra.Group.Subgroup.Elementary
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center

namespace MulAut

variable (G : Type*) [Group G]

/-- The action of the abstract quotient group `G ⧸ Z(G)` on `G` by conjugation,
`ad(g) x = g x g⁻¹`. It is
the conjugation homomorphism `MulAut.conj : G →* MulAut G`, which kills the centre, so factors
through the quotient of `G` by its centre. It is only the abstract-group form of the action of
the adjoint group scheme `G^ad` on a reductive group `G`. That scheme-theoretic action is not
declared here, because `AlgebraicGroup.IsAdjointQuotient` lives in a module not imported here.
On `ℚ`-points this gives `ad` only on the image of `G(ℚ)` in `G^ad(ℚ)`. Elements of `G^ad(ℚ)`
that do not lift to `G(ℚ)` are not covered.
See more: Milne, *Introduction to Shimura Varieties*, p. 53, prose.
Catalogue: nt-def-conjugation-action. -/
def conjQuotientCenter : G ⧸ Subgroup.center G →* MulAut G :=
  QuotientGroup.lift (Subgroup.center G) MulAut.conj fun z hz =>
    (MonoidHom.mem_ker).mpr <| MulEquiv.ext fun x => by
      rw [MulAut.conj_apply, MulAut.one_apply, ← Subgroup.mem_center_iff.mp hz x,
        mul_inv_cancel_right]

end MulAut
