/-
The braids on n strands are a subgroup of those on 2n strands.
-/
import Canon.Lemmas.Braid.ArtinFaithful
import Canon.SymplecticKhovanov.Braid

/-!
# Adding trivial strands is injective

Symplectic Khovanov homology of a braid `β` on `n` strands is defined with the braid `β × 1_n`.  The
map `β ↦ β × 1_n` is injective, since both braids act in the same way on the free group.

## Main result

* `Checks.AddedStrands.addTrivialStrands_injective`.
-/

namespace Checks.AddedStrands

open Braid SymplecticKhovanov

/-- A braid and the braid with `n` more trivial strands act in the same way on the free group. -/
theorem artinAction_addTrivialStrands (n : ℕ) (β : BraidGroup n) :
    BraidGroup.artinAction (2 * n) (addTrivialStrands n β) = BraidGroup.artinAction n β := by
  have h : (BraidGroup.artinAction (2 * n)).comp (addTrivialStrands n) =
      BraidGroup.artinAction n := BraidGroup.hom_ext fun i => by
    rw [MonoidHom.comp_apply, addTrivialStrands, BraidGroup.lift_σ, BraidGroup.artinAction_σ,
      BraidGroup.artinAction_σ]
  exact DFunLike.congr_fun h β

/-- **Adding trivial strands is injective**: the braids on `n` strands are a subgroup of those on
`2n` strands. -/
theorem addTrivialStrands_injective (n : ℕ) : Function.Injective (addTrivialStrands n) :=
  fun β β' h => BraidGroup.artinAction_injective n <| by
    rw [← artinAction_addTrivialStrands, h, artinAction_addTrivialStrands]

end Checks.AddedStrands
