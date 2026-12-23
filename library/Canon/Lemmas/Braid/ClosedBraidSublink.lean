/-
The group of a closed braid: homomorphisms are the fixed tuples of the Artin action, and a
closed braid with few of them to the symmetric group on three letters is not split.
-/
import Canon.Lemmas.Braid.ArtinDihedral
import Canon.Lemmas.Braid.ClosedBraidTubeMeridian
import Canon.Lemmas.Knot.SplitFreeProduct

/-!
# Homomorphisms from the group of a closed braid

Let `L` be the closed braid of a non-empty word `w` on `n` strands.  The homomorphisms from the
group of `L` to a group `H` are the tuples `t : Fin n → H` that the word fixes
(`Braid.monoidHomArtinPresentedEquiv`, `Braid.IsClosedBraid.card_monoidHom_compl`), the entry
`t k` being the value on the generator `x_k`.

With the count of homomorphisms to the symmetric group on three letters for split links
(`Knot.Link.IsSplitLink.four_dvd_card_monoidHom_perm_three`) this gives a criterion for a closed
braid to be non-split in terms of the fixed tuples of its word alone
(`Braid.IsClosedBraid.not_isSplitLink_of_not_four_dvd_card`).
-/

open scoped Manifold
open FundamentalGroup

namespace Braid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **Homomorphisms from the group of a closed braid.**  Let `L` be the closed braid of a
non-empty word `w` on `n` strands and `H` a group.  The homomorphisms to `H` from the fundamental
group of the complement of `L`, at any base point, are as many as the tuples `t : Fin n → H`
that the word `w` fixes. -/
theorem IsClosedBraid.card_monoidHom_compl (hw : w ≠ []) (hL : IsClosedBraid w L) (H : Type*)
    [Group H] (x : ↥(L.carrierᶜ)) :
    Nat.card (FundamentalGroup ↥(L.carrierᶜ) x →* H) =
      Nat.card {t : Fin n → H // artinTuple w t = t} := by
  obtain ⟨E⟩ := (hL.exists_mulEquiv_presentedGroup hw).2 x
  exact Nat.card_congr ((MulEquiv.monoidHomCongrLeftEquiv E).symm.trans
    (monoidHomArtinPresentedEquiv w))

/-- **A closed braid with a number of fixed tuples of permutations of three letters that is not
divisible by four is not split.**  Let `L` be the closed braid of a non-empty word `w` on `n`
strands.  If the number of tuples of `n` permutations of three letters that the word `w` fixes
is not divisible by `4`, then `L` is not a split link. -/
theorem IsClosedBraid.not_isSplitLink_of_not_four_dvd_card (hw : w ≠ []) (hL : IsClosedBraid w L)
    (h : ¬ 4 ∣ Nat.card {t : Fin n → Equiv.Perm (Fin 3) // artinTuple w t = t}) :
    ¬ L.IsSplitLink := by
  obtain ⟨x, hx⟩ := (hL.exists_mulEquiv_presentedGroup hw).1.nonempty
  refine Knot.Link.not_isSplitLink_of_not_four_dvd_card_monoidHom_perm_three ⟨x, hx⟩ ?_
  rwa [hL.card_monoidHom_compl hw]

end Braid
