/-
Stars of chains are forests.
-/
import Canon.ChernSimons.UnitaryPlumbing
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Acyclic

/-!
# Stars of chains are forests

The surgery formula asks for a forest; the stars presenting Seifert fibred manifolds are forests.

## Main results

* `ChernSimons.seifertStar_isAcyclic`
-/

namespace ChernSimons

/-- A star of chains is a forest: the place on the leg is a height in which the only neighbour
below a vertex is the previous one on its leg, or the centre. -/
theorem seifertStar_isAcyclic (b : ℤ) {n : ℕ} {p q : Fin n → ℤ} {a : Fin n → List ℤ}
    (h : ∀ j, IsSurgeryChain (p j) (q j) (a j)) : (seifertStar b h).graph.IsAcyclic := by
  have hinj : Function.Injective (starPosition a) := by
    intro u v huv
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective u
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective v
    simp only [starPosition, Equiv.symm_apply_apply] at huv
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [Prod.mk.injEq, Nat.succ_ne_zero, (Nat.succ_ne_zero _).symm, and_self] at huv
    · exact congrArg (fun z => finSumFinEquiv (Sum.inl z)) (Subsingleton.elim x y)
    · refine congrArg (fun z => finSumFinEquiv (Sum.inr z)) (finSigmaFinEquiv.symm.injective ?_)
      rcases hx : finSigmaFinEquiv.symm x with ⟨j, i⟩
      rcases hy : finSigmaFinEquiv.symm y with ⟨j', i'⟩
      rw [hx, hy] at huv
      dsimp only at huv
      obtain rfl : j = j' := Fin.ext (by omega)
      obtain rfl : i = i' := Fin.ext (by omega)
      rfl
  have hcentre : ∀ u, (starPosition a u).2 = 0 → starPosition a u = (0, 0) := fun u hu => by
    unfold starPosition at hu ⊢
    split at hu <;> simp_all
  refine FurtherTheory.isAcyclic_of_height (fun v => (starPosition a v).2) (fun u v hadj => ?_)
    fun v u u' hu hu' hlt hlt' => hinj ?_
  · simp only [seifertStar, SimpleGraph.fromRel_adj] at hadj
    omega
  · simp only [seifertStar, SimpleGraph.fromRel_adj] at hu hu'
    rcases Nat.eq_zero_or_pos (starPosition a u).2 with h0 | h0
    · rw [hcentre u h0, hcentre u' (by omega)]
    · exact Prod.ext (by omega) (by omega)

end ChernSimons
