import Canon.Jacobi.TreeDiagram
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.Jacobi.TreeAS
import Canon.Lemmas.Jacobi.TreeIHX

/-!
# The map from tree diagrams to the free Lie algebra

The space of Jacobi diagrams with legs of `m` colours is mapped to `H ⊗ L(H)`, where `H` is the
free module on the colours and `L(H)` the free Lie algebra on them: a tree `T` goes to
`∑_v a_{c(v)} ⊗ T_v`, and a diagram that is not a tree goes to zero. The antisymmetry and IHX
relations go to the antisymmetry of the bracket and to the Jacobi identity.

## Main definitions

* `Jacobi.treeMap k m`: the map `T ↦ ∑_v a_{c(v)} ⊗ T_v`.
-/

noncomputable section

open TensorProduct

namespace Jacobi

open Classical in
/-- The map from the space of Jacobi diagrams with legs of `m` colours to `H ⊗ L(H)`, where `H`
is the free module on the colours and `L(H)` the free Lie algebra on them, that sends a tree `T`
to `∑_v a_{c(v)} ⊗ T_v`: the sum runs over the legs `v` of `T`, `c(v)` is the colour of `v`, and
`T_v` is the iterated bracket obtained by reading `T` as a rooted binary tree with root `v` and
leaves labelled by the colours of the other legs. A trivalent vertex entered, on the way from the
root, through one of its half-edges gives the bracket of the words of the next-but-one and of the
next half-edge in its cyclic order, in this order: for a tree drawn in the plane with the root
below and the cyclic orders counterclockwise, the bracket of the left and of the right branch.

See more: Habegger–Masbaum, The Kontsevich integral and Milnor's invariants
Convention: a diagram that is not a tree goes to zero: forced if it has a cycle, a default if it is disconnected. The bracket at a vertex is ⁅next-but-one, next⁆ in its cyclic order, counted from the half-edge towards the root: ⁅left, right⁆ in a planar picture with counterclockwise vertices. -/
def treeMap (k : Type*) [CommRing k] (m : ℕ) :
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k]
      (Fin m →₀ k) ⊗[k] FreeLieAlgebra k (Fin m) :=
  TangleSpace.lift (fun D => if D.IsTree then D.treeTensor k else 0)
    (fun D E h => by
      by_cases hD : D.IsTree
      · rw [if_pos hD, if_pos (h.isTree_iff.mpr hD), h.treeTensor_eq k]
      · rw [if_neg hD, if_neg (fun hE => hD (h.isTree_iff.mp hE))])
    (fun D v i j hij => by
      by_cases hD : D.IsTree
      · rw [if_pos hD, if_pos ((D.isTree_swapSlots v i j).mpr hD),
          TangleDiagram.treeTensor_swapSlots k hD v hij]
      · rw [if_neg hD, if_neg (fun hE => hD ((D.isTree_swapSlots v i j).mp hE))]
        exact (neg_zero (G := (Fin m →₀ k) ⊗[k] FreeLieAlgebra k (Fin m))).symm)
    (fun D v w hD hvw => by
      by_cases hT : D.IsTree
      · rw [if_pos hT, if_pos ((D.isTree_ihxSwap hD hvw (by decide)).mpr hT),
          if_pos ((D.isTree_ihxSwap hD hvw (by decide)).mpr hT),
          TangleDiagram.treeTensor_ihx k hT hD hvw]
      · rw [if_neg hT, if_neg (fun hE => hT ((D.isTree_ihxSwap hD hvw (by decide)).mp hE)),
          if_neg (fun hE => hT ((D.isTree_ihxSwap hD hvw (by decide)).mp hE))]
        exact (add_zero (0 : (Fin m →₀ k) ⊗[k] FreeLieAlgebra k (Fin m))).symm)
    (fun D s l₁ l₂ p q hpq hs hl => by
      rcases hs with hs | hs <;> exact absurd hs (by decide))
    (fun D s ℓ hs hℓ => absurd hs (by decide))

end Jacobi

end
