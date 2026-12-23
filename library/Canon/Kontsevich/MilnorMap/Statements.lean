/-
The tree part of the Kontsevich integral of a string link is its Milnor map
(Habegger–Masbaum).
-/
import Canon.Algebra.Lie.BracketKernel
import Canon.GroupTheory.FreeGroup.MilnorMap
import Canon.Jacobi.TreeMap
import Canon.Jacobi.TreeSpace
import Canon.FurtherNotions.BracketedIntegral
import Canon.FurtherNotions.TreeReduction
import Canon.RingTheory.GradedCompletionExp
import Canon.Tangle.MilnorInvariant

/-!
# The tree part of the Kontsevich integral and the Milnor map

For a string link all of whose Milnor invariants of length at most `k` vanish, the tree part of the
logarithm of the Kontsevich integral vanishes below degree `k`, and in degree `k` it is the
combination of trees that stands for the element `μ_k` of `D_k(H)` made of the longitudes.
-/

open Jacobi FurtherNotions

namespace Kontsevich

/-- **Habegger–Masbaum theorem.** Let `m ≥ 1` and `k ≥ 1`, and let `T` be a string link on `m`
strings with the zero framing.

The trees of degree `k` with legs of `m` colours are those with `k - 1` trivalent vertices.  The map
`η(T) = ∑_v a_{c(v)} ⊗ T_v` is an isomorphism from their rational space onto the kernel `D_k(H)` of
the bracket `H ⊗ L_k(H) → L_{k+1}(H)`.

Every zero-framed longitude of `T` is a word in the meridians of the top face, modulo the
`(k + 1)`-st term of the lower central series of the group of `T`.  The Milnor invariants of `T` of
length at most `k` all vanish exactly when these words lie in the `k`-th term of the lower central
series of the free group.

Suppose that they vanish.  Then the classes `ℓ_j` of the longitudes in `L_k(H)` form one element
`μ = ∑_j a_j ⊗ ℓ_j` of `D_k(H)`, the value of the Milnor map.  Let `Z` be the Kontsevich integral of
`T` for any rational Drinfeld associator; there are such associators.  The tree part of `log Z` is
the class, modulo the diagrams with a cycle, of the series of diagrams with coloured legs whose
symmetrization is `log Z`.  It vanishes in every degree `n < k`, and in the degree `k` it is the
class of the combination of trees that `η` takes to `μ`.

Catalogue: qt-thm-tree-part-of-the-kontsevich-integral-is-the-milnor-map
Convention: the brackets `b` on the end points, the same at the top and at the bottom, are part of the construction of `Z` from an associator.
First proved or stated (we believe): Habegger, Masbaum (2000), The Kontsevich integral and Milnor's invariants. -/
theorem treeMap_log_stringLinkIntegral {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {p : Fin m → ℝ}
    {T : TangleB m 0} (hT : T.IsStringLink p) :
    ∃ η : treeSpace ℚ m (k - 1) ≃ₗ[ℚ] FreeLieAlgebra.bracketKernelB ℚ (Fin m) k,
      (∀ x, (η x).1 = treeMap ℚ m x.1) ∧
      (∀ j, ∃ w, hT.IsZeroFramedLongitudeWord k j w) ∧
      ((∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k → hT.IsMilnorInvariant I j 0) ↔
        ∀ j w, hT.IsZeroFramedLongitudeWord k j w →
          w ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1)) ∧
      (∃ φ, Associator.IsDrinfeldAssociator (1 : ℚ) φ) ∧
      ((∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k → hT.IsMilnorInvariant I j 0) →
        ∃ μ : FreeLieAlgebra.bracketKernelB ℚ (Fin m) k,
          (∀ w : Fin m → FreeGroup (Fin m), (∀ j, hT.IsZeroFramedLongitudeWord k j (w j)) →
            FreeGroup.milnorMap ℚ k w = μ) ∧
          ∀ {φ} (hφ : Associator.IsDrinfeldAssociator (1 : ℚ) φ) {b : NonAssocWord Unit}
            (hb : b.length = m),
            (∀ n < k, treeReduction (GradedCompletion.log
                (bracketedIntegral hφ hT hb 0)) n = 0) ∧
              treeReduction (GradedCompletion.log
                (bracketedIntegral hφ hT hb 0)) k =
                Submodule.Quotient.mk (η.symm μ).1) :=
  sorry

end Kontsevich
