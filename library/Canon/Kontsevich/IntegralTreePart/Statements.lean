/-
The tree part of the Kontsevich integral and Milnor's invariants: statements.
-/
import Canon.FurtherTheory.ConnectedPart
import Canon.Kontsevich.IntegralTreePart
import Canon.FurtherNotions.BracketedIntegral
import Canon.FurtherNotions.TreeReduction
import Canon.RingTheory.GradedCompletionExp
import Canon.Tangle.Isotopy
import Canon.Tangle.MilnorInvariant
import Canon.Tangle.Morse

/-!
# The tree part of the Kontsevich integral and Milnor's invariants

* `Kontsevich.component_log_integralTreePart_mem_cyclePart`: the Milnor invariants of length at most
  `k` vanish if and only if the logarithm of `Z^t` for disjoint union vanishes in the degrees below
  `k`.
* `Kontsevich.treeReduction_log_eq_zero_iff`: the tree part of the logarithm of `Z`, for a rational
  associator, vanishes in the degrees below `k` if and only if the same Milnor invariants vanish.
-/

open Jacobi FurtherNotions

namespace Kontsevich

/-- **Habegger–Masbaum: the tree part vanishes in low degrees.**  Let `m ≥ 1`, `k ≥ 1`, and let
`T` be any string link on `m` strings with the zero framing.  Then `T` is isotopic with fixed end
points to a string link in Morse position, on which the Kontsevich integral is evaluated, and every
such string link `S` satisfies the following.  `Z^t(S)`, the image of `χ⁻¹ Z(S)` in the tree
quotient `B^t(m)`, is given by a series of `B(m)`; every such series has the constant term `1`, and
two conditions are equivalent:

* every Milnor invariant `μ(i₁ ⋯ i_r j)` of `T` of length `r + 1 ≤ k` is zero;
* the logarithm of the series for disjoint union vanishes in `B^t(m)` in every degree `d` with
  `1 ≤ d < k`.

Catalogue: qt-thm-w-habeggermasbaum-low-degree-tree-part-of-the-kont
Convention: `Z` of a string link is that of any Morse representative; it is complex, so the rational spaces of the text are extended to `ℂ`, which changes no vanishing.
First proved or stated (we believe): Habegger–Masbaum (2000), The Kontsevich integral and Milnor's invariants. -/
theorem component_log_integralTreePart_mem_cyclePart {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {p : Fin m → ℝ} {T : TangleB m 0} (hT : T.IsStringLink p) :
    (∃ S : TangleB m 0, S.IsStringLink p ∧ S.IsMorse ∧ T.FixedEndIsotopic S) ∧
    ∀ S : TangleB m 0, S.IsStringLink p → S.IsMorse → T.FixedEndIsotopic S →
      (∃ z : GradedCompletion
          (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)),
        ∀ n, IsIntegralTreePart S n (GradedCompletion.component _ n z)) ∧
      ∀ z : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)),
        (∀ n, IsIntegralTreePart S n (GradedCompletion.component _ n z)) →
        GradedCompletion.component _ 0 z = 1 ∧
          ((∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k →
              hT.IsMilnorInvariant I j 0) ↔
            ∀ d, 1 ≤ d → d < k →
              GradedCompletion.component _ d (GradedCompletion.log z) ∈
                TangleSpace.cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk)) :=
  sorry

/-- **The tree part of the logarithm vanishes as far as the Milnor invariants do.**  Let `m ≥ 1` and
let `T` be any string link on `m` strings, with the zero framing.  The zero-framed longitudes of `T`
have words modulo every term of the lower central series, and every Milnor invariant of `T` is one
integer.  There are rational Drinfeld associators.  Let `φ` be any of them, and let `b` be any
brackets on the end points, which make a q-tangle of the string link; `Z` is the Kontsevich integral
of `T` for `φ`.

The symmetrization map `χ`, from the diagrams with legs of `m` colours to the diagrams on `m`
strands, is an isomorphism in every degree.  The series `log Z` is primitive, that is, a series of
connected diagrams on the strands, and `χ⁻¹ (log Z)` is one of connected diagrams with coloured
legs.  The tree part is the class of `χ⁻¹ (log Z)` modulo the diagrams with a cycle.  For every
`k ≥ 1`, two conditions are equivalent:

* the tree part is zero in every degree `d` with `1 ≤ d < k`;
* every Milnor invariant `μ(i₁ ⋯ i_r j)` of `T` of length `r + 1` from `2` to `k` is zero.

Catalogue: qt-thm-w-tree-level-kontsevich-integral-and-milnor-invari
Convention: the brackets `b`, the same at the top and at the bottom, are part of the construction of `Z` from an associator; the classes are taken among all diagrams with coloured legs, connected or not, in which those of the text are contained (`FurtherNotions.BracketedIntegral.connectedPart_inf_cyclePart`).
First proved or stated (we believe): Habegger–Masbaum (2000), The Kontsevich integral and Milnor's invariants. -/
theorem treeReduction_log_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℝ} {T : TangleB m 0}
    (hT : T.IsStringLink p) :
    (∀ j : Fin m, (∀ q, ∃ w, hT.IsZeroFramedLongitudeWord q j w) ∧
      ∀ I : List (Fin m), I ≠ [] → ∃! μ : ℤ, hT.IsMilnorInvariant I j μ) ∧
    (∃ φ, Associator.IsDrinfeldAssociator (1 : ℚ) φ) ∧
    ∀ {φ} (hφ : Associator.IsDrinfeldAssociator (1 : ℚ) φ) {b : NonAssocWord Unit}
      (hb : b.length = m),
      (let χ := symmetrization ℚ (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
          (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht)
       ∀ n, Set.BijOn χ (TangleSpace.degreePart ℚ (fun _ : Fin m => SiteKind.asterisk) n)
          (TangleSpace.degreePart ℚ (fun _ : Fin m => SiteKind.interval) n) ∧
        ∃ x ∈ TangleSpace.degreePart ℚ (fun _ : Fin m => SiteKind.asterisk) n,
          χ x = GradedCompletion.component _ n
            (GradedCompletion.log (bracketedIntegral hφ hT hb 0)) ∧
            x ∈ FurtherTheory.connectedPart ℚ (fun _ : Fin m => SiteKind.asterisk) ∧
            χ x ∈ FurtherTheory.connectedPart ℚ (fun _ : Fin m => SiteKind.interval)) ∧
      ∀ k, 1 ≤ k →
        ((∀ d, 1 ≤ d → d < k →
            treeReduction (GradedCompletion.log (bracketedIntegral hφ hT hb 0)) d = 0) ↔
          ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k →
            hT.IsMilnorInvariant I j 0) :=
  sorry

end Kontsevich
