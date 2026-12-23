/-
Statement of the invariance of the minus and hat versions of grid homology.
-/
import Canon.Grid.MarkedMinusHomology
import Canon.Grid.Link
import Canon.Grid.SignAssignment

open scoped Manifold

namespace Grid

namespace Diagram

/-- Invariance of the minus and hat versions of grid homology (Section 3 and the end of
Section 4.2 of Manolescu, Ozsváth, Szabó and Thurston).

Let `K` be an oriented link in the 3-sphere with `l` components, numbered by `Fin l`, and let `G`
and `G'` be grid diagrams presenting `K`, the `O` of the column `start i` of `G` and the `O` of
the column `start' i` of `G'` lying on the component number `i`; the bijections `e` and `e'`
number the components of the two diagrams accordingly.  Let `S` and `S'` be sign assignments.
Through the chosen `O`s the minus homology of `G` and that of `G'` are modules over the
polynomial ring in `l` variables, the variable number `i` acting as the variable of the column
`start i`, respectively `start' i`.  Then there is an isomorphism of modules over this ring from
the minus homology of `G` to that of `G'` which carries the summand of bidegree `(d, s)` onto
the summand of bidegree `(d, s)`, for every `d` and every `s : Fin l → ℚ`.  Moreover the summands
of bidegree `(d, s)` of the hat versions, in which the variables of the columns `start i`,
respectively `start' i`, are set to zero, are isomorphic abelian groups.

Catalogue: qt-cor-hat-grid-homology-is-a-link-invariant

Convention: the `O` chosen on the component `i` is that of the column `start i`, as `G.PresentsAt start K` records; `e` and `e'` are the bijections, unique by `he` and `he'`, that number the components of the diagrams as those of `K`, so that `s` in `ℚ^l` is a multi-grading of each diagram; the summands are subgroups of the minus homology, which has the same elements over either ring.
First proved or stated (we believe): Manolescu, Ozsváth, Szabó, Thurston (2006), On combinatorial link Floer homology. -/
theorem minusHomology_addEquiv_of_presentsAt {n n' l : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Diagram n) (G' : Diagram n') (start : Fin l → Fin n) (start' : Fin l → Fin n')
    (hG : G.PresentsAt start K) (hG' : G'.PresentsAt start' K)
    (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i)
    (e' : G'.Component ≃ Fin l) (he' : ∀ i, e' (G'.comp (start' i)) = i)
    (S : SignAssignment n) (S' : SignAssignment n') :
    (∃ Φ : G.markedMinusHomology ℤ S.sign start ≃ₗ[MvPolynomial (Fin l) ℤ]
        G'.markedMinusHomology ℤ S'.sign start',
      ∀ (d : ℤ) (s : Fin l → ℚ),
        (G.minusHomologyPiece ℤ S.sign d (fun c => s (e c))).map Φ.toAddMonoidHom =
          G'.minusHomologyPiece ℤ S'.sign d (fun c => s (e' c))) ∧
    ∀ (d : ℤ) (s : Fin l → ℚ),
      Nonempty (G.gridHomology ℤ S.sign (Finset.univ.image start) d (fun c => s (e c)) ≃+
        G'.gridHomology ℤ S'.sign (Finset.univ.image start') d (fun c => s (e' c))) := sorry

end Diagram

end Grid
