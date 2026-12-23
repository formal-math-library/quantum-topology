/-
Statement of the invariance of the grid complex up to filtered quasi-isomorphism.
-/
import Canon.Grid.Filtered
import Canon.Grid.MarkedComplex
import Canon.Grid.Link
import Canon.Grid.SignAssignment
import Mathlib.Data.ZMod.Basic

open scoped Manifold

namespace Grid

namespace Diagram

/-- Invariance of the grid complex up to filtered quasi-isomorphism (Theorem 1.2 of Manolescu,
Ozsváth, Szabó and Thurston).

Let `K` be an oriented link in the 3-sphere with `l` components, numbered by `Fin l`, and let `G`
and `G'` be grid diagrams presenting `K`, the `O` of the column `start i` of `G` and the `O` of
the column `start' i` of `G'` lying on the component number `i`.  The bijections `e` and `e'`
number the components of the two diagrams accordingly, so the Alexander filtrations of the two
grid complexes are indexed by the families `s : Fin l → ℚ`.  Both grid complexes are regarded as
complexes over the polynomial ring in `l` variables, the variable number `i` acting as the
variable of the column `start i`, respectively `start' i`, and having as degree the basis vector
number `i`.  Then for all sign assignments `S` and `S'` the two grid complexes over the integers
are quasi-isomorphic as filtered chain complexes, and so are the two grid complexes over the field
with two elements.

Catalogue: qt-thm-invariance-of-the-grid-complex

Convention: the marking chosen on the component `i` is the `O` of the column `start i`, as `G.PresentsAt start K` records; `e` and `e'` are the bijections of the components of the diagrams with those of `K`, unique by `he` and `he'`; the variable number `i` has degree the basis vector `i`.
First proved or stated (we believe): Manolescu, Ozsváth, Sarkar (2006), A combinatorial description of knot Floer homology [F₂ case, via holomorphic theory]; Manolescu, Ozsváth, Szabó, Thurston (2006), On combinatorial link Floer homology [ℤ case, combinatorial proof over F₂]. -/
theorem filteredQuasiIsomorphic_of_presentsAt {n n' l : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Diagram n) (G' : Diagram n') (start : Fin l → Fin n) (start' : Fin l → Fin n')
    (hG : G.PresentsAt start K) (hG' : G'.PresentsAt start' K)
    (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i)
    (e' : G'.Component ≃ Fin l) (he' : ∀ i, e' (G'.comp (start' i)) = i) :
    (∀ (S : SignAssignment n) (S' : SignAssignment n'),
      FilteredQuasiIsomorphic (fun i : Fin l => Pi.single i (1 : ℚ))
        (G.markedGridComplex ℤ S.sign start e).2.1 (G.markedGridComplex ℤ S.sign start e).2.2
        (G.markedGridComplex ℤ S.sign start e).1
        (G'.markedGridComplex ℤ S'.sign start' e').2.1
        (G'.markedGridComplex ℤ S'.sign start' e').2.2
        (G'.markedGridComplex ℤ S'.sign start' e').1) ∧
      FilteredQuasiIsomorphic (fun i : Fin l => Pi.single i (1 : ℚ))
        (G.markedGridComplex (ZMod 2) (fun _ => 1) start e).2.1
        (G.markedGridComplex (ZMod 2) (fun _ => 1) start e).2.2
        (G.markedGridComplex (ZMod 2) (fun _ => 1) start e).1
        (G'.markedGridComplex (ZMod 2) (fun _ => 1) start' e').2.1
        (G'.markedGridComplex (ZMod 2) (fun _ => 1) start' e').2.2
        (G'.markedGridComplex (ZMod 2) (fun _ => 1) start' e').1 := sorry

end Diagram

end Grid
