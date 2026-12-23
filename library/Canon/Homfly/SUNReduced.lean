/-
The part of Blanchet's category `H^{N,K}` of degree zero modulo `N`.
-/
import Canon.Homfly.SUNSkein
import Canon.TensorCat.AdditiveCompletion
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Blanchet's reduced category

* `Homfly.SUNSkeinCategory.expandedDegree l`: the algebraic number of points in the expansion of
  a row `l` of signed labelled points.
* `Homfly.SUNSkeinCategory.reducedSubcategory k N x s`: the finite direct sums of rows of labelled
  points of degree `0` modulo `N`, as a property of objects of `H^{N,K}` with direct sums.
-/

open CategoryTheory

universe w

noncomputable section

namespace Homfly.SUNSkeinCategory

variable {k : Type w} [Field k] {s : kˣ}

/-- The degree of a row of signed labelled points: the number of cells of the labels, those of the
downward points, whose sign is `true`, counted negatively. -/
def expandedDegree (l : List (completionLabels s × Bool)) : ℤ :=
  (l.map fun p => if p.2 then -(p.1.1.cells.card : ℤ) else (p.1.1.cells.card : ℤ)).sum

/-- The objects graded zero modulo `N` of `H^{N,K}` with finite direct sums added: the finite
direct sums, the empty one included, of the rows of signed labelled points whose degree, the
algebraic number of points in the expansion, is a multiple of `N`.  At the parameters of level `K`
the full subcategory on this property is `H^{PSU(N,K)}`.

Convention: direct sums are added; degree zero mod `N` is read on summands (rows; at the source's parameters, simples); `K` is read off `s`, other `N`, `K`, parameters get the same formula; for coprime `N, K` this stands for `H̃^{N,K}`: its vertices identify an orbit with a representative, here `N ∣` cells.

See more: blanchet-hecke-algebras-modular p.16
See more: blanchet-hecke-algebras-modular p.18
See more: blanchet-hecke-algebras-modular p.17 -/
def reducedSubcategory (k : Type w) [Field k] (N : ℕ) (x s : kˣ) :
    ObjectProperty (TensorCat.additiveCompletion (SUNSkeinCategory k N x s)).carrier :=
  fun X => ∃ (n : ℕ)
    (l : Fin n → {l : List (completionLabels s × Bool) // (N : ℤ) ∣ expandedDegree l}),
    ∃ b : Limits.Bicone fun i =>
      (TensorCat.additiveCompletion.embedding (SUNSkeinCategory k N x s)).obj
        (signedRow (fun μ : completionLabels s => young (k := k) (N := N) x s μ.1) (l i).1),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X)

end Homfly.SUNSkeinCategory

end
