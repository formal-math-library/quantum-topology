/-
The image of the Kontsevich integral of a string link among the coloured trees and forests.
-/
import Canon.Kontsevich.StringLink
import Canon.Jacobi.ColouredOpenAlgebra
import Canon.Jacobi.Symmetrization
import Canon.Jacobi.TreeDiagram
import Canon.RingTheory.GradedCompletion

/-!
# The tree-reduced Kontsevich integral of a string link

The inverse of the symmetrization map carries the Kontsevich integral `Z(T)` of a string link on
`m` strings to a series in the algebra `B(m)` of coloured open Jacobi diagrams under disjoint
union.  Its image modulo the ideal of the diagrams with a cycle is `Z^t(T)`, whose logarithm for
disjoint union is the tree part used by Habegger and Masbaum.

## Main definitions

* `Kontsevich.IsIntegralTreePart T n b`: the element `b` represents the term of degree `n` of
  `Z^t(T)`.
-/

noncomputable section

namespace Jacobi

variable (k : Type*) [CommRing k] (p : ℕ)

theorem forall_asterisk_free :
    ∀ s : Fin p, (fun _ : Fin p => SiteKind.asterisk) s = SiteKind.interval ∨
      (fun _ : Fin p => SiteKind.asterisk) s = SiteKind.asterisk :=
  fun _ => Or.inr rfl

/-- The diagrams with legs of `p` colours form the ring of `Jacobi.colouredOpenAlgebra`: the
product is the disjoint union. -/
instance colourRing : Ring (TangleSpace k (fun _ : Fin p => SiteKind.asterisk)) :=
  { (inferInstance : AddCommGroup (TangleSpace k (fun _ : Fin p => SiteKind.asterisk))),
    colouredRing k p with }

/-- The product of `B(p)` is bilinear. -/
instance colourAlgebra : Algebra k (TangleSpace k (fun _ : Fin p => SiteKind.asterisk)) :=
  Algebra.ofModule
    (fun r a b => LinearMap.map_smul₂ (TangleSpace.stack k _ (forall_asterisk_free p)) r a b)
    (fun r a b => map_smul (TangleSpace.stack k _ (forall_asterisk_free p) a) r b)

/-- The degree is a grading of `B(p)`. -/
instance colourGradedMonoid :
    SetLike.GradedMonoid (TangleSpace.degreePart k (fun _ : Fin p => SiteKind.asterisk)) where
  one_mem := TangleSpace.of_empty_mem_degreePart k _
  mul_mem := fun _ _ _ _ ha hb =>
    TangleSpace.stack_mem_degreePart k _ (forall_asterisk_free p) ha hb

end Jacobi

namespace Kontsevich

/-- The element `b` of `B(m)` represents the term of degree `n` of `Z^t(T)`, the image of
`χ⁻¹ Z(T)` in the quotient `B^t(m)` of `B(m)` by the span of the diagrams that have a cycle, for
a tangle `T` on `m` strings with the zero framing: `b` differs by a combination of diagrams with
a cycle from an element `b'` of degree `n` that the symmetrization map `χ` carries to the term of
degree `n` of the Kontsevich integral of `T`.  The product of `B^t(m)` is the disjoint union, for
which the diagrams with a cycle span an ideal.

See more: moffatt-aarhus-integral-mu p.14
Convention: coefficients in `ℂ`, where the integral lives; the domain is that of `Kontsevich.stringLinkIntegral`, Morse string links, others getting its default; a relation on representatives, `b'` being unique, so one class modulo cycles in every degree. -/
def IsIntegralTreePart {m : ℕ} (T : TangleB m 0) (n : ℕ)
    (b : Jacobi.TangleSpace ℂ (fun _ : Fin m => Jacobi.SiteKind.asterisk)) : Prop :=
  ∃ b' ∈ Jacobi.TangleSpace.degreePart ℂ (fun _ : Fin m => Jacobi.SiteKind.asterisk) n,
    Jacobi.symmetrization ℂ (List.finRange m) (fun _ : Fin m => Jacobi.SiteKind.asterisk)
        (fun _ : Fin m => Jacobi.SiteKind.interval) (List.nodup_finRange m)
        (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) b' =
        GradedCompletion.component _ n (stringLinkIntegral T 0) ∧
      b - b' ∈ Jacobi.TangleSpace.cyclePart ℂ (fun _ : Fin m => Jacobi.SiteKind.asterisk)

end Kontsevich

end
