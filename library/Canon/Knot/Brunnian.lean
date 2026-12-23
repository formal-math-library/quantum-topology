/-
Brunnian links in the 3-sphere, after Habiro, Claspers and finite type invariants of links,
Remark 7.5.
-/
import Canon.Knot.Sphere
import Canon.Knot.Standard

/-!
# Brunnian links

A link in the 3-sphere is Brunnian when all its proper sublinks are trivial: whenever at least
one component is deleted, what is left is an unlink.  The Borromean rings are the classical
example with three components; the Hopf link is Brunnian, and so is every knot.

## Main definition

* `Knot.Link.IsBrunnian L`: every proper sublink of the link `L` in the 3-sphere is isotopic to a
  trivial link.
-/

open scoped Manifold

namespace Knot

namespace Link

/-- A link `L` with `n` components in the 3-sphere is *Brunnian* if each of its proper sublinks
is an unlink: for every `m < n` and every injection `f : Fin m ↪ Fin n`, the sublink of `L`
formed by the components `f 0`, …, `f (m - 1)` is isotopic to the trivial link with `m`
components of the 3-sphere.

See more: habiro-claspers p.60
See more: cdm-vassiliev-book p.36
See more: habiro-claspers p.60
See more: cdm-vassiliev-book p.36
Convention: the 3-sphere is the unit sphere of `ℝ⁴`, and its trivial link with `m` components is the image of `Knot.trivialLink m` under `Knot.Link.toSphere`; sublinks are listed by injections of index sets and compared with the trivial link as links with numbered oriented components, which makes no difference for a trivial link; every knot is Brunnian, and so is the link without components. -/
def IsBrunnian {n : ℕ} (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Prop :=
  ∀ (m : ℕ) (f : Fin m ↪ Fin n), m < n → (L.sublink f).IsotopicB (trivialLink m).toSphere

end Link

end Knot
