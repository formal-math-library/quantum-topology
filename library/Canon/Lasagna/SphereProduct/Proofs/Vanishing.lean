/-
The vanishing of the skein lasagna module of the product of two 2-spheres, assembled.
-/
import Canon.Lasagna.SphereProduct.Proofs.Cut.Cut
import Canon.Lasagna.SphereProduct.Proofs.Dots.SphereThroughFibre
import Canon.Lasagna.SphereProduct.Proofs.SupportBound
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.Bound
import Canon.Lemmas.Lasagna.SphereSquare.Orientations
import Canon.Lemmas.Lasagna.SphereSquare.Position.Normal
import Canon.Lemmas.Lasagna.SphereSquare.Reduction

/-!
# The vanishing of `S₀(S² × S²)`

Every labelled filling has the class of a normal one, dotted spheres add two points on the sphere
of square zero without changing class or bidegree, and cutting turns a normal filling into a label
on its end link; the groups of end links vanish in large total degree, by Ng's bound on the
Thurston–Bennequin number of a Legendrian model.

## Main result

* `Lasagna.SphereSquare.subsingleton_skeinModule_of_support`: the vanishing for a lasagna algebra
  with a dot whose groups vanish where Khovanov cohomology does.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.SphereSquare

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- **The vanishing from its inputs.**  The skein lasagna module of `S² × S²` vanishes for every
orientation, if the lasagna algebra has a class of one dot and its group of a link shown by a framed
link vanishes where the Khovanov cohomology of the latter does. -/
theorem subsingleton_skeinModule_of_support {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}
    (hx : A.IsDot x)
    (support : ∀ (K : SphereLink) (n : ℕ) (Lf : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
      (w : ℤ), IsShownBy K Lf → HasFramingNumber Lf w → ∀ h q : ℤ,
        Subsingleton (Lf.toLink.khovanovCohomology h (-q + w)) → Subsingleton (A.space K (h, q)))
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Subsingleton (SkeinModule A o (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
  subsingleton_skeinModule_orientation
    (subsingleton_skeinModule_of_normal (fun F => exists_isNormalFilling_mk_eq F)
      (exists_dots_of_isDot hx) (fun k₁ k₂ D F hF => EndData.exists_endLink_mk_eq k₁ k₂ D F hF)
      (exists_bound_endLink exists_endLink_legendrianModel support)) o

end Lasagna.SphereSquare

end
