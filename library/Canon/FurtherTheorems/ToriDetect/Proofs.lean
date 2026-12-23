/-
One torus for each component detects invertibility of once-extended field theories: proof.
-/
import Canon.Lemmas.Bordism.Torus.InvertibleTorus
import Canon.Lemmas.Checks.Proofs.HigherCat.PicardFactorisation
import Canon.Lemmas.FurtherTheorems.TorusFrames.Closed
import Canon.FurtherTheorems.ToriDetect.Statements

/-!
# One torus for each component detects invertibility: proof

A theory with an invertible value at one framed torus for each component of the space of the
tangential structure has invertible values at all structures on the torus, and so it is invertible.
-/

open HigherBord HigherCat CategoryTheory

namespace FurtherTheorems.ToriDetect

/-- **One torus for each component detects invertibility** (Schommer-Pries).

Route: the source inducts on the dimension: it reduces along a circle to structures with trivial
holonomy, starts from the spherophilic structures on surfaces, and compares the framings of the
torus by diffeomorphisms of a framed 2-torus. Here there is no induction on the dimension. First the
value at every structure on the torus is shown to be invertible. A torus is a composite of two half
circles times the other circles, and these are invertible as soon as the value at one slice, turned
once along the circle, is (`FurtherTheorems.TorusCircles.axisInvertible_of_slice`); shears of the
torus, as in the source, then lead from every structure to constant frames turned once along the
first circle (`FurtherTheorems.TorusFrames.Framing.isInvertible_of_turnedOn`), which are the framed
tori. The rest is the argument of the converse direction for all structures: closed products of
spheres, handles, Morse slabs (`HigherBord.hasInvertibleHandles_of_tori`,
`HigherBord.isInvertibleTheory_of_hasInvertibleHandles`). -/
theorem isInvertibleTheory_and_factorsThroughPicard_proved {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + (k + 1)))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + (k + 1)))) ξ.bundle.E
      (1 + (k + 1)) (1 + 1)) C).Obj)
    (hZ : HasInvertibleFramedTorusValues Z) :
    symmMonoidalFun.IsInvertibleTheory Z ∧ symmMonoidalFun.FactorsThroughPicard Z := by
  classical
  have h : symmMonoidalFun.IsInvertibleTheory Z := isInvertibleTheory_of_hasInvertibleHandles hC
    (hasInvertibleHandles_of_tori (by omega) hC
      (TorusFrames.closedInvertible_of_hasInvertibleFramedTorusValues hC hk hZ)
      fun _ hn ha hP => Torus.objectInvertible_of_closedInvertible hC hn ha hP)
  exact ⟨h, (Checks.factorsThroughPicard_iff_isInvertibleTheory hC Z).2 h⟩

end FurtherTheorems.ToriDetect
