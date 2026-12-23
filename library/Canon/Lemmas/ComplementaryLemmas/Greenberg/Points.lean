import Canon.AlgebraicGeometry.Variety.WeilRestriction
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsFullyFaithful
import Mathlib.Algebra.DualNumber

/-!
# The Greenberg transform is unique

A scheme over `k` is determined by its points in all `k`-algebras, so there is at most one scheme
that represents the functor of points of a Greenberg transform.  In particular the transform of a
point is a point, and not a point with nilpotent functions.

## Main results

* `nonempty_iso`: two Greenberg transforms of the same scheme are isomorphic over `k`.
* `isGreenbergTransform_point`: the spectrum of `k` is the transform of the spectrum of `R_n`.
* `not_isGreenbergTransform_dualNumber`: the spectrum of the dual numbers is not.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComplementaryLemmas.Greenberg

/-- The points of a scheme on algebras are the morphisms from their spectra. -/
noncomputable def pointsIso {B : CommRingCat.{u}} (Y : Over (Spec B)) :
    (commAlgCatEquivUnder B).functor ⋙ pointsFunctor Y ≅ (algSpec B).rightOp ⋙ yoneda.obj Y :=
  Functor.isoWhiskerRight (commAlgCatEquivUnder B).unitIso.symm ((algSpec B).rightOp ⋙ yoneda.obj Y)

/-- A scheme over `Spec B` is determined by its points on all `B`-algebras. -/
theorem nonempty_iso_of_pointsFunctor_iso {B : CommRingCat.{u}} {X Y : Over (Spec B)}
    (e : (commAlgCatEquivUnder B).functor ⋙ pointsFunctor X ≅
      (commAlgCatEquivUnder B).functor ⋙ pointsFunctor Y) : Nonempty (X ≅ Y) :=
  ⟨fullyFaithfulYonedaAlgSpec.preimageIso
    (Functor.isoWhiskerLeft (unopUnop _) ((pointsIso X).symm ≪≫ e ≪≫ pointsIso Y))⟩

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {R : Type u} [CommRing R]
  [IsLocalRing R] {n : ℕ} [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)]

/-- **The Greenberg transform is unique** up to isomorphism over `k`. -/
theorem nonempty_iso {X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ n)))}
    {G G' : Over (Spec (.of k))} (h : IsGreenbergTransform p k R n X G)
    (h' : IsGreenbergTransform p k R n X G') : Nonempty (G ≅ G') :=
  nonempty_iso_of_pointsFunctor_iso (h.some ≪≫ h'.some.symm)

/-- The Greenberg transform of the point `Spec R_n` is the point `Spec k`. -/
theorem isGreenbergTransform_point :
    IsGreenbergTransform p k R n (Over.mk (𝟙 _)) (Over.mk (𝟙 _)) :=
  ⟨NatIso.ofComponents
    (fun _ => Equiv.toIso
      { toFun _ := Over.mkIdTerminal.from _
        invFun _ := Over.mkIdTerminal.from _
        left_inv _ := Over.mkIdTerminal.hom_ext _ _
        right_inv _ := Over.mkIdTerminal.hom_ext _ _ })
    fun _ => by ext; exact Over.mkIdTerminal.hom_ext _ _⟩

/-- The double point `Spec k[ε]` is not a Greenberg transform of the point `Spec R_n`. -/
theorem not_isGreenbergTransform_dualNumber [Nontrivial k] :
    ¬ IsGreenbergTransform p k R n (Over.mk (𝟙 _))
      ((algSpec (.of k)).obj (op (.of k (DualNumber k)))) := fun h => by
  obtain ⟨e⟩ := nonempty_iso h isGreenbergTransform_point
  have h1 : 𝟙 (op (CommAlgCat.of k (DualNumber k))) =
      (CommAlgCat.ofHom ((TrivSqZeroExt.inlAlgHom k k k).comp (TrivSqZeroExt.fstHom k k k))).op :=
    algSpec.fullyFaithful.map_injective ((cancel_mono e.hom).1 (Over.mkIdTerminal.hom_ext _ _))
  have h2 := congrArg (fun f => f.unop.hom DualNumber.eps) h1
  exact one_ne_zero (α := k) (congrArg TrivSqZeroExt.snd h2)

end ComplementaryLemmas.Greenberg
