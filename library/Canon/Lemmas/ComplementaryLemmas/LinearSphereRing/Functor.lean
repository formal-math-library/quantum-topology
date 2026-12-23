import Canon.Lemmas.ComplementaryLemmas.LinearSphereRing.HomotopyRing
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.LinearMonoidAlgebra
import Canon.Lemmas.FurtherTheory.StolzTeichner.RingMaps

/-!
# The Eilenberg–MacLane functor

A homomorphism of commutative rings, applied to the coefficients of linear combinations of points of
the spheres, is a map of Eilenberg–MacLane ring spectra. The functor `π₀` takes it back to the
homomorphism.

## Main definitions

* `ComplementaryLemmas.LinearSphereRing.functor`: the functor from commutative rings to ring spectra.
* `ComplementaryLemmas.LinearSphereRing.functorIso`: the isomorphisms `π₀(HR) = R`.
* `ComplementaryLemmas.LinearSphereRing.bijective_pointClass`: they come from the points of `(HR)₀`.
-/

open CategoryTheory FurtherTheory FurtherTheory.StableConjugation FurtherNotions

noncomputable section

namespace ComplementaryLemmas.LinearSphereRing

open LinearSphere SpectralScheme

/-- The functor that sends a commutative ring to its Eilenberg–MacLane ring spectrum. -/
def functor : CommRingCat.{0} ⥤ CommutativeRingSpectrum where
  obj R := linearSphereRing R
  map φ := ringMap φ.hom
  map_id _ := ringSpectrum_hom_ext fun _ _ => ext_value fun _ => rfl
  map_comp _ _ := ringSpectrum_hom_ext fun _ _ => ext_value fun _ => rfl

/-- The ring `π₀` of the Eilenberg–MacLane ring spectrum of `R` is `R`. -/
def functorIso : functor ⋙ FurtherNotions.homotopyRing ≅ 𝟭 CommRingCat.{0} :=
  (NatIso.ofComponents (F := 𝟭 CommRingCat.{0}) (G := functor ⋙ FurtherNotions.homotopyRing) (fun R =>
    (RingEquiv.ofBijective (toHomotopyRing R) bijective_toHomotopyRing).toCommRingCatIso)
    fun φ => by
      classical
      ext r
      refine Eq.trans ?_
        (HomotopyRing.mapHom_mk (ringMap φ.hom) ⟨⟨2, le_rfl⟩, multipleLoop r 2⟩).symm
      refine congrArg (fun p => HomotopyRing.mk (A := linearSphereRing _) ⟨⟨2, le_rfl⟩, p⟩)
        (GenLoop.ext _ _ fun t => LinearSphere.ext fun x => ?_)
      refine (coeff_multipleLoop _ t x).trans (Eq.trans ?_
        (congrArg φ.hom (coeff_multipleLoop r t x)).symm)
      rw [apply_ite φ.hom, map_zero]
      rfl).symm

/-- Every element of `π₀(HA)` is the class of exactly one point of `(HA)₀`. -/
theorem bijective_pointClass (A : Type) [CommRing A] :
    Function.Bijective fun a : A => pointClass ((pointsEquiv A).symm a) := by
  have h (a : A) : pointClass ((pointsEquiv A).symm a) =
      homotopyGroupEquiv (linearSphereRing A) 0 (toHomotopyRing A a) := by
    refine Eq.trans ?_ (homotopyGroupEquiv_multipleClass a 2 le_rfl).symm
    refine congrArg (loopClass (X := (linearSphereRing A).obj.toMatrixGroupSpectrum) le_rfl) ?_
    refine Eq.trans (congrArg (stabilize _) ?_) (stabilize_multipleLoop a 1)
    refine Eq.trans (congrArg (stabilize _) ?_) (stabilize_multipleLoop a 0)
    classical
    refine GenLoop.ext _ _ fun t => LinearSphere.ext fun x => ?_
    refine Eq.trans ?_ ((coeff_multipleLoop a t x).trans (if_pos fun i => i.elim0)).symm
    exact (value_combination _ _ x).trans (by simp [Subsingleton.elim x 0])
  exact (congrArg Function.Bijective (funext h)).mpr
    ((homotopyGroupEquiv (linearSphereRing A) 0).bijective.comp bijective_toHomotopyRing)

end ComplementaryLemmas.LinearSphereRing
