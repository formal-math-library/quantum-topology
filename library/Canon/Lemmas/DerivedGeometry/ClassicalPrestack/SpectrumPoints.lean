import Canon.DerivedGeometry.SchemePoints

/-!
# The points of an algebra are points of its spectrum

## Main definition and results

* `DerivedGeometry.toSpectrumPoints`: the points of an algebra, as points of its spectrum.
* `DerivedGeometry.isIso_toSpectrumPoints`: they are all points.
* `DerivedGeometry.coyonedaEquiv_symm_eq`: points of schemes as maps from the spectrum.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The points of an algebra, as points of its spectrum. -/
abbrev toSpectrumPoints :
    coyoneda.obj (op A) ⟶ (Scheme.schemePoints (.of k)).obj ((algSpec (.of k)).obj (op A)) :=
  coyonedaEquiv.symm (𝟙 ((algSpec (.of k)).obj (op A)))

/-- **The points of an algebra are those of its spectrum.** -/
instance isIso_toSpectrumPoints : IsIso (toSpectrumPoints A) := by
  have (R : CommAlgCat.{u} k) : IsIso ((toSpectrumPoints A).app R) := by
    refine (isIso_iff_bijective _).2 ?_
    have h : Function.Bijective fun x : A ⟶ R => (algSpec (CommRingCat.of k)).map x.op :=
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_bijective _ _).comp
        Quiver.Hom.opEquiv.bijective
    exact (congrArg Function.Bijective (funext fun x => (Category.comp_id _).symm)).mp h
  exact NatIso.isIso_of_isIso_app _

variable {A}

/-- A point of a scheme over an algebra, as a map from the spectrum. -/
theorem coyonedaEquiv_symm_eq {Y : Over (Spec (CommRingCat.of k))}
    (f : (algSpec (.of k)).obj (op A) ⟶ Y) :
    (coyonedaEquiv.symm f : coyoneda.obj (op A) ⟶ (Scheme.schemePoints (.of k)).obj Y) =
      toSpectrumPoints A ≫ (Scheme.schemePoints (.of k)).map f := by
  ext R g
  exact congrArg (· ≫ f) (Category.comp_id ((algSpec (.of k)).map g.op)).symm

/-- The points of algebras are natural. -/
theorem coyoneda_map_comp_toSpectrumPoints {B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    coyoneda.map φ.op ≫ toSpectrumPoints A =
      toSpectrumPoints B ≫ (Scheme.schemePoints (.of k)).map ((algSpec (.of k)).map φ.op) :=
  (coyonedaEquiv_symm_map φ _).symm.trans ((congrArg coyonedaEquiv.symm
    (Category.comp_id ((algSpec (.of k)).map φ.op))).trans (coyonedaEquiv_symm_eq _))

end DerivedGeometry

end
