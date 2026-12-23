/-
The character conditions of the Lê–Tran theorem in the two parts of the library.
-/
import Canon.Bridge.Proofs.CharacterVariety.CharRing
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Lemmas.CharacterVariety.ComponentTransport
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.SumHomCount
import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupEquiv

/-!
# Character conditions for the groups of a knot

A knot of the sphere isotopic to the link of a knot of space has the group of the sphere image of
the period-one form of that knot, at all base points, so the conditions on the components of its
characters and on its universal character ring agree in the two parts of the library.

## Main results

* `Knot.nonempty_mulEquiv_knotGroup`
* `Knot.hasAbelianAndNonabelianComponent_iff`
* `Knot.isReduced_characterRing_iff`
-/

noncomputable section

open scoped Manifold
open Metric

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The complement of the sphere image of the period-one form is homeomorphic to the complement
of an isotopic knot. -/
theorem nonempty_homeomorph_compl_sphereImage (hiso : K₀.toSphere.IsotopicB K) :
    Nonempty (↥(K₀.toPeriodOne.sphereImage)ᶜ ≃ₜ ↥K.complement) := by
  obtain ⟨e⟩ := Link.nonempty_homeomorph_complement_toSphere K₀
  obtain ⟨e'⟩ := hiso.nonempty_homeomorph_complement
  exact ⟨e.trans e'⟩

/-- The complement of the sphere image of the period-one form of a knot of space is not empty. -/
theorem nonempty_compl_sphereImage (hiso : K₀.toSphere.IsotopicB K) :
    Nonempty ↥(K₀.toPeriodOne.sphereImage)ᶜ := by
  have := Link.pathConnectedSpace_complement_knot K
  obtain ⟨e⟩ := nonempty_homeomorph_compl_sphereImage hiso
  exact (inferInstance : Nonempty ↥K.complement).map e.symm

/-- The group of the sphere image of the period-one form is the group of an isotopic knot, at all
base points. -/
theorem nonempty_mulEquiv_knotGroup (hiso : K₀.toSphere.IsotopicB K) (x : K.complement)
    (y : ↥(K₀.toPeriodOne.sphereImage)ᶜ) :
    Nonempty (Canon.knotGroup K₀.toPeriodOne.sphereImage y ≃*
      FundamentalGroup K.complement x) := by
  have := Link.pathConnectedSpace_complement_knot K
  obtain ⟨e⟩ := nonempty_homeomorph_compl_sphereImage hiso
  exact FundamentalGroup.nonempty_mulEquiv_of_homeomorph e y x

open CharacterVariety in
/-- The characters form the abelian ones and one further component in one library exactly when
they do in the other. -/
theorem hasAbelianAndNonabelianComponent_iff (hiso : K₀.toSphere.IsotopicB K) (x : K.complement) :
    (∀ y : ↥(K₀.toPeriodOne.sphereImage)ᶜ,
      Canon.CharacterVariety.HasAbelianAndNonabelianComponent
        (Canon.knotGroup K₀.toPeriodOne.sphereImage y)) ↔
      ∃ C : Set (characterSet (FundamentalGroup K.complement x)),
        C ≠ abelianCharacters (FundamentalGroup K.complement x) ∧
          AlgebraicSet.irreducibleComponents
              (characterCoordinateRing (FundamentalGroup K.complement x)) =
            {abelianCharacters (FundamentalGroup K.complement x), C} := by
  have := Link.pathConnectedSpace_complement_knot K
  have hfg := Link.fg_fundamentalGroup_complement K x
  have hfg' : ∀ y, Group.FG (Canon.knotGroup K₀.toPeriodOne.sphereImage y) := fun y =>
    let ⟨e⟩ := nonempty_mulEquiv_knotGroup hiso x y
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  constructor
  · intro h
    obtain ⟨y⟩ := nonempty_compl_sphereImage hiso
    have := hfg' y
    obtain ⟨e⟩ := nonempty_mulEquiv_knotGroup hiso x y
    exact exists_irreducibleComponents_eq_pair_of_mulEquiv e
      ((CharacterVariety.hasAbelianAndNonabelianComponent_iff _).1 (h y))
  · intro h y
    have := hfg' y
    obtain ⟨e⟩ := nonempty_mulEquiv_knotGroup hiso x y
    exact (CharacterVariety.hasAbelianAndNonabelianComponent_iff _).2
      (exists_irreducibleComponents_eq_pair_of_mulEquiv e.symm h)

open CharacterVariety in
/-- Two components, one of them abelian, are two component ideals. -/
theorem ncard_componentIdeals_eq_two (hiso : K₀.toSphere.IsotopicB K) (x : K.complement)
    (h : ∃ C : Set (characterSet (FundamentalGroup K.complement x)),
      C ≠ abelianCharacters (FundamentalGroup K.complement x) ∧
        AlgebraicSet.irreducibleComponents
            (characterCoordinateRing (FundamentalGroup K.complement x)) =
          {abelianCharacters (FundamentalGroup K.complement x), C})
    (y : ↥(K₀.toPeriodOne.sphereImage)ᶜ) :
    (Canon.CharacterVariety.componentIdeals
      (Canon.knotGroup K₀.toPeriodOne.sphereImage y)).ncard = 2 := by
  have := Link.pathConnectedSpace_complement_knot K
  have hfg := Link.fg_fundamentalGroup_complement K x
  obtain ⟨e⟩ := nonempty_mulEquiv_knotGroup hiso x y
  have : Group.FG (Canon.knotGroup K₀.toPeriodOne.sphereImage y) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨C, hne, hC⟩ := exists_irreducibleComponents_eq_pair_of_mulEquiv e.symm h
  rw [CharacterVariety.ncard_componentIdeals, hC, Set.ncard_pair hne.symm]

/-- The universal character ring is reduced in one library exactly when it is in the other. -/
theorem isReduced_characterRing_iff (hiso : K₀.toSphere.IsotopicB K) (x : K.complement) :
    (∀ y : ↥(K₀.toPeriodOne.sphereImage)ᶜ, IsReduced
      (Canon.CharacterVariety.characterRing (Canon.knotGroup K₀.toPeriodOne.sphereImage y))) ↔
      IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup K.complement x)) := by
  rw [CharacterVariety.isReduced_charRing_iff]
  constructor
  · intro h
    obtain ⟨y⟩ := nonempty_compl_sphereImage hiso
    obtain ⟨e⟩ := nonempty_mulEquiv_knotGroup hiso x y
    have := h y
    exact Canon.CharacterVariety.isReduced_characterRing_of_mulEquiv e
  · intro h y
    obtain ⟨e⟩ := nonempty_mulEquiv_knotGroup hiso x y
    exact Canon.CharacterVariety.isReduced_characterRing_of_mulEquiv e.symm

end Knot

end
