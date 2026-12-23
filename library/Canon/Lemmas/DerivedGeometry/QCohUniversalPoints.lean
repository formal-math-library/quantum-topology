import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SectionsUniversal
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.CoCartesianSectionsBaseChange

/-!
# Quasi-coherent sheaves on a stackification, on dg points of the prestack

Let `η : T ⟶ Z` be universal among maps to derived stacks and `s` dg points of `Z` indexed by `T`
whose underlying points are equivalent to `η`.  When dg algebras model animated algebras and a
family equivalent to the module family descends along the descent cones, quasi-coherent sheaves on
`Z` are, by restriction along `s`, the coCartesian sections of the module family over `T`.

## Main result

* `DerivedGeometry.Prestack.isEquivalence_restrict_universalPoints`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Restriction of quasi-coherent sheaves along dg points equivalent to a universal map to a
derived stack is an equivalence. -/
theorem isEquivalence_restrict_universalPoints
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) {X : SSet.{u + 1}}
    {q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}} {j : moduleFamily k ⟶ X}
    (hq : IsCoCartesianFibration q) (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    (hdesc : ∀ c : DescentCone k, InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict q (c.cone.hom ▷ NFin.{u + 1} ≫ 𝟙 _) c.inclusion.left))
    {T : Over (animatedAlgebras k)} [Quasicategory T.left] {Z : Prestack k} {η : T ⟶ Z.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) (s : T.left ⟶ (dgPoints Z : SSet.{u + 1}))
    (hs : AreNaturallyEquivalent η.left (s ≫ (dgPoints Z).ι ≫ fst _ _)) :
    InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict (moduleFamilyProj k)
        (dgPoints.algebra Z ▷ NFin.{u + 1}) s) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory ((animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}) :=
    (hT.whiskerRight NFin.{u + 1}).2.1
  have ha := isEquivalence_dgPoints_fst hT Z
  have : Quasicategory Z.points := ha.2.1
  have := hM.1
  have := hq.1
  let g := dgPoints.algebra Z ▷ NFin.{u + 1}
  let a : (dgPoints Z : SSet.{u + 1}) ⟶ Z.points := (dgPoints Z).ι ≫ fst _ _
  have hg : a ▷ NFin.{u + 1} ≫ (Z.proj ▷ NFin.{u + 1} ≫ 𝟙 _) =
      g ≫ toAnimated k ▷ NFin.{u + 1} := by
    rw [Category.comp_id, ← comp_whiskerRight, (isPullback_dgPoints Z).w, ← comp_whiskerRight]
  -- restriction along the underlying points
  have hx : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict q (Z.proj ▷ NFin.{u + 1} ≫ 𝟙 _) (s ≫ a)) :=
    isEquivalence_coCartesianSectionsRestrict_of_areNaturallyEquivalent hq _ hs
      (isEquivalence_coCartesianSectionsRestrict_of_descent hq (𝟙 _) hdesc hη)
  obtain ⟨J, hJ, hJι⟩ := exists_isEquivalence_coCartesianSections_postcomp hM hq
    (hT.whiskerRight NFin.{u + 1}) hj hw g
  obtain ⟨J', hJ', hJι'⟩ := exists_isEquivalence_coCartesianSections_postcomp hM hq
    (hT.whiskerRight NFin.{u + 1}) hj hw (s ▷ NFin.{u + 1} ≫ g)
  have hRa : InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo q a hg) := by
    have := quasicategory_coCartesianSections_of_innerFibration q
      (Z.proj ▷ NFin.{u + 1} ≫ 𝟙 _)
    have := quasicategory_coCartesianSections_of_innerFibration q
      (g ≫ toAnimated k ▷ NFin.{u + 1})
    have := quasicategory_coCartesianSections_of_innerFibration q
      (a ▷ NFin.{u + 1} ≫ Z.proj ▷ NFin.{u + 1} ≫ 𝟙 _)
    exact (isEquivalenceOver_coCartesianSectionsRestrictTo hq a hg
      (isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hq _
        ha).isEquivalence).isEquivalence
  have hg' : s ▷ NFin.{u + 1} ≫ g ≫ toAnimated k ▷ NFin.{u + 1} =
      (s ▷ NFin.{u + 1} ≫ g) ≫ toAnimated k ▷ NFin.{u + 1} := (Category.assoc _ _ _).symm
  have hRs : InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo q s hg') := by
    refine IsEquivalence.of_comp_left hRa ?_
    rw [coCartesianSectionsRestrictTo_comp]
    exact hx.comp (isEquivalence_homOfLE_of_eq (by
      rw [comp_whiskerRight, Category.assoc, hg, hg']) _)
  have hsq := coCartesianSectionsRestrictTo_postcomp (p := moduleFamilyProj k) s hg'
    (rfl : s ▷ NFin.{u + 1} ≫ g = s ▷ NFin.{u + 1} ≫ g) hJι hJι'
  have h := hJ.comp hRs
  rw [← hsq] at h
  have h' := IsEquivalence.of_comp_right hJ' h
  rw [coCartesianSectionsRestrictTo, show Subcomplex.homOfLE _ = 𝟙 _ from rfl,
    Category.comp_id] at h'
  exact h'

end DerivedGeometry.Prestack
