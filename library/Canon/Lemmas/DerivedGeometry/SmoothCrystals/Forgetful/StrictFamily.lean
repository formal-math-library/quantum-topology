import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CrystalFamily.AffinePoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.StrictComparison

/-!
# The crystal family at strict points

Strict points are affine points, and the modules of the crystals at them are the modules of the
underlying tuples pulled back.

## Main results

* `DerivedGeometry.DTuplePoint.toAffinePoint_family`;
* `DerivedGeometry.DTuplePoint.areNaturallyEquivalentOver_toAffinePoint_family`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open SmoothCrystals

variable {k : Type u} [Field k] [CharZero k]

/-- Equal diagrams have equal families. -/
theorem affineFamily_congr {C : Type (u + 1)} [Category.{u} C]
    {G G' : C ⥤ Scheme.KFlatTuple (qcsSchemes k)} {b b' : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1}}
    (hG : G = G') (hb : b = b')
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
    (h' : G' ⋙ Scheme.KFlatTuple.proj = b' ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) :
    affineFamily G b h = affineFamily G' b' h' := by
  subst hG hb
  rfl

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : P ≤ qcsSchemes k)

namespace DTuplePoint

omit [CharZero k] in
/-- As affine points, strict points are the strict points. -/
theorem toAffinePoint_toCrystalPoint :
    toAffinePoint hP ⋙ IndexedCrystalPoint.toCrystalPoint P (affineSchemes k) =
      toCrystalPoint hP :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

omit [CharZero k] in
/-- The algebras and positions of strict points. -/
theorem toAffinePoint_base :
    toAffinePoint hP ⋙ IndexedCrystalPoint.base P (affineSchemes k) =
      forget hP ⋙ TuplePoint.base hP :=
  rfl

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- The crystals at strict points, through the affine points. -/
theorem toAffinePoint_crystal :
    toAffinePoint hP ⋙ IndexedCrystalPoint.crystal P (affineSchemes k) = crystal hP :=
  (Functor.assoc (toAffinePoint hP) (IndexedCrystalPoint.toCrystalPoint P (affineSchemes k))
      (CrystalPoint.crystalTuples P (qcsSchemes k))).symm.trans
    (congrArg (· ⋙ CrystalPoint.crystalTuples P (qcsSchemes k)) (toAffinePoint_toCrystalPoint hP))

/-- They lie over the spectra and the positions of the affine points. -/
theorem toAffinePoint_crystal_proj :
    (toAffinePoint hP ⋙ IndexedCrystalPoint.crystal P (affineSchemes k)) ⋙
        Scheme.KFlatTuple.proj = (toAffinePoint hP ⋙ IndexedCrystalPoint.base P (affineSchemes k)) ⋙
          (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) :=
  (congrArg (fun G : DTuplePoint hP ⥤ Scheme.KFlatTuple (qcsSchemes k) =>
      G ⋙ Scheme.KFlatTuple.proj) (toAffinePoint_crystal hP)).trans
    ((crystal_proj hP).trans
      (congrArg (fun b : DTuplePoint hP ⥤ CommAlgCat.{u} k × FinPtd.{u + 1} =>
        b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) (toAffinePoint_base hP).symm))

/-- The crystal family at strict points. -/
theorem toAffinePoint_family :
    nerveMap (toAffinePoint hP) ≫ AffineCrystalPoint.family P =
      affineFamily (crystal hP) (forget hP ⋙ TuplePoint.base hP) (crystal_proj hP) := by
  rw [AffineCrystalPoint.family]
  exact (affineFamily_comp (toAffinePoint hP) (IndexedCrystalPoint.crystal P (affineSchemes k))
      (IndexedCrystalPoint.base P (affineSchemes k)) (IndexedCrystalPoint.crystal_proj P _)
      (toAffinePoint_crystal_proj hP)).trans
    (affineFamily_congr (toAffinePoint_crystal hP) (toAffinePoint_base hP)
      (toAffinePoint_crystal_proj hP) (crystal_proj hP))

variable (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- **The crystal family at strict points has the modules of the underlying tuples.** -/
theorem areNaturallyEquivalentOver_toAffinePoint_family :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (nerveMap (toAffinePoint hP) ≫ AffineCrystalPoint.family P)
      (nerveMap (forget hP) ≫ TuplePoint.family hP c) := by
  rw [toAffinePoint_family]
  exact areNaturallyEquivalentOver_family hP c

end DTuplePoint

end DerivedGeometry

end
