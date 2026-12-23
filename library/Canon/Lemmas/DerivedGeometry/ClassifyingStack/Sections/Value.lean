import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Functor

/-!
# The value of sections at the trivial torsor over the field

A coCartesian section over the trivial torsors has at the trivial torsor over the field `k` a
tuple of modules over the resolution of `k`, which the ground ring maps to.

## Main definitions and results

* `DerivedGeometry.TrivialTorsors.origin`, `resolvedGround`, `toResolvedGround`;
* `DerivedGeometry.TrivialTorsors.sectionsValue`, with `sectionsValue_proj`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.TrivialTorsors

variable (k : Type u) [Field k] [CharZero k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The trivial torsor over the field. -/
abbrev origin : TrivialTorsors k H :=
  Translation.torsor (CommAlgCat.of k k)

/-- The trivial torsor over the field, as a vertex. -/
abbrev originVertex : (nerve (TrivialTorsors k H) : SSet.{u + 1}) _⦋0⦌ :=
  nerveEquiv.symm (origin k H)

/-- The resolution of the field. -/
abbrev resolvedGround : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨semifreeResolution (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k)),
    isSemifree_semifreeResolution _⟩

/-- The map from the ground ring to the resolution of the field. -/
abbrev toResolvedGround : groundAlgebra k ⟶ (resolvedGround k).1 :=
  fromGround _

/-- The algebra at the origin is the resolution of the field. -/
theorem resolutionsMap_origin :
    (resolutionsMap k H).app (op ⦋0⦌) (originVertex k H) =
      algebraVertex (resolvedGround k) :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The value of sections at the origin. -/
def sectionsValue :
    (sections k H : SSet.{u + 1}) ⟶ Mod (algebraVertex (resolvedGround k)) :=
  Subcomplex.lift (coCartesianSectionsEval (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1})
      (originVertex k H))
    (InfinityCat.range_le_fibre _ _ _ (by
      refine (congrArg (coCartesianSectionsEval _ _ _ ≫ ·) (lift_fst (moduleFamilyToAlgebra k)
        (moduleFamilyToNFin k)).symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ fst _ _) (coCartesianSectionsEval_comp (moduleFamilyProj k)
            (resolutionsMap k H ▷ NFin.{u + 1}) (originVertex k H))).trans ?_))
      rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp,
        resolutionsMap_origin]))

/-- The value lies over pointed finite sets. -/
theorem sectionsValue_proj :
    sectionsValue k H ≫ modProj (algebraVertex (resolvedGround k)) = sectionsProj k H := by
  refine Eq.trans (b := coCartesianSectionsEval (moduleFamilyProj k)
    (resolutionsMap k H ▷ NFin.{u + 1}) (originVertex k H) ≫ moduleFamilyToNFin k) rfl ?_
  refine (congrArg (coCartesianSectionsEval _ _ _ ≫ ·) (lift_snd (moduleFamilyToAlgebra k)
    (moduleFamilyToNFin k)).symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ snd _ _) (coCartesianSectionsEval_comp (moduleFamilyProj k)
        (resolutionsMap k H ▷ NFin.{u + 1}) (originVertex k H))).trans ?_))
  rw [Category.assoc, whiskerRight_snd, lift_snd]

end DerivedGeometry.TrivialTorsors
