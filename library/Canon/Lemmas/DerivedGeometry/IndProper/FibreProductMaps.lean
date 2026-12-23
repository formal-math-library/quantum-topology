import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform

/-!
# Coordinates of maps of fibre products of prestacks

A map into a fibre product of prestacks is given by its two projections and its path.  Here are
the coordinates of the standard maps and the map induced by one of the first factors.

## Main definitions and results

* `DerivedGeometry.Prestack.fibreProduct.path`, `DerivedGeometry.Prestack.fibreProduct.hom_ext`.
* `DerivedGeometry.Prestack.fibreProduct.mapLeft`: functoriality in the first factor.
-/

universe u

open CategoryTheory Limits SSet

noncomputable section

namespace DerivedGeometry.Prestack.fibreProduct

variable {k : Type u} [CommRing k] {X X' U U' V T : Prestack k}

/-- The path of a point of the fibre product. -/
abbrev path (f : X ⟶ V) (g : U ⟶ V) :
    (fibreProduct f g).obj.left ⟶ SSet.VerticalPath V.obj.hom :=
  pullback.snd (InfinityCat.imagesOfPair f.hom g.hom) (SSet.VerticalPath.ends V.obj.hom)

variable {f : X ⟶ V} {g : U ⟶ V}

/-- Maps to a fibre product agree when their projections and paths do. -/
theorem hom_ext {φ ψ : T ⟶ fibreProduct f g} (h₁ : φ ≫ fst f g = ψ ≫ fst f g)
    (h₂ : φ ≫ snd f g = ψ ≫ snd f g) (h₃ : φ.hom.left ≫ path f g = ψ.hom.left ≫ path f g) :
    φ = ψ := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (pullback.hom_ext (pullback.hom_ext ?_ ?_) h₃))
  · exact (Category.assoc _ _ _).trans ((congrArg (fun m : T ⟶ X => m.hom.left) h₁).trans
      (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (fun m : T ⟶ U => m.hom.left) h₂).trans
      (Category.assoc _ _ _).symm)

/-- The first coordinate of a strict cone. -/
@[reassoc]
theorem lift_fst (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) : lift a b h ≫ fst f g = a := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

/-- The second coordinate of a strict cone. -/
@[reassoc]
theorem lift_snd (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) : lift a b h ≫ snd f g = b := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

/-- A strict cone has constant paths. -/
theorem lift_path (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) :
    (lift a b h).hom.left ≫ path f g =
      (a ≫ f).hom.left ≫ SSet.VerticalPath.refl V.obj.hom :=
  pullback.lift_snd _ _ _

variable {g' : U' ⟶ V} (v : U' ⟶ U) (hv : v ≫ g = g')

/-- Changing the second factor keeps the first point. -/
@[reassoc]
theorem mapRight_fst : mapRight f v hv ≫ fst f g = fst f g' := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  exact (Category.assoc _ _ _).trans
    (congrArg (pullback.fst _ _ ≫ ·) ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))

/-- Changing the second factor moves the second point. -/
@[reassoc]
theorem mapRight_snd : mapRight f v hv ≫ snd f g = snd f g' ≫ v := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·)
    (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm)

/-- Changing the second factor keeps the path. -/
theorem mapRight_path : (mapRight f v hv).hom.left ≫ path f g = path f g' :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

variable (f g)

/-- The map to the path replacement starts at the image of the first point. -/
@[reassoc]
theorem toPathReplacement_fst :
    toPathReplacement f g ≫ fst (𝟙 V) g = fst f g ≫ f :=
  toPathReplacement_proj f g

/-- The map to the path replacement keeps the second point. -/
@[reassoc]
theorem toPathReplacement_snd : toPathReplacement f g ≫ snd (𝟙 V) g = snd f g := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_snd _ _ _))

/-- The map to the path replacement keeps the path. -/
theorem toPathReplacement_path : (toPathReplacement f g).hom.left ≫ path (𝟙 V) g = path f g :=
  pullback.lift_snd _ _ _

variable {f g} {f' : X' ⟶ V} (w : X ⟶ X') (hw : w ≫ f' = f)

/-- A map of the first factors over `V` induces a map of fibre products. -/
def mapLeft : fibreProduct f g ⟶ fibreProduct f' g :=
  ObjectProperty.homMk (Over.homMk
    (pullback.lift
      (pullback.lift ((fst f g ≫ w).hom.left) (snd f g).hom.left
        ((Over.w (fst f g ≫ w).hom).trans (Over.w (snd f g).hom).symm))
      (path f g) (by
        subst hw
        refine Eq.trans ?_ pullback.condition
        unfold InfinityCat.imagesOfPair
        apply pullback.hom_ext
        · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
            ?_)
          refine Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
          exact (pullback.lift_fst_assoc _ _ _ _).trans (by simp; rfl)
        · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
            ?_)
          refine Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
          exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)))
    (by
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((pullback.lift_fst_assoc _ _ _ _).trans ?_)
      exact Over.w (fst f g ≫ w).hom))

/-- Changing the first factor moves the first point. -/
@[reassoc]
theorem mapLeft_fst : mapLeft (g := g) w hw ≫ fst f' g = fst f g ≫ w := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

/-- Changing the first factor keeps the second point. -/
@[reassoc]
theorem mapLeft_snd : mapLeft (g := g) w hw ≫ snd f' g = snd f g := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

/-- Changing the first factor keeps the path. -/
theorem mapLeft_path : (mapLeft (g := g) w hw).hom.left ≫ path f' g = path f g :=
  pullback.lift_snd _ _ _

end DerivedGeometry.Prestack.fibreProduct
