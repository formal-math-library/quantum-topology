import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerAnodyne
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerModel

/-!
# The thickenings are initial among the points of finite type

The points of finite type under a point `y` and the tautological one are among all such points, and
contain the thickenings of `y`. So the coreflection onto the tower restricts to them, and for
nontrivial `y` the nerve of the tower is left anodyne there as well.

## Main results

* `DerivedGeometry.DeRhamLine.leftAnodyne_towerArrowsMap`: initiality of the tower.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] (y : (finitePoints k).FullSubcategory)

/-- Structured arrows among the points of finite type, read among all points. -/
def forgetFiniteArrows : StructuredArrow y (Under.forget (finiteTaut k)) ⥤
    StructuredArrow y.obj (Under.forget (LinePoint.taut k)) where
  obj W := StructuredArrow.mk (Y := Under.mk W.right.hom.hom) W.hom.hom
  map g := StructuredArrow.homMk
    (Under.homMk g.right.right.hom (congrArg (fun p => p.hom) (Under.w g.right)))
    (congrArg (fun p => p.hom) (StructuredArrow.w g))

/-- Two maps out of a thickening among the points of finite type under both agree. -/
theorem finiteTower_hom_ext {n : ℕᵒᵖ} {W : StructuredArrow y (Under.forget (finiteTaut k))}
    (p q : (finiteTower y).obj n ⟶ W) : p = q :=
  StructuredArrow.ext _ _ (Under.UnderMorphism.ext (ObjectProperty.hom_ext _
    (congrArg (fun g => g.right.right) (LinePoint.tower_hom_ext y.obj
      ((forgetFiniteArrows y).map p) ((forgetFiniteArrows y).map q)))))

/-- A point of finite type under both receives a map from the thickening of the order of its
displacement. -/
theorem exists_fromFiniteTower (W : StructuredArrow y (Under.forget (finiteTaut k))) :
    Nonempty ((finiteTower y).obj (op (LinePoint.order y.obj ((forgetFiniteArrows y).obj W))) ⟶
      W) := by
  obtain ⟨p⟩ := LinePoint.exists_fromTower y.obj ((forgetFiniteArrows y).obj W)
  exact ⟨StructuredArrow.homMk
    (Under.homMk (ObjectProperty.homMk p.right.right) (ObjectProperty.hom_ext _ (Under.w p.right)))
    (ObjectProperty.hom_ext _ (StructuredArrow.w p))⟩

/-- The tower, between small categories. -/
def smallFiniteTower : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤
    AsSmall.{u + 1} (StructuredArrow y (Under.forget (finiteTaut k))) :=
  towerArrows y ⋙ AsSmall.up

/-- The coreflection onto the tower. -/
def finiteTowerIndex : AsSmall.{u + 1} (StructuredArrow y (Under.forget (finiteTaut k))) ⥤
    AsSmall.{u + 1, 0, 0} ℕᵒᵖ :=
  AsSmall.down ⋙ forgetFiniteArrows y ⋙ AsSmall.up ⋙ LinePoint.towerIndex y.obj

/-- The tower retracts onto its indices. -/
theorem smallFiniteTower_comp_finiteTowerIndex [Nontrivial y.obj.alg] :
    smallFiniteTower y ⋙ finiteTowerIndex y = 𝟭 _ :=
  CategoryTheory.Functor.ext
    (fun n => congrArg (AsSmall.up.{0, 0, u + 1} (C := ℕᵒᵖ)).obj
      (congrArg op (LinePoint.order_tower y.obj (AsSmall.down.obj n))))
    fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)

/-- The map from the thickening of the order. -/
def finiteTowerCounit : finiteTowerIndex y ⋙ smallFiniteTower y ⟶ 𝟭 _ where
  app W := AsSmall.up.map (exists_fromFiniteTower y (AsSmall.down.obj W)).some
  naturality _ _ _ := ULift.ext _ _ (finiteTower_hom_ext y _ _)

/-- Reading a chain in the category is an isomorphism. -/
theorem isIso_nerveOfAsSmall {C : Type (u + 1)} [Category.{u} C] :
    IsIso (InfinityCat.nerveOfAsSmall C) :=
  ⟨⟨InfinityCat.nerveToAsSmall C, rfl, rfl⟩⟩

/-- **Initiality.** For a nontrivial point of finite type the tower of thickenings is left anodyne
among the points of finite type under it and the tautological point. -/
theorem leftAnodyne_towerArrowsMap [Nontrivial y.obj.alg] :
    SSet.leftAnodyne (towerArrowsMap y) :=
  have := isIso_nerveOfAsSmall (C := StructuredArrow y (Under.forget (finiteTaut k)))
  (MorphismProperty.cancel_right_of_respectsIso SSet.leftAnodyne
    (nerveMap (smallFiniteTower y)) (InfinityCat.nerveOfAsSmall _)).2
    (InfinityCat.leftAnodyne_nerveMap_of_coreflection (smallFiniteTower_comp_finiteTowerIndex y)
      (finiteTowerCounit y) fun _ => ULift.ext _ _ (finiteTower_hom_ext y _ _))

/-- The tower of thickenings of a nontrivial point is a monomorphism. -/
theorem mono_towerArrowsMap [Nontrivial y.obj.alg] : Mono (towerArrowsMap y) := by
  have := InfinityCat.mono_nerveMap_of_retraction (smallFiniteTower_comp_finiteTowerIndex y)
  have := isIso_nerveOfAsSmall (C := StructuredArrow y (Under.forget (finiteTaut k)))
  exact mono_comp (nerveMap (smallFiniteTower y)) (InfinityCat.nerveOfAsSmall _)

end DerivedGeometry.DeRhamLine

end
