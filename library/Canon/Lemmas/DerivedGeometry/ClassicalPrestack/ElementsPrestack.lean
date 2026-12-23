import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.InfinityCat.NerveLeftFibration

/-!
# Prestacks of elements and their de Rham prestacks

A functor of sets on the points of a prestack in groupoids gives a prestack of elements over it,
whose points form a left fibration over the points.  Squares of points that are pullbacks give
pullback squares of de Rham prestacks.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.elementsPrestack X F`, with `elementsProj`.
* `DerivedGeometry.ClassicalPrestack.isPullback_nerveMap_elementsMap`.
* `DerivedGeometry.ClassicalPrestack.isPullback_points_deRhamMap`,
  `DerivedGeometry.ClassicalPrestack.isPullback_points_deRhamMap_toPoint`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

section

variable (X : ClassicalPrestack k) (F : X.obj ⥤ Type u)

/-- The prestack of elements of a functor of sets on the points of a prestack in groupoids. -/
def elementsPrestack : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (CategoryOfElements.π F ⋙ X.p)
  exists_lift a S f := by
    obtain ⟨b, φ, hφ⟩ := X.exists_lift a.1 (f : X.p.obj a.1 ⟶ S)
    exact ⟨⟨b, F.map φ a.2⟩, CategoryOfElements.homMk a ⟨b, F.map φ a.2⟩ φ rfl,
      IsHomLift.of_fac' (CategoryOfElements.π F ⋙ X.p) f _ rfl
        (@IsHomLift.codomain_eq _ _ _ _ X.p _ _ _ _ _ φ hφ)
        (@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ _ φ hφ)⟩
  isStronglyCocartesian {a b} φ :=
    isStronglyCocartesian_of_unique (CategoryOfElements.π F ⋙ X.p) φ fun {c} g φ' h => by
      obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := X.existsUnique_factor φ.1 φ'.1 g h.symm
      refine ⟨CategoryOfElements.homMk b c χ ?_, ⟨hχ, CategoryOfElements.ext F _ _ hc⟩,
        fun χ' hχ' => CategoryOfElements.ext F _ _
          (hu χ'.1 ⟨hχ'.1, congrArg Subtype.val hχ'.2⟩)⟩
      rw [← φ.2, ← φ'.2, ← hc]
      exact (Functor.map_comp_apply F φ.1 χ a.2).symm

/-- The projection from a prestack of elements. -/
def elementsProj : (elementsPrestack X F).toBasedCategory ⥤ᵇ X.toBasedCategory where
  toFunctor := CategoryOfElements.π F
  w := rfl

/-- The points of a prestack of elements form a left fibration over the points. -/
theorem leftFibrations_pointsMap_elementsProj :
    SSet.leftFibrations (pointsMap (elementsProj X F)) := by
  refine InfinityCat.leftFibrations_nerveMap_of_existsUnique (CategoryOfElements.π F)
    (fun a S f => ⟨⟨S, F.map f a.2⟩, ⟨f, rfl⟩, IsHomLift.map (CategoryOfElements.π F)
      (CategoryOfElements.homMk a ⟨S, F.map f a.2⟩ f rfl)⟩)
    fun {a b} φ c g w h => ⟨CategoryOfElements.homMk b c w ?_,
      ⟨rfl, CategoryOfElements.ext F _ _ h⟩, fun χ hχ => CategoryOfElements.ext F _ _ hχ.1⟩
  rw [← φ.2, ← g.2, show g.1 = φ.1 ≫ w from h.symm]
  exact (Functor.map_comp_apply F φ.1 w a.2).symm

end

omit [CommRing k] in
/-- Inverse transformations give inverse functors of elements. -/
theorem elementsMap_comp_eq_id {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u} {f : F ⟶ G}
    {g : G ⟶ F} (h : f ≫ g = 𝟙 F) :
    CategoryOfElements.map f ⋙ CategoryOfElements.map g = 𝟭 F.Elements := by
  have hobj : ∀ a : F.Elements,
      (CategoryOfElements.map f ⋙ CategoryOfElements.map g).obj a = a := fun ⟨c, x⟩ =>
    congrArg (Sigma.mk c) (ConcreteCategory.congr_hom (congrArg (fun e => NatTrans.app e c) h) x)
  refine CategoryTheory.Functor.ext hobj fun a b φ => (CategoryOfElements.π F).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)

omit [CommRing k] in
/-- The nerve of a map of elements along a natural isomorphism with a composite is a pullback. -/
theorem isPullback_nerveMap_elementsMap {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)}
    [Category.{u} D] {T : C ⥤ D} {F : D ⥤ Type u} {G : C ⥤ Type u} (η : G ≅ T ⋙ F) :
    IsPullback (nerveMap (CategoryOfElements.map η.hom ⋙ InfinityCat.elementsBaseMap T F))
      (nerveMap (CategoryOfElements.π G)) (nerveMap (CategoryOfElements.π F)) (nerveMap T) := by
  let i : (nerve G.Elements : SSet.{u + 1}) ≅ nerve (T ⋙ F).Elements :=
    { hom := nerveMap (CategoryOfElements.map η.hom)
      inv := nerveMap (CategoryOfElements.map η.inv)
      hom_inv_id := congrArg nerveMap (elementsMap_comp_eq_id η.hom_inv_id)
      inv_hom_id := congrArg nerveMap (elementsMap_comp_eq_id η.inv_hom_id) }
  exact (InfinityCat.isPullback_nerve_elementsBaseMap T F).flip.of_iso i.symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans ((Iso.inv_hom_id_assoc i _).symm))
    ((Category.comp_id _).trans ((Iso.inv_hom_id_assoc i _).symm)) (by simp) (by simp)

variable {X Y : ClassicalPrestack k}

/-- The points under the points of a de Rham prestack. -/
abbrev deRhamPoints (X : ClassicalPrestack k) : X.deRham.points ⟶ X.points :=
  (fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _

/-- The points of a map of de Rham prestacks are pulled back from the map of points. -/
theorem isPullback_deRhamPoints (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    IsPullback (deRhamPoints X) (Prestack.Hom.points (deRhamMap F)) (pointsMap F)
      (deRhamPoints Y) := by
  refine IsPullback.of_bot ?_ ?_
    (isPullback_fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k))
  · exact (congrArg₂ (fun a b => IsPullback (deRhamPoints X) a b
      (animatedAlgebras.reducedPiZero k)) (Prestack.Hom.points_proj (deRhamMap F))
      (pointsMap_pointsProjection F)).mpr
        (isPullback_fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k))
  · ext d ⟨⟨x, a⟩, h⟩
    rfl

/-- The points of a map of de Rham prestacks form a left fibration when those of the morphism
do. -/
theorem leftFibrations_points_deRhamMap (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (hF : SSet.leftFibrations (pointsMap F)) :
    SSet.leftFibrations (Prestack.Hom.points (deRhamMap F)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_deRhamPoints F) hF

variable {P Q : ClassicalPrestack k} {t : Q.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {a : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- A pullback square of points gives one of points of de Rham prestacks. -/
theorem isPullback_points_deRhamMap {b : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {s : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (h : IsPullback (pointsMap t) (pointsMap a) (pointsMap b) (pointsMap s))
    (w : deRhamMap t ≫ deRhamMap b = deRhamMap a ≫ deRhamMap s) :
    IsPullback (Prestack.Hom.points (deRhamMap t)) (Prestack.Hom.points (deRhamMap a))
      (Prestack.Hom.points (deRhamMap b)) (Prestack.Hom.points (deRhamMap s)) := by
  refine IsPullback.of_right ?_ (congrArg Prestack.Hom.points w) (isPullback_deRhamPoints b)
  rw [← (isPullback_deRhamPoints t).w, ← (isPullback_deRhamPoints s).w]
  exact (isPullback_deRhamPoints a).paste_horiz h

/-- A pullback square of points over algebras gives one of points of de Rham prestacks over
animated algebras. -/
theorem isPullback_points_deRhamMap_toPoint
    (h : IsPullback (pointsMap t) (pointsMap a) X.pointsProjection P.pointsProjection) :
    IsPullback (Prestack.Hom.points (deRhamMap t)) (Prestack.Hom.points (deRhamMap a))
      (Prestack.Hom.points (Prestack.toPoint X.deRham))
      (Prestack.Hom.points (Prestack.toPoint P.deRham)) := by
  have hX := isPullback_fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)
  have hP : deRhamPoints P ≫ P.pointsProjection = _ :=
    (isPullback_fibreProduct P.pointsProjection (animatedAlgebras.reducedPiZero k)).w
  have h' := (isPullback_deRhamPoints a).paste_horiz h
  rw [hP, (isPullback_deRhamPoints t).w] at h'
  exact IsPullback.of_right h'
    ((Prestack.Hom.points_proj (deRhamMap t)).trans
      (Prestack.Hom.points_proj (deRhamMap a)).symm) hX

end DerivedGeometry.ClassicalPrestack

end
