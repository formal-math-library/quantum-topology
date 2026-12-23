import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.CylinderEnd
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.TwistSheaf
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# The values of sheaves of systems over the end of a cylinder

The unit modules and the values of a family that is identified by an invertible homotopy with the
pushed modules of systems are families over the algebras at the end of a cylinder along reindexed
indices.  Over the cylinder they are the unit family and the start of the homotopy.

## Main definitions and results

* `DerivedGeometry.levelUnitSection`, `DerivedGeometry.levelValues`: the families.
* `DerivedGeometry.valuesPath`: the homotopy, over the end of the cylinder.
* `DerivedGeometry.isIso_map_valuesPath`: it is invertible.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open Limits (pullback)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.DerivedRectification (nerveMapOfSmallHom)

noncomputable section

namespace DerivedGeometry

/-- Restricting along a functor from a category with small homs. -/
theorem comp_nerveHoFunctor_smallHom {B J : Type (u + 1)} [Category.{0} B] [SmallCategory J]
    {X : SSet.{u + 1}} (F : B ⥤ J) (φ : nerve J ⟶ X) :
    F ⋙ nerveHoFunctor φ = nerveHoFunctor (nerveMapOfSmallHom.{u + 1, u + 1} F ≫ φ) := by
  have h₀ : ∀ b, (nerveMapOfSmallHom.{u + 1, u + 1} F).app (op ⦋0⦌) (nerveEquiv.symm b) =
      nerveEquiv.symm (F.obj b) := fun b => ComposableArrows.ext₀ rfl
  refine CategoryTheory.Functor.ext
    (fun b => congrArg (fun v : (nerve J) _⦋0⦌ =>
      HomotopyCategory.mk (V := (truncation 2).obj X) (φ.app (op ⦋0⦌) v)) (h₀ b).symm)
    fun b b' θ => ?_
  exact homMk_congr ((nerve.edgeMk (F.map θ)).map φ)
    ((nerve.edgeMk θ).map (nerveMapOfSmallHom.{u + 1, u + 1} F ≫ φ))
    (congrArg (fun v : (nerve J) _⦋0⦌ => φ.app (op ⦋0⦌) v) (h₀ b).symm)
    (congrArg (fun v : (nerve J) _⦋0⦌ => φ.app (op ⦋0⦌) v) (h₀ b'))
    (congrArg (fun v : (nerve J) _⦋1⦌ => φ.app (op ⦋1⦌) v) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]
  {H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k} {g₁ : nerve J ⟶ DGAlgebra k} (h₁ : ι₁ ≫ H = g₁)
  {B : Type (u + 1)} [Category.{0} B] (e : B ⥤ J)

/-- The unit modules along the algebras. -/
def levelUnitSection (g : nerve B ⟶ DGAlgebra k) : nerve B ⟶ levelFamily g :=
  pullback.lift (g ≫ unitSection k) (𝟙 _) (by
    rw [Category.assoc, moduleFamilyProj, comp_lift, unitSection_algebra, unitSection_toNFin,
      comp_lift, Category.comp_id, comp_const, Category.id_comp])

omit [CharZero k] in
/-- Its values. -/
theorem levelUnitSection_toTotal (g : nerve B ⟶ DGAlgebra k) :
    levelUnitSection g ≫ familyOver.toTotal (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) =
      g ≫ unitSection k :=
  pullback.lift_fst _ _ _

omit [CharZero k] in
/-- Its indices. -/
theorem levelUnitSection_proj (g : nerve B ⟶ DGAlgebra k) :
    levelUnitSection g ≫ levelProj g = 𝟙 _ :=
  pullback.lift_snd _ _ _

variable {ι : Type (u + 1)} [SmallCategory ι] {Φ : nerve J ⊗ (nerve ι ⊗ Δ[1]) ⟶ moduleFamily k}
  (hΦ : Φ ≫ moduleFamilyProj k = fst _ _ ≫ lift g₁ (SSet.const (NFin.pt.{u + 1} 1)))

/-- The values of the start of the homotopy, along the algebras. -/
def levelValues : nerve B ⊗ nerve ι ⟶
    levelFamily (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁) :=
  pullback.lift (nerveMapOfSmallHom.{u + 1, u + 1} e ▷ nerve ι ≫ nerve J ◁ ι₀ ≫ Φ) (fst _ _) (by
    rw [Category.assoc, Category.assoc, hΦ, whiskerLeft_fst_assoc, ← Category.assoc,
      whiskerRight_fst, Category.assoc]
    simp only [comp_lift, comp_const])

omit [CharZero k] in
/-- Their values. -/
theorem levelValues_toTotal :
    levelValues e hΦ ≫ familyOver.toTotal (moduleFamilyProj k)
        (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁) (NFin.pt.{u + 1} 1) =
      nerveMapOfSmallHom.{u + 1, u + 1} e ▷ nerve ι ≫ nerve J ◁ ι₀ ≫ Φ :=
  pullback.lift_fst _ _ _

omit [CharZero k] in
/-- Their indices. -/
theorem levelValues_proj :
    levelValues e hΦ ≫ levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁) = fst _ _ :=
  pullback.lift_snd _ _ _

/-- The values at one index. -/
def valuesFibre (b : B) : nerve ι ⟶ (InfinityCat.fibre
    (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁)) (nerveEquiv.symm b) : SSet.{u + 1}) :=
  Subcomplex.lift (lift (SSet.const (nerveEquiv.symm b)) (𝟙 _) ≫ levelValues e hΦ)
    (range_le_fibre _ _ _ (by rw [Category.assoc, levelValues_proj, lift_fst]))

/-- The values of one system. -/
def valuesOver (a : ι) :
    nerve B ⟶ levelFamily (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁) :=
  lift (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm a)) ≫ levelValues e hΦ

omit [CharZero k] in
/-- They lie over the index. -/
theorem valuesOver_proj (a : ι) :
    valuesOver e hΦ a ≫ levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁) = 𝟙 _ := by
  rw [valuesOver, Category.assoc, levelValues_proj, lift_fst]

/-- The unit at one index. -/
def unitFibre (g : nerve B ⟶ DGAlgebra k) (b : B) :
    (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(levelUnitSection g).app (op ⦋0⦌) (nerveEquiv.symm b), (vertex_mem_fibre_iff _ _ _).2
    (ConcreteCategory.congr_hom (NatTrans.congr_app (levelUnitSection_proj g) (op ⦋0⦌))
      (nerveEquiv.symm b))⟩

/-- A homotopy of families over the algebras, as a family. -/
abbrev homotopyFamily (Φ : nerve J ⊗ (nerve ι ⊗ Δ[1]) ⟶ moduleFamily k) :
    nerve (J × ι) ⊗ Δ[1] ⟶ moduleFamily k :=
  (nerveProdIso J ι).hom ▷ Δ[1] ≫ (α_ _ _ _).hom ≫ Φ

omit [CharZero k] in
include hΦ in
/-- It consists of single modules. -/
theorem range_le_homotopyFamily :
    Subcomplex.range (homotopyFamily Φ) ≤
      InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) := by
  refine range_le_fibre _ _ _ ?_
  have h := hΦ =≫ snd _ _
  simp only [moduleFamilyProj, Category.assoc, lift_snd, comp_const] at h
  rw [homotopyFamily, Category.assoc, Category.assoc, h, comp_const, comp_const]

include h₁ in
/-- The homotopy, over the end of the cylinder. -/
def valuesPath : nerve ((J × ι) × ULift.{u + 1} (Fin 2)) ⟶ cylinderFamily H :=
  pullback.lift ((nerveCylinderIso (J × ι)).hom ≫ Subcomplex.lift _ (range_le_homotopyFamily hΦ))
    (nerveMap (CategoryTheory.Prod.fst (J × ι) _ ⋙ CategoryTheory.Prod.fst J ι ⋙
      CategoryTheory.Prod.sectL J (ULift.up 1))) (by
      have h := hΦ =≫ fst _ _
      simp only [moduleFamilyProj, Category.assoc, lift_fst] at h
      rw [Category.assoc, Subcomplex.lift_ι_assoc, homotopyFamily, Category.assoc, Category.assoc,
        h]
      change _ = nerveMap (CategoryTheory.Prod.fst (J × ι) _ ⋙ CategoryTheory.Prod.fst J ι) ≫
        nerveMap (CategoryTheory.Prod.sectL J (ULift.up 1)) ≫ (nerveCylinderIso J).hom ≫ H
      rw [reassoc_of% (nerveMap_sectL_one_nerveCylinderIso J), h₁]
      rfl)

omit [CharZero k] in
/-- Its values. -/
theorem valuesPath_fst :
    valuesPath h₁ hΦ ≫ pullback.fst _ _ ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      (nerveCylinderIso (J × ι)).hom ≫ homotopyFamily Φ := by
  rw [valuesPath, pullback.lift_fst_assoc, Category.assoc, Subcomplex.lift_ι]

omit [CharZero k] in
/-- It lies over the end. -/
theorem valuesPath_proj :
    valuesPath h₁ hΦ ≫ cylinderProj H =
      nerveMap (CategoryTheory.Prod.fst (J × ι) _ ⋙ CategoryTheory.Prod.fst J ι ⋙
        CategoryTheory.Prod.sectL J (ULift.up 1)) :=
  pullback.lift_snd _ _ _

omit [CharZero k] in
/-- The unit modules over the cylinder. -/
theorem levelUnitSection_toCylinderEnd
    (hU : (H ≫ unitSection k) ≫ moduleFamilyProj k =
      lift (nerveMap (𝟭 J) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1))) :
    levelUnitSection (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁) ≫
        toCylinderEnd (endBase_cylinderBase e h₁) =
      nerveMapOfSmallHom.{u + 1, u + 1} (e ⋙ CategoryTheory.Prod.sectL J (ULift.up 1)) ≫
        toCylinder hU := by
  refine cylinderFamily_hom_ext ?_ ?_
  · simp only [Category.assoc]
    rw [toCylinderEnd_fst, levelUnitSection_toTotal, toCylinder_fst, ← endBase_cylinderBase e h₁]
    rfl
  · rw [Category.assoc, toCylinderEnd_proj, ← Category.assoc, levelUnitSection_proj, Category.assoc,
      toCylinder_proj]
    rfl

omit [CharZero k] in
/-- The values of one system over the cylinder. -/
theorem levelValues_over_toCylinderEnd (a : ι) :
    valuesOver e hΦ a ≫ toCylinderEnd (endBase_cylinderBase e h₁) =
      nerveMapOfSmallHom.{u + 1, u + 1}
          (Functor.prod' e ((Functor.const B).obj a) ⋙
            CategoryTheory.Prod.sectL (J × ι) (ULift.up 0)) ≫ valuesPath h₁ hΦ := by
  rw [valuesOver]
  refine cylinderFamily_hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, toCylinderEnd_fst, levelValues_toTotal, Category.assoc,
      valuesPath_fst]
    simp only [← Category.assoc]
    congr 1
  · rw [Category.assoc, Category.assoc, toCylinderEnd_proj, Category.assoc, valuesPath_proj,
      ← Category.assoc (levelValues e hΦ), levelValues_proj, lift_fst_assoc, Category.id_comp]
    rfl

omit [CharZero k] in
/-- The values at one index over the cylinder. -/
theorem valuesFibre_toCylinderEnd (b : B) :
    (valuesFibre e hΦ b ≫ (InfinityCat.fibre
        (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁)) (nerveEquiv.symm b)).ι) ≫
        toCylinderEnd (endBase_cylinderBase e h₁) =
      nerveMap (CategoryTheory.Prod.sectR (e.obj b) ι ⋙
        CategoryTheory.Prod.sectL (J × ι) (ULift.up 0)) ≫ valuesPath h₁ hΦ := by
  rw [valuesFibre, Subcomplex.lift_ι]
  refine cylinderFamily_hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, toCylinderEnd_fst, levelValues_toTotal, Category.assoc,
      valuesPath_fst]
    simp only [← Category.assoc]
    congr 1
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Prod.ext (ComposableArrows.ext (fun _ => rfl) fun _ _ =>
      (e.map_id b).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
        (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))
  · rw [Category.assoc, Category.assoc, toCylinderEnd_proj, Category.assoc, valuesPath_proj,
      ← Category.assoc (levelValues e hΦ), levelValues_proj, lift_fst_assoc]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ComposableArrows.ext (fun _ => rfl) fun _ _ => Prod.ext
      ((e.map_id b).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
      (Subsingleton.elim _ _)

variable {r : J ⥤ CommAlgCat.{u} k} (V : ι ⥤ BaseChangeSystem r)
  {G : nerve (IndexedModule r) ⊗ Δ[1] ⟶ moduleFamily k}
  (hG : G ≫ moduleFamilyProj k =
    lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))
  (hΦ₁ : nerve J ◁ ι₁ ≫ Φ = (nerveProdIso J ι).inv ≫
    nerveMap (BaseChangeSystem.familySection V) ≫ ι₁ ≫ G)
  (hΦi : ∀ (j : (nerve J) _⦋0⦌) (a : (nerve ι) _⦋0⦌), IsInvertibleEdge
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const j) (lift (SSet.const a) (𝟙 Δ[1])) ≫ Φ))))

omit [CharZero k] in
include hΦ₁ in
/-- The homotopy ends at the pushed systems. -/
theorem nerveMap_sectL_one_valuesPath :
    nerveMap (CategoryTheory.Prod.sectL (J × ι) (ULift.up 1)) ≫ valuesPath h₁ hΦ =
      nerveMap (BaseChangeSystem.familySection V ⋙
        CategoryTheory.Prod.sectL _ (ULift.up 1)) ≫ toCylinder hG := by
  refine cylinderFamily_hom_ext ?_ ?_
  · rw [Category.assoc, valuesPath_fst, Category.assoc, toCylinder_fst,
      reassoc_of% (nerveMap_sectL_one_nerveCylinderIso (J × ι))]
    change _ = nerveMap (BaseChangeSystem.familySection V) ≫
      nerveMap (CategoryTheory.Prod.sectL (IndexedModule r) (ULift.up 1)) ≫
        (nerveCylinderIso _).hom ≫ G
    rw [reassoc_of% (nerveMap_sectL_one_nerveCylinderIso (IndexedModule r))]
    have h := congrArg ((nerveProdIso J ι).hom ≫ ·) hΦ₁
    simp only [Iso.hom_inv_id_assoc] at h
    exact Eq.trans rfl h
  · rw [Category.assoc, valuesPath_proj, Category.assoc, toCylinder_proj]
    exact congrArg (fun F : J × ι ⥤ J => nerveMap (F ⋙
      CategoryTheory.Prod.sectL J (ULift.up 1))) (BaseChangeSystem.familySection_proj V).symm

omit [CharZero k] in
/-- The homotopy lies over identities. -/
theorem isHomLift_map_valuesPath (x : J × ι) :
    (indexFunctor (cylinderProj H)).IsHomLift
      (𝟙 ((x.1, ULift.up 1) : J × ULift.{u + 1} (Fin 2)))
      ((nerveHoFunctor (valuesPath h₁ hΦ)).map (cylinderArrow (J × ι) x)) :=
  isHomLift_homMk _ _ _ ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (valuesPath_proj h₁ hΦ) (op ⦋1⦌))
      (nerve.edgeMk (cylinderArrow (J × ι) x)).edge).trans
    (ComposableArrows.ext₁
      (G := ComposableArrows.mk₁ (𝟙 ((x.1, ULift.up 1) : J × ULift.{u + 1} (Fin 2)))) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

include hΦi in
/-- **The homotopy is invertible over the cylinder.** -/
theorem isIso_map_valuesPath (x : J × ι) :
    IsIso ((nerveHoFunctor (valuesPath h₁ hΦ)).map (cylinderArrow (J × ι) x)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgAlgebra k
  have := quasicategory_cylinderFamily H
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := quasicategory_moduleFamily k
  have : (indexFunctor (cylinderProj H)).IsStronglyCocartesian
      (𝟙 ((x.1, ULift.up 1) : J × ULift.{u + 1} (Fin 2)))
      ((nerveHoFunctor (valuesPath h₁ hΦ)).map (cylinderArrow (J × ι) x)) := by
    refine isStronglyCocartesian_nerveHoFunctor_map (valuesPath_proj h₁ hΦ)
      (cylinderArrow (J × ι) x) (isCoCartesianEdge_cylinderFamily H ?_)
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr
      (isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k) _
        ((isInvertibleEdge_iff_edge _).1 (hΦi (nerveEquiv.symm x.1) (nerveEquiv.symm x.2))))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (valuesPath_fst h₁ hΦ) (op ⦋1⦌))
      (nerve.edgeMk (cylinderArrow (J × ι) x)).edge).trans ?_
    refine (app_nerveCylinderIso_cylinderArrow (homotopyFamily Φ) x).trans ?_
    refine congrArg SSet.yonedaEquiv ?_
    rw [homotopyFamily, ← Category.assoc, ← Category.assoc]
    congr 1
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (indexFunctor (cylinderProj H))
    (𝟙 ((x.1, ULift.up 1) : J × ULift.{u + 1} (Fin 2))) _

end DerivedGeometry
