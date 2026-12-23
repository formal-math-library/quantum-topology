import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.PullbackFibreHo

/-!
# The modules over a cylinder of diagrams of semifree algebras

A homotopy of diagrams of semifree algebras over an index pulls the modules back to the index
times an interval.  Families of modules over the homotopy give functors to the homotopy category
there, with strongly cocartesian arrows along the interval where their components are
coCartesian, and the fibres at the vertices are those of the modules over the algebras.

## Main definitions and results

* `DerivedGeometry.cylinderFamily H`: the pulled back family.
* `DerivedGeometry.toCylinder`: maps to it from families over the homotopy.
* `DerivedGeometry.isStronglyCocartesian_cylinderArrow`: the arrows along the interval.
* `DerivedGeometry.cylinderFibre`: the fibres.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open Limits (pullback)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace DerivedGeometry

/-- The fibre in the pullback is the fibre. -/
theorem fibreTo_fst {D : Type u} [Category.{u} D] {Z B : SSet.{u}} (q : Z ⟶ B) (j : nerve D ⟶ B)
    (d : D) : fibreTo q j d ≫ pullback.fst q j = (InfinityCat.fibre q _).ι :=
  pullback.lift_fst _ _ _

/-- The fibre in the pullback lies over the vertex. -/
theorem fibreTo_snd {D : Type u} [Category.{u} D] {Z B : SSet.{u}} (q : Z ⟶ B) (j : nerve D ⟶ B)
    (d : D) : fibreTo q j d ≫ pullback.snd q j = SSet.const (nerveEquiv.symm d) :=
  pullback.lift_snd _ _ _

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]
  (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k)

/-- The algebras over the index times an interval. -/
abbrev cylinderBase : nerve (J × ULift.{u + 1} (Fin 2)) ⟶ DGAlgebra k :=
  (nerveCylinderIso J).hom ≫ H

/-- The modules over them. -/
abbrev cylinderFamily : SSet.{u + 1} :=
  pullback (moduleOneProj k) (cylinderBase H)

/-- Their projection to the index times an interval. -/
abbrev cylinderProj : cylinderFamily H ⟶ nerve (J × ULift.{u + 1} (Fin 2)) :=
  pullback.snd _ _

/-- The family of modules over one point is coCartesian over the algebras. -/
theorem isCoCartesianFibration_moduleOneProj : IsCoCartesianFibration (moduleOneProj k) :=
  (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj

/-- The pulled back family is coCartesian. -/
theorem isCoCartesianFibration_cylinderProj : IsCoCartesianFibration (cylinderProj H) :=
  isCoCartesianFibration_moduleOneProj.of_isPullback (IsPullback.of_hasPullback _ _)

/-- It is a quasicategory. -/
theorem quasicategory_cylinderFamily : Quasicategory (cylinderFamily H) :=
  have := (isCoCartesianFibration_cylinderProj H).1
  quasicategory_of_innerFibration (cylinderProj H)

omit [CharZero k] in
/-- A coCartesian edge of the family of modules over a degenerate edge of pointed finite sets
gives one of the pulled back family. -/
theorem isCoCartesianEdge_cylinderFamily {e : (cylinderFamily H) _⦋1⦌}
    (he : IsCoCartesianEdge (moduleFamilyProj k)
      ((pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι).app
        _ e)) :
    IsCoCartesianEdge (cylinderProj H) e :=
  IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _)
    (IsCoCartesianEdge.of_isPullback isPullback_moduleOneProj he)

variable {H} in
omit [CharZero k] in
/-- Maps to the family over the cylinder agree when they agree in the family of modules and
below. -/
theorem cylinderFamily_hom_ext {X : SSet.{u + 1}} {a b : X ⟶ cylinderFamily H}
    (h₁ : a ≫ pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι =
      b ≫ pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι)
    (h₂ : a ≫ cylinderProj H = b ≫ cylinderProj H) : a = b :=
  pullback.hom_ext ((cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k)
    (NFin.pt.{u + 1} 1)).ι).1 (by simpa only [Category.assoc] using h₁)) h₂

variable {H} {C : Type (u + 1)} [SmallCategory C] {N : C ⥤ J}
  {Ψ : nerve C ⊗ Δ[1] ⟶ moduleFamily k}
  (hΨ : Ψ ≫ moduleFamilyProj k =
    lift (nerveMap N ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))

omit [CharZero k] in
include hΨ in
/-- A family over the homotopy consists of single modules. -/
theorem range_le_fibre_toNFin :
    Subcomplex.range Ψ ≤ InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) :=
  range_le_fibre _ _ _ (by simpa [moduleFamilyProj] using hΨ =≫ snd _ _)

/-- A family over the homotopy, in the pulled back family. -/
def toCylinder : nerve (C × ULift.{u + 1} (Fin 2)) ⟶ cylinderFamily H :=
  pullback.lift ((nerveCylinderIso C).hom ≫ Subcomplex.lift Ψ (range_le_fibre_toNFin hΨ))
    (nerveMap (N.prod (𝟭 _))) (by
      have h : Ψ ≫ moduleFamilyToAlgebra k = nerveMap N ▷ Δ[1] ≫ H := by
        simpa [moduleFamilyProj] using hΨ =≫ fst _ _
      rw [Category.assoc, Subcomplex.lift_ι_assoc, h, ← Category.assoc]
      rfl)

omit [CharZero k] in
/-- Its values in the family of modules. -/
theorem toCylinder_fst :
    toCylinder hΨ ≫ pullback.fst _ _ ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      (nerveCylinderIso C).hom ≫ Ψ := by
  rw [toCylinder, pullback.lift_fst_assoc, Category.assoc, Subcomplex.lift_ι]

omit [CharZero k] in
/-- It lies over the index times the interval. -/
theorem toCylinder_proj : toCylinder hΨ ≫ cylinderProj H = nerveMap (N.prod (𝟭 _)) :=
  pullback.lift_snd _ _ _

/-- The functor of a family. -/
abbrev cylinderFunctor : C × ULift.{u + 1} (Fin 2) ⥤
    ((truncation 2).obj (cylinderFamily H)).HomotopyCategory :=
  nerveHoFunctor (toCylinder hΨ)

omit [CharZero k] in
/-- It lies over the index times the interval. -/
theorem isHomLift_cylinderFunctor_map {x y : C × ULift.{u + 1} (Fin 2)} (f : x ⟶ y) :
    (indexFunctor (cylinderProj H)).IsHomLift ((N.prod (𝟭 _)).map f)
      ((cylinderFunctor hΨ).map f) :=
  isHomLift_homMk _ _ _ ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (toCylinder_proj hΨ) (op ⦋1⦌)) (nerve.edgeMk f).edge).trans
      (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ ((N.prod (𝟭 _)).map f)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- **CoCartesian components give strongly cocartesian arrows along the interval.** -/
theorem isStronglyCocartesian_cylinderArrow (x : C)
    (hx : IsCoCartesianEdge (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ Ψ))) :
    (indexFunctor (cylinderProj H)).IsStronglyCocartesian ((N.prod (𝟭 _)).map (cylinderArrow C x))
      ((cylinderFunctor hΨ).map (cylinderArrow C x)) := by
  have := quasicategory_cylinderFamily H
  refine isStronglyCocartesian_nerveHoFunctor_map (toCylinder_proj hΨ) _
    (isCoCartesianEdge_cylinderFamily H ?_)
  refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr hx
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (toCylinder_fst hΨ) (op ⦋1⦌))
    (nerve.edgeMk (cylinderArrow C x)).edge).trans (app_nerveCylinderIso_cylinderArrow Ψ x)

variable (H) in
/-- The fibre at a vertex, in the pulled back family. -/
abbrev cylinderFibre (b : J × ULift.{u + 1} (Fin 2)) :
    ((truncation 2).obj (InfinityCat.fibre (moduleOneProj k)
      ((cylinderBase H).app _ (nerveEquiv.symm b)) : SSet.{u + 1})).HomotopyCategory ⥤
      ((truncation 2).obj (cylinderFamily H)).HomotopyCategory :=
  mapHo (fibreTo (moduleOneProj k) (cylinderBase H) b)

/-- It is the fibre of the homotopy category. -/
theorem isFibreModel_cylinderFibre (b : J × ULift.{u + 1} (Fin 2)) :
    (indexFunctor (cylinderProj H)).IsFibreModel b (cylinderFibre H b) :=
  have := (isCoCartesianFibration_moduleOneProj (k := k)).1
  isFibreModel_fibreTo _ _ b

end DerivedGeometry
