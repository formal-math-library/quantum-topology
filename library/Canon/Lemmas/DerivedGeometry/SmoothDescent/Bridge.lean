import Canon.DerivedGeometry.DiagramModules
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.DerivedGeometry.SmoothDescent.EquivalentPointsDescent

/-!
# Restriction along a diagram of points as descent

The dg points of a diagram of points of a prestack `Y` are its pullback to the dg points of `Y`.
Restriction of sheaves to a diagram is an equivalence exactly when coCartesian sections of the
family of modules descend along the dg points of its replacement by the equivalent points.  For
the fibre powers of a left fibration, whose pullbacks are those of the pulled back fibration,
restriction is an equivalence as soon as sections descend to the dg points that lift to it.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_iff`
* `DerivedGeometry.Prestack.descends_diagramPointsMap_iff`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_iff_of_lift`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_strictCechNerve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open InfinityCat.MappingFamily (family toBase)

namespace DerivedGeometry

section

variable {U K K' X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

omit [Quasicategory S] in
/-- The pullback of a Čech nerve is the Čech nerve of the pullback, for descent. -/
theorem descends_toBase_augmentation_of_cechNerve (hq : InnerFibration q) (v : K' ⟶ S)
    (f : U ⟶ K) (p : K' ⟶ K)
    (h : Descends q v (strictCechNerve.augmentation (toBase f p))) :
    Descends q v (toBase (strictCechNerve.augmentation f) p) := by
  rw [← desc_fibrePowerImage] at h ⊢
  exact RelativeNerveShift.descends_toBase p hq v (P := strictFibrePower f)
    (P' := strictFibrePower (toBase f p)) (ε' := fibrePowerImage (toBase f p))
    { app := fun i => fibrePowerBaseChange f p (AsSmall.down.obj i).unop
      naturality := fun _ _ _ => rfl }
    (fun _ => rfl) (fun _ n x y => fibrePowerBaseChange_injective f p _ n x y)
    (fun _ n x z => exists_fibrePowerBaseChange_eq f p _ n x z) h

omit [Quasicategory S] in
/-- The projection of a pullback of a left fibration is a left fibration. -/
theorem leftFibrations_toBase {f : U ⟶ K} (hf : leftFibrations f) (p : K' ⟶ K) :
    leftFibrations (toBase f p) := by
  have h : IsPullback (InfinityCat.MappingFamily.toFamily f p) (toBase f p) f p := by
    refine IsPullback.mk' ?_ (fun _ a b h₁ h₂ => ?_) fun _ a b w => ?_
    · ext d x
      exact x.2
    · exact (cancel_mono (family f p).ι).1 (CartesianMonoidalCategory.hom_ext _ _
        (by simpa only [Category.assoc] using h₁) (by simpa only [Category.assoc] using h₂))
    · exact ⟨Subcomplex.lift (lift a b) (by
        rintro d _ ⟨c, rfl⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app w d) c), rfl, rfl⟩
  exact MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) h hf

end

namespace Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k) {C : SSet.{u + 1}} (a : C ⟶ Y.points)

/-- The dg points of a prestack form a quasicategory. -/
theorem quasicategory_dgPoints [Algebra ℚ k] : Quasicategory (dgPoints Y : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hY : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  have := hY.innerFibration
  exact quasicategory_of_innerFibration (dgPoints.algebra Y)

/-- The points of a prestack form a quasicategory. -/
private theorem quasicategory_points_aux : Quasicategory Y.points := by
  have := animatedAlgebras.quasicategory k
  have hY : SSet.leftFibrations Y.proj := Y.2
  have := hY.innerFibration
  exact quasicategory_of_innerFibration Y.proj

variable [Algebra ℚ k]

/-- Restriction to a diagram of points is an equivalence exactly when sections descend along the
map of dg points of its replacement by the equivalent points. -/
theorem isEquivalence_diagramRestriction_iff :
    InfinityCat.IsEquivalence (diagramRestriction Y a) ↔
      Descends (moduleFamilyProj k)
        (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
        (diagramPointsMap Y (equivalentPoints.map a)) := by
  refine MarkedPair.Descends.iff_isEquivalence (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1)
    (g' := diagramPoints.algebra (equivalentPoints.map a ≫ Y.proj) ▷ NFin.{u + 1})
    (t' := NFin.pt.{u + 1} 1)
    (isCoCartesianFamily_moduleFamilyProj k).1.1 rfl ?_ ?_
  · rw [← diagramPointsMap_algebra]
    rfl
  · apply MonoidalClosed.curry_injective
    rfl

omit [Algebra ℚ k] in
/-- The dg points of a diagram of points are its pullback to the dg points, for descent. -/
theorem descends_diagramPointsMap_iff {X S : SSet.{u + 1}} {q : X ⟶ S} [Quasicategory S]
    (hq : InnerFibration q) (v : (dgPoints Y : SSet.{u + 1}) ⟶ S) :
    Descends q v (diagramPointsMap Y a) ↔ Descends q v (toBase a ((dgPoints Y).ι ≫ fst _ _)) := by
  obtain ⟨e, he⟩ : ∃ e : (diagramPoints (a ≫ Y.proj) : SSet.{u + 1}) ⟶
      family a ((dgPoints Y).ι ≫ fst _ _),
      e = Subcomplex.lift (lift ((diagramPoints (a ≫ Y.proj)).ι ≫ fst _ _) (diagramPointsMap Y a))
        (by rintro d _ ⟨x, rfl⟩; rfl) := ⟨_, rfl⟩
  have : ∀ n, IsIso (e.app n) := fun n => (isIso_iff_bijective _).2 (by
    subst he
    refine ⟨fun x y hxy => Subtype.ext (Prod.ext ?_ ?_), fun y => ?_⟩
    · exact congrArg (fun w => w.1.1) hxy
    · exact congrArg (fun w => w.1.2.1.2) hxy
    · refine ⟨⟨(y.1.1, y.1.2.1.2), ?_⟩, Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext ?_ rfl)))⟩
      · exact (congrArg (Y.proj.app n) y.2).trans y.1.2.2
      · exact y.2)
  have : IsIso e := NatIso.isIso_of_isIso_app e
  have heq : e ≫ toBase a ((dgPoints Y).ι ≫ fst _ _) = diagramPointsMap Y a := by
    subst he
    rfl
  rw [← heq]
  exact ⟨fun h => MarkedPair.Descends.of_comp_right (MarkedPair.descends_of_isIso hq e) h,
    fun h => h.comp (MarkedPair.descends_of_isIso hq e)⟩

/-- When the equivalences lift to a diagram, restriction to it is an equivalence exactly when
sections descend along its own dg points. -/
theorem isEquivalence_diagramRestriction_iff_of_lift
    (G : (equivalentPoints a : SSet.{u + 1}) ⊗ Δ[1] ⟶ C)
    (hG₀ : ι₀ ≫ G = (equivalentPoints a).ι ≫ fst _ _) (hG : G ≫ a = equivalentPointsArrows a) :
    InfinityCat.IsEquivalence (diagramRestriction Y a) ↔
      Descends (moduleFamilyProj k)
        (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (diagramPointsMap Y a) := by
  have := quasicategory_points_aux Y
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1.1
  rw [isEquivalence_diagramRestriction_iff, descends_diagramPointsMap_iff Y _ hq,
    descends_diagramPointsMap_iff Y _ hq]
  exact descends_toBase_equivalentPoints_iff a hq _ G hG₀ hG

/-- **The fibre powers of a left fibration** over the points: restriction to them is an
equivalence as soon as sections descend to the dg points that lift to it. -/
theorem isEquivalence_diagramRestriction_strictCechNerve {U : SSet.{u + 1}} {f : U ⟶ Y.points}
    (hf : SSet.leftFibrations f)
    (h : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
        (imageVertices (toBase f ((dgPoints Y).ι ≫ fst _ _)))).ι) :
    InfinityCat.IsEquivalence (diagramRestriction Y (strictCechNerve.augmentation f)) := by
  have := quasicategory_dgPoints Y
  have := quasicategory_points_aux Y
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  obtain ⟨G, hG₀, hG⟩ := exists_equivalentPoints_lift_cechNerve hf
  refine (isEquivalence_diagramRestriction_iff_of_lift Y _ G hG₀ hG).2
    ((descends_diagramPointsMap_iff Y _ hq.1 _).2
      (descends_toBase_augmentation_of_cechNerve hq.1 _ _ _ ?_))
  rw [← Subcomplex.lift_ι (strictCechNerve.augmentation _) (range_augmentation_le _)]
  exact h.comp (descends_lift_augmentation hq (leftFibrations_toBase hf _) _)

end Prestack

end DerivedGeometry
