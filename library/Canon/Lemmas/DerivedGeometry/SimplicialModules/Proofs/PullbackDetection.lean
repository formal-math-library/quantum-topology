import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.QCStable
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PullbackColimits
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension

/-!
# Maps reaching every simplicial point detect zero sheaves

A quasi-coherent sheaf on a prestack is zero when its pullbacks along a family of maps reaching
every simplicial point are zero.

## Main results

* `DerivedGeometry.Prestack.isZeroVertex_of_forall_qcPullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A sheaf is strongly initial exactly when its values at all simplicial points are. -/
theorem isStronglyInitial_iff_qcEvaluation
    (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k)) (Y : Prestack k)
    (x : (QC Y : SSet.{u + 1}) _⦋0⦌) :
    IsStronglyInitial x ↔ ∀ y, IsStronglyInitial
      ((fibreMap (qcEvaluation Y y) (qcEvaluation_proj Y y) (NFin.pt.{u + 1} 1)).app _ x) := by
  let K : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
  have hK : ∀ n, IsEmpty (K.obj n) := fun n => ⟨fun s => s.2⟩
  have : IsEmpty (K _⦋0⦌) := hK _
  let d : K ⊗ Δ[1] ⟶ (QC Y : SSet.{u + 1}) := SSet.const x
  obtain ⟨-, -, hdet⟩ := qc_stable_cocomplete hq Y
  exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty d x).symm.trans
    ((hdet K (fun _ => inferInstance) d x (hom_ext_of_isEmpty_vertex _ _)).trans
      (forall_congr' fun y => isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _))

/-- A strongly initial value of a pullback is one of the sheaf. -/
theorem isStronglyInitial_qcEvaluation_of_pullback {X Y : Prestack k} (f : X ⟶ Y)
    (w : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌) (v : (QC Y : SSet.{u + 1}) _⦋0⦌)
    (h : IsStronglyInitial
      ((fibreMap (qcPullback f) (qcPullback_proj f) (NFin.pt.{u + 1} 1) ≫
        fibreMap (qcEvaluation X w) (qcEvaluation_proj X w) (NFin.pt.{u + 1} 1)).app _ v)) :
    IsStronglyInitial ((fibreMap (qcEvaluation Y ((simplicialPointsMap f).app _ w))
      (qcEvaluation_proj Y _) (NFin.pt.{u + 1} 1)).app _ v) := by
  have key : ∀ (R R' : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
      (a : (QC Y : SSet.{u + 1}) ⟶
        InfinityCat.fibre (familyFibreProj (simplicialModuleFamilyProj k) R) (NFin.pt.{u + 1} 1))
      (b : (QC Y : SSet.{u + 1}) ⟶
        InfinityCat.fibre (familyFibreProj (simplicialModuleFamilyProj k) R') (NFin.pt.{u + 1} 1)),
      R = R' →
      a ≫ (InfinityCat.fibre _ _).ι ≫ (InfinityCat.fibre _ _).ι =
        b ≫ (InfinityCat.fibre _ _).ι ≫ (InfinityCat.fibre _ _).ι →
      IsStronglyInitial (a.app _ v) → IsStronglyInitial (b.app _ v) := by
    rintro R _ a b rfl hab h
    rwa [← (cancel_mono ((InfinityCat.fibre _ _).ι ≫ (InfinityCat.fibre _ _).ι)).1 hab]
  refine key _ _ _ _ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (simplicialPointsMap_algebra f) _) w).symm ?_ h
  rw [Category.assoc, fibreMap_qcEvaluation_ι, fibreMap_qcEvaluation_ι]
  exact (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg ((QC Y).ι ≫ ·) (qcPullback_comp_eval f w)))

/-- **Maps reaching every simplicial point detect zero sheaves.** -/
theorem isZeroVertex_of_forall_qcPullback (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    {Y : Prestack k} {ι : Type*} {X : ι → Prestack k} (j : ∀ i, X i ⟶ Y)
    (hj : ∀ y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌,
      ∃ i w, (simplicialPointsMap (j i)).app _ w = y)
    {v : (QC Y : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ i, IsZeroVertex _
      ((fibreMap (qcPullback (j i)) (qcPullback_proj _) (NFin.pt.{u + 1} 1)).app _ v)) :
    IsZeroVertex (QC Y : SSet.{u + 1}) v := by
  obtain ⟨hS, -, -⟩ := qc_stable_cocomplete hq Y
  have := hS.quasicategory
  refine isZeroVertex_of_isStronglyInitial hS.exists_zero
    ((isStronglyInitial_iff_qcEvaluation hq Y v).2 fun y => ?_)
  obtain ⟨i, w, rfl⟩ := hj y
  have := (qc_stable_cocomplete hq (X i)).1.quasicategory
  exact isStronglyInitial_qcEvaluation_of_pullback (j i) w v
    ((isStronglyInitial_iff_qcEvaluation hq (X i) _).1 (isStronglyInitial_of_isHomInitial (hv i).1) w)

end DerivedGeometry.Prestack
