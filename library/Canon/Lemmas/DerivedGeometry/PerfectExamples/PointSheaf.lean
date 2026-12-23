import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DeRhamPoint

/-!
# Complexes as values of sheaves on the point

At a strongly initial dg point evaluation is a trivial fibration, so every module is the value
there of a sheaf.  The ground ring is such a point of the point.

## Main results

* `DerivedGeometry.Prestack.exists_sheaf_tupleOf`: every module is a value at such a point;
* `DerivedGeometry.Prestack.exists_sheaf_point_tupleOf`: every complex is a value.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Every module is the value of a sheaf at a strongly initial dg point. -/
theorem exists_sheaf_tupleOf {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : InfinityCat.IsStronglyInitial y) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) (M : SemifreeModule R.1.obj) :
    ∃ x : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      tupleOf ((evaluation Y y ≫ (Mod _).ι).app _ x.1) =
        ⟨R, InfinityCat.FinPtd.of 1, fun _ => M⟩ := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  have hφ := rlp_evaluation_of_isStronglyInitial hq Y hy
  obtain ⟨w, hw⟩ : ∃ w : (InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1}) _⦋0⦌, (Mod _).ι.app _ w.1 =
        tupleVertex (⟨R, InfinityCat.FinPtd.of 1, fun _ => M⟩ : SemifreeTuple k) := by
    rw [hR]
    obtain ⟨hm, hu⟩ := tupleVertex_mem
      (⟨R, InfinityCat.FinPtd.of 1, fun _ => M⟩ : SemifreeTuple k) rfl
    exact ⟨⟨⟨_, hm⟩, hu⟩, rfl⟩
  obtain ⟨x, hx⟩ := InfinityCat.exists_vertex_app_eq_of_rlp hφ w.1
  have hxq : x ∈ (QCoh Y).obj (op ⦋0⦌) := by
    refine (InfinityCat.vertex_mem_fibre_iff _ _ x).2 ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (evaluation_proj Y y) _) x
    rw [← h, NatTrans.comp_app_apply, hx]
    exact (InfinityCat.vertex_mem_fibre_iff _ _ _).1 w.2
  refine ⟨⟨x, hxq⟩, ?_⟩
  rw [NatTrans.comp_app_apply, hx, hw]
  rfl

omit [Algebra ℚ k] in
/-- The ground ring is a strongly initial dg point of the point. -/
theorem exists_isStronglyInitial_point : ∃ y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌,
    InfinityCat.IsStronglyInitial y ∧
      (dgPoints.algebra (point k)).app _ y = algebraVertex (groundSemifree k) :=
  let a := algebraVertex (groundSemifree k)
  let y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ := ⟨((toAnimated k).app _ a, a), rfl⟩
  ⟨y, (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point y).1
    (isStronglyInitial_groundSemifree k), rfl⟩

/-- Every complex over the ground ring is the value of a sheaf on the point. -/
theorem exists_sheaf_point_tupleOf (M : SemifreeModule (groundSemifree k).1.obj) :
    ∃ (x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌)
      (y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌),
      tupleOf ((evaluation (point k) y ≫ (Mod _).ι).app _ x.1) =
        ⟨groundSemifree k, InfinityCat.FinPtd.of 1, fun _ => M⟩ :=
  let ⟨y, hy, hR⟩ := exists_isStronglyInitial_point (k := k)
  let ⟨x, hx⟩ := exists_sheaf_tupleOf hy hR M
  ⟨x, y, hx⟩

end DerivedGeometry.Prestack
