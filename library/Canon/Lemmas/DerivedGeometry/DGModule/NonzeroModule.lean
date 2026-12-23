import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyNerve
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.NotZeroVertex

/-!
# A module over the ground ring that is not zero

`H₀` separates the identity of the unit from the zero map, so the infinity-category of modules
over a nontrivial ground ring, and every infinity-category equivalent to it, has an object that is
not zero.

## Main results

* `DerivedGeometry.exists_not_isZeroVertex_of_isEquivalence_moduleCategory`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k] [Nontrivial k]

/-- Over a nontrivial ring an infinity-category equivalent to the modules over the ground ring
has an object that is not zero. -/
theorem exists_not_isZeroVertex_of_isEquivalence_moduleCategory {X : SSet.{u + 1}}
    {e : X ⟶ (moduleCategory (⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ :
      {R : CommDGAlgCat.{u} k // IsSemifree R}) : SSet.{u + 1})}
    (he : InfinityCat.IsEquivalence e) : ∃ M, ¬ IsZeroVertex X M := by
  let R : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
  let P : SemifreeModule R.1.obj := SemifreeModule.unit R.1.obj
  let up : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) ⥤
      ULiftHom.{u + 1} (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) := ULiftHom.up
  refine InfinityCat.exists_not_isZeroVertex_of_isEquivalence he
    (moduleHomology R ≫ InfinityCat.nerveMapUp up)
    (chainMapEdge (R := R) (DGModule.homCycleOfHom (𝟙 P.toDGModule)))
    (chainMapEdge (R := R) (DGModule.homCycleOfHom (0 : P.toDGModule ⟶ P.toDGModule))) fun h => ?_
  simp only [NatTrans.comp_app, comp_apply, moduleHomology_chainMapEdge] at h
  have hup : ∀ {A B : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)} (f : A ⟶ B),
      (InfinityCat.nerveMapUp up).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₁ (up.map f) := fun f =>
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [hup, hup] at h
  have h₁ : DGModule.cycleHomologyMap (DGModule.homCycleOfHom (𝟙 P.toDGModule)) =
      DGModule.cycleHomologyMap (DGModule.homCycleOfHom (0 : P.toDGModule ⟶ P.toDGModule)) :=
    congrArg ModuleCat.Hom.hom (congrArg ULift.down (InfinityCat.mk₁_injective h))
  let x : P.toDGModule.carrier := Finsupp.single PUnit.unit 1
  have hd : ∀ z : P.toDGModule.carrier, P.toDGModule.d z = 0 := fun z => by
    change SemifreeModule.extendD _ _ z = 0
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single i c =>
      rw [SemifreeModule.extendD_single]
      change Finsupp.single i ((groundAlgebra k).obj.d c) + Twist.twist _ c • (0 : _ →₀ _) = 0
      rw [smul_zero, add_zero, show (groundAlgebra k).obj.d c = 0 from rfl, Finsupp.single_zero]
  let xc : P.toDGModule.cycles 0 :=
    ⟨x, SemifreeModule.single_mem _ (SetLike.one_mem_graded _) (zero_add _), hd x⟩
  obtain ⟨w, -, hw⟩ := QuotientAddGroup.eq_iff_sub_mem.1
    (congrArg (fun φ => φ (QuotientAddGroup.mk xc)) h₁)
  rw [hd] at hw
  exact one_ne_zero ((Finsupp.single_eq_same.symm.trans
    (congrArg (fun z : PUnit →₀ k => z PUnit.unit) ((sub_zero x).symm.trans hw.symm))) :
      (1 : k) = 0)

end DerivedGeometry
