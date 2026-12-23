import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits

/-!
# A prestack with a point over the ground ring has two sheaves

Evaluation at a dg point over the ground ring tells the pullbacks from the point of the ground ring
as a module over itself and of zero apart.

## Main results

* `DerivedGeometry.Prestack.exists_two_sheaves`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- On a prestack with a dg point over the ground ring two sheaves of the point have different
pullbacks. -/
theorem exists_two_sheaves (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex (groundSemifree k)) :
    ∃ s t : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      (underlyingPullback (toPoint Y)).app _ s ≠ (underlyingPullback (toPoint Y)).app _ t := by
  let a := algebraVertex (groundSemifree k)
  let y₀ : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ := ⟨((toAnimated k).app _ a, a), rfl⟩
  have hy₂ : y.1.2 = a := hy
  have hy₁ : Y.proj.app _ y.1.1 = (toAnimated k).app _ a :=
    (show Y.proj.app _ y.1.1 = (toAnimated k).app _ y.1.2 from y.2).trans
      (congrArg (fun z => (toAnimated k).app (op ⦋0⦌) z) hy₂)
  have hy₀ : (dgPointsMap (toPoint Y)).app _ y = y₀ := Subtype.ext (Prod.ext hy₁ hy₂)
  have hi : InfinityCat.IsStronglyInitial y₀ :=
    (isStronglyInitial_dgPoint_iff _ trivialFibrations_point y₀).1
      (isStronglyInitial_groundSemifree k)
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  have hlift := rlp_evaluation_of_isStronglyInitial (isCoCartesianFibration_moduleFamilyProj k)
    (point k) hi _ (MorphismProperty.monomorphisms.infer_property
      (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι)
  have sheaf : ∀ M : (InfinityCat.underlying (modProj ((dgPoints.algebra (point k)).app _ y₀)) :
        SSet.{u + 1}) _⦋0⦌,
      ∃ s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
        (evaluation (point k) y₀ ≫ (Mod _).ι).app _ s.1 = M.1.1 := by
    intro M
    have sq : CommSq ((Subcomplex.isInitialBot).to _) (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
        (evaluation (point k) y₀) (SSet.yonedaEquiv.symm M.1) :=
      ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
    have hv : (evaluation (point k) y₀).app _ (SSet.yonedaEquiv sq.lift) = M.1 := by
      rw [← SSet.yonedaEquiv_comp, sq.fac_right]
      exact SSet.yonedaEquiv.apply_symm_apply M.1
    refine ⟨⟨SSet.yonedaEquiv sq.lift, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 ?_⟩, ?_⟩
    · rw [← evaluation_proj (point k) y₀, NatTrans.comp_app_apply, hv]
      exact (InfinityCat.vertex_mem_fibre_iff _ _ _).1 M.2
    · exact (NatTrans.comp_app_apply _ _ _ _).trans (congrArg Subtype.val hv)
  let Z : SemifreeTuple k := ⟨groundSemifree k, InfinityCat.FinPtd.of 1,
    fun _ => SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim)⟩
  obtain ⟨s, hs⟩ := sheaf (unitObject (groundSemifree k))
  obtain ⟨t, ht⟩ := sheaf ⟨⟨tupleVertex Z, (tupleVertex_mem Z rfl).1⟩, (tupleVertex_mem Z rfl).2⟩
  refine ⟨s, t, fun h => ?_⟩
  have key : ∀ w : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      (evaluation Y y ≫ (Mod _).ι).app _ ((underlyingPullback (toPoint Y)).app _ w).1 =
        (evaluation (point k) y₀ ≫ (Mod _).ι).app _ w.1 := fun w => by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback_evaluation_ι (toPoint Y) y) (op ⦋0⦌)) w.1
    rw [NatTrans.comp_app_apply] at h₁
    exact h₁.trans (congrArg (fun z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ =>
      (evaluation (point k) z ≫ (Mod _).ι).app (op ⦋0⦌) w.1) hy₀)
  have h' := (key s).symm.trans ((congrArg (fun w : (QCoh Y : SSet.{u + 1}) _⦋0⦌ =>
    (evaluation Y y ≫ (Mod _).ι).app _ w.1) h).trans (key t))
  rw [hs, ht] at h'
  have hT : tupleOf (tupleVertex (unitTuple (groundSemifree k))) = tupleOf (tupleVertex Z) :=
    congrArg tupleOf h'
  have hB : Nonempty ((i : Fin (tupleOf (tupleVertex (unitTuple (groundSemifree k)))).index.card) ×
      ((tupleOf (tupleVertex (unitTuple (groundSemifree k)))).obj i).basis) :=
    ⟨⟨(0 : Fin 1), PUnit.unit⟩⟩
  rw [hT] at hB
  obtain ⟨⟨i, e⟩⟩ := hB
  exact (show PEmpty.{u + 1} from e).elim

end DerivedGeometry.Prestack
