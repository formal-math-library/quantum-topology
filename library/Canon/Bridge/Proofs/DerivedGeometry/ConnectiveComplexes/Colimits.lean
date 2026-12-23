import Canon.Bridge.Proofs.DerivedGeometry.ModuleColimits
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Vanishing
import Canon.Lemmas.InfinityCat.Generation.ClosedOfSkeleta

/-!
# The connective modules are closed under colimits

The modules without homology in negative degrees are closed under equivalence, under direct sums
and under pushouts along inclusions of cells, hence under all small colimits, as the connective
part of a t-structure is (Lurie, *Higher algebra*, Section 1.2.1).

## Main results

* `DerivedGeometry.isClosedUnderSmallColimits_connective`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **The connective modules are closed under small colimits.** -/
theorem isClosedUnderSmallColimits_connective (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsClosedUnderSmallColimits.{u} (moduleCategory R)
      {x | ∀ a, ∀ i : ℤ, i < 0 →
        ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes i} := by
  have := quasicategory_moduleCategory R
  refine isClosedUnderSmallColimits_of_small (fun x y e he hx => ?_) (fun J _ p hp => ?_)
    fun σ hσ => ?_
  · obtain ⟨I⟩ := he.nonempty_invStruct
    have : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := isIso_homMk_of_invStruct I
    exact fun a n hn => (forall_tupleOf_iff y n).2 (homologyVanishes_moduleOf_of_iso
      (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated) this)
      ((forall_tupleOf_iff x n).1 fun b => hx b n hn)) a
  · obtain ⟨c, hc, hP⟩ := exists_isStronglyInitial_moduleCategory_discrete_of R J p
      (fun M => ∀ i : ℤ, i < 0 → M.toDGModule.HomologyVanishes i)
      (fun X hX i hi => SemifreeModule.homologyVanishes_sigma X fun j => hX j i hi)
      fun v i hi => (forall_tupleOf_iff (p.app _ v) i).1 fun a => hp v a i hi
    exact ⟨c, hc, fun a i hi => (forall_tupleOf_iff _ i).2 (hP i hi) a⟩
  · obtain ⟨c, hc, hP⟩ := exists_isStronglyInitial_moduleCategory_span_of σ
      (fun M => ∀ i : ℤ, i < 0 → M.toDGModule.HomologyVanishes i)
      (fun h hinj hdeg hδ f r hr hL hM hN i hi =>
        SemifreeModule.homologyVanishes_cellPushout h hinj hdeg hδ f (hM i hi)
          (fun x hx => (hr i).2 x hx (hN i hi (DGModule.map_mem_cycles r hx)))
          (hL (i - 1) (by omega)))
      fun v i hi => (forall_tupleOf_iff (σ.app _ v) i).1 fun a => hσ v a i hi
    exact ⟨c, hc, fun a i hi => (forall_tupleOf_iff _ i).2 (hP i hi) a⟩

end DerivedGeometry
