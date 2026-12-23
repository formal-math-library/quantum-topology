import Canon.Lemmas.DerivedGeometry.DGModule.DualisablePerfect
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualPair
import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineSmooth
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesGenerated

/-!
# Compact modules and compact complexes

Modules over a semifree algebra are compact exactly if they are perfect.  Over a field of
characteristic zero these are the complexes whose homology, in all degrees together, is
finite-dimensional.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I.1, Section 10.1.

## Main results

* `DerivedGeometry.DGExamples.isCardinalCompact_iff_isRetractOfFinite`: modules.
* `DerivedGeometry.DGExamples.isCardinalCompact_iff_isCoherent`: complexes over a field.
-/

universe u

open CategoryTheory SSet InfinityCat
open scoped Cardinal

namespace DerivedGeometry.DGExamples

/-- **The compact modules are the perfect ones**, the retracts up to homotopy of finite modules. -/
theorem isCardinalCompact_iff_isRetractOfFinite {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (M : SemifreeModule R.1.obj) :
    IsCardinalCompact.{u} ℵ₀ (moduleObject R M) ↔ M.IsRetractOfFinite := by
  have hc := (FurtherNotions.PerfectModules.compactlyGenerated_modTensorCategory R).2
  have := quasicategory_moduleCategory R
  refine ⟨fun h => isRetractOfFinite_of_isDualisable M ((hc _).1 h), fun ⟨P, _, i, hi, r, hr, h⟩ =>
    isCardinalCompact_of_retract (D := moduleCategory R) (b := moduleObject R P)
      { i := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨i, hi⟩).toTruncated
        r := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨r, hr⟩).toTruncated
        retract := ?_ } ((hc _).2 (isDualisable_of_finite P))⟩
  refine (homMk_chainMapEdge_comp _ _).trans ?_
  refine Eq.trans (homMk_chainMapEdge_eq_iff.2 (Eq.symm ?_)) homMk_chainMapEdge_id
  exact QuotientAddGroup.eq_iff_sub_mem.2 h

variable {k : Type u} [Field k]

/-- A field is coherent as a complex over itself. -/
theorem isCoherent_self_groundAlgebra : (DGModule.self (groundAlgebra k).obj).IsCoherent := by
  classical
  refine ⟨⟨0, 0, fun n hn x hx => ?_⟩, fun n => ?_⟩
  · rw [eq_zero_of_mem_groundDeg k (by omega) hx.1]
    exact zero_mem _
  by_cases hn : n = 0
  · subst hn
    refine ⟨{(1 : (groundAlgebra k).obj.carrier)}, fun x hx => ?_, fun x hx => ?_⟩
    · rw [Finset.mem_singleton.1 hx]
      exact ⟨SetLike.one_mem_graded (groundAlgebra k).obj.deg,
        DGAlgCat.d_unit (groundAlgebra k).obj⟩
    · exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨x, hx.1, hx.2, (1 : (groundAlgebra k).obj.carrier), Finset.mem_singleton_self _,
          mul_one (show (groundAlgebra k).obj.carrier from x)⟩)
  · refine ⟨∅, by simp, fun x hx => ?_⟩
    rw [eq_zero_of_mem_groundDeg k hn hx.1]
    exact zero_mem _

/-- **The compact complexes are the finite-dimensional ones**: over a field of characteristic zero a
complex is compact exactly if its homology, in all degrees together, is finite-dimensional. -/
theorem isCardinalCompact_iff_isCoherent [CharZero k]
    (M : SemifreeModule (groundSemifree k).1.obj) :
    IsCardinalCompact.{u} ℵ₀ (moduleObject (groundSemifree k) M) ↔ M.toDGModule.IsCoherent := by
  have hb : Function.Bijective (algebraMap k (groundAlgebra k).zeroHomology) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun r => ?_⟩
    · obtain ⟨b, -, hb⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hc
      exact hb.symm
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨a.1, congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)⟩
  have hft : Algebra.FiniteType k (groundAlgebra k).zeroHomology :=
    .of_surjective (Algebra.ofId k _) hb.2
  have := Algebra.FiniteType.isNoetherianRing k (groundAlgebra k).zeroHomology
  have : Fact (IsSemifree (groundAlgebra k)) := ⟨isSemifree_groundAlgebra k⟩
  rw [isCardinalCompact_iff_isRetractOfFinite]
  refine ⟨fun h => (SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect
    isCoherent_self_groundAlgebra ((SemifreeModule.isPerfect_iff_isRetractOfFinite M).2 h)).1,
    isRetractOfFinite_of_isCoherent_of_smooth
      (fun e he a ha => eq_zero_of_mem_groundDeg k he.ne ha) isCoherent_self_groundAlgebra.2
      (fun n hn x hx => ?_) (RingHom.smooth_algebraMap.1 (.of_bijective hb))⟩
  rw [eq_zero_of_mem_groundDeg k hn hx.1]
  exact zero_mem _

end DerivedGeometry.DGExamples
