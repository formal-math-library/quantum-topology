import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.SelfModule
import Canon.Lemmas.ComplementaryLemmas.Spectral.AdicExamples
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible

/-!
# Ordinary rings are complete

The homotopy limit of a tower of zero maps is contractible. So the Eilenberg–MacLane module of an
ordinary ring is complete with respect to the zero ideal.

## Main results

* `ComplementaryLemmas.isComplete_ofCommRing`: a commutative ring with the discrete topology is complete.
-/

universe u

open EInfinityRingSpace
open scoped unitInterval

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}}

/-- If the multiplication by `a` is the constant map, then the homotopy limit of the tower of
multiplications by `a` is contractible: it consists of the sequences of paths that start at the base
point. -/
theorem contractibleSpace_towerLimit {A : EInfinityRingSpace P} (M : A.RingSpaceHomotopyModule)
    {a : A.carrier} {i : ℕ} (h : ∀ x, M.act i (a, x) = M.seq.base i) :
    ContractibleSpace (M.towerLimit a i) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨(fun _ => M.seq.base i, fun _ => .const _
    (M.seq.base i)), fun k => ⟨(h _).symm, rfl⟩⟩, ContinuousMap.Homotopic.symm ⟨?_⟩⟩
  exact
    { toFun := fun q => ⟨(fun k => q.2.1.2 k q.1, fun k => (q.2.1.2 k).comp
        ⟨fun t => q.1 * t, by fun_prop⟩), fun k => ⟨by
          simp [h, (q.2.2 k).1], by simp⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (.prodMk (continuous_pi fun k => by fun_prop)
          (continuous_pi fun k => ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
        exact continuous_eval.comp (f := fun q : (I × M.towerLimit a i) × I =>
          (q.1.2.1.2 k, q.1.1 * q.2)) (by fun_prop)
      map_zero_left := fun p => Subtype.ext (Prod.ext (funext fun k => (p.2 k).1.trans (h _))
        (funext fun k => ContinuousMap.ext fun t => by simp [(p.2 k).1, h]))
      map_one_left := fun p => Subtype.ext (Prod.ext (funext fun k => (p.2 k).2)
        (funext fun k => ContinuousMap.ext fun t => by simp)) }

/-- **A commutative ring with the discrete topology is a complete adic `E∞`-ring.** -/
theorem isComplete_ofCommRing {k : Type u} [CommRing k] :
    (AdicEInfinityRing.ofCommRing (P := P) k).IsComplete := by
  refine ⟨⊥, isIdealOfDefinition_bot k, _, EilenbergMacLane.isSelf_eilenbergMacLane,
    fun x hx a ha i => ?_⟩
  obtain rfl : a = (ofCommRing P k).zero :=
    ((discretePi0 P k).equiv.symm_apply_eq.2 ha).trans
      (((Submodule.mem_bot k).1 hx).trans (Fin.sum_univ_zero Fin.elim0).symm)
  have := contractibleSpace_towerLimit (EilenbergMacLane.eilenbergMacLane P k k) (i := i)
    fun x => EilenbergMacLane.zero_scale x
  exact ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _

end ComplementaryLemmas
