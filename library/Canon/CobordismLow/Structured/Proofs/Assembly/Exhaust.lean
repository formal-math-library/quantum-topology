import Canon.CobordismLow.Structured.Proofs.Assembly.Compact

/-!
# Bordisms over finite subcomplexes

Let the values of a kind of fields have images in a CW complex under a continuous map.  The
bordisms whose values lie over some finite subcomplex contain the tame ones and stay so under
trimming, so they include by a levelwise weak equivalence in all bordisms.

## Main definitions

* `CobordismLow.Tower.finiteSub f`: the bordisms over finite subcomplexes.

## Main results

* `CobordismLow.Tower.isWeakEquivalence_finiteSubι`, `isLocal_finiteSubι`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open Topology.RelCWComplex (cell)

noncomputable section

namespace CobordismLow.Tower

variable {n : ℕ} {D : FieldType n} {Y : Type*} [TopologicalSpace Y]
  [CWComplex (univ : Set Y)] (f : C(D.Value, Y))

/-- The bordisms whose values lie over some finite subcomplex. -/
def finiteSub : Local.Sub (Opens.fieldBord D) :=
  Local.Sub.iUnion fun S : {S : Finset (Σ n, cell (univ : Set Y) n) // IsClosedCells S} =>
    Opens.valueSub D fun v => f v ∈ cellUnion S.1

/-- The bordisms over finite subcomplexes include by a weak equivalence at every index. -/
theorem isWeakEquivalence_finiteSubι [T2Space Y] (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((finiteSub f).ι.app d) := by
  refine isWeakEquivalence_ι_of_tame (fun {d L x} h => ?_) (fun {d L} r {x} h => ?_) d
  · obtain ⟨S, hS, hx⟩ := IsTame.exists_cellUnion_value h f
    exact ⟨⟨S, hS⟩, hx⟩
  · obtain ⟨S, hS⟩ := h
    refine ⟨S, fun p => ?_⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact hS ⟨p.1, mem_iUnion.2 ⟨β, (mem_trim_part_iff.1 hβ).2⟩⟩

/-- The bordisms over finite subcomplexes are local in all bordisms. -/
theorem isLocal_finiteSubι [T2Space Y] : Local.IsLocal (finiteSub f).ι :=
  Local.isLocal_of_levelwise (isWeakEquivalence_finiteSubι f)

end CobordismLow.Tower
