import Canon.Bridge.Proofs.HigherBord.Families.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Kan

/-!
# Tuples over topological simplices

The tuples of families of bordisms over a topological simplex are the simplices of the space of
bordisms of any dimension, the change of parameters being the pullback.

## Main definitions

* `HigherBord.ParamFamily.topologicalEquiv`: the correspondence.
-/

open CategoryTheory Canon Canon.Bordism

namespace HigherBord

variable {n d m l : ℕ} {k : Fin d → ℕ}

/-- The grid of interval families of a grid over a topological simplex. -/
def ParamGrid.toIntervalGrid (I : ParamGrid k (TopologicalSimplex l)) : IntervalGrid k l :=
  fun i ↦
    { lo := fun j ↦ I.lo i j
      hi := fun j ↦ I.hi i j
      continuous_lo := fun j ↦ (I.lo i j).continuous
      continuous_hi := fun j ↦ (I.hi i j).continuous
      lo_lt_hi := I.lo_lt_hi i
      monotone_lo := I.monotone_lo i
      monotone_hi := I.monotone_hi i }

/-- The grid over a topological simplex of a grid of interval families. -/
def ParamGrid.ofIntervalGrid (I : IntervalGrid k l) : ParamGrid k (TopologicalSimplex l) where
  lo i j := ⟨(I i).lo j, (I i).continuous_lo j⟩
  hi i j := ⟨(I i).hi j, (I i).continuous_hi j⟩
  lo_lt_hi i := (I i).lo_lt_hi
  monotone_lo i := (I i).monotone_lo
  monotone_hi i := (I i).monotone_hi

/-- The tuples over a topological simplex are the simplices of the space of bordisms. -/
noncomputable def ParamFamily.topologicalEquiv :
    ParamFamily n d m k (TopologicalSimplex l) ≃ BordismFamilyOfDim n d m k l where
  toFun F :=
    { intervals := F.grid.toIntervalGrid
      part := F.part
      isBordismFamily := fun β ↦
        let ⟨N, h⟩ := F.isFamily β
        ⟨N, ⟨h.mem_box, h.eq_zero, h.isFibrewiseSubmanifold, h.isClosed,
          fun _ hK hKB ↦ isCompact_of_isClosed_of_bounded h.isClosed h.bounded hK hKB,
          h.bounded, h.submersive⟩⟩
      disjoint := F.disjoint }
  invFun σ :=
    { grid := ParamGrid.ofIntervalGrid σ.intervals
      part := σ.part
      isFamily := fun β ↦
        let ⟨N, h⟩ := σ.isBordismFamily β
        ⟨N, ⟨h.mem_box, h.eq_zero, h.isFibrewiseSubmanifold, h.isClosed, h.bounded,
          h.submersive⟩⟩
      disjoint := σ.disjoint }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The change of parameters along a map of simplices is the pullback. -/
theorem ParamFamily.topologicalEquiv_pull {a b : SimplexCategory}
    (F : ParamFamily n d m k (TopologicalSimplex b.len)) (f : a ⟶ b) :
    topologicalEquiv (F.pull (TopologicalSimplex.map f)) =
      (topologicalEquiv F).reindex some (fun _ ↦ OrderHom.id) f :=
  BordismFamilyOfDim.eq_of_sameMember fun s ↦
    BordismFamilyOfDim.SameMember.symm <| (BordismFamilyOfDim.sameMember_reindex _ f s).trans
      ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩

end HigherBord
