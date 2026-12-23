/-
Isomorphisms of the transverse moves exist in their positions.
-/
import Canon.Khovanov.TransverseInvariance
import Canon.Khovanov.Plamenevskaya.Proofs.MoveIsomorphisms
import Canon.Lemmas.Khovanov.Transverse.MoveSigns

/-!
# The isomorphisms of the moves exist

In each of the positions of the transverse moves the relation of cycles of the proof of
invariance induces isomorphisms of Khovanov homology in all bidegrees.

## Main results

* `KhovanovB.exists_curlInduced`, `KhovanovB.exists_bigonInduced`: the isomorphisms.
-/

open Diagram TensorProduct

namespace KhovanovB

variable {D' : PD} {o' : D'.Orientation}

/-- The relation of a positive curl induces an isomorphism. -/
theorem exists_curlInduced {a : D'.Crossing} {o : (D'.resolve a true).Orientation}
    (h : D'.resolve a false = (D'.resolve a true).addLoop) (hpos : IsCurlPosition D' o' a o) :
    ∃ μ : HomologyIso ⟨D'.resolve a true, o⟩ ⟨D', o'⟩,
      IsInducedBy (fun _ => curlRelation a h) μ := by
  choose e he hrep using fun i j => exists_curlEquiv ℤ a hpos.1 hpos.2.1 h o' o hpos.2.2.2
    (PD.sign_eq_one_of_resolve_eq_addLoop h o') i j
  refine ⟨fun i j => (e i j).symm, fun i j => ⟨fun q => ?_, fun z z' hz => ?_⟩⟩
  · obtain ⟨z, rfl⟩ : ∃ z, cycleClass ℤ (D'.resolve a true) o i j z = q :=
      Submodule.Quotient.mk_surjective _ q
    obtain ⟨z', y, hz'⟩ := hrep i j z
    exact ⟨z, z', ⟨y, hz'⟩, rfl⟩
  · obtain ⟨y, hy⟩ := hz
    obtain ⟨_, hx⟩ := he i j z' y z.1 hy
    exact (LinearEquiv.symm_apply_eq _).2 hx.symm

/-- The relation of a second move between parallel strands induces an isomorphism, if the
diagrams differ by an oriented second move. -/
theorem exists_bigonInduced {a b : D'.Dart} {a' : (D'.resolve b.1 true).Crossing}
    {o : ((D'.resolve b.1 true).resolve a' false).Orientation}
    (hpos : IsParallelBigonPosition D' o' a b a' o) {m : Bool × Bool}
    (hm : PD.IsOrientedReidemeisterMove (.inr (.inl m))
      ⟨(D'.resolve b.1 true).resolve a' false, o⟩ ⟨D', o'⟩) :
    ∃ μ : HomologyIso ⟨(D'.resolve b.1 true).resolve a' false, o⟩ ⟨D', o'⟩,
      IsInducedBy (bigonRelation a b a') μ := by
  obtain ⟨hab, hba, hoa, hob, hb, ha, ha', ho, -⟩ := hpos
  choose e he using fun i j =>
    exists_bigonEquiv ℤ D' a b hab hba hoa hob hb ha a' ha' o' o ho m hm i j
  refine ⟨e, fun i j => ⟨fun q => ?_, fun z z' hz => ?_⟩⟩
  · obtain ⟨z, rfl⟩ :
        ∃ z, cycleClass ℤ ((D'.resolve b.1 true).resolve a' false) o i j z = q :=
      Submodule.Quotient.mk_surjective _ q
    obtain ⟨h, -⟩ := he i j z
    exact ⟨z, ⟨_, h⟩, rfl, rfl⟩
  · obtain ⟨h, hx⟩ := he i j z
    exact hx.trans (congrArg _ (Subtype.ext hz.symm))

end KhovanovB
