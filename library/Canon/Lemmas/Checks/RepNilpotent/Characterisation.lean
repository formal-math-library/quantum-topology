/-
The representations of a finite group are a nilpotent tensor category exactly when the group is
nilpotent.
-/
import Canon.Lemmas.Checks.RepNilpotent.CentralGrading
import Canon.Lemmas.Checks.RepNilpotent.GroupOfCategory
import Canon.Lemmas.TensorCat.TrivialRep

/-!
# Nilpotent groups and nilpotent tensor categories

For a finite group `G` and an algebraically closed field `k` in which the order of `G` is not zero,
the tensor category of finite-dimensional representations of `G` over `k` is nilpotent in the sense
of `TensorCat.IsNilpotent` exactly when `G` is a nilpotent group.

* `Checks.RepNilpotent.isNilpotent_fdRep_iff`
-/

open CategoryTheory TensorCat

namespace Checks.RepNilpotent

universe u

variable (k : Type u) [Field k]

/-- The representations of a trivial group are the vector spaces. -/
theorem isTensorEquivalent_of_subsingleton (G : Type u) [Group G] [Subsingleton G] :
    IsTensorEquivalent k (FGModuleCat.{u} k) (FDRep k G) := by
  have : (trivialRep k G).Full := ⟨fun f => ⟨f.hom, rfl⟩⟩
  have : (trivialRep k G).EssSurj := ⟨fun V => ⟨V.V, ⟨Action.mkIso (Iso.refl _) fun g => by
    rw [Subsingleton.elim g 1, map_one, map_one]
    rfl⟩⟩⟩
  have : (trivialRep k G).IsEquivalence := { }
  exact ⟨trivialRep k G, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

variable [IsAlgClosed k]

/-- The representations of a finite nilpotent group, over an algebraically closed field in which the
order of the group is not zero, are a nilpotent tensor category. -/
theorem isNilpotent_fdRep (G : Type u) [Group G] [Finite G] [h : NeZero (Nat.card G : k)]
    [Group.IsNilpotent G] : TensorCat.IsNilpotent k (FDRep k G) := by
  revert h
  revert ‹Finite G›
  refine Group.nilpotent_center_quotient_ind (P := fun G _ _ => ∀ [Finite G]
    [NeZero (Nat.card G : k)], TensorCat.IsNilpotent k (FDRep k G)) G ?_ ?_
  · intro G _ _ _ _
    exact .vec (isTensorEquivalent_of_subsingleton k G).symm
  · intro G _ _ ih _ hG
    have : NeZero (Nat.card (G ⧸ Subgroup.center G) : k) := ⟨fun h => hG.out <| by
      rw [← Subgroup.card_mul_index (Subgroup.center G), Nat.cast_mul, Subgroup.index, h, mul_zero]⟩
    exact .of_grading (centralGrading k G)
      (isTensorEquivalent_quotient _ _ (centralGrading_component_one_iff k G)) ih

/-- The representations of a finite group `G`, over an algebraically closed field in which the order
of `G` is not zero, are a nilpotent tensor category exactly when `G` is nilpotent. -/
theorem isNilpotent_fdRep_iff (G : Type u) [Group G] [Finite G] [NeZero (Nat.card G : k)] :
    TensorCat.IsNilpotent k (FDRep k G) ↔ Group.IsNilpotent G :=
  have := (fdRep_isFusion k G).toIsSemisimple
  ⟨fun h => isNilpotent_of_isTensorEquivalent h G (.refl k _), fun _ => isNilpotent_fdRep k G⟩

end Checks.RepNilpotent
