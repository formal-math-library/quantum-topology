/-
Categories of twisted graded vector spaces are split separable.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LabelEdges
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitPureTensors
import Canon.Lemmas.FusionFieldTheory.Separable.GradedVect

/-!
# Twisted graded vector spaces are split separable

For a finite group `G` whose order is not zero in a perfect field `k`, in particular over a field
of characteristic zero, the tensor category `Vec_G^ω` is separable and its simple objects have
scalar endomorphisms. So it is among the objects to which the criterion of full dualizability
applies over every such field.

* `FusionFieldTheory.Dualizable.isSplitSeparable_finTensorCat_vecG`: the statement.
* `FusionFieldTheory.Dualizable.isSplitSeparable_gradedVect`: the untwisted case.
-/

open CategoryTheory TensorCat groupCohomology

namespace FusionFieldTheory.Dualizable

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]

/-- The category `Vec_G^ω` is split separable over a perfect field in which the order of `G` is
not zero. -/
theorem isSplitSeparable_finTensorCat_vecG_of_card_ne_zero [PerfectField k]
    (ω : mulCocycles₃ G kˣ) (hG : (Nat.card G : k) ≠ 0) :
    IsSplitSeparable (VecG.finTensorCat k ω) :=
  ⟨isSeparable_finTensorCat_vecG_of_card_ne_zero k ω hG,
    fun S hS x => exists_eq_smul_id_vecG ω S hS x⟩

/-- The category `Vec_G^ω` is split separable over a field of characteristic zero. -/
theorem isSplitSeparable_finTensorCat_vecG [CharZero k] (ω : mulCocycles₃ G kˣ) :
    IsSplitSeparable (VecG.finTensorCat k ω) :=
  isSplitSeparable_finTensorCat_vecG_of_card_ne_zero ω (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- The category `Vec_G` is split separable over a field of characteristic zero. -/
theorem isSplitSeparable_gradedVect [CharZero k] (G : Type) [Group G] [Finite G] :
    IsSplitSeparable (gradedVect k G) :=
  isSplitSeparable_finTensorCat_vecG 1

end FusionFieldTheory.Dualizable
