/-
Twists joining two sets of strands, conjugated by a braid.
-/
import Canon.Lemmas.Braid.Combing.Generation

/-!
# Twists joining two sets of strands, conjugated

A braid carries the twists joining two sets of strands to conjugates of the twists joining their
images.

## Main results

* `FiniteTypeFoundations.PureBraid.conjNormal_mem_normalClosure`.
-/

open Braid Braid.BraidGroup Braid.PureBraidGroup Braid.Combing

namespace FiniteTypeFoundations.PureBraid

/-- Conjugation by a braid carries the normal closure of the twists joining two sets of strands
into that of the twists joining their images. -/
theorem conjNormal_mem_normalClosure {n : ℕ} (g : BraidGroup n) (P Q : Finset (Fin n))
    {z : ↥(PureBraidGroup n)}
    (hz : z ∈ Subgroup.normalClosure
      {z : ↥(PureBraidGroup n) | ∃ a ∈ P, ∃ b ∈ Q, (z : BraidGroup n) = A a b}) :
    MulAut.conjNormal g z ∈ Subgroup.normalClosure {z : ↥(PureBraidGroup n) |
      ∃ a ∈ P.image (toPerm n g), ∃ b ∈ Q.image (toPerm n g), (z : BraidGroup n) = A a b} := by
  set φ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n) := (MulAut.conjNormal g).toMonoidHom
  set N := Subgroup.normalClosure {z : ↥(PureBraidGroup n) |
    ∃ a ∈ P.image (toPerm n g), ∃ b ∈ Q.image (toPerm n g), (z : BraidGroup n) = A a b}
  refine (show Subgroup.normalClosure _ ≤ N.comap φ from ?_) hz
  refine Subgroup.normalClosure_le_normal ?_
  rintro y ⟨a, ha, b, hb, hy⟩
  obtain ⟨q, hq, e⟩ := exists_conj_A g a b
  have hmem : (⟨_, A_mem (toPerm n g a) (toPerm n g b)⟩ : ↥(PureBraidGroup n)) ∈ N :=
    Subgroup.subset_normalClosure
      ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb, rfl⟩
  have he : φ y = ⟨q, hq⟩ * ⟨_, A_mem (toPerm n g a) (toPerm n g b)⟩ * (⟨q, hq⟩)⁻¹ :=
    Subtype.ext (by simpa [φ, hy] using e)
  change φ y ∈ N
  rw [he]
  exact Subgroup.normalClosure_normal.conj_mem _ hmem _

end FiniteTypeFoundations.PureBraid
