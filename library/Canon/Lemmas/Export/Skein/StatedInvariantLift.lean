/-
Homomorphisms given by functions obeying the rules of a stated skein algebra.
-/
import Canon.Export.Skein.StatedInvariant
import Canon.Lemmas.Export.Skein.StatedLift

/-!
# Lifting the functions that obey the rules of the stated skein algebra

## Main statements

* `Export.IsStatedSkeinInvariant.exists_algHom`: such a function extends to a homomorphism on the
  stated skein algebra.
-/

open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {u : Rˣ}
  {B : Type*} [Ring B] [Algebra R B] {v : Skein.StatedSurfaceTangle I S → B}

/-- A function obeying the rules kills each kind of relator, so it extends to a homomorphism of
algebras on the stated skein algebra. -/
theorem IsStatedSkeinInvariant.exists_algHom (hv : IsStatedSkeinInvariant o u v) :
    ∃ f : Skein.StatedSkein o R u →ₐ[R] B, ∀ T, f (Skein.StatedSkein.mk o R u T) = v T := by
  refine exists_algHom_statedSkein v hv.isotopic hv.empty hv.stack ?_
  rintro x (((h | h) | h) | h)
  · rcases h with ⟨Tp, TA, TB, h, rfl⟩ | ⟨T, T', h, rfl⟩
    · erw [map_sub, map_sub, map_smul, map_smul, statedFreeLift_single, statedFreeLift_single,
        statedFreeLift_single, hv.skein _ _ _ h]
      abel
    · erw [map_add, map_smul, statedFreeLift_single, statedFreeLift_single, hv.loop _ _ h]
      rw [← add_smul]
      convert zero_smul R (v T)
      rw [← Units.val_mul, ← Units.val_mul, ← mul_inv, ← pow_add]
      simp
  · obtain ⟨T, T', h, rfl⟩ := h
    erw [map_sub, map_smul, statedFreeLift_single, statedFreeLift_single, hv.trivialArc _ _ h]
    exact sub_self _
  · obtain ⟨T, T', h, rfl⟩ := h
    erw [statedFreeLift_single]
    exact h.elim (hv.trivialArc_same _ _ _) (hv.trivialArc_same _ _ _)
  · obtain ⟨T₁, T₂, T₃, h, rfl⟩ := h
    erw [map_sub, map_sub, map_smul, map_smul, statedFreeLift_single, statedFreeLift_single,
      statedFreeLift_single, hv.stateExchange _ _ _ h]
    abel

end Export
