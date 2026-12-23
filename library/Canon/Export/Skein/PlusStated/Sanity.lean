/-
Tests for plus-stated tangles.
-/
import Canon.Export.Skein.PlusStated
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Lemmas.Skein.HalfPlaneDiagramArcs

/-!
# Tests for `Export.IsPlusStated`

The empty tangle is plus stated.  A tangle presented by bands with signs at the ends is plus stated
exactly when all the signs are `+`.  The standard trivial arc of the half-plane is plus stated
exactly when both of its states are `+`.
-/

namespace Export.PlusStatedSanity

open scoped Manifold ContDiff
open Skein Set

noncomputable section

/-- The empty tangle is plus stated. -/
theorem isPlusStated_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] :
    IsPlusStated (StatedTangle.empty I (I.boundary S) ℤˣ) :=
  rfl

/-- The tangle without ends of the half-plane is plus stated. -/
theorem isPlusStated_emptyHalfPlane :
    IsPlusStated (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ) :=
  rfl

/-- In any presentation by bands with signs at the ends, a stated tangle of a surface is plus
stated exactly when all these signs are `+`. -/
theorem isPlusStated_iff_forall_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (T : StatedSurfaceTangle I S) {m : ℕ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ} (h : T.1.2 = bandEnds a σ) :
    IsPlusStated T ↔ ∀ j b, σ j b = 1 := by
  unfold IsPlusStated
  rw [h, eq_empty_iff_forall_notMem]
  constructor
  · intro he j b
    by_contra hne
    have e := (Int.units_eq_one_or (σ j b)).resolve_left hne
    cases b
    · exact he (a j (0, 0)) ⟨j, 0, by simp, Or.inl ⟨e, rfl⟩⟩
    · exact he (a j (1, 0)) ⟨j, 0, by simp, Or.inr ⟨e, rfl⟩⟩
  · rintro he p ⟨j, s, -, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> exact absurd ((he j _).symm.trans e) (by decide)

/-- The standard trivial arc is plus stated exactly when both of its states are `+`. -/
theorem isPlusStated_returnTangle_iff (μ ν : ℤˣ) :
    IsPlusStated (returnTangle μ ν) ↔ μ = 1 ∧ ν = 1 := by
  unfold IsPlusStated
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h
    constructor <;> by_contra hne
    · have e := (Int.units_eq_one_or μ).resolve_left hne
      refine h (HalfPlaneBand.pt 0 (-1), 1)
        ((mem_returnTangle_ends μ ν _ _).2 (Or.inl ⟨⟨?_, ?_, ?_⟩, e⟩))
      · rw [HalfPlaneBand.pt_val_zero, max_self]
      · rw [HalfPlaneBand.pt_val_one]
      · norm_num
    · have e := (Int.units_eq_one_or ν).resolve_left hne
      refine h (HalfPlaneBand.pt 0 1, 0)
        ((mem_returnTangle_ends μ ν _ _).2 (Or.inr ⟨⟨?_, ?_, ?_⟩, e⟩))
      · rw [HalfPlaneBand.pt_val_zero, max_self]
      · rw [HalfPlaneBand.pt_val_one]
      · norm_num
  · rintro ⟨rfl, rfl⟩ p hp
    rcases (mem_returnTangle_ends _ _ _ p).1 hp with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)

end

end Export.PlusStatedSanity
