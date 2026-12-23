/-
Tests for the fibres of the Beilinson–Drinfeld Grassmannian of a torus.
-/
import Canon.LanglandsStatement.TorusDivisor.Sanity
import Canon.LanglandsStatement.TorusFibre
import Canon.Lemmas.LanglandsStatement.SatakeTorus.FibreDivisor

/-!
# Tests for the fibre at a tuple

The trivial point has divisor zero, a point has exactly one divisor, supported on the entries, and
every such divisor is that of exactly one point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace LanglandsStatement.TorusFibreTests

open AlgebraicGeometry.BeilinsonDrinfeld

section Divisors

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Finite I]
  (M : Type u) [AddCommGroup M]

/-- Without entries the only divisor supported on them is zero. -/
theorem entryDivisors_of_isEmpty [IsEmpty I]
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) : entryDivisors M x = {0} := by
  ext D
  refine ⟨fun h => Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun p hp => ?_),
    fun h => ?_⟩
  · exact isEmptyElim (h p hp).choose
  · rw [Set.mem_singleton_iff.1 h]
    exact fun p hp => absurd hp (by simp)

/-- The zero divisor is supported on every tuple. -/
theorem zero_mem_entryDivisors (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) :
    (0 : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) ∈ entryDivisors M x :=
  fun p hp => absurd hp (by simp)

/-- A point with a non-zero coefficient is supported on a tuple exactly when it is an entry. -/
theorem single_mem_entryDivisors_iff (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (l : M →+ ℤ) :
    Finsupp.single p l ∈ entryDivisors M x ↔ l = 0 ∨ ∃ i, BeilinsonDrinfeld.coord x i = p := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [zero_mem_entryDivisors]
  · refine ⟨fun h => .inr (h p (by simp [hl])), fun h q hq => ?_⟩
    obtain rfl : q = p := by simpa using Finsupp.support_single_subset hq
    exact h.resolve_left hl

end Divisors

section Fibre

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]
  [IsLocallyNoetherian X.left] {I : Type u} [Finite I] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I)

/-- The trivial point of a fibre has divisor zero. -/
theorem hasDivisor_unit :
    TorusFibre.HasDivisor (TrivialisedTorsor.Class.unit _ _ : TorusFibre M x) 0 := by
  change IsTorusDivisor
    ((TrivialisedTorsor.Class.unit (torusScheme k M) (openInclusion (offGraphs x))).pullbackOpen
      (lift (𝟙 X) (toUnit X)) le_rfl) 0
  rw [TrivialisedTorsor.Class.pullbackOpen_trivial]
  exact TorusDivisorTests.isTorusDivisor_unit (U := offEntries x)

variable {x}

omit [Module.Finite ℤ M] in
/-- A point of a fibre has exactly one divisor, which is supported on the entries. -/
theorem existsUnique_hasDivisor_mem (c : TorusFibre M x) :
    ∃! D, c.HasDivisor D ∧ D ∈ entryDivisors M x := by
  obtain ⟨D, hD, h⟩ := existsUnique_hasDivisor c
  exact ⟨D, ⟨hD, mem_entryDivisors_of_hasDivisor c D hD⟩, fun D' h' => h D' h'.1⟩

/-- Every divisor supported on the entries is that of exactly one point of the fibre. -/
theorem existsUnique_point {D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)}
    (hD : D ∈ entryDivisors M x) : ∃! c : TorusFibre M x, c.HasDivisor D :=
  existsUnique_of_mem_entryDivisors D hD

/-- Every cocharacter is the coefficient at `p` of a point of the fibre at `p`. -/
theorem exists_hasDivisor_single (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (l : M →+ ℤ) :
    ∃ c : TorusFibre M (tuple fun _ : PUnit.{u + 1} => p), c.HasDivisor (Finsupp.single p l) :=
  (existsUnique_point ((single_mem_entryDivisors_iff M _ p l).2
    (.inr ⟨PUnit.unit, coord_tuple _ _⟩))).exists

end Fibre

end LanglandsStatement.TorusFibreTests

end
