import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.Constructions

/-!
# The infinite-dimensional affine space

The union of the complex affine spaces of all dimensions, with the colimit topology: the simplest
infinite-dimensional ind-variety.

## Main definitions

* `ComplementaryLemmas.InfiniteAffine`: the space.
* `ComplementaryLemmas.InfiniteAffine.piece n`: the points with all coordinates from the `n`-th on zero.
-/

open Set Topology

namespace ComplementaryLemmas

/-- The sequences of complex numbers that are zero from some place on. -/
def InfiniteAffine : Type := {x : ℕ → ℂ // ∃ n, ∀ i, n ≤ i → x i = 0}

namespace InfiniteAffine

/-- The points whose coordinates from the `n`-th on are zero. -/
def piece (n : ℕ) : Set InfiniteAffine := {x | ∀ i, n ≤ i → x.1 i = 0}

/-- The inclusion of `ℂⁿ`. -/
noncomputable def incl (n : ℕ) (v : Fin n → ℂ) : InfiniteAffine :=
  ⟨fun i ↦ if h : i < n then v ⟨i, h⟩ else 0, n, fun _ hi ↦ dif_neg (by omega)⟩

/-- The colimit topology: a set is open if its preimages in all `ℂⁿ` are. -/
noncomputable instance : TopologicalSpace InfiniteAffine :=
  ⨆ n, TopologicalSpace.coinduced (incl n) inferInstance

instance : Nonempty InfiniteAffine := ⟨⟨0, 0, fun _ _ ↦ rfl⟩⟩

/-- A set is open if and only if its preimages in all `ℂⁿ` are. -/
theorem isOpen_iff {s : Set InfiniteAffine} : IsOpen s ↔ ∀ n, IsOpen (incl n ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A set is closed if and only if its preimages in all `ℂⁿ` are. -/
theorem isClosed_iff {s : Set InfiniteAffine} : IsClosed s ↔ ∀ n, IsClosed (incl n ⁻¹' s) := by
  simp only [isClosed_iSup_iff, isClosed_coinduced]

/-- The image of `ℂⁿ` is the `n`-th piece. -/
theorem range_incl (n : ℕ) : range (incl n) = piece n := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨fun i ↦ x.1 i, Subtype.ext (funext fun i ↦ ?_)⟩⟩
  · rintro ⟨v, rfl⟩ i hi
    exact dif_neg (by omega)
  · by_cases h : i < n
    · exact dif_pos h
    · exact (dif_neg h).trans (hx i (by omega)).symm

/-- The pieces are closed. -/
theorem isClosed_piece (n : ℕ) : IsClosed (piece n) := by
  refine isClosed_iff.2 fun m ↦ ?_
  have : incl m ⁻¹' piece n = ⋂ i : Fin m, {v | n ≤ (i : ℕ) → v i = 0} := by
    ext v
    simp only [mem_preimage, piece, mem_ofPred_eq, incl, mem_iInter]
    refine ⟨fun h i hi ↦ by simpa using h i hi, fun h i hi ↦ ?_⟩
    by_cases him : i < m
    · exact (dif_pos him).trans (h ⟨i, him⟩ hi)
    · exact dif_neg him
  rw [this]
  refine isClosed_iInter fun i ↦ ?_
  by_cases hi : n ≤ (i : ℕ)
  · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const
  · simp [hi]

/-- The pieces increase. -/
theorem monotone_piece : Monotone piece := fun _ _ h _ hx i hi ↦ hx i (h.trans hi)

/-- The pieces cover the space. -/
theorem iUnion_piece : ⋃ n, piece n = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 x.2

/-- The space has the colimit topology of its pieces. -/
theorem isClosed_of_forall_inter_piece (s : Set InfiniteAffine)
    (h : ∀ n, IsClosed (s ∩ piece n)) : IsClosed s := by
  refine isClosed_iff.2 fun n ↦ ?_
  have := isClosed_iff.1 (h n) n
  rwa [preimage_inter, ← range_incl, preimage_range, inter_univ] at this

end InfiniteAffine

end ComplementaryLemmas
