/-
Khovanov's Frobenius algebra over a field, with its quantum grading.
-/
import Canon.Khovanov.FrobeniusAlgebra
import Mathlib.Algebra.DirectSum.Module

/-!
# The graded Frobenius algebra of a circle

Over a field `k` the vector space that Khovanov's theory attaches to a circle is
`KhovanovB.frobeniusAlgebra k`, the ring of dual numbers with its trace and comultiplication,
graded so that `1` (Bar-Natan's `v₊`) has degree `1` and `ε` (his `v₋`) has degree `-1`.  The
degrees by which the four structure maps shift this grading are computed in `Sanity`.

## Main definitions

* `KhovanovB.gradedFrobeniusAlgebra k`: the algebra `V` of a circle, with its grading.
-/

open scoped DualNumber

namespace KhovanovB

universe u

section

variable (k : Type u) [Field k]

/-- The piece of degree `d` of `k[ε]` when `1` is put in degree `p` and `ε` in degree `q`. -/
def degreePiece (p q d : ℤ) : Submodule k k[ε] :=
  if d = p then k ∙ (1 : k[ε]) else if d = q then k ∙ (ε : k[ε]) else ⊥

theorem fst_eq_zero_of_mem_degreePiece {p q d : ℤ} (h : d ≠ p) {x : k[ε]}
    (hx : x ∈ degreePiece k p q d) : x.fst = 0 := by
  unfold degreePiece at hx
  rw [if_neg h] at hx
  split_ifs at hx
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp
  · simp [(Submodule.mem_bot k).1 hx]

theorem snd_eq_zero_of_mem_degreePiece {p q d : ℤ} (h : d ≠ q) {x : k[ε]}
    (hx : x ∈ degreePiece k p q d) : x.snd = 0 := by
  unfold degreePiece at hx
  rw [if_neg h] at hx
  split_ifs at hx
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp
  · simp [(Submodule.mem_bot k).1 hx]

theorem isInternal_degreePiece {p q : ℤ} (hpq : p ≠ q) :
    DirectSum.IsInternal (degreePiece k p q) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro d
    rw [Submodule.disjoint_def]
    intro x hd hx
    -- the other pieces have no component along the generator of degree `d`
    have hrest : (d = p → x.fst = 0) ∧ (d = q → x.snd = 0) := by
      refine Submodule.iSup_induction' _
        (motive := fun y _ => (d = p → y.fst = 0) ∧ (d = q → y.snd = 0)) ?_ ?_ ?_ hx
      · intro e y hy
        by_cases he : e = d
        · simp [he] at hy
          simp [hy]
        · simp only [ne_eq, he, not_false_eq_true, iSup_pos] at hy
          exact ⟨fun h => fst_eq_zero_of_mem_degreePiece k (h ▸ he) hy,
            fun h => snd_eq_zero_of_mem_degreePiece k (h ▸ he) hy⟩
      · simp
      · intro a b _ _ ha hb
        exact ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
    apply TrivSqZeroExt.ext
    · by_cases h : d = p
      · simpa using hrest.1 h
      · simpa using fst_eq_zero_of_mem_degreePiece k h hd
    · by_cases h : d = q
      · simpa using hrest.2 h
      · simpa using snd_eq_zero_of_mem_degreePiece k h hd
  · refine eq_top_iff.2 fun x _ => ?_
    have hx : x = x.fst • (1 : k[ε]) + x.snd • (ε : k[ε]) := by
      apply TrivSqZeroExt.ext <;> simp
    rw [hx]
    refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem p ?_) (Submodule.mem_iSup_of_mem q ?_)
    · rw [degreePiece, if_pos rfl]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [degreePiece, if_neg hpq.symm, if_pos rfl]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end

/-- The graded Frobenius algebra `V` that Khovanov's theory attaches to a circle, over a field
`k`: the Frobenius algebra `KhovanovB.frobeniusAlgebra k`, so `V = k[X]/(X²)` with product `m`,
unit `ι`, comultiplication `Δ` and trace, in which the line spanned by `v₊ = 1` is the piece of
degree `1`, the line spanned by `v₋ = ε` is the piece of degree `-1`, and every other piece is
zero.

See more: bar-natan-khovanov-2002 p.34
See more: bar-natan-khovanov-2002 p.2
See more: bar-natan-khovanov-2002 p.2
See more: bar-natan-khovanov-2002 p.34 -/
noncomputable def gradedFrobeniusAlgebra (k : Type u) [Field k] :
    Σ V : CommFrobAlgCat.{u, u} k, {grade : ℤ → Submodule k V // DirectSum.IsInternal grade} :=
  ⟨frobeniusAlgebra k, degreePiece k 1 (-1), isInternal_degreePiece k (by decide)⟩

end KhovanovB
