import Canon.Lemmas.FareySet.SelfFoldedFlips
import Canon.Cluster.ExchangeMatrix

/-!
# A diagonal exchange between triangulations without self-folded triangle is a mutation

If neither side of a diagonal exchange has a self-folded triangle, an edge of the square cannot
follow and precede the diagonal, so the rule for the numbers of corners
(`FareySet.IdealTriangulation.IsFlip.adjacency_of_ne`) is matrix mutation.  For the exchange matrix, the opposite of the adjacency matrix on the inner
edges, the mutation is `FareySet.IdealTriangulation.IsFlip.exchangeMatrix_eq`.

## Main results

* `FareySet.IdealTriangulation.IsFlip.cornerCount_eq_zero_or`: each other edge has corners with
  the exchanged one on one side only.
* `FareySet.IdealTriangulation.IsFlip.adjacency_eq_matrixMutation`: the adjacency matrix mutates.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}
variable {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- Between two triangulations without self-folded triangle, every edge follows or precedes the
exchanged edge, but not both. -/
theorem IsFlip.cornerCount_eq_zero_or (hf : T.IsFlip T' i) (hT : ∀ j, T.cornerCount j j = 0)
    (hT' : ∀ j, T'.cornerCount j j = 0) (h : ι) :
    T.cornerCount h i = 0 ∨ T.cornerCount i h = 0 := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hi, -, ⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩⟩ :=
    hf.exists_square
  have n1 : a ≠ d := by
    rintro rfl
    have := hq.cornerCount_self_pos ha hd
    have := hT a
    omega
  have n2 : c ≠ b := by
    rintro rfl
    have := hq.rotate.cornerCount_self_pos hc hb
    have := hT c
    omega
  have n3 : b ≠ a := by
    rintro rfl
    have := hq'.cornerCount_self_pos hb' ha'
    have := hT' b
    omega
  have n4 : d ≠ c := by
    rintro rfl
    have := hq'.rotate.cornerCount_self_pos hd' hc'
    have := hT' d
    omega
  rw [hq.cornerCount_right hi hb hd, hq.cornerCount_left hi ha hc]
  grind

variable [DecidableEq ι]

/-- Between two triangulations without self-folded triangle, the adjacency matrix of the second is
the mutation at the exchanged edge of that of the first. -/
theorem IsFlip.adjacency_eq_matrixMutation (hf : T.IsFlip T' i)
    (hT : ∀ j, T.cornerCount j j = 0) (hT' : ∀ j, T'.cornerCount j j = 0) :
    Matrix.of T'.adjacency = Cluster.matrixMutation id (Matrix.of T.adjacency) i := by
  ext h k
  simp only [Cluster.matrixMutation, Matrix.of_apply, id_eq]
  by_cases hk : k = i
  · subst hk
    simp [hf.adjacency_right h]
  by_cases hh : h = i
  · subst hh
    have := hf.adjacency_right k
    simp only [adjacency, true_or, if_true] at this ⊢
    omega
  rw [if_neg (by simp [hh, hk]), hf.adjacency_of_ne hh hk]
  have h1 := hf.cornerCount_eq_zero_or hT hT' h
  have h2 := hf.cornerCount_eq_zero_or hT hT' k
  simp only [adjacency]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp only [h1, h2, Nat.cast_zero, zero_sub, sub_zero, abs_neg, Nat.abs_cast] <;> ring_nf <;>
    omega

end IdealTriangulation

end FareySet
