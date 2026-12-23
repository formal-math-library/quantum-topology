/-
The signs of a triangulated closed oriented manifold.
-/
import Canon.Bordism.FundamentalChain
import Canon.Lemmas.Triangulation.Purity
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# The two sides of a face in an oriented closed manifold

A simplex with vertices `0 < ⋯ < n` and sign `ε` gives its `i`-th face, the one without the vertex
`i`, the sign `(-1) ^ i * ε`.  In a triangulated oriented closed manifold every simplex of
codimension one is a face of exactly two top simplices, and it gets each sign from one of them.

The signs are those of the `TriangulationB.Orientation` that agrees with the orientation of the
manifold (`TriangulationB.existsUnique_isFundamental` in
`Canon.Lemmas.Triangulation.AgreeingOrientation`).

## Main statements

* `Checks.TriangulationOrientation.existsUnique_face`
-/

open scoped Manifold
open Module TriangulationB

namespace Checks.TriangulationOrientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M] {T : TriangulationB M} {d : ℕ}

/-- **The two sides of a face.**  In a `C¹` triangulation of an oriented closed manifold of
dimension `d + 1`, a simplex `t` of dimension `d` lies in exactly two simplices of dimension
`d + 1`, and it gets each of the signs `1` and `-1` as a face of exactly one of them. -/
theorem existsUnique_face (hT : T.IsOfClass I 1) {o : Manifold.Orientation I M}
    {oT : T.Orientation (d + 1)} (h : oT.IsFundamental o) (t : T.Simplex d) :
    Nat.card {s : T.Simplex (d + 1) // t.1 ⊆ s.1} = 2 ∧
      ∀ ε : ℤˣ, ∃! s : T.Simplex (d + 1), ∃ i, s.face i = t ∧ (-1) ^ (i : ℕ) * oT.sign s = ε := by
  classical
  let P : Type := {p : T.Simplex (d + 1) × Fin (d + 2) // p.1.face p.2 = t}
  let f : P → ℤˣ := fun p => (-1) ^ (p.1.2 : ℕ) * oT.sign p.1.1
  let e : P ≃ {s : T.Simplex (d + 1) // t.1 ⊆ s.1} := Equiv.ofBijective
    (fun p => ⟨p.1.1, (congrArg Subtype.val p.2).ge.trans (Finset.erase_subset _ _)⟩)
    ⟨fun ⟨⟨s, i⟩, hi⟩ ⟨⟨s', j⟩, hj⟩ hpq => by
      obtain rfl : s = s' := congrArg Subtype.val hpq
      obtain rfl := s.face_injective (hi.trans hj.symm)
      rfl, fun s => by
      obtain ⟨i, hi⟩ := Simplex.exists_face_eq s.2
      exact ⟨⟨(s.1, i), hi⟩, rfl⟩⟩
  have hcard : Nat.card P ≤ 2 := (Nat.card_congr e).trans_le
    (oT.natCard_cofaces_le_two (oT.isFundamentalCycle_singularChain_iff.2 h) t)
  have hne : Nonempty P := by
    obtain ⟨u, hu, hcu, htu⟩ := hT.exists_top_containing t.2.1
    exact ⟨e.symm ⟨⟨u, hu, hcu.trans (congrArg (· + 1) h.1)⟩, htu⟩⟩
  have hsum : ∑ p : P, ((f p : ℤˣ) : ℤ) = 0 := by
    have h0 := oT.boundary_eq_zero t.1 t.2.1
    rw [finsum_eq_sum_of_fintype, ← Fintype.sum_prod_type', ← Finset.sum_filter] at h0
    rw [Finset.sum_subtype (p := fun p : T.Simplex (d + 1) × Fin (d + 2) => p.1.face p.2 = t) _
      fun p => by simp [Subtype.ext_iff, Simplex.face]] at h0
    simpa [f] using h0
  have hsurj : Function.Surjective f := fun ε => by
    by_contra! hε
    simp [fun p => Int.units_ne_iff_eq_neg.1 (hε p)] at hsum
  have hbij : Function.Bijective f :=
    hsurj.bijective_of_nat_card_le (hcard.trans (by simp))
  refine ⟨(Nat.card_congr (e.symm.trans (Equiv.ofBijective f hbij))).trans (by simp), fun ε => ?_⟩
  obtain ⟨p, hp, huniq⟩ := hbij.existsUnique ε
  exact ⟨p.1.1, ⟨p.1.2, p.2, hp⟩, fun s ⟨i, hi, hs⟩ =>
    congrArg (fun q : P => q.1.1) (huniq ⟨(s, i), hi⟩ hs)⟩

end Checks.TriangulationOrientation
