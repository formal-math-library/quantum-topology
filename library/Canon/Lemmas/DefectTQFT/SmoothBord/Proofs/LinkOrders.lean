/-
The links of the vertices of a decorated piecewise linear sphere are circles.
-/
import Canon.Lemmas.DefectTQFT.SmoothSphere.Proofs.SphereComplex
import Canon.Lemmas.FurtherTheory.RTDefect.Suspension

/-!
# The links of the vertices of a sphere

In a labelled complex whose underlying manifold is a piecewise linear sphere with its signs, the
link of every vertex is a circle, whatever the labels are.

## Main result

* `DefectTQFT.StratifiedComplex.nonempty_cyclicOrder_link_of_equivalent`
-/

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u}

/-- The vertices of a circle are listed as those of the underlying manifold. -/
def CyclicOrder.ofUnderlying {S : StratifiedComplex L 2} (C : CyclicOrder S.underlying) :
    CyclicOrder S where
  __ := C
  isSome_label s := by rw [← C.isSome_label, underlying, Option.isSome_map]
  orient_edge i := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (C.edge_mem i))
    have h := S.underlying.card_le hx
    have h2 := Finset.card_pair (C.vertex_ne_succ i)
    exact (orient_underlying ⟨x, hx, by omega⟩).2.symm.trans (C.orient_edge i)

/-- **The links of the vertices of a decorated sphere are circles.** -/
theorem nonempty_cyclicOrder_link_of_equivalent {S : StratifiedComplex L 1} {o : ℤˣ}
    (h : S.underlying.Equivalent
      (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} 3) (3 + 1))))
    {b : ℕ} (hb : b ∈ S.vertices) : Nonempty (CyclicOrder (S.link b)) := by
  have ⟨C⟩ := FurtherNotions.RTDefect.nonempty_cyclicOrder (D := DefectData.closed.{u} 3)
    (isDefectSphere_closed h) (v := b)
    ((faces_underlying S).superset hb)
  exact ⟨.ofUnderlying (link_underlying S b ▸ C)⟩

end DefectTQFT.StratifiedComplex
