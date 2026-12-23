/-
One edge with gauge transformations in a finite cyclic group at its target.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.CyclicCharacters

/-!
# Gauge transformations at one end of an edge

* `ComplementaryLemmas.LatticeGauge.edgeGraph`: the ciliated graph with two vertices and one edge.
* `ComplementaryLemmas.LatticeGauge.segmentRep`: the link representations of `ℤ/N` for gauge
  transformations at the second vertex.
-/

noncomputable section

namespace ComplementaryLemmas.LatticeGauge

/-- One edge: the link `true` points from the vertex `0` to the vertex `1`. -/
def edgeGraph : CiliatedGraph (Fin 2) Bool where
  reverse := not
  reverse_reverse := by decide
  reverse_ne := by decide
  target i := if i then 1 else 0
  next := 1
  target_next := by decide
  sameCycle := fun i j h => by
    cases i <;> cases j <;> first | exact Equiv.Perm.SameCycle.refl _ _ | simp at h
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim
  marked_eq_empty := rfl
  markedVertices_eq_empty := rfl
  cilium := Set.univ
  exists_cilium i := ⟨i, trivial, rfl⟩
  cilium_unique := fun c _ c' _ => by cases c <;> cases c' <;> simp

/-- The link representations of `ℤ/N` on the edge, for gauge transformations at the vertex `1`: on
the link that points to it the character of the label, on the reversed link the inverse character. -/
def segmentRep {N : ℕ} (ψ : AddChar (ZMod N) ℂ) (i : Bool) (p : ZMod N) :
    MonoidAlgebra ℂ (Multiplicative (ZMod N)) →ₐ[ℂ] Matrix (Unit × Unit) (Unit × Unit) ℂ :=
  (Algebra.ofId ℂ _).comp (cyclicChar ψ (if i then p else -p))

end ComplementaryLemmas.LatticeGauge
