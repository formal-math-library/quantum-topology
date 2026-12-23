/-
The trees and the orientation of a marked triangulation, on the faces of the triangulation.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.TorsionPaths
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.WireIncidence
import Canon.Lemmas.Graph.RootedTree
import Canon.Other.Proofs.Lemmas.Combinatorics.SpanningTreeComplement

/-!
# The trees of a marking as rooted trees

The trees of a marking, given by their connectedness and bridges, are rooted trees: every vertex
and every tetrahedron but the root has a parent, and the faces of one and two dimensions are
those outside the trees and those that join a cell to its parent.  The signs of the tetrahedra
give opposite incidences to their common triangles.

* `Gauge.SplittingTorsion.exists_tree_equiv`: rooted trees from bridges.
* `Gauge.SplittingTorsion.TriangulationMarking.exists_vertexTree`,
  `Gauge.SplittingTorsion.TriangulationMarking.exists_tetTree`: the trees of a marking.
* `Gauge.SplittingTorsion.orientationSign_add_eq_zero`: the cancellation.
-/

noncomputable section

open Set Function
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram Canon.OrderedSimplicialComplex

namespace Gauge.SplittingTorsion

open IsReidemeisterTorsion (Face faces mem_faces)

/-- Edges outside the range of `σ` that connect all vertices and are all bridges form a tree:
for every root the other vertices have parents of smaller rank, one edge for each. -/
theorem exists_tree_equiv {V V' E E' ι : Type*} [Fintype V] [Fintype E] (ends : E → V × V)
    {σ : ι → E} (hσ : Injective σ)
    (hconn : ∀ x y, Relation.ReflTransGen
      (fun a b => ∃ e, e ∉ range σ ∧ s((ends e).1, (ends e).2) = s(a, b)) x y)
    (hbridge : ∀ e, e ∉ range σ → ¬Relation.ReflTransGen
      (fun a b => ∃ e', e' ∉ range σ ∧ e' ≠ e ∧ s((ends e').1, (ends e').2) = s(a, b))
        (ends e).1 (ends e).2)
    (φ : V ≃ V') (ψ : E ≃ E') (v₀ : V') :
    ∃ (par : V' → V') (rank : V' → ℕ) (eE : ι ⊕ {v // v ≠ v₀} ≃ E'),
      (∀ v, v ≠ v₀ → rank (par v) < rank v) ∧ (∀ i, eE (Sum.inl i) = ψ (σ i)) ∧
        ∀ v : {v // v ≠ v₀}, ∃ e, e ∉ range σ ∧ eE (Sum.inr v) = ψ e ∧
          s((ends e).1, (ends e).2) = s(φ.symm v.1, φ.symm (par v.1)) := by
  classical
  let ends' : {e // e ∉ range σ} → V × V := fun e => ends e.1
  have hconn' : ∀ x y, Relation.ReflTransGen
      (fun a b => ∃ e, s((ends' e).1, (ends' e).2) = s(a, b)) x y := fun x y =>
    Relation.ReflTransGen.mono (fun a b ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩) x y (hconn x y)
  have hcard : Fintype.card {e // e ∉ range σ} + 1 = Fintype.card V := by
    have : Nonempty V := ⟨φ.symm v₀⟩
    have hc : (SimpleGraph.fromRel fun x y => ∃ e, ends' e = (x, y)).Connected := by
      refine ⟨fun x y => ?_⟩
      induction hconn' x y with
      | refl => exact SimpleGraph.Reachable.refl x
      | @tail b c _ hbc ih =>
        refine ih.trans ?_
        rcases eq_or_ne b c with rfl | hne
        · exact SimpleGraph.Reachable.refl b
        obtain ⟨e, he⟩ := hbc
        refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, ?_⟩)
        exact (Sym2.eq_iff.1 he).imp (fun h => ⟨e, Prod.ext h.1 h.2⟩)
          fun h => ⟨e, Prod.ext h.1 h.2⟩
    obtain ⟨k, σ', -, hk, hσc, -⟩ := Canon.exists_spanningTree_complement ends' hc
    suffices k = 0 by omega
    by_contra hk0
    set e := σ' ⟨0, Nat.pos_of_ne_zero hk0⟩
    refine hbridge e.1 e.2 (Relation.ReflTransGen.mono (fun a b ⟨e', he', h⟩ => ?_) _ _
      (hσc (ends' e).1 (ends' e).2))
    exact ⟨e'.1, e'.2, fun hee => he' ⟨_, Subtype.ext hee.symm⟩, h⟩
  obtain ⟨par, rank, edge, hrank, hedge⟩ := exists_rootedTree ends' (φ.symm v₀) hconn' hcard
  let moved : {v // v ≠ v₀} ≃ {v // v ≠ φ.symm v₀} :=
    φ.symm.subtypeEquiv fun v => by simp
  refine ⟨fun v => φ (par (φ.symm v)), rank ∘ φ.symm,
    ((Equiv.sumCongr (Equiv.ofInjective σ hσ) (moved.trans edge)).trans
      (Equiv.sumCompl (· ∈ range σ))).trans ψ, fun v hv => ?_, fun i => ?_, fun v => ?_⟩
  · simpa using hrank (φ.symm v) fun h => hv (φ.symm.injective h)
  · simp
  · refine ⟨(edge (moved v)).1, (edge (moved v)).2, by simp, ?_⟩
    simpa [moved] using hedge (moved v)

variable {n : ℕ} {S : OrientedSingularManifold (Fin n)} {M : Type*} [TopologicalSpace M]
  (f : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M)

/-- The vertices as faces of the triangulation. -/
def vertexEquiv : Fin n ≃ Face (faces (S.toTriangulation f)) 0 :=
  Equiv.ofBijective (vertexFace (S.toTriangulation f))
    ⟨fun _ _ h => Finset.singleton_injective (congrArg Subtype.val h), fun w => by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 w.2.2
      exact ⟨v, Subtype.ext hv.symm⟩⟩

/-- The sign of a tetrahedron as a face of the triangulation. -/
def orientationSign (w : Face (faces (S.toTriangulation f)) 3) : ℝ :=
  ((S.sign ((faceEquiv f 3).symm w) : ℤ) : ℝ)

theorem orientationSign_mul_self (w : Face (faces (S.toTriangulation f)) 3) :
    orientationSign f w * orientationSign f w = 1 := by
  rw [orientationSign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- A triangle has from the tetrahedron on its side `true` the sign `1` and from the other `-1`. -/
theorem orientationSign_mul_incidenceSign (hrel : ∀ v w, S.rel v w → v < w) (s : S.Simplex 2)
    (b : Bool) :
    orientationSign f (faceEquiv f 3 (sideTet s b)) *
        incidenceSign (sideTet s b).vertices s.vertices = if b then 1 else -1 := by
  rw [orientationSign, Equiv.symm_apply_apply, sideTet,
    ← inducedSign_eq_mul_incidenceSign hrel (coface_face S s _), inducedSign_coface]
  cases b <;> simp

/-- The tetrahedra at a triangle are the two sides. -/
theorem exists_eq_sideTet {t : Face (faces (S.toTriangulation f)) 2}
    {w : Face (faces (S.toTriangulation f)) 3} {s : S.Simplex 2} (hts : t.1 = s.vertices)
    (h : t.1 ⊆ w.1) : ∃ b, w = faceEquiv f 3 (sideTet s b) := by
  obtain ⟨τ, rfl⟩ := (faceEquiv f 3).surjective w
  obtain ⟨b, hb⟩ := exists_sideTet_eq (s := s) (τ := τ) (hts ▸ h)
  exact ⟨b, congrArg _ hb.symm⟩

/-- The incidences of the two tetrahedra at a triangle cancel. -/
theorem orientationSign_add_eq_zero (hrel : ∀ v w, S.rel v w → v < w)
    (t : Face (faces (S.toTriangulation f)) 2) (w w' : Face (faces (S.toTriangulation f)) 3)
    (hne : w ≠ w') (h : t.1 ⊆ w.1) (h' : t.1 ⊆ w'.1) :
    orientationSign f w * incidenceSign w.1 t.1 + orientationSign f w' * incidenceSign w'.1 t.1 =
      0 := by
  obtain ⟨s, rfl⟩ := (faceEquiv f 2).surjective t
  obtain ⟨b, rfl⟩ := exists_eq_sideTet f (coe_faceEquiv f s) h
  obtain ⟨b', rfl⟩ := exists_eq_sideTet f (coe_faceEquiv f s) h'
  have := orientationSign_mul_incidenceSign f hrel s
  rw [coe_faceEquiv, coe_faceEquiv, coe_faceEquiv, this, this]
  cases b <;> cases b' <;> simp_all

variable {f} (m : TriangulationMarking f)

namespace TriangulationMarking

/-- The tree of the edges as a rooted tree of the faces. -/
theorem exists_vertexTree (v₀ : Face (faces (S.toTriangulation f)) 0) :
    ∃ (par : Face (faces (S.toTriangulation f)) 0 → Face (faces (S.toTriangulation f)) 0)
      (rank : Face (faces (S.toTriangulation f)) 0 → ℕ)
      (eE : Fin m.genus ⊕ {v // v ≠ v₀} ≃ Face (faces (S.toTriangulation f)) 1),
      (∀ v, v ≠ v₀ → rank (par v) < rank v) ∧
        (∀ i, eE (Sum.inl i) = faceEquiv f 1 (m.edge i)) ∧
        ∀ v : {v // v ≠ v₀}, ∃ e a b, e ∉ range m.edge ∧ eE (Sum.inr v) = faceEquiv f 1 e ∧
          v.1.1 = {a} ∧ (par v.1).1 = {b} ∧ a ≠ b ∧ e.vertices = {b, a} := by
  obtain ⟨par, rank, eE, hrank, hl, hr⟩ := exists_tree_equiv (edgeEnds S) m.edge_injective
    m.edge_tree_connected m.edge_tree_bridge (vertexEquiv f) (faceEquiv f 1) v₀
  refine ⟨par, rank, eE, hrank, hl, fun v => ?_⟩
  obtain ⟨e, he, hev, hs⟩ := hr v
  have hv : ∀ w, w.1 = {(vertexEquiv f).symm w} := fun w =>
    (congrArg Subtype.val ((vertexEquiv f).apply_symm_apply w)).symm
  refine ⟨e, (vertexEquiv f).symm v.1, (vertexEquiv f).symm (par v.1), he, hev, hv _, hv _,
    fun h => (hrank v.1 v.2).ne (congrArg rank ((vertexEquiv f).symm.injective h)).symm, ?_⟩
  rw [vertices_edge]
  rcases Sym2.eq_iff.1 hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp only [edgeEnds] at h0 h1 <;> rw [h0, h1]
  exact Finset.pair_comm _ _

/-- The tree of the triangles as a rooted tree of the faces. -/
theorem exists_tetTree (w₀ : Face (faces (S.toTriangulation f)) 3) :
    ∃ (par : Face (faces (S.toTriangulation f)) 3 → Face (faces (S.toTriangulation f)) 3)
      (rank : Face (faces (S.toTriangulation f)) 3 → ℕ)
      (eT : Fin m.genus ⊕ {w // w ≠ w₀} ≃ Face (faces (S.toTriangulation f)) 2),
      (∀ w, w ≠ w₀ → rank (par w) < rank w) ∧
        (∀ j, eT (Sum.inl j) = faceEquiv f 2 (m.triangle j)) ∧
        ∀ w : {w // w ≠ w₀}, ∃ s b, s ∉ range m.triangle ∧ eT (Sum.inr w) = faceEquiv f 2 s ∧
          w.1 = faceEquiv f 3 (sideTet s b) ∧ par w.1 = faceEquiv f 3 (sideTet s !b) := by
  obtain ⟨par, rank, eT, hrank, hl, hr⟩ := exists_tree_equiv (triangleEnds S)
    m.triangle_injective m.triangle_tree_connected m.triangle_tree_bridge (faceEquiv f 3)
    (faceEquiv f 2) w₀
  refine ⟨par, rank, eT, hrank, hl, fun w => ?_⟩
  obtain ⟨s, hs, hsw, hends⟩ := hr w
  have ht : (triangleEnds S s).1 = sideTet s true := by simp [triangleEnds, sideTet]
  have hf : (triangleEnds S s).2 = sideTet s false := by simp [triangleEnds, sideTet]
  rcases Sym2.eq_iff.1 hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨s, true, hs, hsw, by rw [← ht, h0, Equiv.apply_symm_apply],
      by rw [Bool.not_true, ← hf, h1, Equiv.apply_symm_apply]⟩
  · exact ⟨s, false, hs, hsw, by rw [← hf, h1, Equiv.apply_symm_apply],
      by rw [Bool.not_false, ← ht, h0, Equiv.apply_symm_apply]⟩

end TriangulationMarking

end Gauge.SplittingTorsion
