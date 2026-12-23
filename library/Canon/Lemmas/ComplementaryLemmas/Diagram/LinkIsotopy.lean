/-
Isotopic link diagrams: what they have in common.
-/
import Canon.Diagram.SurfaceMoves.LinkIsotopy
import Canon.Lemmas.ComplementaryLemmas.Diagram.FlipEquivalent
import Canon.Lemmas.Diagram.MarkedLobes
import Canon.Lemmas.Diagram.MarkedSheets
import Canon.Lemmas.Diagram.MarkedVertexCount
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Main

/-!
# Isotopic link diagrams

Isotopy of link diagrams (`ComplementaryLemmas.LinkIsotopicVia`) is isotopy of marked diagrams up to
replacing marked corners by the opposite corners.

* `ComplementaryLemmas.LinkIsotopicVia.refl`, `symm`, `trans`: it is an equivalence relation, the
  correspondences of components being composed.
* `ComplementaryLemmas.LinkIsotopicVia.exists_param`, `vertex_iff`, `exists_double_iff`,
  `ncard_vertices_eq`, `tait_eq`, `connectedComponent_apply_eq`: isotopic link diagrams have the
  same vertices and Tait numbers, and their components lie in the same connected components of the
  surface.
* `ComplementaryLemmas.LinkIsotopicVia.selfSign_eq_tait_of_ncard_eq_one`: the sign of a kink which is the
  only vertex of a knot diagram is the Tait number.
* `ComplementaryLemmas.LinkIsotopicVia.moveEquivalentVia`: isotopic link diagrams are related by isotopies
  and moves of marked diagrams.
-/

open scoped Manifold ContDiff

namespace ComplementaryLemmas.LinkIsotopicVia

open Diagram Diagram.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' n'' : ℕ} {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
  {D'' : MarkedDiagram J F n''} {e : Fin n ≃ Fin n'} {e' : Fin n' ≃ Fin n''}

/-- An isotopy of marked diagrams is an isotopy of their link diagrams. -/
theorem of_isotopicVia (h : D.IsotopicVia e D') : LinkIsotopicVia D e D' :=
  ⟨D', h, FlipEquivalent.refl D'⟩

/-- Marked diagrams with the same curves, whose marked corners are equal or opposite, give isotopic
link diagrams, every component staying in its place. -/
theorem of_flipEquivalent {D D' : MarkedDiagram J F n} (h : D.FlipEquivalent D') :
    LinkIsotopicVia D (Equiv.refl (Fin n)) D' := by
  have := D.isManifold
  have := D.t2Space
  exact ⟨D, (OrientedIsotopic.refl D).isotopicVia, h⟩

/-- Isotopy of link diagrams is reflexive. -/
theorem refl (D : MarkedDiagram J F n) : LinkIsotopicVia D (Equiv.refl (Fin n)) D :=
  exists_isotopicVia_flipEquivalent_refl D

/-- Isotopy of link diagrams is symmetric, with the inverse correspondence of components. -/
theorem symm (h : LinkIsotopicVia D e D') : LinkIsotopicVia D' e.symm D :=
  exists_isotopicVia_flipEquivalent_symm h

/-- Isotopy of link diagrams is transitive, with the composite correspondence of components. -/
theorem trans (h : LinkIsotopicVia D e D') (h' : LinkIsotopicVia D' e' D'') :
    LinkIsotopicVia D (e.trans e') D'' :=
  exists_isotopicVia_flipEquivalent_trans h h'

/-- An isotopy of link diagrams matches the points of their circles, in both directions: under the
maps `θ i`, from the `i`-th circle of `D` to the `e i`-th circle of `D'`, and under the maps `θ' i`
back, two parameters are the same point of the circles, and have the same image on the surface,
exactly if the corresponding parameters do. -/
theorem exists_param (h : LinkIsotopicVia D e D') :
    ∃ θ θ' : Fin n → ℝ → ℝ,
      (∀ i j s t, (D' (e i) (θ i s) = D' (e j) (θ j t) ↔ D i s = D j t) ∧
        (SameParam (e i) (e j) (θ i s) (θ j t) ↔ SameParam i j s t)) ∧
      ∀ i j s t, (D i (θ' i s) = D j (θ' j t) ↔ D' (e i) s = D' (e j) t) ∧
        (SameParam i j (θ' i s) (θ' j t) ↔ SameParam (e i) (e j) s t) := by
  obtain ⟨Z, hZ, hf, -⟩ := h
  simpa only [hf] using hZ.exists_param

/-- Isotopic link diagrams have vertices together. -/
theorem vertex_iff (h : LinkIsotopicVia D e D') :
    (∃ i j s t, D i s = D j t ∧ ¬ SameParam i j s t) ↔
      ∃ i j s t, D' i s = D' j t ∧ ¬ SameParam i j s t := by
  obtain ⟨Z, hZ, hf, -⟩ := h
  simpa only [hf] using hZ.vertex_iff

/-- Corresponding components of isotopic link diagrams have double points together. -/
theorem exists_double_iff (h : LinkIsotopicVia D e D') (i : Fin n) :
    (∃ s t, D i s = D i t ∧ ¬ SameParam i i s t) ↔
      ∃ s t, D' (e i) s = D' (e i) t ∧ ¬ SameParam (e i) (e i) s t := by
  obtain ⟨θ, θ', hθ, hθ'⟩ := h.exists_param
  constructor
  · rintro ⟨s, t, hst, hne⟩
    exact ⟨θ i s, θ i t, (hθ i i s t).1.2 hst, fun hs => hne ((hθ i i s t).2.1 hs)⟩
  · rintro ⟨s, t, hst, hne⟩
    exact ⟨θ' i s, θ' i t, (hθ' i i s t).1.2 hst, fun hs => hne ((hθ' i i s t).2.1 hs)⟩

/-- Isotopic link diagrams have the same number of vertices. -/
theorem ncard_vertices_eq (h : LinkIsotopicVia D e D') :
    {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard =
      {x | ∃ i j s t, D' i s = x ∧ D' j t = x ∧ ¬ SameParam i j s t}.ncard := by
  have := D.t2Space
  obtain ⟨Z, hZ, hf, -⟩ := h
  simpa only [hf] using hZ.ncard_vertices_eq

/-- Isotopic link diagrams have the same Tait numbers on corresponding components. -/
theorem tait_eq (h : LinkIsotopicVia D e D') (i : Fin n) : D.tait i = D'.tait (e i) := by
  obtain ⟨Z, hZ, hf⟩ := h
  exact (hZ.tait_eq' i).trans (FlipEquivalent.tait_eq hf (e i))

/-- If the link diagram of a knot diagram `D` with exactly one vertex is isotopic to that of a
diagram `X` which is a diagram `Y` with a kink added, then the sign of the vertex of the kink is the
Tait number of `D`. -/
theorem selfSign_eq_tait_of_ncard_eq_one {D X Y : MarkedDiagram J F 1} {e : Fin 1 ≃ Fin 1}
    (hD : LinkIsotopicVia D e X) {c : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {i : Fin 1} {a b s t : ℝ} (h : Y.AddsKink X c i a b s t)
    (h1 : {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w}.ncard = 1) :
    X.selfSign i (X i s) = D.tait 0 := by
  obtain ⟨-, -, hst, hne, -⟩ := h.arc_vertex
  rw [hD.ncard_vertices_eq] at h1
  rw [hD.tait_eq 0, Subsingleton.elim (e 0) i]
  exact (tait_eq_selfSign_of_ncard_vertices_eq_one h1 hst hne).symm

/-- An isotopy of link diagrams keeps every component in its connected component of the surface. -/
theorem connectedComponent_apply_eq (h : LinkIsotopicVia D e D') (i : Fin n) (s t : ℝ) :
    connectedComponent (D' (e i) t) = connectedComponent (D i s) := by
  obtain ⟨Z, hZ, hf, -⟩ := h
  rw [hf]
  exact hZ.connectedComponent_apply_eq i s t

/-- Isotopic link diagrams are related by isotopies and moves of marked diagrams: a marked corner is
replaced by the opposite corner by second moves. -/
theorem moveEquivalentVia (h : LinkIsotopicVia D e D') : D.MoveEquivalentVia e D' := by
  have := D.isManifold
  have := D.t2Space
  obtain ⟨Z, hZ, hf⟩ := h
  have key : ∀ {X Y : MarkedDiagram J F n'}, X.MoveChain Y → D.MoveEquivalentVia e X →
      D.MoveEquivalentVia e Y := by
    intro X Y hc
    induction hc with
    | refl => exact id
    | isotopy _ hiso ih => exact fun hX => MoveEquivalentVia.isotopy (ih hX) hiso.isotopicVia
    | move1 _ hm ih => exact fun hX => MoveEquivalentVia.move1 (ih hX) hm
    | move2 _ hm ih => exact fun hX => MoveEquivalentVia.move2 (ih hX) hm.isMove2
    | move3 _ hm ih => exact fun hX => MoveEquivalentVia.move3 (ih hX) hm.isMove3
  exact key hf.moveChain (MoveEquivalentVia.isotopy MoveEquivalentVia.refl hZ)

end ComplementaryLemmas.LinkIsotopicVia
