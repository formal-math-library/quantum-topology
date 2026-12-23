/-
A bundle over the circle with surface fibres has a total space of dimension three.
-/
import Canon.Surface.ChiMinus
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The dimension of a bundle over the circle with surface fibres

Let `f : N → S¹` be locally trivial, and suppose that a non-empty fibre of `f` is a compact
orientable surface, that is, has a complexity `χ₋`.  Near a point of that fibre the space `N` is
the product of an arc of the circle and a piece of the surface, so the point has a chart of
dimension three.  By invariance of dimension it has no chart of another dimension: a curve or a
surface does not fibre over the circle with surface fibres.

## Main statements

* `Topology.CircleBundle.eq_three_of_hasChiMinus_fibre`: a point of a surface fibre of a locally
  trivial map to the circle that has a chart into `ℝᵈ` forces `d = 3`.
* `Topology.CircleBundle.not_hasChiMinus_fibre_of_forall_chart_plane`,
  `Topology.CircleBundle.not_hasChiMinus_fibre_of_forall_chart_line`: a space all of whose points
  have a chart into the plane, resp. the line, is not a bundle over the circle with non-empty
  surface fibres.
* `Topology.CircleBundle.not_hasChiMinus_fibre_torus`,
  `Topology.CircleBundle.not_hasChiMinus_fibre_circle`: the torus and the circle are not.
-/

open Set Bundle
open scoped Manifold

namespace Topology.CircleBundle

variable {N : Type*} [TopologicalSpace N]

/-- **The dimension at a point of a surface fibre.**  Let `f : N → S¹` be locally trivial and let
the fibre through `x` have a complexity, so that it is a compact orientable surface.  If `x` has
a neighbourhood in `N` homeomorphic to an open subset of `ℝᵈ`, then `d = 3`: through a local
trivialisation, `x` has a neighbourhood homeomorphic to an open subset of `ℝ³` or of the closed
half-space of `ℝ³`, according as `x` is an interior or a boundary point of the fibre. -/
theorem eq_three_of_hasChiMinus_fibre (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) {x : N} {c : ℕ}
    (hc : Surface.HasChiMinus ↥(f ⁻¹' {f x}) c) {d : ℕ}
    (ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))) (hψ : x ∈ ψ.source) : d = 3 := by
  obtain ⟨k, C, g, n, hopen, -, hcover, htype, -⟩ := hc
  obtain ⟨e, he⟩ := hf (f x)
  have hxs : x ∈ e.toOpenPartialHomeomorph.source := (e.mem_source).2 he
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ▸ mem_univ (e x).2 : (e x).2 ∈ ⋃ j, C j)
  have hcirc := TopManifold.exists_chart_circle (e x).1
  have hpt : e.toOpenPartialHomeomorph x = ((e x).1, (e x).2) := rfl
  rcases (htype j).isTopologicalManifold.2.2 ⟨(e x).2, hj⟩ with hpl | ⟨_, hbd⟩
  · have hplF : Surface.IsPlanarAt (e x).2 :=
      (Surface.isPlanarAt_subtype_iff (hopen j) (x := ⟨(e x).2, hj⟩)).2 hpl
    obtain ⟨Θ, hΘ⟩ := TopManifold.exists_chart_prod (k := 1) (m := 2) hcirc hplF
    have h := Brouwer.finrank_eq_of_mem_source (𝓡 d) (𝓡 (1 + 2)) ψ
      (e.toOpenPartialHomeomorph.trans Θ) hψ
      (by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨hxs, by rw [mem_preimage, hpt]; exact hΘ⟩)
    simpa using h
  · have hbdF : (e x).2 ∈ TopManifold.boundary 2 ↥(f ⁻¹' {f x}) := by
      have h1 : (⟨(e x).2, hj⟩ : ↥(C j)) ∈ TopManifold.boundary 2 ↥(C j) := hbd
      rw [TopManifold.boundary_subtype_of_isOpen (hopen j)] at h1
      exact h1
    have hchart : ∃ Φ : OpenPartialHomeomorph ↥(f ⁻¹' {f x}) (EuclideanHalfSpace 2),
        (e x).2 ∈ Φ.source := by
      obtain ⟨Φ, hΦ, -⟩ := hbdF
      exact ⟨Φ, hΦ⟩
    obtain ⟨Φ, hΦ, -⟩ := (TopManifold.mem_boundary_prod_iff' (k := 2) (m := 1) hcirc hchart).2 hbdF
    have h := Brouwer.finrank_eq_of_mem_source (𝓡 d) (𝓡∂ (2 + 1)) ψ
      (e.toOpenPartialHomeomorph.trans Φ) hψ
      (by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨hxs, by rw [mem_preimage, hpt]; exact hΦ⟩)
    simpa using h

/-- A space in which every point has a neighbourhood homeomorphic to an open subset of `ℝᵈ`,
`d ≠ 3`, is not a bundle over the circle with non-empty surface fibres: no non-empty fibre of a
locally trivial map to the circle has a complexity. -/
theorem not_hasChiMinus_fibre_of_forall_chart {d : ℕ} (hd : d ≠ 3)
    (hN : ∀ x : N, ∃ ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)), x ∈ ψ.source)
    (f : C(N, Circle)) (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (b : Circle) (hb : (f ⁻¹' {b}).Nonempty) (c : ℕ) : ¬ Surface.HasChiMinus ↥(f ⁻¹' {b}) c := by
  obtain ⟨x, hx⟩ := hb
  obtain rfl : f x = b := hx
  obtain ⟨ψ, hψ⟩ := hN x
  exact fun hc => hd (eq_three_of_hasChiMinus_fibre f hf hc ψ hψ)

/-- A surface is not a bundle over the circle with non-empty surface fibres: if every point of
`N` has a neighbourhood homeomorphic to an open subset of the plane, then no non-empty fibre of
a locally trivial map `N → S¹` has a complexity. -/
theorem not_hasChiMinus_fibre_of_forall_chart_plane
    (hN : ∀ x : N, ∃ ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source)
    (f : C(N, Circle)) (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (b : Circle) (hb : (f ⁻¹' {b}).Nonempty) (c : ℕ) : ¬ Surface.HasChiMinus ↥(f ⁻¹' {b}) c :=
  not_hasChiMinus_fibre_of_forall_chart (by norm_num) hN f hf b hb c

/-- A curve is not a bundle over the circle with non-empty surface fibres: if every point of `N`
has a neighbourhood homeomorphic to an open subset of the line, then no non-empty fibre of a
locally trivial map `N → S¹` has a complexity. -/
theorem not_hasChiMinus_fibre_of_forall_chart_line
    (hN : ∀ x : N, ∃ ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 1)), x ∈ ψ.source)
    (f : C(N, Circle)) (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (b : Circle) (hb : (f ⁻¹' {b}).Nonempty) (c : ℕ) : ¬ Surface.HasChiMinus ↥(f ⁻¹' {b}) c :=
  not_hasChiMinus_fibre_of_forall_chart (by norm_num) hN f hf b hb c

/-- The torus `S¹ × S¹` is not a bundle over the circle with non-empty surface fibres. -/
theorem not_hasChiMinus_fibre_torus (f : C(Circle × Circle, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (b : Circle) (hb : (f ⁻¹' {b}).Nonempty) (c : ℕ) : ¬ Surface.HasChiMinus ↥(f ⁻¹' {b}) c :=
  not_hasChiMinus_fibre_of_forall_chart_plane TopManifold.exists_chart_circle_prod_circle f hf b
    hb c

/-- The circle is not a bundle over the circle with non-empty surface fibres. -/
theorem not_hasChiMinus_fibre_circle (f : C(Circle, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (b : Circle) (hb : (f ⁻¹' {b}).Nonempty) (c : ℕ) : ¬ Surface.HasChiMinus ↥(f ⁻¹' {b}) c :=
  not_hasChiMinus_fibre_of_forall_chart_line TopManifold.exists_chart_circle f hf b hb c

end Topology.CircleBundle
