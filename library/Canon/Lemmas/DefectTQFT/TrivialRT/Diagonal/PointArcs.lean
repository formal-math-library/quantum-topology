import Canon.Lemmas.DefectTQFT.TrivialRT.DatumPoint
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Germs
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.SphereSymmetry

/-!
# Arcs at a point go into the arcs of the sphere of the datum

An identification of a link with the sphere of a point label of a spherical category sends the
inside of a surface along a path that starts at a point of a line into the two halves of one edge
of the tetrahedron.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main results

* `DefectTQFT.DatumSphere.exists_edge_of_arc`: the edge of an arc.
-/

universe u v₁ u₁

open Finset CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT.DatumSphere

open StratifiedComplex

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {N : ℕ} {S : Fin N → C} {ψ : Fin N → kˣ} {φ : kˣ}

/-- An arc from a point of a line goes to the germ of an edge at the image of the point, and its
other end into the inside of that edge. -/
theorem exists_edge_of_arc {P : StratifiedComplex (trivialRTLabel k) 1} (x : PointLabel k)
    (hx : x.sphere = datumSphere S ψ φ) {ε : ℤˣ} (Φ : P.Iso (x.linkModel ε)) {a b f : ℕ}
    (hab : a ≠ b) {σ τ : SurfaceLabel k} (h₂ : P.label {a, b} = some ⟨2, σ⟩)
    (hb : P.label {b} = some ⟨2, τ⟩) (hf : f ∈ faces₃) (hΦ : Φ.MapsTo {a} {f}) :
    ∃ e, IsEdgeOf f e ∧ Φ.GermMapsTo a {a, b} {f, e} ∧
      ∀ y : P.Space, P.support y.1 = {b} → e ∈ edges₆ ∧ (Φ.toHomeomorph y).1 e ≠ 0 ∧
        ∀ e' ∈ edges₆, (Φ.toHomeomorph y).1 e' ≠ 0 → e' = e := by
  classical
  have h : ({a, b} : Finset ℕ) ∈ P.faces := mem_faces.2 (by rw [h₂]; rfl)
  have hsup : ∀ w, (x.linkModel ε).support w = (datumSphere S ψ φ).support w := fun w => by
    rw [x.support_linkModel, hx]
  have hpts : ∀ y : P.Space, (Φ.toHomeomorph y).1 ∈ (datumSphere S ψ φ).points := fun y => by
    rw [← hx, ← x.points_linkModel ε]
    exact (Φ.toHomeomorph y).2
  let q : P.Space → (datumSphere S ψ φ).Space := fun y => ⟨(Φ.toHomeomorph y).1, hpts y⟩
  have hq : Continuous q :=
    (continuous_subtype_val.comp Φ.toHomeomorph.continuous).subtype_mk _
  have hlab : ∀ y : P.Space, (∃ s, P.labelAt y = some ⟨2, s⟩) →
      ∃ s, (datumSphere S ψ φ).labelAt (q y) = some ⟨2, s⟩ := by
    rintro y ⟨s, hs⟩
    rw [← Φ.labelAt_eq, labelAt, hsup] at hs
    have h' := x.label_eq_of_linkModel ε (i := 2) (y := s) hs
    rw [hx] at h'
    exact ⟨s, h'⟩
  let D := Set.Ioc (0 : ℝ) 1
  let z : D → P.Space := fun t => edgePoint hab h t.1
  have hz : ∀ t : D, ∃ s, P.labelAt (z t) = some ⟨2, s⟩ := fun t => by
    rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · refine ⟨τ, ?_⟩
      have hs : P.support (z t).1 = {b} := by
        change P.support (edgePoint hab h t.1).1 = _
        rw [h1]
        ext w
        rw [← P.ne_zero_iff_mem_support (edgePoint hab h 1) w, edgePoint_one]
        by_cases hw : w = b <;> simp [hw]
      rw [labelAt, hs, hb]
    · exact ⟨σ, by rw [labelAt, support_edgePoint t.2.1 h1, h₂]⟩
  choose E hE6 hEne hEuniq hEface using fun t : D => exists_edge (q (z t)) (hlab _ (hz t))
  have hcont : Continuous fun t : D => (q (z t)).1 :=
    continuous_subtype_val.comp (hq.comp (continuous_edgePoint.comp continuous_subtype_val))
  have hloc : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq E).2 fun t => by
    filter_upwards [((continuous_apply (E t)).comp hcont).continuousAt.eventually_ne (hEne t)]
      with u hu
    exact (hEuniq u (E t) (hE6 t) hu).symm
  have : PreconnectedSpace D := Subtype.preconnectedSpace isPreconnected_Ioc
  let one : D := ⟨1, zero_lt_one, le_rfl⟩
  have hconst : ∀ t, E t = E one := fun t => hloc.apply_eq_of_preconnectedSpace t one
  have h0 : (Φ.toHomeomorph (edgePoint hab h 0)).1 f ≠ 0 := by
    have hs : P.support (edgePoint hab h 0).1 = {a} := by
      ext w
      rw [← P.ne_zero_iff_mem_support, edgePoint_zero]
      by_cases hw : w = a <;> simp [hw]
    rw [Iso.MapsTo.apply_eq hΦ hs, Pi.single_eq_same]
    exact one_ne_zero
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1
    (((continuous_apply f).comp (continuous_subtype_val.comp
      (Φ.toHomeomorph.continuous.comp continuous_edgePoint))).continuousAt.eventually_ne h0)
  have hnear' : ∀ t : D, (t : ℝ) < δ →
      (datumSphere S ψ φ).support (q (z t)).1 = {f, E one} ∧ IsEdgeOf f (E one) := fun t ht => by
    rw [← hconst t]
    refine hEface t f hf (hnear ?_)
    rwa [Real.dist_eq, sub_zero, abs_of_pos t.2.1]
  refine ⟨E one, ?_, ⟨min δ 1, lt_min hδ one_pos, fun y hy hya => ?_⟩, fun y hy => ?_⟩
  · exact (hnear' ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _⟩
      ((min_le_left _ _).trans_lt (half_lt_self hδ))).2
  · have hyb : y.1 b ≠ 0 := (ne_zero_iff_mem_support y b).2 (by rw [hy]; simp)
    have hsum := sum_eq_one P y (subset_vertexFinset h) hy.subset
    rw [sum_pair hab] at hsum
    have hle : y.1 b ≤ 1 := by linarith [y.2.1 a]
    rw [hsup, eq_edgePoint (hab := hab) (h := h) y hy.subset]
    exact (hnear' ⟨y.1 b, lt_of_le_of_ne (y.2.1 b) (Ne.symm hyb), hle⟩
      (show y.1 b < δ by linarith [min_le_left δ 1])).1
  · have hy1 : y = z one := by
      refine Subtype.ext ((eq_single_of_support_subset_singleton y hy.subset).trans ?_)
      exact edgePoint_one.symm
    subst hy1
    exact ⟨hE6 one, hEne one, fun e' he' h' => hEuniq one e' he' h'⟩

end DefectTQFT.DatumSphere
