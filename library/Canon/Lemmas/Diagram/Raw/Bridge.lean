/-
Two arcs of a drawn code joined by a segment on their right bound one face.
-/
import Canon.Lemmas.Diagram.Raw.Marking

/-!
# Arcs joined by a segment on their right

Let a raw code be drawn in the plane.  If a straight segment joins a point of the arc of a dart
`d` to a point of the arc of a dart `d'`, meets the curves at its two ends only, and leaves both
arcs to their right, then the winding sum of every flow has the same value on the right of the
two arcs: the segment lies in one face.  Hence every flow has a face potential that takes the
same value at `d` and at `d'`.

## Main results

* `Diagram.RawPD.ComplexDrawing.rightValue_eq_of_segment`: the two right values agree.
* `Diagram.RawPD.ComplexDrawing.exists_facePotential`: the face potential of a flow, with the
  right values of the winding sum.
* `Diagram.RawPD.IsMarking.exists_flow_potential_of_segment`: for a raw code marked on a plane
  diagram, every flow has a face potential with the same value at two darts whose arcs are joined
  by a segment on their right.
-/

open Set ComplexCurve

open scoped Topology

namespace Diagram

namespace RawPD

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- **Arcs joined by a segment on their right have the same right value.**  If the open segment
between a point of the arc of `d` and a point of the arc of `d'` misses the curves and leaves
both arcs to their right, then the winding sum of a flow has the same side value on the right of
the two arcs. -/
theorem rightValue_eq_of_segment (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {r : P.Dart → ℂ}
    (hr : ∀ d, ∀ θ ∈ Ioo 0 (A.len d), ∀ w : ℂ,
      cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 →
        A.HasSideValue z (A.curve (A.comp d) (A.par d + o.sgn d * θ)) w (r d))
    {d d' : P.Dart} {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) (hθ' : θ' ∈ Ioo 0 (A.len d'))
    (hseg : ∀ u ∈ Ioo (0 : ℝ) 1, A.curve (A.comp d) (A.par d + o.sgn d * θ) +
      u * (A.curve (A.comp d') (A.par d' + o.sgn d' * θ') -
        A.curve (A.comp d) (A.par d + o.sgn d * θ)) ∉ A.support)
    (hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ))
      (A.curve (A.comp d') (A.par d' + o.sgn d' * θ') -
        A.curve (A.comp d) (A.par d + o.sgn d * θ)) < 0)
    (hw' : cross (o.sgn d' * A.velocity (A.comp d') (A.par d' + o.sgn d' * θ'))
      (A.curve (A.comp d) (A.par d + o.sgn d * θ) -
        A.curve (A.comp d') (A.par d' + o.sgn d' * θ')) < 0) :
    r d = r d' := by
  set p : ℂ := A.curve (A.comp d) (A.par d + o.sgn d * θ) with hp
  set p' : ℂ := A.curve (A.comp d') (A.par d' + o.sgn d' * θ') with hp'
  have h1 := hr d θ hθ (p' - p) hw
  have h2 := hr d' θ' hθ' (p - p') hw'
  obtain ⟨ε, ⟨-, hε⟩, hε01⟩ := (h1.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨ε', ⟨-, hε'⟩, hε01'⟩ := (h2.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hS : IsPreconnected ((fun u : ℝ => p + u * (p' - p)) '' Ioo 0 1) :=
    isPreconnected_Ioo.image _ (by fun_prop : Continuous fun u : ℝ => p + u * (p' - p)).continuousOn
  have hsub : (fun u : ℝ => p + u * (p' - p)) '' Ioo 0 1 ⊆ A.supportᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    exact hseg u hu
  have h3 := A.windingSum_eq_of_isPreconnected z hz hc hS hsub ⟨ε, hε01, rfl⟩
    ⟨1 - ε', ⟨by linarith [hε01'.2], by linarith [hε01'.1]⟩, rfl⟩
  have h4 : p + ((1 - ε' : ℝ) : ℂ) * (p' - p) = p' + ε' * (p - p') := by
    push_cast
    ring
  simp only [h4] at h3
  rw [← hε, ← hε', h3]

/-- **The face potential of a flow** on a raw code drawn in the plane: a rational function `g`
on the darts, constant along the faces, whose coboundary is the flow; the winding sum of the flow
has the side value `-2πi g d` on the right of the arc of every dart `d`. -/
theorem exists_facePotential (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : P.Dart → ℚ, (∀ d, g (P.rot (P.edge d)) = g d) ∧ (∀ d, (z d : ℚ) = g d - g (P.edge d)) ∧
      ∃ r : P.Dart → ℂ, (∀ d d', r d = r d' → g d = g d') ∧
        ∀ d, ∀ θ ∈ Ioo 0 (A.len d), ∀ w : ℂ,
          cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 →
            A.HasSideValue z (A.curve (A.comp d) (A.par d + o.sgn d * θ)) w (r d) := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  obtain ⟨r, hr, hjump, hcorner⟩ := A.exists_rightPotential z hz hc
  choose n hn using A.exists_int_of_rightValue hz hc hr
  refine ⟨fun d => -(n d : ℚ), fun d => ?_, fun d => ?_, r, fun d d' hdd' => ?_, hr⟩
  · have h1 : r (P.rot (P.edge d)) = r d := by rw [hcorner, P.edge_edge]
    rw [hn, hn] at h1
    have h2 : (n (P.rot (P.edge d)) : ℂ) = n d := mul_right_cancel₀ hpi h1
    have h3 : n (P.rot (P.edge d)) = n d := by exact_mod_cast h2
    change -(n (P.rot (P.edge d)) : ℚ) = -(n d : ℚ)
    rw [h3]
  · have h1 := hjump d
    rw [hn, hn, ← sub_mul] at h1
    have h2 : ((n (P.edge d) : ℂ) - n d) = z d := mul_right_cancel₀ hpi h1
    have h3 : n (P.edge d) - n d = z d := by exact_mod_cast h2
    change (z d : ℚ) = -(n d : ℚ) - -(n (P.edge d) : ℚ)
    rw [← h3]
    push_cast
    ring
  · rw [hn d, hn d'] at hdd'
    have h2 : (n d : ℂ) = n d' := mul_right_cancel₀ hpi hdd'
    have h3 : n d = n d' := by exact_mod_cast h2
    change -(n d : ℚ) = -(n d' : ℚ)
    rw [h3]

end ComplexDrawing

variable {k : ℕ} {P : RawPD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- **Arcs joined by a segment on their right bound one face.**  Let a raw code be marked on a
plane diagram `D`, and let the curves leave the darts `d` and `d'`.  Let the curve of `d` reach
the point `D (comp d) (par d + t)` without meeting a crossing after `d`, and the curve of `d'`
the point `D (comp d') (par d' + t')` likewise.  If no point of `D` lies on the straight segment
strictly between these two points, and the segment leaves both curves to their right, then every
flow on the code has a face potential with the same value at `d` and at `d'`. -/
theorem IsMarking.exists_flow_potential_of_segment (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hd : o.out d = true) (hd' : o.out d' = true) {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (hfree : ∀ θ ∈ Ioc 0 t, D (comp d) (par d + θ) ∉ D.crossings)
    (hfree' : ∀ θ ∈ Ioc 0 t', D (comp d') (par d' + θ) ∉ D.crossings)
    (hseg : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ j s, D j s ≠ D (comp d) (par d + t) +
      u • (D (comp d') (par d' + t') - D (comp d) (par d + t)))
    (hw : planeDet (deriv (D (comp d)) (par d + t))
      (D (comp d') (par d' + t') - D (comp d) (par d + t)) < 0)
    (hw' : planeDet (deriv (D (comp d')) (par d' + t'))
      (D (comp d) (par d + t) - D (comp d') (par d' + t')) < 0)
    (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : P.Dart → ℚ, (∀ d, g (P.rot (P.edge d)) = g d) ∧
      (∀ d, (z d : ℚ) = g d - g (P.edge d)) ∧ g d = g d' := by
  obtain ⟨A, hcurve, hvel, rfl, rfl⟩ := h.exists_complexDrawing
  obtain ⟨g, hg1, hg2, r, hrg, hr⟩ := A.exists_facePotential z hz hc
  refine ⟨g, hg1, hg2, hrg d d' ?_⟩
  -- the parameter `t` is inside the arc of `d`
  have hlen : ∀ e : P.Dart, o.out e = true → ∀ τ : ℝ, 0 < τ →
      (∀ θ ∈ Ioc 0 τ, D (A.comp e) (A.par e + θ) ∉ D.crossings) → τ ∈ Ioo 0 (A.len e) := by
    intro e he τ hτ hfr
    have hl : A.len e = A.step e := if_pos he
    refine ⟨hτ, ?_⟩
    by_contra hle
    rw [hl, not_lt] at hle
    refine hfr (A.step e) ⟨A.step_pos e he, hle⟩ ?_
    rw [← D.apply_eq_of_sameParam (A.sameParam_edge e he), h.apply_dart_eq]
    exact h.2.2.2.2.1.mapsTo (mem_univ _)
  have hsg : o.sgn d = 1 := o.sgn_of_out hd
  have hsg' : o.sgn d' = 1 := o.sgn_of_out hd'
  have hL : ∀ u v : EuclideanSpace ℝ (Fin 2), ∀ a : ℝ,
      planeToComplex u + a * (planeToComplex v - planeToComplex u) =
        planeToComplex (u + a • (v - u)) := by
    intro u v a
    rw [map_add, map_smul, map_sub, Complex.real_smul]
  refine A.rightValue_eq_of_segment z hz hc hr (θ := t) (θ' := t') (hlen d hd t ht hfree)
    (hlen d' hd' t' ht' hfree') ?_ ?_ ?_
  · intro u hu
    rw [hsg, hsg', one_mul, one_mul, hcurve, hcurve, hL]
    rintro ⟨j, s, hjs⟩
    rw [hcurve] at hjs
    exact hseg u hu j s (planeToComplex_injective hjs)
  · rw [hsg, hsg', one_mul, one_mul, Complex.ofReal_one, one_mul, hcurve, hcurve, hvel,
      ← map_sub, cross_planeToComplex]
    exact hw
  · rw [hsg, hsg', one_mul, one_mul, Complex.ofReal_one, one_mul, hcurve, hcurve, hvel,
      ← map_sub, cross_planeToComplex]
    exact hw'

end RawPD

end Diagram
