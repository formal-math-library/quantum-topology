/-
The winding sum of a flow carried by arcs in a disc vanishes outside the disc.
-/
import Canon.Lemmas.Diagram.Raw.Marking

/-!
# Flows carried by arcs in a disc

Let a raw code be drawn in the plane, and let the arcs that carry a flow lie in a closed disc.
Seen from a point outside the disc, the disc lies in a half plane, so the logarithms along the
arcs of the flow cancel: the winding sum of the flow vanishes outside the disc.  Hence the face
potential of the flow vanishes on every arc that leaves the disc.

## Main results

* `Diagram.RawPD.ComplexDrawing.windingSum_eq_zero_of_notMem_closedBall`: the winding sum of a
  flow carried by arcs in a closed disc vanishes outside the disc.
* `Diagram.RawPD.ComplexDrawing.rightPotential_eq_zero_of_notMem_closedBall`: the right potential
  of such a flow vanishes at both darts of every arc with a point outside the disc.
* `Diagram.RawPD.IsMarking.exists_flowPotential`: a flow on a raw code marked on a plane diagram
  has an integer potential, which vanishes at the darts of the arcs that leave a disc containing
  the flow.
-/

open Set ComplexCurve Filter

open scoped Topology

namespace Diagram

/-- The identification of the plane with the complex plane carries closed discs to closed
discs. -/
theorem planeToComplex_mem_closedBall_iff {x c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} :
    planeToComplex x ∈ Metric.closedBall (planeToComplex c) R ↔ x ∈ Metric.closedBall c R := by
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖planeToComplex v‖ = ‖v‖ := by
    intro v
    have h1 : ‖planeToComplex v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, planeToComplex_re, planeToComplex_im,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, ← map_sub,
    hnorm]

namespace RawPD

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- **The winding sum vanishes outside a disc that contains the flow.**  If the arcs that carry a
flow lie in a closed disc, the winding sum of the flow vanishes at every point outside the
disc. -/
theorem windingSum_eq_zero_of_notMem_closedBall (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {c₀ : ℂ} {R : ℝ}
    (hsupp : ∀ d, o.out d = true → z d ≠ 0 → ∀ t ∈ Icc (A.par d) (A.par d + A.step d),
      A.curve (A.comp d) t ∈ Metric.closedBall c₀ R)
    {q : ℂ} (hq : q ∉ Metric.closedBall c₀ R) : A.windingSum z q = 0 := by
  classical
  rw [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hq
  -- seen from `q`, the disc lies in a half plane
  set c : ℂ := (starRingEnd ℂ) (c₀ - q) with hcdef
  have hslit : ∀ x ∈ Metric.closedBall c₀ R, c * (x - q) ∈ Complex.slitPlane := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 : c * (x - q) = c * (x - c₀) + c * (c₀ - q) := by ring
    have h2 : (c * (c₀ - q)).re = ‖c₀ - q‖ ^ 2 := by
      rw [hcdef, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h3 : -(‖c₀ - q‖ * ‖x - c₀‖) ≤ (c * (x - c₀)).re := by
      have h4 := Complex.abs_re_le_norm (c * (x - c₀))
      rw [norm_mul, hcdef, RCLike.norm_conj] at h4
      have := neg_abs_le (c * (x - c₀)).re
      linarith
    rw [h1, Complex.add_re, h2]
    have hpos : 0 < ‖c₀ - q‖ := lt_of_le_of_lt (norm_nonneg _) (lt_of_le_of_lt hx hq)
    nlinarith [norm_nonneg (x - c₀)]
  -- the logarithms of the crossing points
  set L : P.Dart → ℂ := fun d => Complex.log (c * (A.point d - q)) with hL
  have hLc : ∀ (x : P.Crossing) (i : ZMod 4), L (x, i) = L (x, 0) := fun x i => by
    simp only [hL, A.point_eq x i]
  have hstep : ∀ d, o.out d = true → z d ≠ 0 → A.arcIntegral d q = L (P.edge d) - L d := by
    intro d hd hzd
    have hpos := A.step_pos d hd
    have h1 := LogIntegral.integral_eq_log_sub_log (γ := A.curve (A.comp d))
      (γ' := A.velocity (A.comp d)) (A.hasDerivAt (A.comp d)) (A.continuous_velocity (A.comp d))
      (a := A.par d) (b := A.par d + A.step d) (q := q) (c := c) (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact hslit _ (hsupp d hd hzd t ht))
    rw [A.curve_add_step hd] at h1
    exact h1
  have hterm : ∀ d, (if o.out d = true then (z d : ℂ) * A.arcIntegral d q else 0) =
      if o.out d = true then (z d : ℂ) * (L (P.edge d) - L d) else 0 := by
    intro d
    by_cases hd : o.out d = true
    · rw [if_pos hd, if_pos hd]
      by_cases hzd : z d = 0
      · rw [hzd]
        simp
      · rw [hstep d hd hzd]
    · rw [if_neg hd, if_neg hd]
  unfold windingSum
  rw [Finset.sum_congr rfl fun d _ => hterm d]
  -- the differences of logarithms cancel
  have h1 : ∑ d, (if o.out d = true then (z d : ℂ) * L (P.edge d) else 0) =
      ∑ d, (if o.out d = true then 0 else -((z d : ℂ) * L d)) := by
    rw [← Equiv.sum_comp P.edgePerm]
    refine Finset.sum_congr rfl fun d _ => ?_
    change (if o.out (P.edge d) = true then (z (P.edge d) : ℂ) * L (P.edge (P.edge d)) else 0) = _
    rw [o.out_edge, P.edge_edge, hz]
    cases o.out d <;> simp
  have h2 : ∑ d, (if o.out d = true then (z d : ℂ) * (L (P.edge d) - L d) else 0) =
      ∑ d, (if o.out d = true then (z d : ℂ) * L (P.edge d) else 0) -
        ∑ d, (if o.out d = true then (z d : ℂ) * L d else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [h2, h1, ← Finset.sum_sub_distrib]
  have h3 : ∀ d, ((if o.out d = true then (0 : ℂ) else -((z d : ℂ) * L d)) -
      (if o.out d = true then (z d : ℂ) * L d else 0)) = -((z d : ℂ) * L d) := by
    intro d
    split_ifs <;> ring
  simp only [h3]
  rw [Finset.sum_neg_distrib, neg_eq_zero, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h4 : ∑ i : ZMod 4, (z (x, i) : ℂ) * L (x, i) =
      (∑ i : ZMod 4, (z (x, i) : ℂ)) * L (x, 0) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hLc x i]
  rw [h4, ← Int.cast_sum, hc x, Int.cast_zero, zero_mul]

/-- A side value of the winding sum of a flow carried by arcs in a closed disc vanishes at every
point of the curves outside the disc. -/
theorem HasSideValue.eq_zero_of_notMem_closedBall {z : P.Dart → ℤ}
    (hz : ∀ d, z (P.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {c₀ : ℂ} {R : ℝ}
    (hsupp : ∀ d, o.out d = true → z d ≠ 0 → ∀ t ∈ Icc (A.par d) (A.par d + A.step d),
      A.curve (A.comp d) t ∈ Metric.closedBall c₀ R)
    {p w v : ℂ} (h : A.HasSideValue z p w v) (hp : p ∉ Metric.closedBall c₀ R) : v = 0 := by
  have hcont : Continuous fun ε : ℝ => p + ε * w :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hopen : IsOpen (Metric.closedBall c₀ R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
  have h0 : p + ((0 : ℝ) : ℂ) * w ∈ (Metric.closedBall c₀ R)ᶜ := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    exact hp
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε * w ∈ (Metric.closedBall c₀ R)ᶜ :=
    (hcont.continuousAt.eventually (hopen.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, h1, h2⟩ := (h.and hev).exists
  rw [← h1.2]
  exact A.windingSum_eq_zero_of_notMem_closedBall z hz hc hsupp h2

/-- **The right potential of a flow vanishes on the arcs that leave a disc containing the
flow**: at both darts of every arc with a point outside the closed disc. -/
theorem rightPotential_eq_zero_of_notMem_closedBall {z : P.Dart → ℤ}
    (hz : ∀ d, z (P.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {r : P.Dart → ℂ}
    (hr : ∀ d, ∀ θ ∈ Ioo 0 (A.len d), ∀ w : ℂ,
      cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 →
        A.HasSideValue z (A.curve (A.comp d) (A.par d + o.sgn d * θ)) w (r d))
    {c₀ : ℂ} {R : ℝ}
    (hsupp : ∀ d, o.out d = true → z d ≠ 0 → ∀ t ∈ Icc (A.par d) (A.par d + A.step d),
      A.curve (A.comp d) t ∈ Metric.closedBall c₀ R)
    {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d))
    (hp : A.curve (A.comp d) (A.par d + o.sgn d * θ) ∉ Metric.closedBall c₀ R) :
    r d = 0 ∧ r (P.edge d) = 0 := by
  have hsg : (o.sgn d : ℂ) ≠ 0 := by
    rcases o.sgn_eq_or d with h | h <;> rw [h] <;> norm_num
  have hv₀ : (o.sgn d : ℂ) * A.velocity (A.comp d) (A.par d + o.sgn d * θ) ≠ 0 :=
    mul_ne_zero hsg (A.velocity_ne_zero _ _)
  have hn := Complex.normSq_pos.2 hv₀
  constructor
  · refine (hr d θ hθ (-((o.sgn d : ℂ) * A.velocity (A.comp d) (A.par d + o.sgn d * θ) *
      Complex.I)) ?_).eq_zero_of_notMem_closedBall A hz hc hsupp hp
    rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one]
    linarith
  · refine (A.hasSideValue_left_of_right hr d hθ (w := (o.sgn d : ℂ) *
      A.velocity (A.comp d) (A.par d + o.sgn d * θ) * Complex.I) ?_).eq_zero_of_notMem_closedBall
        A hz hc hsupp hp
    rw [cross_mul_self_left, Complex.I_im, mul_one]
    exact hn

end ComplexDrawing

variable {k : ℕ} {P : RawPD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- **A flow on the raw code of a plane diagram has a potential on the faces, which vanishes away
from the flow.**  Let `z` be a flow on the darts of a raw code placed on a plane diagram, and
suppose that the arcs that carry the flow lie in a closed disc.  Then there is an integer function
`g` on the darts which jumps by `z d` across the arc of `d`, takes the same value at the two darts
of a corner of a face, and vanishes at both darts of every arc that leaves the disc. -/
theorem IsMarking.exists_flowPotential (h : P.IsMarking o D comp par) (z : P.Dart → ℤ)
    (hz : ∀ d, z (P.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0)
    (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (hsupp : ∀ d, o.out d = true → z d ≠ 0 → ∀ u, par d ≤ u →
      (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) → D (comp d) u ∈ Metric.closedBall c R) :
    ∃ g : P.Dart → ℤ, (∀ d, g (P.edge d) - g d = z d) ∧ (∀ e, g (P.rot e) = g (P.edge e)) ∧
      ∀ d θ, 0 < θ → (∀ θ' ∈ Ioc 0 θ, D (comp d) (par d + o.sgn d * θ') ∉ D.crossings) →
        D (comp d) (par d + o.sgn d * θ) ∉ Metric.closedBall c R → g d = 0 ∧ g (P.edge d) = 0 := by
  obtain ⟨A, hcurve, hvel, rfl, rfl⟩ := h.exists_complexDrawing
  obtain ⟨r, hr, hjump, hcorner⟩ := A.exists_rightPotential z hz hc
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  choose n hn using A.exists_int_of_rightValue hz hc hr
  -- a point of the diagram with a simple parameter is not a crossing
  have hsimple : ∀ i t, A.IsSimple i t → D i t ∉ D.crossings := by
    rintro i t hs ⟨i₁, i₂, s₁, s₂, h1, h2, hne⟩
    have e1 : SameParam i₁ i s₁ t := hs i₁ s₁ (by rw [hcurve, hcurve, h1])
    have e2 : SameParam i₂ i s₂ t := hs i₂ s₂ (by rw [hcurve, hcurve, h2])
    exact hne (e1.trans e2.symm)
  have hsupp' : ∀ d, o.out d = true → z d ≠ 0 →
      ∀ t ∈ Icc (A.par d) (A.par d + A.step d),
        A.curve (A.comp d) t ∈ Metric.closedBall (planeToComplex c) R := by
    intro d hd hzd t ht
    rw [hcurve, planeToComplex_mem_closedBall_iff]
    refine hsupp d hd hzd t ht.1 fun θ hθ => ?_
    have hs := A.isSimple_of_mem hd (θ := θ - A.par d)
      ⟨by linarith [hθ.1], by linarith [hθ.2, ht.2]⟩
    rw [add_sub_cancel] at hs
    exact hsimple _ _ hs
  refine ⟨n, fun d => ?_, fun e => ?_, fun d θ hθ hfree hout => ?_⟩
  · have h1 := hjump d
    rw [hn, hn, ← sub_mul] at h1
    have h2 : ((n (P.edge d) : ℂ) - n d) = z d := mul_right_cancel₀ hpi h1
    exact_mod_cast h2
  · have h1 := hcorner e
    rw [hn, hn] at h1
    have h2 : (n (P.rot e) : ℂ) = n (P.edge e) := mul_right_cancel₀ hpi h1
    exact_mod_cast h2
  · -- the parameter lies strictly inside the arc, whose end is a crossing
    have hlen : θ < A.len d := by
      by_contra hle
      rw [not_lt] at hle
      have hcr : D (A.comp d) (A.par d + o.sgn d * A.len d) ∈ D.crossings := by
        have hs := A.sameParam_arc d (A.len d)
        rw [sub_self, mul_zero, add_zero] at hs
        rw [D.apply_eq_of_sameParam hs]
        exact h.mem_crossings (P.edge d)
      exact hfree (A.len d) ⟨A.len_pos d, hle⟩ hcr
    have hout' : A.curve (A.comp d) (A.par d + o.sgn d * θ) ∉
        Metric.closedBall (planeToComplex c) R := by
      rw [hcurve, planeToComplex_mem_closedBall_iff]
      exact hout
    obtain ⟨h1, h2⟩ := A.rightPotential_eq_zero_of_notMem_closedBall hz hc hr hsupp' ⟨hθ, hlen⟩
      hout'
    rw [hn] at h1 h2
    have h3 : (n d : ℂ) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hpi
    have h4 : (n (P.edge d) : ℂ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hpi
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

end RawPD

end Diagram
