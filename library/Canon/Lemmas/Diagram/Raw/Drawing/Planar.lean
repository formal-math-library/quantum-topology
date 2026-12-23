/-
A code that has a drawing in the plane is planar.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Jump
import Canon.Lemmas.Diagram.Raw.Drawing.Corner
import Canon.Lemmas.Diagram.Raw.PlanarityCriterion

/-!
# Codes drawn in the plane are planar

If an oriented code `(P, o)` has a drawing by closed curves in the complex plane
(`Diagram.RawPD.ComplexDrawing`), then `P` satisfies Euler's formula: `P.IsPlanar`
(`Diagram.RawPD.ComplexDrawing.isPlanar`).

For a flow `z` on the darts, the winding sum of `z` has a side value on the right of every arc.
Divided by `-2πi` it is an integer `g d` attached to the dart `d` at which the arc starts.  It
does not change around a corner, so `g` is constant around every face, and it jumps by `z d`
across the arc, so `z d = g d - g (edge d)`.  Hence every flow is the coboundary of a function on
the faces, which is the homological form of Euler's formula
(`Diagram.RawPD.isPlanar_of_flows_coboundaries`).  The Jordan curve theorem is not used.

The side values themselves, with their jumps and their constancy around corners, are
`Diagram.RawPD.ComplexDrawing.exists_rightPotential`.
-/

open Set ComplexCurve Filter

open scoped Topology

namespace Diagram

namespace RawPD

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- The length of the parameter interval of the arc of a dart, whichever end of the arc the dart
is. -/
def len (d : P.Dart) : ℝ := if o.out d = true then A.step d else A.step (P.edge d)

theorem out_edge_of_not_out {d : P.Dart} (hd : ¬ o.out d = true) : o.out (P.edge d) = true := by
  rw [o.out_edge]
  simpa using hd

theorem len_pos (d : P.Dart) : 0 < A.len d := by
  unfold len
  split_ifs with hd
  · exact A.step_pos d hd
  · exact A.step_pos _ (out_edge_of_not_out hd)

theorem len_edge (d : P.Dart) : A.len (P.edge d) = A.len d := by
  unfold len
  by_cases hd : o.out d = true
  · have he : ¬ o.out (P.edge d) = true := by
      rw [o.out_edge, hd]
      simp
    rw [if_pos hd, if_neg he, P.edge_edge]
  · rw [if_neg hd, if_pos (out_edge_of_not_out hd)]

/-- The arc of a dart, run through from the dart, is the arc of the other dart of the arc run
through backwards. -/
theorem sameParam_arc (d : P.Dart) (θ : ℝ) :
    SameParam (A.comp d) (A.comp (P.edge d)) (A.par d + o.sgn d * θ)
      (A.par (P.edge d) + o.sgn (P.edge d) * (A.len d - θ)) := by
  by_cases hd : o.out d = true
  · obtain ⟨hcomp, m, hm⟩ := A.sameParam_edge d hd
    have hlen : A.len d = A.step d := if_pos hd
    refine ⟨hcomp.symm, -m, ?_⟩
    rw [o.sgn_edge, o.sgn_of_out hd, hlen]
    push_cast
    linarith
  · have he := out_edge_of_not_out (o := o) hd
    obtain ⟨hcomp, m, hm⟩ := A.sameParam_edge (P.edge d) he
    rw [P.edge_edge] at hcomp hm
    have hlen : A.len d = A.step (P.edge d) := if_neg hd
    refine ⟨hcomp, m, ?_⟩
    rw [o.sgn_of_out he, o.sgn_of_not_out hd, hlen]
    linarith

/-- The parameter points strictly inside the arc of a dart are simple. -/
theorem isSimple_arc (d : P.Dart) {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) :
    A.IsSimple (A.comp d) (A.par d + o.sgn d * θ) := by
  by_cases hd : o.out d = true
  · have hlen : A.len d = A.step d := if_pos hd
    rw [o.sgn_of_out hd, one_mul]
    exact A.isSimple_of_mem hd (hlen ▸ hθ)
  · have he := out_edge_of_not_out (o := o) hd
    have hlen : A.len d = A.step (P.edge d) := if_neg hd
    have h1 : A.IsSimple (A.comp (P.edge d)) (A.par (P.edge d) + (A.len d - θ)) :=
      A.isSimple_of_mem he ⟨by linarith [hθ.2], by rw [← hlen]; linarith [hθ.1]⟩
    have h2 := A.sameParam_arc d θ
    rw [o.sgn_of_out he, one_mul] at h2
    exact h1.of_sameParam h2

/-- The winding sum of a flow has one side value on the right of the arc of a dart, seen in the
direction in which the dart leaves its crossing. -/
theorem exists_rightValue (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) (d : P.Dart) :
    ∃ v, ∀ θ ∈ Ioo 0 (A.len d), ∀ w : ℂ,
      cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 →
        A.HasSideValue z (A.curve (A.comp d) (A.par d + o.sgn d * θ)) w v := by
  rcases o.sgn_eq_or d with hsg | hsg
  · have hs : ∀ t ∈ Ioo (A.par d) (A.par d + A.len d), A.IsSimple (A.comp d) t := by
      intro t ht
      have := A.isSimple_arc d (θ := t - A.par d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hsg, one_mul, add_sub_cancel] at this
      exact this
    obtain ⟨v, hv⟩ := A.exists_sideValue_of_simple z hz hc hs (-1)
    refine ⟨v, fun θ hθ w hw => ?_⟩
    rw [hsg, one_mul] at hw ⊢
    rw [Complex.ofReal_one, one_mul] at hw
    exact hv _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ w (by linarith)
  · have hs : ∀ t ∈ Ioo (A.par d - A.len d) (A.par d), A.IsSimple (A.comp d) t := by
      intro t ht
      have := A.isSimple_arc d (θ := A.par d - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [hsg] at this
      have h1 : A.par d + -1 * (A.par d - t) = t := by ring
      rwa [h1] at this
    obtain ⟨v, hv⟩ := A.exists_sideValue_of_simple z hz hc hs 1
    refine ⟨v, fun θ hθ w hw => ?_⟩
    rw [hsg] at hw ⊢
    rw [cross_real_mul_left] at hw
    have h1 : A.par d + -1 * θ ∈ Ioo (A.par d - A.len d) (A.par d) :=
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    exact hv _ h1 w (by linarith)

/-- If the winding sum of a flow has the side value `r d` on the right of the arc of every dart
`d`, then on the left of the arc of `d` it has the value of the other dart of the arc: the left
of an arc is the right of the arc run through backwards. -/
theorem hasSideValue_left_of_right {z : P.Dart → ℤ} {r : P.Dart → ℂ}
    (hr : ∀ d, ∀ θ ∈ Ioo 0 (A.len d), ∀ w : ℂ,
      cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 →
        A.HasSideValue z (A.curve (A.comp d) (A.par d + o.sgn d * θ)) w (r d))
    (d : P.Dart) {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) {w : ℂ}
    (hw : 0 < cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w) :
    A.HasSideValue z (A.curve (A.comp d) (A.par d + o.sgn d * θ)) w (r (P.edge d)) := by
  have hsame := A.sameParam_arc d θ
  rw [A.curve_eq_of_sameParam hsame]
  refine hr (P.edge d) (A.len d - θ) ?_ w ?_
  · rw [A.len_edge]
    exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  · rw [← A.velocity_eq_of_sameParam hsame, o.sgn_edge, cross_real_mul_left]
    rw [cross_real_mul_left] at hw
    linarith

/-- **The right potential of a flow.**  For a flow `z` on a code drawn in the plane there is a
complex number `r d` for every dart `d` such that the winding sum of `z` has the side value `r d`
on the right of the arc of `d`, seen in the direction in which `d` leaves its crossing; it jumps
by `2πi z d` across the arc and does not change around a corner of a face. -/
theorem exists_rightPotential (z : P.Dart → ℤ) (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ r : P.Dart → ℂ,
      (∀ d, ∀ θ ∈ Ioo 0 (A.len d), ∀ w : ℂ,
        cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 →
          A.HasSideValue z (A.curve (A.comp d) (A.par d + o.sgn d * θ)) w (r d)) ∧
      (∀ d, r (P.edge d) - r d = z d * (2 * Real.pi * Complex.I)) ∧
      ∀ e, r (P.rot e) = r (P.edge e) := by
  choose r hr using A.exists_rightValue z hz hc
  -- the side value on the left of an arc is the value on the right of the reversed arc
  have hleft : ∀ d, ∀ θ ∈ Ioo 0 (A.len d), ∀ w : ℂ,
      0 < cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w →
        A.HasSideValue z (A.curve (A.comp d) (A.par d + o.sgn d * θ)) w (r (P.edge d)) :=
    fun d _ hθ _ hw => A.hasSideValue_left_of_right hr d hθ hw
  -- the jump across an arc
  have hjump_out : ∀ d, o.out d = true →
      r (P.edge d) - r d = z d * (2 * Real.pi * Complex.I) := by
    intro d hd
    have hsg : o.sgn d = 1 := o.sgn_of_out hd
    have hlen : A.len d = A.step d := if_pos hd
    have hlpos := A.len_pos d
    have hθ : A.len d / 2 ∈ Ioo 0 (A.len d) := ⟨by linarith, by linarith⟩
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = A.par d + o.sgn d * (A.len d / 2) := ⟨_, rfl⟩
    have hL := hleft d (A.len d / 2) hθ
    have hR := hr d (A.len d / 2) hθ
    rw [← ht₀] at hL hR
    simp only [hsg, Complex.ofReal_one, one_mul] at hL hR
    have hcross : 0 < cross (A.velocity (A.comp d) t₀) (A.velocity (A.comp d) t₀ * Complex.I) := by
      rw [cross_mul_self_left, Complex.I_im, mul_one]
      exact Complex.normSq_pos.2 (A.velocity_ne_zero (A.comp d) t₀)
    have ht : t₀ ∈ Ioo (A.par d) (A.par d + A.step d) := by
      rw [ht₀, hsg, one_mul, ← hlen]
      exact ⟨by linarith, by linarith⟩
    exact A.sideValue_sub_sideValue z hd ht hcross (hL _ hcross)
      (hR _ (by rw [cross_neg_right]; linarith))
  refine ⟨r, hr, fun d => ?_, fun e => ?_⟩
  · by_cases hd : o.out d = true
    · exact hjump_out d hd
    · have h1 := hjump_out (P.edge d) (out_edge_of_not_out hd)
      rw [P.edge_edge, hz] at h1
      push_cast at h1
      linear_combination -h1
  -- the value does not change around a corner
  · obtain ⟨v, η, hη, h0, h1⟩ := A.exists_sideValue_corner z hz hc e
    have hcont₀ : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        0 < cross (o.sgn e * A.velocity (A.comp e) (A.par e + o.sgn e * τ)) (A.dir (P.rot e)) := by
      have hcn : Continuous fun τ : ℝ =>
          cross (o.sgn e * A.velocity (A.comp e) (A.par e + o.sgn e * τ)) (A.dir (P.rot e)) :=
        continuous_cross.comp ((continuous_const.mul ((A.continuous_velocity _).comp
          (continuous_const.add (continuous_const.mul continuous_id)))).prodMk continuous_const)
      have hpos : 0 < cross (o.sgn e * A.velocity (A.comp e) (A.par e + o.sgn e * 0))
          (A.dir (P.rot e)) := by
        rw [mul_zero, add_zero]
        exact A.cross_dir_pos e
      exact (hcn.continuousAt.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
    have hcont₁ : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        cross (o.sgn (P.rot e) * A.velocity (A.comp (P.rot e))
          (A.par (P.rot e) + o.sgn (P.rot e) * τ)) (A.dir e) < 0 := by
      have hcn : Continuous fun τ : ℝ => cross (o.sgn (P.rot e) * A.velocity (A.comp (P.rot e))
          (A.par (P.rot e) + o.sgn (P.rot e) * τ)) (A.dir e) :=
        continuous_cross.comp ((continuous_const.mul ((A.continuous_velocity _).comp
          (continuous_const.add (continuous_const.mul continuous_id)))).prodMk continuous_const)
      have hneg : cross (o.sgn (P.rot e) * A.velocity (A.comp (P.rot e))
          (A.par (P.rot e) + o.sgn (P.rot e) * 0)) (A.dir e) < 0 := by
        rw [mul_zero, add_zero]
        have := A.cross_dir_pos e
        rw [cross_swap] at this
        unfold dir at this ⊢
        linarith
      exact (hcn.continuousAt.eventually (gt_mem_nhds hneg)).filter_mono nhdsWithin_le_nhds
    have hI : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ∈ Ioo 0 (min η (min (A.len e) (A.len (P.rot e)))) :=
      Ioo_mem_nhdsGT (lt_min hη (lt_min (A.len_pos e) (A.len_pos (P.rot e))))
    obtain ⟨τ, hτ0, hτ1, hτ⟩ := (hcont₀.and (hcont₁.and hI)).exists
    have hτη : τ < η := lt_of_lt_of_le hτ.2 (min_le_left _ _)
    have hτe : τ < A.len e :=
      lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hτe' : τ < A.len (P.rot e) :=
      lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hv₀ : v = r (P.edge e) := (h0 τ ⟨hτ.1, hτη⟩).unique (hleft e τ ⟨hτ.1, hτe⟩ _ hτ0)
    have hv₁ : v = r (P.rot e) := (h1 τ ⟨hτ.1, hτη⟩).unique (hr (P.rot e) τ ⟨hτ.1, hτe'⟩ _ hτ1)
    rw [← hv₁, hv₀]

/-- The right potential of a flow takes its values in the integer multiples of `2πi`. -/
theorem exists_int_of_rightValue {z : P.Dart → ℤ} (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {r : P.Dart → ℂ}
    (hr : ∀ d, ∀ θ ∈ Ioo 0 (A.len d), ∀ w : ℂ,
      cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 →
        A.HasSideValue z (A.curve (A.comp d) (A.par d + o.sgn d * θ)) w (r d)) (d : P.Dart) :
    ∃ n : ℤ, r d = n * (2 * Real.pi * Complex.I) := by
  have hlpos := A.len_pos d
  have hθ : A.len d / 2 ∈ Ioo 0 (A.len d) := ⟨by linarith, by linarith⟩
  have hsg : (o.sgn d : ℂ) ≠ 0 := by
    rcases o.sgn_eq_or d with h | h <;> rw [h] <;> norm_num
  have hv₀ : (o.sgn d : ℂ) * A.velocity (A.comp d) (A.par d + o.sgn d * (A.len d / 2)) ≠ 0 :=
    mul_ne_zero hsg (A.velocity_ne_zero _ _)
  have hcr : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * (A.len d / 2)))
      (-((o.sgn d : ℂ) * A.velocity (A.comp d) (A.par d + o.sgn d * (A.len d / 2)) *
        Complex.I)) < 0 := by
    rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one]
    have := Complex.normSq_pos.2 hv₀
    linarith
  exact (hr d _ hθ _ hcr).exists_int hz hc

/-- **A code that has a drawing in the plane is planar.** -/
theorem isPlanar {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k) :
    P.IsPlanar := by
  refine P.isPlanar_of_flows_coboundaries fun z hz hc => ?_
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  obtain ⟨r, hr, hjump, hcorner⟩ := A.exists_rightPotential z hz hc
  -- the side values are integer multiples of `2πi`
  choose n hn using A.exists_int_of_rightValue hz hc hr
  refine ⟨fun d => -(n d : ℚ), fun d => ?_, fun d => ?_⟩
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

end ComplexDrawing

end RawPD

end Diagram
