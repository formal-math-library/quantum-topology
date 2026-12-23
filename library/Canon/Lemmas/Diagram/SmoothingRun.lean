/-
The next-crossing condition for the new curves of a smoothing frame.
-/
import Canon.Lemmas.Diagram.SmoothingMarking

/-!
# Runs of the new curves of a smoothing frame

Let `(comp, par)` place the darts of a code `P` on a plane diagram `D`, and let `F` be a smoothing
frame of `D` at the crossing of `D` marked by the crossing `c` of `P`.  The code of the smoothed
diagram joins a dart `d` away from `c` to the dart `P.resolveEdge c (P.orientedState o c) d`.  This
file shows that the new curves of the frame do the same: starting at the point that comes from
`d`, the new curve meets no crossing of `D` until it arrives at the point that comes from that
dart.  On the way it may pass through one corner of the frame, or through both.

## Main results

* `Diagram.PlaneDiagram.SmoothingFrame.IsAt.exists_run`: the next-crossing condition for the new
  curves.
-/

namespace Diagram

namespace PlaneDiagram

namespace SmoothingFrame

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {Q : Type} {F : D.SmoothingFrame Q} {c : P.Crossing}

/-- If the arc that leaves the junction `a` has no crossing of `D` between the parameter `t₀` and
its end, then the arc that arrives at the junction `nx a` has none at the corresponding
parameters before its cut. -/
theorem notMem_crossings_before_cut (F : D.SmoothingFrame Q) (a : Bool) {t₀ δ₀ : ℝ}
    (hend : t₀ + δ₀ = F.len a)
    (hfree : ∀ s ∈ Set.Ioo 0 δ₀, D (F.cut (!a)).1 ((F.cut (!a)).2 + (t₀ + s)) ∉ D.crossings)
    {t : ℝ} (h1 : -δ₀ < t) (h2 : t < 0) :
    D (F.cut (F.nx a)).1 ((F.cut (F.nx a)).2 + t) ∉ D.crossings := by
  have hs := F.sameParam_arc a (F.len a + t)
  rw [add_sub_cancel_left] at hs
  rw [← D.apply_eq_of_sameParam hs]
  have := hfree (δ₀ + t) ⟨by linarith, by linarith⟩
  have e : t₀ + (δ₀ + t) = F.len a + t := by linarith
  rwa [e] at this

/-- **The next-crossing condition for the new curves.**  Let `d` be a dart away from `c` at which
the curve leaves its crossing, and let the parameter point of `d` be the origin of the point of
parameter `θ` of the new curve `j`.  Then the new curve `j` runs from this point, without meeting
a crossing of `D`, to a point whose origin is the parameter point of the dart that the smoothed
code joins to `d`. -/
theorem IsAt.exists_run (hF : F.IsAt comp par c) (h : P.IsMarking o D comp par) {d : P.Dart}
    (hd : d.1 ≠ c) (ho : o.out d = true) {j : F.Index} {θ : ℝ} (hj : F.Org (comp d, par d) j θ) :
    ∃ δ > 0, F.Org (comp (P.resolveEdge c (P.orientedState o c) d),
        par (P.resolveEdge c (P.orientedState o c) d)) j (θ + δ) ∧
      ∀ s ∈ Set.Ioo 0 δ, F.newCurve j (θ + s) ∉ D.crossings := by
  cases j with
  | inl i =>
    obtain ⟨δ₀, hδ₀, hs, hfree⟩ := h.2.2.2.2.2.1 d ho
    have hj' : SameParam (comp d) i.1 (par d) θ := hj
    have hne : (P.edge d).1 ≠ c := by
      intro hc
      have h2 := hF.sameParam_dart h (P.edge d).2
      have e : P.edge d = (c, (P.edge d).2) := Prod.ext hc rfl
      rw [← e] at h2
      have h3 : i.1 = (F.cut (decide ((P.edge d).2 = 1 ∨ (P.edge d).2 = 3))).1 :=
        hj'.1.symm.trans (hs.1.symm.trans h2.1)
      cases hb : decide ((P.edge d).2 = 1 ∨ (P.edge d).2 = 3)
      · rw [hb] at h3
        exact i.2.1 h3
      · rw [hb] at h3
        exact i.2.2 h3
    rw [P.resolveEdge_of_ne c _ d hd hne]
    refine ⟨δ₀, hδ₀, hs.trans (sameParam_add_right hj' δ₀), fun s hs' => ?_⟩
    show D i.1 (θ + s) ∉ D.crossings
    rw [← D.apply_eq_of_sameParam (sameParam_add_right hj' s)]
    exact hfree s hs'
  | inr q =>
    obtain ⟨a, t₀, m, rfl, h1, h2, rfl, hX⟩ := hj
    have hε := F.eps_pos
    have hsp := F.speed_pos a
    have hl := F.two_eps_lt_len a
    have hl₁ := F.two_eps_lt_len (F.nx a)
    obtain ⟨δ₀, hδ₀, free₀, pos₀, hcase⟩ :=
      hF.run h ho (a := a) (t₀ := t₀) (by linarith) (by linarith) hX
    rcases hcase with ⟨hne, hA, hB⟩ | ⟨hend, hedge⟩
    · -- the run ends on the arc on which it started
      rw [P.resolveEdge_of_ne c _ d hd hne]
      refine ⟨F.speed a * δ₀, mul_pos hsp hδ₀,
        ⟨a, t₀ + δ₀, m, rfl, hA, hB, by rw [dev, dev]; ring, pos₀⟩, fun s hs => ?_⟩
      refine F.window_free a (t₁ := t₀) (t₂ := t₀ + δ₀) (by linarith) hB
        (fun t ht1 _ ht3 => absurd ht3 (by linarith)) (fun t ht1 ht2 _ => ?_) m hs.1
        (by have := hs.2; rwa [add_sub_cancel_left])
      have := free₀ (t - t₀) ⟨by linarith, by linarith⟩
      rwa [add_sub_cancel] at this
    · -- the run reaches the end of its arc, at the junction `nx a`
      have hS : P.smooth (fun _ => P.orientedState o c) (P.edge d) =
          endDart o c (!F.nx a) true := by rw [hedge, smooth_endDart]
      have hc1 : (P.edge d).1 = c := by rw [hedge, endDart_fst]
      obtain ⟨m₀, hm₀⟩ := F.exists_dev_nx a
      have hb := hm₀ (F.len a)
      simp only [dev, sub_self, mul_zero, add_zero] at hb
      have hsp₁ := F.speed_nx a
      have hcomp₁ := F.comp_nx a
      have hnx := F.nx_nx a
      have hin₁ : ∀ t, -δ₀ < t → t < 0 →
          D (F.cut (F.nx a)).1 ((F.cut (F.nx a)).2 + t) ∉ D.crossings :=
        fun t ht1 ht2 => F.notMem_crossings_before_cut a hend free₀ ht1 ht2
      have hθ : F.dev a t₀ + m * (2 * Real.pi) =
          F.dev (F.nx a) (-δ₀) + ((m - m₀ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [dev, dev, hb, hsp₁]
        push_cast
        linear_combination (F.speed a) * hend
      obtain ⟨δ₂, hδ₂, free₂, pos₂, hcase₂⟩ :=
        hF.run h (out_endDart o c (!F.nx a) true) (a := F.nx a) (t₀ := 0) le_rfl (by linarith)
          (by rw [add_zero]; exact hF.sameParam_endDart h (!F.nx a) true)
      simp only [zero_add] at free₂ pos₂ hcase₂
      rcases hcase₂ with ⟨hne₂, hA₂, hB₂⟩ | ⟨hend₂, hedge₂⟩
      · -- the run ends on the arc that leaves the junction `nx a`
        have hres : P.resolveEdge c (P.orientedState o c) d =
            P.edge (endDart o c (!F.nx a) true) := by
          rw [P.resolveEdge_of_edge c _ d hd hc1 (by rw [hS]; exact hne₂), hS]
        rw [hres]
        refine ⟨F.speed a * (δ₂ + δ₀), mul_pos hsp (by linarith),
          ⟨F.nx a, δ₂, m - m₀, hcomp₁, hA₂, hB₂, ?_, pos₂⟩, fun s hs => ?_⟩
        · rw [hθ, dev, dev, hsp₁]
          ring
        · rw [hθ, ← hcomp₁]
          refine F.window_free (F.nx a) (t₁ := -δ₀) (t₂ := δ₂) (by rw [hnx]; linarith) hB₂
            (fun t ht1 _ ht3 => hin₁ t ht1 (by linarith))
            (fun t _ ht2 ht3 => free₂ t ⟨by linarith, ht2⟩) (m - m₀) hs.1 ?_
          rw [hsp₁, sub_neg_eq_add]
          exact hs.2
      · -- the run reaches the end of this arc as well, back at the junction `a`
        subst hend₂
        rw [hnx] at hedge₂
        have hS₂ : P.smooth (fun _ => P.orientedState o c)
            (P.edge (endDart o c (!F.nx a) true)) = endDart o c (!a) true := by
          rw [hedge₂, smooth_endDart]
        have hc2 : (P.edge (P.smooth (fun _ => P.orientedState o c) (P.edge d))).1 = c := by
          rw [hS, hedge₂, endDart_fst]
        have hres : P.resolveEdge c (P.orientedState o c) d =
            P.edge (endDart o c (!a) true) := by
          rw [P.resolveEdge_of_edge_of_edge c _ d hd hc1 hc2, hS, hS₂]
        have hne₄ : (P.edge (endDart o c (!a) true)).1 ≠ c := by
          rw [← hres]
          exact P.resolveEdge_fst_ne c _ d hd
        rw [hres]
        obtain ⟨m₁, hm₁⟩ := F.exists_dev_nx (F.nx a)
        have hb₁ := hm₁ (F.len (F.nx a))
        simp only [dev, sub_self, mul_zero, add_zero] at hb₁
        rw [hnx, hsp₁] at hb₁
        obtain ⟨δ₄, hδ₄, free₄, pos₄, hcase₄⟩ :=
          hF.run h (out_endDart o c (!a) true) (a := a) (t₀ := 0) le_rfl (by linarith)
            (by rw [add_zero]; exact hF.sameParam_endDart h (!a) true)
        simp only [zero_add] at free₄ pos₄ hcase₄
        rcases hcase₄ with ⟨-, hA₄, hB₄⟩ | ⟨-, hedge₄⟩
        swap
        · exact absurd (by rw [hedge₄, endDart_fst]) hne₄
        have hin₂ : ∀ t, -F.len (F.nx a) < t → t < 0 →
            D (F.cut a).1 ((F.cut a).2 + t) ∉ D.crossings := by
          intro t ht1 ht2
          have := F.notMem_crossings_before_cut (F.nx a) (t₀ := 0) (zero_add _)
            (fun s hs => by rw [zero_add]; exact free₂ s hs) ht1 ht2
          rwa [hnx] at this
        have hθ₂ : F.dev a t₀ + m * (2 * Real.pi) + F.speed a * (δ₀ + F.ε) =
            F.dev a (-(F.len (F.nx a) - F.ε)) + ((m - m₀ - m₁ : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [dev, dev]
          push_cast
          linear_combination (F.speed a) * hend - hb - hb₁
        refine ⟨F.speed a * (δ₀ + F.len (F.nx a) + δ₄), mul_pos hsp (by linarith),
          ⟨a, δ₄, m - m₀ - m₁, rfl, hA₄, hB₄, ?_, pos₄⟩, fun s hs => ?_⟩
        · rw [dev, dev]
          push_cast
          linear_combination (F.speed a) * hend - hb - hb₁
        · rcases lt_or_ge s (F.speed a * (F.len (F.nx a) - F.ε + δ₀)) with hlt | hge
          · -- the point lies in the window of the junction `nx a`
            rw [hθ, ← hcomp₁]
            refine F.window_free (F.nx a) (t₁ := -δ₀) (t₂ := F.len (F.nx a) - F.ε)
              (by rw [hnx]; linarith) le_rfl (fun t ht1 _ ht3 => hin₁ t ht1 (by linarith))
              (fun t _ ht2 ht3 => free₂ t ⟨by linarith, by linarith⟩) (m - m₀) hs.1 ?_
            rw [hsp₁, sub_neg_eq_add]
            exact hlt
          · -- the point lies in the window of the junction `a`
            have e : F.dev a t₀ + m * (2 * Real.pi) + s =
                F.dev a (-(F.len (F.nx a) - F.ε)) + ((m - m₀ - m₁ : ℤ) : ℝ) * (2 * Real.pi) +
                  (s - F.speed a * (δ₀ + F.ε)) := by
              rw [← hθ₂]
              ring
            rw [e]
            have hlt : F.speed a * (δ₀ + F.ε) < F.speed a * (F.len (F.nx a) - F.ε + δ₀) :=
              mul_lt_mul_of_pos_left (by linarith) hsp
            have e2 : F.speed a * (δ₄ - -(F.len (F.nx a) - F.ε)) =
                F.speed a * (δ₀ + F.len (F.nx a) + δ₄) - F.speed a * (δ₀ + F.ε) := by ring
            refine F.window_free a (t₁ := -(F.len (F.nx a) - F.ε)) (t₂ := δ₄) le_rfl hB₄
              (fun t ht1 _ ht3 => hin₂ t (by linarith) (by linarith))
              (fun t _ ht2 ht3 => free₄ t ⟨by linarith, ht2⟩) (m - m₀ - m₁) (by linarith) ?_
            rw [e2]
            linarith [hs.2]

end SmoothingFrame

end PlaneDiagram

end Diagram
