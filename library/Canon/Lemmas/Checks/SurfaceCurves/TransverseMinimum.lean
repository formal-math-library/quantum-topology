/-
The geometric intersection number is realised by transverse representatives.
-/
import Canon.Lemmas.Surface.CrossingOrPush
import Canon.Lemmas.Surface.FinitePosition.Transverse
import Canon.Lemmas.Surface.TouchingPoint

/-!
# Minimal position is transverse

`Surface.geometricIntersection` is a minimum over all isotopic copies of two sets, transverse or
not.  Frohman and Kania-Bartoszynska say on page 5 of their paper on skein algebras at roots of
unity that transverse copies attain it.  This file proves it for compact sets which are lines in
charts of the surface, such as systems of simple closed curves: every copy with the least number of
common points is transverse to the other set, because a point where the two sets only touch can be
pushed off.

## Main statements

* `Checks.exists_chart_of_encard_inter_eq`: two sets with as few common points as possible are
  transverse.
* `Checks.exists_isotopic_transverse_encard_eq`: transverse copies attain the geometric
  intersection number.
-/

open Set Function Topology Surface

namespace Checks

variable {X : Type*} [TopologicalSpace X] [T2Space X] {α β : Set X}

/-- Two compact sets, lines in charts, with as few common points as their geometric intersection
number allows are transverse: they are the two axes of a chart at each common point. -/
theorem exists_chart_of_encard_inter_eq (hα : IsCompact α)
    (hαf : ∀ p ∈ α, MarkedSurface.PlanarAt α p {z | z.im = 0}) (hβ : IsCompact β)
    (hβf : ∀ p ∈ β, MarkedSurface.PlanarAt β p {z | z.im = 0})
    (h : (α ∩ β).encard = geometricIntersection α β) {p : X} (hp : p ∈ α ∩ β) :
    ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (α ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (β ∩ e.source) = {z | z.re = 0} ∩ e.target := by
  have hfin : (α ∩ β).Finite := by
    rw [← encard_ne_top_iff, h]
    exact geometricIntersection_ne_top hα hαf hβ hβf
  rcases crossing_or_exists_fewer hαf hβf hfin isClosed_empty hp (notMem_empty p) with
    hc | ⟨⟨e, hpe, hp0, he, heα, heβ⟩, -⟩
  · exact hc
  -- a touching point can be pushed off
  have h0 : Metric.ball (0 : ℂ) 1 ⊆ e.target := Metric.ball_subset_closedBall.trans he
  have hW : e.source ∩ e ⁻¹' Metric.ball 0 1 ∈ 𝓝 p :=
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hpe, by simp [hp0]⟩
  have hσ : ContinuousOn (fun x => (e x).im) (e.source ∩ e ⁻¹' Metric.ball 0 1) :=
    Complex.continuous_im.comp_continuousOn (e.continuousOn.mono inter_subset_left)
  have hsign : ∀ U ∈ 𝓝 p, (∃ x ∈ U, 0 < (e x).im) ∧ ∃ x ∈ U, (e x).im < 0 := by
    intro U hU
    have hs : e.symm 0 = p := by rw [← hp0, e.left_inv hpe]
    have hc : ContinuousAt e.symm 0 := e.continuousAt_symm (hp0 ▸ e.map_source hpe)
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hc.preimage_mem_nhds (hs ▸ hU))
      (e.open_target.mem_nhds (hp0 ▸ e.map_source hpe)))
    have hδ2 : |δ| / 2 < δ := by
      rw [abs_of_pos hδ]
      exact half_lt_self hδ
    have h1 := hδU (show ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball 0 δ by simpa using hδ2)
    have h2 := hδU (show ((-(δ / 2) : ℝ) : ℂ) * Complex.I ∈ Metric.ball 0 δ by simpa using hδ2)
    refine ⟨⟨_, h1.1, ?_⟩, _, h2.1, ?_⟩
    · rw [e.right_inv h1.2]
      simpa using hδ
    · rw [e.right_inv h2.2]
      simpa using hδ
  obtain ⟨β', hiso, hsub, hpβ⟩ := exists_isotopic_inter_subset_of_touching (hαf p hp.1) hW hσ
    (fun x hx => heα x hx.1) hsign
    fun x hx => heβ x hx.1 hx.2.1 (Metric.ball_subset_closedBall hx.2.2)
  have hlt : (α ∩ β').encard < (α ∩ β).encard := (hfin.subset hsub).encard_lt_encard
    ⟨hsub, fun hcon => hpβ (hcon hp).2⟩
  exact absurd (geometricIntersection_le_encard_inter (.refl α) hiso) (h ▸ hlt).not_ge

/-- **Transverse copies attain the geometric intersection number.**  Of two compact sets that are
lines in charts, the second one can be moved by an isotopy with compact support so that the two are
transverse and have exactly `i(α, β)` common points. -/
theorem exists_isotopic_transverse_encard_eq (hα : IsCompact α)
    (hαf : ∀ p ∈ α, MarkedSurface.PlanarAt α p {z | z.im = 0}) (hβ : IsCompact β)
    (hβf : ∀ p ∈ β, MarkedSurface.PlanarAt β p {z | z.im = 0}) :
    ∃ β', IsotopicWithCompactSupport β β' ∧ (α ∩ β').encard = geometricIntersection α β ∧
      ∀ p ∈ α ∩ β', ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧ e p = 0 ∧
        e '' (α ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
        e '' (β' ∩ e.source) = {z | z.re = 0} ∩ e.target := by
  obtain ⟨β', hiso, hcard⟩ := exists_isotopic_encard_inter_eq α β
  refine ⟨β', hiso, hcard, fun p hp => exists_chart_of_encard_inter_eq hα hαf (hiso.isCompact hβ)
    ?_ (hcard.trans (geometricIntersection_congr_right α hiso)) hp⟩
  obtain ⟨h, -, -, -, rfl⟩ := hiso
  rintro _ ⟨x, hx, rfl⟩
  exact (hβf x hx).image (h 1)

end Checks
