/-
Charts of links on one side of a plane.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Charts
import Canon.Lasagna.KhovanovTheory.Proofs.Split.SideTracks
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Knot.Beside.Support
import Canon.Lemmas.Knot.Beside.Translate

/-!
# Charts on one side of a plane

A link on one side of a plane `x₀ = c` has charts whose tracks stay on that side and whose drawn
links lie beyond any other plane `x₀ = b`: a chart lies in a slab, so after a slide of the link far
out along the first axis it can be followed there.

## Main results

* `Lasagna.GlTwo.Chart.exists_lt`, `Lasagna.GlTwo.Chart.exists_gt`: charts on one side.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Lasagna.GlTwo

namespace Chart

variable {L : SpaceLink}

/-- The drawn link of a chart lies where its track does. -/
theorem mem_of_track {P : Set R3} (d : Chart L) (h : ∀ p ∈ d.track.carrier, p.1 ∈ P) {x : R3}
    (hx : x ∈ d.record.link.carrier) : x ∈ P := by
  obtain ⟨ε, hε, htop⟩ := d.track.top'
  exact h (x, 2) (((htop 2 (by linarith)).1 x).2 hx)

/-- The points of the plane diagram of a chart are over those of its drawn link. -/
theorem exists_mem_diagram (d : Chart L) (i : Fin d.record.frame.n) (s : ℝ) :
    ∃ x ∈ d.record.link.carrier, x 0 = d.record.frame.diagram i s 0 :=
  ⟨d.record.frame.link i s, Set.mem_iUnion.2 ⟨i, s, rfl⟩,
    (Diagram.PlaneDiagram.vertProj_apply_zero _).symm.trans
      (congrArg (· 0) (d.record.frame.isProjectionOf.1 i s).symm)⟩

/-- A chart can be followed at a translated place. -/
theorem exists_translate (c : Chart L) (v : R3) :
    ∃ d : Chart L, (∀ x ∈ d.record.link.carrier, x - v ∈ c.record.link.carrier) ∧
      ∀ p ∈ d.track.carrier,
        (∃ r ∈ Icc (0 : ℝ) 1, p.1 - r • v ∈ L.2.carrier) ∨ ∃ t, (p.1 - v, t) ∈ c.track.carrier := by
  have hv : ∀ (i : Fin c.record.frame.n) (s : ℝ),
      (c.record.frame.move 0 v).link i s = c.record.link i s + v := fun i s =>
    (Knot.Link.move_apply _ _ _ _ _).trans (Knot.spaceMove_zero_eq _ _)
  obtain ⟨T, hT, hmem⟩ :=
    c.isTrack'.exists_translate (B' := (c.record.frame.move 0 v).link) v hv
  refine ⟨⟨⟨c.record.diagram, c.record.frame.move 0 v, c.record.shows'.move 0 v⟩, T, hT⟩,
    fun x hx => ?_, hmem⟩
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨i, s, (eq_sub_iff_add_eq.2 (hv i s).symm)⟩

/-- A link in a half space, given by a linear function, has a chart with its track there and its
drawn link beyond any bound. -/
theorem exists_lt_of_linear (φ : R3 →L[ℝ] ℝ) {u : R3} (hu : φ u = -1) {c : ℝ}
    (hL : ∀ x ∈ L.2.carrier, φ x < c) (b : ℝ) :
    ∃ d : Chart L, (∀ p ∈ d.track.carrier, φ p.1 < c) ∧
      ∀ x ∈ d.record.link.carrier, φ x < b := by
  obtain ⟨e⟩ := Chart.nonempty L
  obtain ⟨K, hK, hsub⟩ := e.track.exists_isCompact_levels
  obtain ⟨R, hR⟩ := (hK.image φ.continuous).bddAbove
  have hR' : ∀ x ∈ K, φ x ≤ R := fun x hx => hR ⟨x, hx, rfl⟩
  set s : ℝ := max (max (R - c + 1) (R - b + 1)) 0
  have hs0 : 0 ≤ s := le_max_right _ _
  have hsc : R - c + 1 ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hsb : R - b + 1 ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hφ : ∀ (r : ℝ) (x : R3), φ (x - r • s • u) = φ x + r * s := fun r x => by
    simp [map_sub, map_smul, hu]
  obtain ⟨d, hlink, htrack⟩ := e.exists_translate (s • u)
  refine ⟨d, fun p hp => ?_, fun x hx => ?_⟩
  · rcases htrack p hp with ⟨r, hr, h⟩ | ⟨t, h⟩
    · have h' := hL _ h
      rw [hφ] at h'
      nlinarith [hr.1, mul_nonneg hr.1 hs0]
    · have h' := hR' _ (hsub _ h)
      rw [show p.1 - s • u = p.1 - (1 : ℝ) • s • u by rw [one_smul], hφ, one_mul] at h'
      linarith
  · obtain ⟨t, h⟩ : ∃ t, (x - s • u, t) ∈ e.track.carrier := by
      obtain ⟨ε, hε, htop⟩ := e.track.top'
      exact ⟨2, ((htop 2 (by linarith)).1 _).2 (hlink x hx)⟩
    have h' := hR' _ (hsub _ h)
    rw [show x - s • u = x - (1 : ℝ) • s • u by rw [one_smul], hφ, one_mul] at h'
    linarith

/-- **A chart on the negative side**: a link with `x₀ < c` has a chart whose track stays there and
whose drawn link has `x₀ < b`. -/
theorem exists_lt {c : ℝ} (hL : ∀ x ∈ L.2.carrier, x 0 < c) (b : ℝ) :
    ∃ d : Chart L, (∀ p ∈ d.track.carrier, p.1 0 < c) ∧
      ∀ x ∈ d.record.link.carrier, x 0 < b :=
  exists_lt_of_linear (EuclideanSpace.proj 0) (u := EuclideanSpace.single 0 (-1))
    (by simp) hL b

/-- **A chart on the positive side**: a link with `c < x₀` has a chart whose track stays there and
whose drawn link has `b < x₀`. -/
theorem exists_gt {c : ℝ} (hL : ∀ x ∈ L.2.carrier, c < x 0) (b : ℝ) :
    ∃ d : Chart L, (∀ p ∈ d.track.carrier, c < p.1 0) ∧
      ∀ x ∈ d.record.link.carrier, b < x 0 := by
  obtain ⟨d, h₁, h₂⟩ := exists_lt_of_linear (L := L) (-(EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ))
    (u := EuclideanSpace.single 0 1) (by simp) (c := -c) (fun x hx => by simpa using hL x hx) (-b)
  exact ⟨d, fun p hp => by simpa using h₁ p hp, fun x hx => by simpa using h₂ x hx⟩

end Chart

end Lasagna.GlTwo

end
