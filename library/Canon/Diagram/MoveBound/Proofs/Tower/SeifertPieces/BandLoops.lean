/-
Loops of the fibre on two cut pieces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFibre

/-!
# Loops of the fibre after a cut

At a point of the frontier of a cut piece the fibre runs along a side, along an end torus beside
the band or in a torus that the band misses.  A map that agrees with the old one and with the
bands carries each of these loops to a loop of the fibre of the cut image, whichever map of the
sides was taken.

## Main results

* `LowDimensionalTopology.Tower.exists_fibre_loops_seifertCut`: loops of the fibre on both cut pieces.

This file contains auxiliary lemmas only.
-/

open Set Real
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {t t' : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
  {h : ∀ x : X, FundamentalGroup X x} {h' : ∀ x : X', FundamentalGroup X' x}
  {β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {g g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A loop of the cut piece with the class of the fibre in the level has the class of the fibre of
the cut piece. -/
theorem IsSeifertBand.class_seifertCut (hb : IsSeifertBand X h β) (hX : IsSeifertLevel t X h)
    {h₁ : ∀ x : seifertCut X β, FundamentalGroup (seifertCut X β) x}
    (hi : ∀ x, FundamentalGroup.map
      (⟨inclusion (sdiff_subset : seifertCut X β ⊆ X), continuous_inclusion _⟩ :
        C(seifertCut X β, X)) x (h₁ x) = h ⟨x.1, x.2.1⟩)
    {x : seifertCut X β} (l : Path x x) (m : Path (⟨x.1, x.2.1⟩ : X) ⟨x.1, x.2.1⟩)
    (hlm : ∀ s, (m s : EuclideanSpace ℝ (Fin 3)) = l s)
    (hm : fromPath (qmk m) = h ⟨x.1, x.2.1⟩) : fromPath (qmk l) = h₁ x := by
  refine hb.injective_map_seifertCut hX x ?_
  rw [hi, ← hm]
  exact congrArg (fun p => fromPath (qmk p)) (Path.ext (funext fun s => Subtype.ext (hlm s).symm))

/-- A matching map carries what a band leaves of the frontier into what the matching band leaves
of the image. -/
theorem mapsTo_frontier_seifertCut (hX' : IsCompact X') (hm : IsSeifertMatched X h X' h' g)
    (hb : IsSeifertBand X h β) (hb' : IsSeifertBand X' h' β')
    (hends : ∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) :
    MapsTo g (frontier X ∩ seifertCut X β) (frontier X' ∩ seifertCut X' β') := by
  rintro y ⟨hy, hyc⟩
  refine ⟨hm.bijOn.mapsTo hy, hX'.isClosed.frontier_subset (hm.bijOn.mapsTo hy), ?_⟩
  rintro ⟨p, hp, hpy⟩
  have hp₂ : p ∈ seifertBandBox 2 := ⟨trivial, hp.2.1,
    by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  have hu : p.2.1 = 0 ∨ p.2.1 = 1 :=
    (hb'.mem_frontier_iff p hp₂).1 (hpy ▸ hm.bijOn.mapsTo hy)
  exact hyc.2 ⟨p, hp,
    hm.bijOn.injOn ((hb.mem_frontier_iff p hp₂).2 hu) hy ((hends p hp₂ hu).trans hpy)⟩

/-- At a point of an end torus off the middle the turn of the torus is a loop of the fibre, and so
is its image. -/
theorem exists_loops_end_torus (hX : IsCompact X) (hX' : IsCompact X')
    (hh : IsFibreClass X h) (hh' : IsFibreClass X' h')
    (hm : IsSeifertMatched X h X' h' g) (hb : IsSeifertBand X h β) (hb' : IsSeifertBand X' h' β')
    (hends : ∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p)
    {e : ℝ} (he : e = 0 ∨ e = 1) {x : EuclideanSpace ℝ (Fin 3)} (hxc : x ∈ seifertCut X β)
    (hxe : x ∈ connectedComponentIn (frontier X) (β (1, e, 0))) {y : X} {y' : X'}
    (hy : (y : EuclideanSpace ℝ (Fin 3)) = x) (hy' : (y' : EuclideanSpace ℝ (Fin 3)) = g x) :
    ∃ (m : Path y y) (m' : Path y' y'),
      (∀ s, (m s : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ∩ seifertCut X β ∧
        (m' s : EuclideanSpace ℝ (Fin 3)) = g (m s)) ∧
      fromPath (qmk m) = h y ∧ fromPath (qmk m') = h' y' := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨τ, hτc, hτi, hrange, hτ⟩ := hb.exists_chart e he
  obtain ⟨⟨z, θ⟩, rfl⟩ := hrange.superset hxe
  have hfr : ∀ w, τ w ∈ frontier X := fun w =>
    connectedComponentIn_subset _ _ (hrange.subset (mem_range_self w))
  have hp : ((1 : Circle), e, (0 : ℝ)) ∈ seifertBandBox 2 :=
    ⟨trivial, by rcases he with rfl | rfl <;> norm_num, by norm_num, by norm_num⟩
  have hedge : ∀ w : Circle, τ (w, 1) = β (w, e, 0) := fun w => by
    rw [← hτ w 0 ⟨by norm_num, by norm_num⟩, zero_mul, Circle.exp_zero]
  let F : C(Circle × Circle, X) :=
    ⟨fun w => ⟨τ w, hX.isClosed.frontier_subset (hfr w)⟩, hτc.subtype_mk _⟩
  let F' : C(Circle × Circle, X') :=
    ⟨fun w => ⟨g (τ w), hX'.isClosed.frontier_subset (hm.bijOn.mapsTo (hfr w))⟩,
      (hm.continuousOn.comp_continuous hτc hfr).subtype_mk _⟩
  obtain ⟨l₀, hl₀, hc₀⟩ : ∃ l₀ : Path (F (1, 1)) (F (1, 1)),
      (∀ s : unitInterval, l₀ s = F (Circle.exp (2 * π * s), 1)) ∧
        fromPath (qmk l₀) = h _ := by
    obtain ⟨l, hl, hc⟩ := hb.exists_turn_band hh hp
    rw [show F (1, 1) = ⟨β (1, e, 0), hb.mapsTo hp⟩ from Subtype.ext (hedge 1)]
    exact ⟨l, fun s => Subtype.ext (by rw [hl, one_mul]; exact (hedge _).symm), hc⟩
  obtain ⟨l₀', hl₀', hc₀'⟩ : ∃ l₀ : Path (F' (1, 1)) (F' (1, 1)),
      (∀ s : unitInterval, l₀ s = F' (Circle.exp (2 * π * s), 1)) ∧
        fromPath (qmk l₀) = h' _ := by
    obtain ⟨l, hl, hc⟩ := hb'.exists_turn_band hh' hp
    have hedge' : ∀ w : Circle, g (τ (w, 1)) = β' (w, e, 0) := fun w => by
      rw [hedge]
      exact hends _ ⟨trivial, hp.2⟩ he
    rw [show F' (1, 1) = ⟨β' (1, e, 0), hb'.mapsTo hp⟩ from Subtype.ext (hedge' 1)]
    exact ⟨l, fun s => Subtype.ext (by rw [hl, one_mul]; exact (hedge' _).symm), hc⟩
  obtain rfl : y = F (z, θ) := Subtype.ext hy
  obtain rfl : y' = F' (z, θ) := Subtype.ext hy'
  obtain ⟨m, hm₀, hc⟩ := exists_turn hh.natural F l₀ hl₀ hc₀ z θ
  obtain ⟨m', hm₀', hc'⟩ := exists_turn hh'.natural F' l₀' hl₀' hc₀' z θ
  refine ⟨m, m', fun s => ⟨?_, by rw [hm₀, hm₀']; rfl⟩, hc, hc'⟩
  rw [hm₀]
  refine ⟨hfr _, hX.isClosed.frontier_subset (hfr _), ?_⟩
  rintro ⟨⟨w, u, r⟩, ⟨-, hu, hr⟩, hwr⟩
  have hr₂ : r ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain rfl : u = e := hb.eq_of_end_mem (p := (w, u, r)) ⟨trivial, hu, hr₂⟩ he
    (hwr ▸ hrange.subset (mem_range_self _))
  rw [← hτ w r hr₂] at hwr
  refine hxc.2 ⟨(z, u, r), ⟨trivial, hu, hr⟩, ?_⟩
  rw [← hτ z r hr₂, show Circle.exp (r * (π / 3)) = θ from (Prod.ext_iff.1 (hτi hwr)).2]

/-- **The fibre on both cut pieces**: at a point of the new frontier a loop of the fibre whose image
is one of the fibre. -/
theorem exists_fibre_loops_seifertCut (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h')
    (hm : IsSeifertMatched X h X' h' g) (hb : IsSeifertBand X h β) (hb' : IsSeifertBand X' h' β')
    (hends : ∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p)
    (hold : EqOn g₁ g (frontier X ∩ seifertCut X β))
    (hside : ∀ p ∈ seifertBandBox 1, (p.2.2 = -1 ∨ p.2.2 = 1) → g₁ (β p) = β' p)
    {h₁ : ∀ x : seifertCut X β, FundamentalGroup (seifertCut X β) x}
    (hi : ∀ x, FundamentalGroup.map
      (⟨inclusion (sdiff_subset : seifertCut X β ⊆ X), continuous_inclusion _⟩ :
        C(seifertCut X β, X)) x (h₁ x) = h ⟨x.1, x.2.1⟩)
    {h₁' : ∀ x : seifertCut X' β', FundamentalGroup (seifertCut X' β') x}
    (hi' : ∀ x, FundamentalGroup.map
      (⟨inclusion (sdiff_subset : seifertCut X' β' ⊆ X'), continuous_inclusion _⟩ :
        C(seifertCut X' β', X')) x (h₁' x) = h' ⟨x.1, x.2.1⟩)
    (x : seifertCut X β) (x' : seifertCut X' β') (hx : x.1 ∈ frontier (seifertCut X β))
    (hxx' : x'.1 = g₁ x) :
    ∃ (l : Path x x) (l' : Path x' x'), (∀ s, (l s).1 ∈ frontier (seifertCut X β) ∧
        (l' s).1 = g₁ (l s)) ∧
      fromPath (qmk l) = h₁ x ∧ fromPath (qmk l') = h₁' x' := by
  have hc := hX.polyhedron.isCompact
  have hc' := hX'.polyhedron.isCompact
  have hfr := hb.frontier_seifertCut hc
  have hmaps := mapsTo_frontier_seifertCut hc' hm hb hb' hends
  -- loops in the levels that stay in the frontier of the cut piece are enough
  suffices H : ∃ (m : Path (⟨x.1, x.2.1⟩ : X) ⟨x.1, x.2.1⟩)
      (m' : Path (⟨x'.1, x'.2.1⟩ : X') ⟨x'.1, x'.2.1⟩),
      (∀ s, (m s : EuclideanSpace ℝ (Fin 3)) ∈ frontier (seifertCut X β) ∧
        (m' s : EuclideanSpace ℝ (Fin 3)) ∈ seifertCut X' β' ∧
        (m' s : EuclideanSpace ℝ (Fin 3)) = g₁ (m s)) ∧
      fromPath (qmk m) = h ⟨x.1, x.2.1⟩ ∧ fromPath (qmk m') = h' ⟨x'.1, x'.2.1⟩ by
    obtain ⟨m, m', hm₀, hcls, hcls'⟩ := H
    let l : Path x x := ⟨⟨fun s => ⟨m s,
        (hb.isCompact_seifertCut hc).isClosed.frontier_subset (hm₀ s).1⟩, by fun_prop⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
    let l' : Path x' x' := ⟨⟨fun s => ⟨m' s, (hm₀ s).2.1⟩, by fun_prop⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
    exact ⟨l, l', fun s => ⟨(hm₀ s).1, (hm₀ s).2.2⟩,
      hb.class_seifertCut hX hi l m (fun _ => rfl) hcls,
      hb'.class_seifertCut hX' hi' l' m' (fun _ => rfl) hcls'⟩
  rcases hfr.subset hx with ⟨hxf, -⟩ | ⟨p, hp, hpx⟩
  · -- on the old frontier
    suffices H : ∃ (m : Path (⟨x.1, x.2.1⟩ : X) ⟨x.1, x.2.1⟩)
        (m' : Path (⟨x'.1, x'.2.1⟩ : X') ⟨x'.1, x'.2.1⟩),
        (∀ s, (m s : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ∩ seifertCut X β ∧
          (m' s : EuclideanSpace ℝ (Fin 3)) = g (m s)) ∧
        fromPath (qmk m) = h ⟨x.1, x.2.1⟩ ∧ fromPath (qmk m') = h' ⟨x'.1, x'.2.1⟩ by
      obtain ⟨m, m', hm₀, hcls⟩ := H
      exact ⟨m, m', fun s => ⟨hfr.superset (.inl (hm₀ s).1), (hm₀ s).2 ▸ (hmaps (hm₀ s).1).2,
        (hm₀ s).2.trans (hold (hm₀ s).1).symm⟩, hcls⟩
    have hx' : x'.1 = g x := hxx'.trans (hold ⟨hxf, x.2⟩)
    by_cases he : ∃ e : ℝ, (e = 0 ∨ e = 1) ∧
        x.1 ∈ connectedComponentIn (frontier X) (β (1, e, 0))
    · obtain ⟨e, he, hxe⟩ := he
      exact exists_loops_end_torus hc hc' hX.isFibreClass hX'.isFibreClass hm hb hb' hends he
        x.2 hxe rfl hx'
    · obtain ⟨m, m', hm₀, hcls, hcls'⟩ := hm.fibre ⟨x.1, x.2.1⟩ ⟨x'.1, x'.2.1⟩ hxf hx'
      refine ⟨m, m', fun s => ⟨⟨(hm₀ s).1, (m s).2, ?_⟩, (hm₀ s).2⟩, hcls, hcls'⟩
      rintro ⟨⟨w, u, r⟩, ⟨-, hu, hr⟩, hwr⟩
      have hr₂ : r ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hu' := (hb.mem_frontier_iff (w, u, r) ⟨trivial, hu, hr₂⟩).1 (hwr ▸ (hm₀ s).1)
      have hmem : (m s : EuclideanSpace ℝ (Fin 3)) ∈ connectedComponentIn (frontier X) x.1 :=
        IsPreconnected.subset_connectedComponentIn
          (isPreconnected_range (f := fun s => (m s : EuclideanSpace ℝ (Fin 3))) (by fun_prop))
          ⟨0, by simp⟩ (range_subset_iff.2 fun s => (hm₀ s).1) (mem_range_self s)
      refine he ⟨u, hu', ?_⟩
      rw [connectedComponentIn_eq (hb.end_mem_component hu' w hr₂), hwr,
        ← connectedComponentIn_eq hmem]
      exact mem_connectedComponentIn hxf
  · -- on a side
    have hp₁ : p ∈ seifertBandBox 1 := ⟨trivial, hp.2.1, by
      rcases hp.2.2 with h3 | h3 <;> rw [h3] <;> norm_num⟩
    have hp₂ := seifertBandBox_mono one_le_two hp₁
    have hpx' : x'.1 = β' p := by rw [hxx', ← hpx, hside p hp₁ hp.2.2]
    obtain ⟨m, hm₀, hcls⟩ := hb.exists_turn_band hX.isFibreClass hp₂
    obtain ⟨m', hm₀', hcls'⟩ := hb'.exists_turn_band hX'.isFibreClass hp₂
    have e : (⟨x.1, x.2.1⟩ : X) = ⟨β p, hb.mapsTo hp₂⟩ := Subtype.ext hpx.symm
    have e' : (⟨x'.1, x'.2.1⟩ : X') = ⟨β' p, hb'.mapsTo hp₂⟩ := Subtype.ext hpx'
    rw [e, e']
    refine ⟨m, m', fun s => ?_, hcls, hcls'⟩
    have hs : (p.1 * Circle.exp (2 * π * s), p.2) ∈ seifertBandBox 1 := ⟨trivial, hp₁.2⟩
    rw [hm₀, hm₀', hside _ hs hp.2.2]
    have hmid : (p.1 * Circle.exp (2 * π * s), p.2) ∈
        univ ×ˢ Icc (0 : ℝ) 1 ×ˢ ({-1, 1} : Set ℝ) := ⟨trivial, hp.2⟩
    exact ⟨hfr.superset (.inr (mem_image_of_mem β hmid)),
      (hb'.inter_seifertCut.superset (mem_image_of_mem β' hmid)).1, rfl⟩

end LowDimensionalTopology.Tower
