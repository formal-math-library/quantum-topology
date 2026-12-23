/-
The two sides of a state surface whose reduced state graph is a tree.
-/
import Canon.Knot.StateSurface.Proofs.ChartSides
import Canon.Knot.StateSurface.Proofs.FibreBandStrips
import Canon.Knot.StateSurface.Proofs.Flat
import Canon.Knot.StateSurface.Proofs.FibreColour
import Canon.Knot.StateSurface.Proofs.FibreSeam
import Canon.Knot.StateSurface.Proofs.SurfaceConnected
import Canon.Knot.StateSurface.Proofs.Injective.CircleDiscs
import Canon.Knot.StateSurface.Proofs.Injective.Cover
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingEuler

/-!
# The two sides of a state surface with tree reduced graph

The colours of the slots given by a tree reduced graph choose a side of each band.  At the seams
it continues into a side of each disc: the points below the plane under the slots of the chosen
colour on the circle of the disc.  So the surface without the link has two open sides, and beside
the band of a crossing each of them is told by the sign of the form of the band.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_surfaceSides`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface

/-- Two slots of a planar code on one circle with one face on the left are on one side. -/
theorem side_eq_of_circleAt_eq {E : Canon.UnorientedDiagram} (hE : E.IsPlanar)
    {x y : Fin E.numCrossings × Fin 4} (hc : E.circleAt x = E.circleAt y)
    (hl : E.leftFace ∅ x = E.leftFace ∅ y) : E.side x = E.side y := by
  rcases Canon.UnorientedDiagram.circleAt_eq_iff.1 hc with h | h
  · exact h.symm
  exfalso
  obtain ⟨ψ, hψ⟩ := hE.exists_sidePotential (E.side x)
  have he : E.leftFace ∅ y = E.leftFace ∅ (E.edge x) :=
    Canon.UnorientedDiagram.leftFace_eq_of_side_eq h (by simp)
  have hj := hψ x
  rw [hl, he, Canon.UnorientedDiagram.leftFace_eq_edge, E.edge_edge, sub_self, if_pos rfl,
    if_neg (Canon.UnorientedDiagram.side_edge_ne x)] at hj
  norm_num at hj

namespace Drawing

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

section Points

variable {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne} (d : Drawing L F V)
  {c : Fin C.numCrossings}

/-- A band is in the surface. -/
theorem band_subset_surface : d.band c ⊆ F := fun _ hp =>
  d.surface_eq.symm ▸ Or.inr (mem_iUnion.2 ⟨c, hp⟩)

/-- A disc is in the surface. -/
theorem range_disc_subset_surface (j : Fin d.numDiscs) : range (d.disc j) ⊆ F := fun _ hp =>
  d.surface_eq.symm ▸ Or.inl (mem_iUnion.2 ⟨j, hp⟩)

/-- The edges of a band are on the link. -/
theorem bandPoint_mem_carrier {s u : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hu : u = 0 ∨ u = 1) :
    d.bandPoint c (s, u) ∈ L.carrier := by
  exact (bandPoint_mem_carrier_iff ⟨hs, by rcases hu with rfl | rfl <;> norm_num⟩).2 hu

/-- A point inside a band is in the domain of the band. -/
theorem bandPoint_mem_bandDomain {s u : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    d.bandPoint c (s, u) ∈ d.bandDomain c := by
  have hsq : bandBase s u ∈ openSquare := by
    obtain ⟨s0, s1⟩ := hs
    obtain ⟨u0, u1⟩ := hu
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [bandBase] <;> nlinarith
  have hco := coord_eq (openSquare_subset hsq) (d.groundPoint_bandPoint (c := c) (s, u))
  have hhi := d.hi_pos c s hs
  have hlo := d.lo_neg c (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨⟨_, hsq, (d.groundPoint_bandPoint (s, u)).symm⟩, ?_, ?_, ?_⟩ <;>
    rw [hco] <;> simp only [bandBase, bandPoint_height]
  · rw [show (1 - u) * s - -(u * s) = s by ring]
    exact abs_lt.2 hs
  · rw [show -(u * s) - (1 - u) * s = -s by ring]
    nlinarith [hu.2]
  · rw [show (1 - u) * s - -(u * s) = s by ring]
    nlinarith [hu.1]

/-- In the domain of its crossing a band is off the discs. -/
theorem notMem_disc_of_mem_bandDomain {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.bandDomain c)
    (hb : p ∈ d.band c) (j : Fin d.numDiscs) : p ∉ range (d.disc j) := by
  obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := hb
  intro hj
  obtain ⟨-, hlt, -⟩ := hp
  rw [coord_eq (bandBase_mem_square hs hu) (d.groundPoint_bandPoint (s, u))] at hlt
  simp only [bandBase] at hlt
  rw [show (1 - u) * s - -(u * s) = s by ring] at hlt
  rcases d.disc_inter_band j c s hs u hu hj with rfl | rfl <;> norm_num at hlt

/-- Below the plane a disc is off the link. -/
theorem notMem_carrier_of_mem_disc {j : Fin d.numDiscs} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ range (d.disc j)) (hz : p 2 < 0) : p ∉ L.carrier := fun hL =>
  let ⟨_, hc⟩ := d.exists_mem_band_of_mem_carrier hL hz
  d.notMem_band_of_mem_disc hp hz hc

/-- A point of the surface off the link is inside a band, below the plane in a disc, or in a seam
of a band and a disc. -/
theorem surface_cases {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) (hL : p ∉ L.carrier) :
    (∃ j, p ∈ range (d.disc j) ∧ p 2 < 0) ∨ (∃ c, p ∈ d.band c ∧ p ∈ d.bandDomain c) ∨
      ∃ c σ, ∃ u ∈ Ioo (0 : ℝ) 1, p = d.bandPoint c (endCoord σ, u) := by
  have hcases : ∀ (c : Fin C.numCrossings) (s u : ℝ), s ∈ Icc (-1 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      d.bandPoint c (s, u) ∉ L.carrier → u ∈ Ioo (0 : ℝ) 1 := fun c s u hs hu h =>
    ⟨hu.1.lt_of_ne fun e => h (d.bandPoint_mem_carrier hs (.inl e.symm)),
      hu.2.lt_of_ne fun e => h (d.bandPoint_mem_carrier hs (.inr e))⟩
  rcases d.surface_eq.subset hp with hp' | hp'
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hp'
    rcases (d.disc_height j z).1.lt_or_eq with h | h
    · exact Or.inl ⟨j, mem_range_self z, h⟩
    obtain ⟨q, hq, he⟩ := d.rims.subset
      (mem_iUnion.2 ⟨j, z, (d.disc_height j z).2.1 h, rfl⟩)
    rcases hq with ⟨⟨l, hl, rfl⟩, hout⟩ | hq
    · refine absurd ?_ hL
      rw [← he]
      show planeHeightHomeomorph (groundPoint l, (0 : ℝ)) ∈ L.carrier
      have h0 := d.height_eq_zero l hl fun c hc => hout (mem_iUnion.2 ⟨c, hc⟩)
      rw [← h0, show planeHeightHomeomorph (groundPoint l, l 2) = l from
        planeHeightHomeomorph.apply_symm_apply l]
      exact hl
    · obtain ⟨c, _, ⟨s, u, hs, hu, rfl⟩, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨σ, rfl⟩ : ∃ σ, endCoord σ = s :=
        hs.elim (fun h => ⟨true, h.symm⟩) fun h => ⟨false, h.symm⟩
      have hpt : d.disc j z = d.bandPoint c (endCoord σ, u) :=
        he.symm.trans (d.bandPoint_end c σ u).symm
      exact Or.inr (Or.inr ⟨c, σ, u, hcases c _ u (endCoord_mem σ).1 hu (hpt ▸ hL), hpt⟩)
  · obtain ⟨c, ⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := mem_iUnion.1 hp'
    have hu' := hcases c s u hs hu hL
    by_cases hs' : s ∈ Ioo (-1 : ℝ) 1
    · exact Or.inr (Or.inl ⟨c, ⟨(s, u), ⟨hs, hu⟩, rfl⟩, d.bandPoint_mem_bandDomain hs' hu'⟩)
    obtain ⟨σ, rfl⟩ : ∃ σ, endCoord σ = s := by
      rcases hs.1.lt_or_eq with h | h
      · exact ⟨true, le_antisymm (not_lt.1 fun h' => hs' ⟨h, h'⟩) hs.2⟩
      · exact ⟨false, h⟩
    exact Or.inr (Or.inr ⟨c, σ, u, hu', rfl⟩)

/-- The part of a disc below the plane is connected. -/
theorem isPreconnected_disc_below (j : Fin d.numDiscs) :
    IsPreconnected (range (d.disc j) ∩ {p | p 2 < 0}) := by
  have hpre : range (d.disc j) ∩ {p | p 2 < 0} =
      d.disc j '' {z | ‖(z : ℂ)‖ < 1} := by
    ext p
    constructor
    · rintro ⟨⟨z, rfl⟩, h⟩
      exact ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun e =>
        h.ne ((d.disc_height j z).2.2 e), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_range_self z, lt_of_le_of_ne (d.disc_height j z).1 fun e =>
        hz.ne ((d.disc_height j z).2.1 e)⟩
  rw [hpre]
  refine IsPreconnected.image ?_ _ (d.isEmbedding_disc j).continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have him : Subtype.val '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} =
      Metric.ball (0 : ℂ) 1 := by
    ext z
    refine ⟨?_, fun hz => ⟨⟨z, Metric.ball_subset_closedBall hz⟩, by simpa using hz, rfl⟩⟩
    rintro ⟨z, hz, rfl⟩
    simpa using hz
  rw [him]
  exact (convex_ball _ _).isPreconnected

/-- Every point of a disc is a limit of its points below the plane. -/
theorem range_disc_subset_closure (j : Fin d.numDiscs) :
    range (d.disc j) ⊆ closure (range (d.disc j) ∩ {p | p 2 < 0}) := by
  rintro _ ⟨z, rfl⟩
  have hc : Continuous fun t : ℝ => ((projIcc 0 1 zero_le_one t : ℝ) • (z : ℂ)) := by fun_prop
  have hmem : ∀ t : ℝ, (projIcc 0 1 zero_le_one t : ℝ) • (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro t
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one t).2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_one₀ h1 (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => d.disc j ⟨_, hmem t⟩
  have hg : Continuous g := (d.isEmbedding_disc j).continuous.comp (hc.subtype_mk _)
  have hg1 : g 1 = d.disc j z := congrArg (d.disc j) (Subtype.ext (by simp))
  rw [← hg1]
  refine map_mem_closure hg (s := Ioo (0 : ℝ) 1) ?_ fun t ht => ⟨mem_range_self _, ?_⟩
  · rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  · refine lt_of_le_of_ne (d.disc_height j _).1 fun e => ?_
    have h : ‖(projIcc 0 1 zero_le_one t : ℝ) • (z : ℂ)‖ = 1 := (d.disc_height j _).2.1 e
    rw [show (projIcc 0 1 zero_le_one t : ℝ) = t by
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)], norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1] at h
    nlinarith [norm_nonneg (z : ℂ), mem_closedBall_zero_iff.1 z.2, ht.2, ht.1]

/-- A set below the plane off the surface, without gaps, is under a slot wholly or not at all. -/
theorem isUnder_of_isPreconnected {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsPreconnected T)
    (hsub : T ⊆ {q | q 2 < 0} \ F) {x : Fin C.numCrossings × Fin 4}
    {q q' : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ T) (hq' : q' ∈ T) (h : d.IsUnder x q) :
    d.IsUnder x q' :=
  ⟨hsub hq', connectedComponentIn_eq (hT.subset_connectedComponentIn hq hsub hq') ▸ h.2⟩

/-- In a small chart at a point inside a band one half is the negative side of the band. -/
theorem exists_chartHalf_iff_bandForm_neg {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ d.bandDomain c) (hb : p ∈ d.band c)
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)} (hpe : p ∈ e.source)
    (hzero : ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) (hconv : Convex ℝ e.target)
    (hsub : e.source ⊆ d.bandDomain c) (hband : ∀ q ∈ e.source, q ∈ F → q ∈ d.band c) :
    ∃ b, ∀ q ∈ e.source, q ∉ F → (q ∈ chartHalf e (halfSign b) ↔ d.bandForm c q < 0) := by
  have hform : ∀ q ∈ e.source, q ∈ F ↔ d.bandForm c q = 0 := fun q hq =>
    ⟨fun h => (mem_band_iff_bandForm_eq_zero (hsub hq)).1 (hband q hq h),
      fun h => d.band_subset_surface ((mem_band_iff_bandForm_eq_zero (hsub hq)).2 h)⟩
  have hne : ∀ κ, ∀ q ∈ chartHalf e (halfSign κ), d.bandForm c q ≠ 0 := fun κ q hq h0 =>
    snd_ne_zero_of_mem_chartHalf hq ((hzero q hq.1).1 ((hform q hq.1).2 h0))
  have hsign : ∀ κ, (∀ q ∈ chartHalf e (halfSign κ), d.bandForm c q < 0) ∨
      ∀ q ∈ chartHalf e (halfSign κ), 0 < d.bandForm c q := by
    intro κ
    have hcont : ContinuousOn (d.bandForm c) (chartHalf e (halfSign κ)) := fun q hq =>
      (continuousAt_bandForm (hsub hq.1).1).continuousWithinAt
    by_contra hn
    push Not at hn
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hn
    obtain ⟨q, hq, hq0⟩ :=
      (isPreconnected_chartHalf hconv (halfSign κ)).intermediate_value hb ha hcont ⟨hb', ha'⟩
    exact hne κ q hq hq0
  -- the form takes both signs near the point
  obtain ⟨hab, hlt, h1, h2⟩ := id hp
  set x := (d.coord c p).1 with hx
  set y := (d.coord c p).2 with hy
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    planeHeightHomeomorph (d.box c (x + t, y + t), p 2)
  have hg : Continuous g := by
    have := d.continuous_box c
    fun_prop
  have hg0 : g 0 = p := by
    simp only [g, add_zero, hx, hy]
    exact (eq_lift_coord hab).symm
  have hxy : Continuous fun t : ℝ => (x + t, y + t) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ e.source ∧ (x + t, y + t) ∈ openSquare :=
    (hg.continuousAt.eventually (hg0.symm ▸ e.open_source.eventually_mem hpe)).and
      (hxy.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).eventually_mem (by
        simpa [hx, hy] using (coord_spec hab).1)))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h0 := (mem_band_iff_bandForm_eq_zero hp).1 hb
  have hval : ∀ t, dist t 0 < η → d.bandForm c (g t) =
      -t * (d.hi c (x - y) - d.lo c (y - x)) := fun t ht => by
    have hco := coord_eq (openSquare_subset (hball ht).2)
      (groundPoint_planeHeightHomeomorph (d.box c (x + t, y + t), p 2)).1
    rw [bandForm, ← hx, ← hy] at h0
    simp only [bandForm, g, hco, (groundPoint_planeHeightHomeomorph _).2,
      add_sub_add_right_eq_sub]
    linear_combination h0
  have hpos : 0 < d.hi c (x - y) - d.lo c (y - x) := by linarith
  have hboth : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∃ κ, ∃ q ∈ chartHalf e (halfSign κ), 0 < σ * d.bandForm c q := by
    intro σ hσ
    have hd : dist (-σ * (η / 2)) 0 < η := by
      rcases hσ with rfl | rfl <;> simp [abs_of_pos hη] <;> linarith
    have hv : 0 < σ * d.bandForm c (g (-σ * (η / 2))) := by
      rw [hval _ hd]
      rcases hσ with rfl | rfl <;> nlinarith
    obtain ⟨κ, hκ⟩ := exists_mem_chartHalf (hball hd).1 fun h => by
      rw [(hform _ (hball hd).1).1 ((hzero _ (hball hd).1).2 h), mul_zero] at hv
      exact lt_irrefl _ hv
    exact ⟨κ, _, hκ, hv⟩
  obtain ⟨κp, qp, hqp, hp'⟩ := hboth 1 (.inl rfl)
  obtain ⟨κn, qn, hqn, hn'⟩ := hboth (-1) (.inr rfl)
  have hnn : ∀ q ∈ chartHalf e (halfSign κn), d.bandForm c q < 0 :=
    (hsign κn).resolve_right fun h => by linarith [h qn hqn]
  have hpp : ∀ q ∈ chartHalf e (halfSign κp), 0 < d.bandForm c q :=
    (hsign κp).resolve_left fun h => by linarith [h qp hqp]
  refine ⟨κn, fun q hq hqF => ⟨hnn q, fun hneg => ?_⟩⟩
  obtain ⟨κ, hκ⟩ := exists_mem_chartHalf hq fun h => hqF ((hzero q hq).2 h)
  rcases eq_or_ne κ κn with rfl | hκn
  · exact hκ
  · refine absurd (hpp q ?_) hneg.not_gt
    have : κp ≠ κn := fun h => by
      subst h
      linarith [hnn qp hqp]
    convert hκ using 3
    revert hκn this
    cases κ <;> cases κp <;> cases κn <;> simp

variable (k : Fin C.numCrossings × Fin 4 → Bool) (e : Fin C.numCrossings → Bool → Fin d.numDiscs)

/-- A point under a slot of the given colour on the circle of a disc. -/
def IsUnderColour (j : Fin d.numDiscs) (κ : Bool) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ z, (∀ c σ, e c σ = j → C.toUnorientedDiagram.circleAt z =
      C.toUnorientedDiagram.circleAt (c, if σ then 1 else 3)) ∧ k z = κ ∧ d.IsUnder z q

variable {d k e}

/-- At a point below the plane in a disc, one half of a small chart is under the slots of one
colour on its circle and the other half under those of the other colour, when this is so at one
such point of the disc. -/
theorem exists_chartHalf_subset_isUnderColour {j : Fin d.numDiscs}
    {g g' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)} {b : Bool}
    (hdisj : ∀ q, d.IsUnderColour k e j true q → ¬ d.IsUnderColour k e j false q)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ g.source) (hy' : y ∈ g'.source) (hyF : y ∈ F)
    (hzero : ∀ q ∈ g.source, q ∈ F ↔ (g q).2 = 0) (hconv : Convex ℝ g.target)
    (hsub : g.source ⊆ {q | q 2 < 0}) (hzero' : ∀ q ∈ g'.source, q ∈ F ↔ (g' q).2 = 0)
    (hgerm : ∀ κ, ∀ᶠ q in 𝓝 y, q ∈ chartHalf g' (halfSign (if κ then b else !b)) →
      d.IsUnderColour k e j κ q) :
    ∃ b', ∀ κ, chartHalf g (halfSign (if κ then b' else !b')) ⊆
      {q | d.IsUnderColour k e j κ q} := by
  have hoff : ∀ β, chartHalf g (halfSign β) ⊆ {q | q 2 < 0} \ F := fun β q hq =>
    ⟨hsub hq.1, fun h => snd_ne_zero_of_mem_chartHalf hq ((hzero q hq.1).1 h)⟩
  have hall : ∀ β, ∃ κ, chartHalf g (halfSign β) ⊆ {q | d.IsUnderColour k e j κ q} := by
    intro β
    obtain ⟨q, hq, hqs, hqt, hqf⟩ := mem_closure_iff_nhds.1
      (mem_closure_chartHalf (halfSign_ne_zero β) hy ((hzero y hy).1 hyF)) _
      ((g'.open_source.eventually_mem hy').and ((hgerm true).and (hgerm false)))
      |>.imp fun q hq => (⟨hq.2, hq.1⟩ : q ∈ chartHalf g (halfSign β) ∧ _)
    obtain ⟨β', hβ'⟩ := exists_mem_chartHalf hqs fun h => (hoff β hq).2 ((hzero' q hqs).2 h)
    have hcol : ∃ κ, d.IsUnderColour k e j κ q := by
      rcases eq_or_ne β' b with rfl | hne
      exacts [⟨true, hqt (by simpa using hβ')⟩,
        ⟨false, hqf (by simpa [Bool.eq_not_iff.2 hne] using hβ')⟩]
    obtain ⟨κ, z, hz1, hz2, hz3⟩ := hcol
    exact ⟨κ, fun q' hq' => ⟨z, hz1, hz2,
      d.isUnder_of_isPreconnected (isPreconnected_chartHalf hconv _) (hoff β) hq hq' hz3⟩⟩
  choose f hf using hall
  have hsurj : ∀ κ, ∃ β, f β = κ := by
    intro κ
    obtain ⟨q, hq, hqs, hqc⟩ := mem_closure_iff_nhds.1
      (mem_closure_chartHalf (halfSign_ne_zero (if κ then b else !b)) hy' ((hzero' y hy').1 hyF))
      _ ((g.open_source.eventually_mem hy).and (hgerm κ)) |>.imp fun q hq =>
        (⟨hq.2, hq.1⟩ : q ∈ chartHalf g' (halfSign (if κ then b else !b)) ∧ _)
    obtain ⟨β, hβ⟩ := exists_mem_chartHalf hqs fun h =>
      snd_ne_zero_of_mem_chartHalf hq ((hzero' q hq.1).1 ((hzero q hqs).2 h))
    refine ⟨β, ?_⟩
    have h1 : d.IsUnderColour k e j (f β) q := hf β hβ
    have h2 := hqc hq
    revert h1 h2
    cases f β <;> cases κ <;> intro h1 h2
    · rfl
    · exact absurd h1 (hdisj q h2)
    · exact absurd h2 (hdisj q h1)
    · rfl
  obtain ⟨b', hb'⟩ := hsurj true
  obtain ⟨b'', hb''⟩ := hsurj false
  refine ⟨b', fun κ => ?_⟩
  have hne : b'' = !b' := Bool.eq_not_iff.2 fun h => by rw [h, hb'] at hb''; simp at hb''
  cases κ
  · simpa [← hne, hb''] using hf b''
  · simpa [hb'] using hf b'

end Points

variable {V : (P.toLinkDiagram o).Visits L.toPeriodOne}

/-- **The two sides of a state surface with tree reduced graph.** -/
theorem exists_surfaceSides (hP : P.Presents o D) (hc : P.IsConnected) (hn : P.numCrossings ≠ 0)
    (hA : P.IsAAdequate)
    (hT : (StateGraph.circleGraph P fun _ : Fin P.numCrossings => false).IsTree)
    (hF : D.IsAllAStateSurface L F) (d : Drawing L F V) :
    ∃ (k : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → Bool)
      (U : Bool → Set (EuclideanSpace ℝ (Fin 3))),
      (∀ x, k ((P.toLinkDiagram o).edge x) = !k x) ∧
      (∀ x, k ((P.toLinkDiagram o).arcPartner true x) = k x) ∧
      (∀ x, k ((P.toLinkDiagram o).nextSlot x) = k x) ∧
      (∀ κ, IsOpen (U κ)) ∧ Disjoint (U true) (U false) ∧
      (∀ x ∈ F \ L.carrier, ∃ N ∈ 𝓝 x, N \ F ⊆ U true ∪ U false) ∧
      (∀ x ∈ F \ L.carrier, ∀ κ, x ∈ closure (U κ)) ∧
      ∀ c, ∀ p ∈ d.bandDomain c, p ∈ d.band c →
        ∀ᶠ q in 𝓝 p, q ∉ F → (q ∈ U (k (c, 1)) ↔ d.bandForm c q < 0) := by
  obtain ⟨k, hk⟩ := exists_slotColour_of_isTree o hA hT
  have hfree := exists_comp_eq_of_isConnected hc hn V
  have hplanar := P.toLinkDiagram_isPlanar o
  obtain ⟨e, he⟩ := d.exists_isEndDisc
  have := Subtype.preconnectedSpace
    (isPathConnected_diff_carrier hP hc hF).1.isConnected.isPreconnected
  have hend := exists_endDisc_eq he ⟨0, Nat.pos_of_ne_zero hn⟩
  let E := (P.toLinkDiagram o).toUnorientedDiagram
  have hk2 : ∀ c, k (c, 2) = k (c, 1) := fun c =>
    (congrArg k (Canon.UnorientedDiagram.arcPartner_true_apply (D := E) c 1)).symm.trans
      (hk (c, 1)).2.1
  have hkarc : ∀ x, k (E.arcPartner false x) = !k x := fun x => by
    rw [← Canon.UnorientedDiagram.nextSlot_edge, (hk _).2.2, (hk x).1]
  have hk0 : ∀ c, k (c, 0) = !k (c, 1) := fun c =>
    (congrArg k (Canon.UnorientedDiagram.arcPartner_false_apply (D := E) c 1)).symm.trans
      (hkarc (c, 1))
  have hk3 : ∀ c, k (c, 3) = !k (c, 1) := fun c =>
    ((congrArg k (Canon.UnorientedDiagram.arcPartner_false_apply (D := E) c 2)).symm.trans
      (hkarc (c, 2))).trans (congrArg (!·) (hk2 c))
  have hdisj : ∀ j q, d.IsUnderColour k e j true q → ¬ d.IsUnderColour k e j false q := by
    rintro j q ⟨z, hz, hz', hzq⟩ ⟨w, hw, hw', hwq⟩
    obtain ⟨c, σ, hcσ⟩ := hend j
    have h := side_eq_of_circleAt_eq hplanar ((hz c σ hcσ).trans (hw c σ hcσ).symm)
      (leftFace_empty_eq_of_isUnder (hc.toLinkDiagram o) d hzq hwq)
    have := Canon.UnorientedDiagram.apply_eq_of_side_eq (F := k) h fun z _ => (hk z).2.2
    rw [hz', hw'] at this
    exact Bool.false_ne_true this.symm
  -- at an end of a band the two slots by the colours of their sides
  have hcol : ∀ c σ (β : Bool) q, d.IsUnder (c,
      if β then (if σ then 1 else 2) else (if σ then 0 else 3)) q →
      d.IsUnderColour k e (e c σ) (if β then k (c, 1) else !k (c, 1)) q := by
    intro c σ β q hq
    refine ⟨_, fun c' σ' h => Eq.trans ?_
      (d.circleAt_eq_of_isEndDisc he hfree (c := c) (σ := σ) h.symm), ?_, hq⟩
    · have harc : ∀ a, E.circleAt (c, ![1, 0, 3, 2] a) = E.circleAt (c, a) := fun a =>
        (congrArg E.circleAt (Canon.UnorientedDiagram.arcPartner_false_apply (D := E) c a)).symm
          |>.trans (Canon.UnorientedDiagram.circleAt_arcPartner _)
      cases β <;> cases σ
      exacts [rfl, harc 1, harc 3, rfl]
    · cases β <;> cases σ
      exacts [hk3 c, hk0 c, hk2 c, rfl]
  -- the germs: a side of each band and of each disc
  let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Prop := fun y q =>
    (∀ c, y ∈ d.band c → y ∈ d.bandDomain c → (k (c, 1) = true ↔ d.bandForm c q < 0)) ∧
      ∀ j, y ∈ range (d.disc j) → y 2 < 0 → d.IsUnderColour k e j true q
  have hΦband : ∀ c y q, y ∈ d.band c → y ∈ d.bandDomain c →
      (Φ y q ↔ (k (c, 1) = true ↔ d.bandForm c q < 0)) := fun c y q hb hd => by
    refine ⟨fun h => h.1 c hb hd, fun h => ⟨fun c' hb' hd' => ?_, fun j hj _ => ?_⟩⟩
    · rwa [eq_of_mem_aboveBox hd'.1 hd.1]
    · exact absurd hj (d.notMem_disc_of_mem_bandDomain hd hb j)
  have hΦdisc : ∀ j y q, y ∈ range (d.disc j) → y 2 < 0 →
      (Φ y q ↔ d.IsUnderColour k e j true q) := fun j y q hj hz => by
    refine ⟨fun h => h.2 j hj hz, fun h => ⟨fun c hb _ => ?_, fun i hi _ => ?_⟩⟩
    · exact absurd hb (d.notMem_band_of_mem_disc hj hz)
    · obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (d.disjoint_disc hne) hi hj
      exact h
  let S₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    (⋃ c, d.band c ∩ d.bandDomain c) ∪ ⋃ j, range (d.disc j) ∩ {p | p 2 < 0}
  have hS₀ : S₀ ⊆ F \ L.carrier := by
    rintro p (hp | hp)
    · obtain ⟨c, hb, hd⟩ := mem_iUnion.1 hp
      exact ⟨d.band_subset_surface hb, d.notMem_carrier_of_mem_bandDomain hd⟩
    · obtain ⟨j, hj, hz⟩ := mem_iUnion.1 hp
      exact ⟨d.range_disc_subset_surface j hj, d.notMem_carrier_of_mem_disc hj hz⟩
  have hdense : F \ L.carrier ⊆ closure S₀ := by
    rintro p ⟨hp, hL⟩
    rcases d.surface_cases hp hL with ⟨j, hj⟩ | ⟨c, hb⟩ | ⟨c, σ, u, hu, rfl⟩
    · exact subset_closure (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
    · exact subset_closure (Or.inl (mem_iUnion.2 ⟨c, hb⟩))
    · refine closure_mono (fun q hq => Or.inr (mem_iUnion.2 ⟨e c σ, hq⟩))
        (d.range_disc_subset_closure (e c σ) (he c σ u (Ioo_subset_Icc_self hu)))
  -- a small chart at a point below the plane in a disc
  have hdiscChart : ∀ j, ∀ y ∈ range (d.disc j) ∩ {p | p 2 < 0},
      ∃ g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ), y ∈ g.source ∧
        Convex ℝ g.target ∧ (∀ q ∈ g.source, q ∈ F ↔ (g q).2 = 0) ∧
        g.source ⊆ {q | q 2 < 0} ∧ ∀ q ∈ g.source, q ∈ F → q ∈ range (d.disc j) := by
    rintro j y ⟨hy, hz⟩
    obtain ⟨g₀, hyg, hg₀⟩ := exists_flatChart_allAStateSurface hF
      (d.range_disc_subset_surface j hy) (d.notMem_carrier_of_mem_disc hy hz)
    set B := (⋃ c, d.band c) ∪ ⋃ i ∈ {i | i ≠ j}, range (d.disc i)
    have hO : {q : EuclideanSpace ℝ (Fin 3) | q 2 < 0} \ B ∈ 𝓝 y := by
      refine ((isOpen_lt (by fun_prop) continuous_const).sdiff
        ((isClosed_iUnion_of_finite fun c => d.isClosed_band).union
          ((toFinite _).isClosed_biUnion fun i _ =>
            (isCompact_range (d.isEmbedding_disc i).continuous).isClosed))).mem_nhds ⟨hz, ?_⟩
      rintro (h | h)
      · obtain ⟨c, hcy⟩ := mem_iUnion.1 h
        exact d.notMem_band_of_mem_disc hy hz hcy
      · obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (d.disjoint_disc hi) hiy hy
    obtain ⟨g, hyg', hsub, hconv, hval⟩ := exists_chart_convex hyg hO
    refine ⟨g, hyg', hconv, fun q hq => by rw [hval q hq]; exact hg₀ q (hsub hq).2,
      fun q hq => (hsub hq).1.1, fun q hq hqF => ?_⟩
    rcases d.surface_eq.subset hqF with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      by_cases hij : i = j
      exacts [hij ▸ hi, absurd (show q ∈ B from Or.inr (mem_iUnion₂.2 ⟨i, hij, hi⟩)) (hsub hq).1.2]
    · exact absurd (Or.inl h) (hsub hq).1.2
  -- the colours at a point below the plane in a disc, carried over the disc from a seam
  let Good : Fin d.numDiscs → EuclideanSpace ℝ (Fin 3) → Prop := fun j y =>
    ∃ (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)) (b : Bool), y ∈ g.source ∧
      (∀ q ∈ g.source, q ∈ F ↔ (g q).2 = 0) ∧ ∀ κ, ∀ᶠ q in 𝓝 y,
        q ∈ chartHalf g (halfSign (if κ then b else !b)) → d.IsUnderColour k e j κ q
  have hgood : ∀ j, ∀ y ∈ range (d.disc j) ∩ {p | p 2 < 0}, Good j y := by
    intro j
    obtain ⟨c, σ, hcσ⟩ := hend j
    subst hcσ
    obtain ⟨g, hr, -, -, hzero, -, -, hdisc, -⟩ :=
      exists_seamChart hF d c σ (u := 1 / 2) (by norm_num)
    obtain ⟨y₀, hy₀g, hy₀⟩ := mem_closure_iff.1
      (d.range_disc_subset_closure (e c σ) (he c σ (1 / 2) (by norm_num))) g.source g.open_source hr
    have hy₀F : y₀ ∈ F := d.range_disc_subset_surface _ hy₀.1
    have hgood₀ : Good (e c σ) y₀ := by
      refine ⟨g, k (c, 1), hy₀g, hzero, fun κ => ?_⟩
      filter_upwards [hdisc y₀ hy₀g hy₀F hy₀.2 (d.notMem_band_of_mem_disc hy₀.1 hy₀.2)]
        with q hq hqH
      obtain ⟨hpos, hneg⟩ := hq fun h => snd_ne_zero_of_mem_chartHalf hqH ((hzero q hqH.1).1 h)
      have h2 := hqH.2
      cases hkc : k (c, 1) <;> cases κ <;> simp [hkc, halfSign] at h2
      · simpa [hkc] using hcol c σ true q (hpos h2)
      · simpa [hkc] using hcol c σ false q (hneg h2)
      · simpa [hkc] using hcol c σ false q (hneg h2)
      · simpa [hkc] using hcol c σ true q (hpos h2)
    intro y hy
    refine (d.isPreconnected_disc_below (e c σ)).induction₂'
      (fun a a' => Good (e c σ) a → Good (e c σ) a') (fun a ha => ?_)
      (fun a a' a'' _ _ _ h h' g => h' (h g)) hy₀ hy hgood₀
    obtain ⟨g', hag, hconv, hzero', hlow, hF'⟩ := hdiscChart _ a ha
    have hspread : ∀ a₁ ∈ g'.source, a₁ ∈ F → Good (e c σ) a₁ →
        ∀ a₂ ∈ g'.source, Good (e c σ) a₂ := by
      rintro a₁ h₁ h₁F ⟨g₁, b₁, h₁g, hzero₁, hgerm₁⟩ a₂ h₂
      obtain ⟨b', hb'⟩ := exists_chartHalf_subset_isUnderColour (hdisj _) h₁ h₁g h₁F hzero' hconv
        hlow hzero₁ hgerm₁
      exact ⟨g', b', h₂, hzero', fun κ => Eventually.of_forall fun q hq => hb' κ hq⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (g'.open_source.mem_nhds hag),
      self_mem_nhdsWithin] with a' ha' ha'S
    exact ⟨fun h => hspread a hag (d.range_disc_subset_surface _ ha.1) h a' ha',
      fun h => hspread a' ha' (d.range_disc_subset_surface _ ha'S.1) h a hag⟩
  obtain ⟨U, hUo, hUd, hUN, hUcl, hUgerm⟩ :=
    exists_sides_of_germs Φ sdiff_subset hS₀ hdense (F := F) fun p ⟨hpF, hpL⟩ => by
    rcases d.surface_cases hpF hpL with ⟨j, hj, hz⟩ | ⟨c, hb, hd⟩ | ⟨c, σ, u, hu, rfl⟩
    · obtain ⟨g, hpg, hconv, hzero, hlow, hsurf⟩ := hdiscChart j p ⟨hj, hz⟩
      obtain ⟨g', b₀, hpg', hzero', hgerm⟩ := hgood j p ⟨hj, hz⟩
      obtain ⟨b, hb⟩ := exists_chartHalf_subset_isUnderColour (hdisj j) hpg hpg' hpF hzero hconv
        hlow hzero' hgerm
      refine ⟨g, b, hpg, hzero, fun y hy => ?_⟩
      have hyj := hsurf y hy.1 (hS₀ hy.2).1
      filter_upwards [g.open_source.mem_nhds hy.1] with q hq hqF
      rw [hΦdisc j y q hyj (hlow hy.1)]
      refine ⟨fun h => hb true h, fun h => ?_⟩
      obtain ⟨β, hβ⟩ := exists_mem_chartHalf hq fun h0 => hqF ((hzero q hq).2 h0)
      rcases eq_or_ne β b with rfl | hne
      · exact hβ
      · exact absurd (hb false (by simpa [Bool.eq_not_iff.2 hne] using hβ)) (hdisj j q h)
    · obtain ⟨g₀, hpg₀, hzero₀⟩ := exists_flatChart_allAStateSurface hF hpF hpL
      obtain ⟨g, hpg, hsub, hconv, hval⟩ := exists_chart_convex hpg₀
        (inter_mem (isOpen_bandDomain.mem_nhds hd) (eventually_mem_band hd hb))
      have hzero : ∀ q ∈ g.source, q ∈ F ↔ (g q).2 = 0 := fun q hq => by
        rw [hval q hq]; exact hzero₀ q (hsub hq).2
      have hband : ∀ q ∈ g.source, q ∈ F → q ∈ d.band c := fun q hq => (hsub hq).1.2
      obtain ⟨b, hbg⟩ := d.exists_chartHalf_iff_bandForm_neg hd hb hpg hzero hconv
        (fun q hq => (hsub hq).1.1) hband
      refine ⟨g, if k (c, 1) then b else !b, hpg, hzero, fun y hy => ?_⟩
      have hyb := hband y hy.1 (hS₀ hy.2).1
      filter_upwards [g.open_source.mem_nhds hy.1] with q hq hqF
      rw [hΦband c y q hyb (hsub hy.1).1.1, ← hbg q hq hqF]
      cases k (c, 1)
      · obtain ⟨β, hβ⟩ := exists_mem_chartHalf hq fun h0 => hqF ((hzero q hq).2 h0)
        rcases eq_or_ne β b with rfl | hne
        · simpa [hβ] using fun h => by simpa using eq_of_mem_chartHalf h hβ
        · rw [Bool.eq_not_iff.2 hne] at hβ
          simpa [hβ] using fun h => by simpa using eq_of_mem_chartHalf h hβ
      · simp
    · obtain ⟨g₀, hr, -, -, hzero₀, hband₀, -, hdisc₀, -⟩ := exists_seamChart hF d c σ hu
      set r := d.bandPoint c (endCoord σ, u)
      have hsq : bandBase (endCoord σ) u ∈ openSquare := by
        obtain ⟨u0, u1⟩ := hu
        cases σ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [bandBase, endCoord] <;> linarith
      have hrj := he c σ u (Ioo_subset_Icc_self hu)
      have hO : d.aboveBox c \ ⋃ i ∈ {i | i ≠ e c σ}, range (d.disc i) ∈ 𝓝 r := by
        refine (isOpen_aboveBox.sdiff ((toFinite _).isClosed_biUnion fun i _ =>
          (isCompact_range (d.isEmbedding_disc i).continuous).isClosed)).mem_nhds
          ⟨⟨_, hsq, (d.groundPoint_bandPoint (endCoord σ, u)).symm⟩, fun h => ?_⟩
        obtain ⟨i, hi, hir⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (d.disjoint_disc hi) hir hrj
      obtain ⟨g, hrg, hsub, -, hval⟩ := exists_chart_convex hr hO
      have hzero : ∀ q ∈ g.source, q ∈ F ↔ (g q).2 = 0 := fun q hq => by
        rw [hval q hq]; exact hzero₀ q (hsub hq).2
      refine ⟨g, k (c, 1), hrg, hzero, fun y ⟨hyg, hy⟩ => ?_⟩
      have hmem : ∀ q ∈ g.source, q ∈ chartHalf g (halfSign (k (c, 1))) ↔
          (k (c, 1) = true ∧ 0 < (g₀ q).2 ∨ k (c, 1) = false ∧ (g₀ q).2 < 0) := fun q hq => by
        cases k (c, 1) <;> simp [chartHalf, halfSign, hval q hq, hq]
      rcases hy with hy | hy
      · obtain ⟨c', hb', hd'⟩ := mem_iUnion.1 hy
        obtain rfl : c' = c := eq_of_mem_aboveBox hd'.1 (hsub hyg).1.1
        filter_upwards [hband₀ y ⟨(hsub hyg).2, hd'⟩ hb', g.open_source.mem_nhds hyg]
          with q hq hqs hqF
        rw [hΦband c' y q hb' hd', hmem q hqs, ← hq hqF]
        have hne : (g₀ q).2 ≠ 0 := fun h0 => hqF ((hzero₀ q (hsub hqs).2).2 h0)
        cases k (c', 1) <;> rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.not_gt]
      · obtain ⟨i, hi, hiz⟩ := mem_iUnion.1 hy
        obtain rfl : i = e c σ :=
          by_contra fun hne => (hsub hyg).1.2 (mem_biUnion hne hi)
        filter_upwards [hdisc₀ y (hsub hyg).2 (hS₀ (Or.inr hy)).1 hiz
          (d.notMem_band_of_mem_disc hi hiz), g.open_source.mem_nhds hyg] with q hq hqs hqF
        rw [hΦdisc (e c σ) y q hi hiz, hmem q hqs]
        obtain ⟨hpos, hneg⟩ := hq hqF
        have hne : (g₀ q).2 ≠ 0 := fun h0 => hqF ((hzero₀ q (hsub hqs).2).2 h0)
        have hcp : 0 < (g₀ q).2 → d.IsUnderColour k e (e c σ) (k (c, 1)) q := fun h =>
          hcol c σ true q (hpos h)
        have hcn : (g₀ q).2 < 0 → d.IsUnderColour k e (e c σ) (!k (c, 1)) q := fun h =>
          hcol c σ false q (hneg h)
        rcases lt_or_gt_of_ne hne with h | h <;> cases hkc : k (c, 1)
        · simpa [h, hkc] using hcn h
        · simpa [h.not_gt, hkc] using fun hq' => hdisj _ q hq' (by simpa [hkc] using hcn h)
        · simpa [h.not_gt, hkc] using fun hq' => hdisj _ q hq' (by simpa [hkc] using hcp h)
        · simpa [h, hkc] using hcp h
  refine ⟨k, U, fun x => (hk x).1, fun x => (hk x).2.1, fun x => (hk x).2.2, hUo, hUd, hUN, hUcl,
    fun c p hp hb => ?_⟩
  filter_upwards [hUgerm p (Or.inl (mem_iUnion.2 ⟨c, hb, hp⟩)) (k (c, 1))] with q hq hqF
  refine (hq hqF).trans ((iff_congr Iff.rfl (hΦband c p q hb hp)).trans ?_)
  tauto

end Drawing

end SkeinStructure.StateSurface
