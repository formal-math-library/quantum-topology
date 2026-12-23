/-
The two sides of a state surface at the seam of a band and a disc.
-/
import Canon.Knot.Complement
import Canon.Knot.StateSurface.Proofs.FibreSeamBasic
import Canon.Knot.StateSurface.Proofs.Flat

/-!
# The two sides at a seam

In coordinates at a seam the surface is flat, one of its two sides is the side below the band.
This side reaches the plane between the band and the inside of the seam, the other one is the
side of the points above and beyond the seam.

## Main definitions

* `SkeinStructure.StateSurface.Drawing.IsSeamWindow`

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_isSeamWindow`
* `SkeinStructure.StateSurface.Drawing.IsSeamWindow.below_plane_of_pos`
* `SkeinStructure.StateSurface.Drawing.IsSeamWindow.below_plane_congr`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}

/-- Coordinates at the end `σ` of the band of `c` in a chart `e` of the surface whose upper side
is, near the band, the side where the form of the band is negative; the disc `j` is the only
disc near. -/
structure IsSeamWindow (d : Drawing L F V) (c : Fin C.numCrossings) (σ : Bool)
    (j : Fin d.numDiscs) (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ))
    (u δ η : ℝ) : Prop where
  δ_pos : 0 < δ
  η_pos : 0 < η
  δ_lt_one : δ < 1
  isOpen_image : IsOpen (d.seamPoint c σ ''
    ((Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ Ioo (-η) η))
  square_mem : ∀ a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ),
    bandBase (endCoord σ * a.1) a.2 ∈ openSquare
  unit_mem : ∀ a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ), a.2 ∈ Ioo (0 : ℝ) 1
  height_lt : ∀ a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ),
    |d.seamHeight c σ a| < η / 2
  mem_source : ∀ a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ), ∀ z ∈ Ioo (-η) η,
    d.seamPoint c σ (a, z) ∈ e.source
  surface_iff : ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0
  eq_disc : ∀ q ∈ e.source, ∀ i, q ∈ range (d.disc i) → i = j
  agree : ∀ a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ), a.1 < 1 →
    ∀ᶠ q in 𝓝 (d.seamPoint c σ (a, d.seamHeight c σ a)), q ∉ F →
      (0 < (e q).2 ↔ d.bandForm c q < 0)

/-- A disc meets no inner point of a band. -/
theorem bandPoint_notMem_disc (d : Drawing L F V) (c : Fin C.numCrossings) (i : Fin d.numDiscs)
    {s v : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    d.bandPoint c (s, v) ∉ range (d.disc i) := fun h => by
  rcases d.disc_inter_band i c s (Ioo_subset_Icc_self hs) v hv h with rfl | rfl
  · exact lt_irrefl _ hs.1
  · exact lt_irrefl _ hs.2

/-- The first band coordinate of an inner point. -/
theorem endCoord_mul_mem (σ : Bool) {s : ℝ} (hs0 : 0 < s) (hs : s < 1) :
    endCoord σ * s ∈ Ioo (-1 : ℝ) 1 := by
  cases σ <;> simp [endCoord] <;> constructor <;> linarith

/-- A state surface has a window at each inner point of an end of a band. -/
theorem exists_isSeamWindow (hF : D.IsAllAStateSurface L F) (d : Drawing L F V)
    (c : Fin C.numCrossings) (σ : Bool) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {j : Fin d.numDiscs}
    (hj : d.bandPoint c (endCoord σ, u) ∈ range (d.disc j)) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)) (δ η : ℝ),
      d.IsSeamWindow c σ j e u δ η ∧ Disjoint e.source L.carrier := by
  set r := d.bandPoint c (endCoord σ, u)
  have hrF : r ∈ F := by
    exact d.surface_eq.superset (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
  have hrsq : bandBase (endCoord σ) u ∈ openSquare := by
    obtain ⟨u0, u1⟩ := hu
    cases σ <;> simp only [endCoord, bandBase, if_true, Bool.false_eq_true, if_false] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hrL : r ∉ L.carrier := by
    simp only [r, bandPoint_end]
    rw [d.mem_carrier_iff c _ (openSquare_subset hrsq)]
    simp only [bandBase]
    rintro (⟨h, -⟩ | ⟨h, -⟩) <;> cases σ <;> simp [endCoord] at h <;> linarith [hu.1, hu.2]
  obtain ⟨e₀, hre, heF⟩ := exists_flatChart_allAStateSurface hF hrF hrL
  set T : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i ∈ {i | i ≠ j}, range (d.disc i)
  have hT : IsClosed T := (toFinite _).isClosed_biUnion fun i _ =>
    (isCompact_range (d.isEmbedding_disc i).continuous).isClosed
  have hrT : r ∉ T := fun h => by
    obtain ⟨i, hi, hri⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (d.disjoint_disc hi) hri hj
  have hLc : IsClosed L.carrier := Knot.Link.isClosed_carrier L
  set S := e₀.source ∩ (L.carrier ∪ T)ᶜ
  have hSo : IsOpen S := e₀.open_source.inter (hLc.union hT).isOpen_compl
  set e := e₀.restrOpen S hSo
  have hes : e.source = S := by
    rw [e₀.restrOpen_source, inter_eq_right.2 inter_subset_left]
  obtain ⟨δ, η, hδ, hη, hδ1, himg, hwin⟩ := d.exists_seamWindow c σ hu
    (hSo.mem_nhds ⟨hre, fun h => h.elim hrL hrT⟩)
  set W := Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)
  set W₁ : Set (ℝ × ℝ) := Ioo (1 - δ) 1 ×ˢ Ioo (u - δ) (u + δ)
  let p : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun a => d.seamPoint c σ (a, d.seamHeight c σ a)
  have hz : ∀ a ∈ W, d.seamHeight c σ a ∈ Ioo (-η) η := fun a ha => by
    have := abs_lt.1 (hwin a ha).2.2.1
    constructor <;> linarith [this.1, this.2]
  have hW₁ : W₁ ⊆ W := fun a ha => ⟨⟨ha.1.1, by linarith [ha.1.2]⟩, ha.2⟩
  -- at each band point one of the two sides is the negative side of the form
  have hcases : ∀ a ∈ W₁, (∀ᶠ q in 𝓝 (p a), q ∉ F → (0 < (e q).2 ↔ d.bandForm c q < 0)) ∨
      ∀ᶠ q in 𝓝 (p a), q ∉ F → ((e q).2 < 0 ↔ d.bandForm c q < 0) := by
    rintro ⟨s, v⟩ ha
    obtain ⟨hsq, hv, -, hmem⟩ := hwin _ (hW₁ ha)
    have hs0 : 0 < s := by linarith [ha.1.1]
    set H := d.seamHeight c σ (s, v)
    have hp : p (s, v) = d.bandPoint c (endCoord σ * s, v) := seamPoint_seamHeight d c σ (s, v)
    have hdom : p (s, v) ∈ d.bandDomain c := by
      refine ⟨seamPoint_mem_aboveBox hsq, ?_, ?_, ?_⟩ <;>
        simp only [p, coord_seamPoint hsq, seamPoint_height, bandBase]
      · rw [show (1 - v) * (endCoord σ * s) - -(v * (endCoord σ * s)) = endCoord σ * s by ring]
        exact abs_lt.2 (endCoord_mul_mem σ hs0 ha.1.2)
      · rw [show -(v * (endCoord σ * s)) - (1 - v) * (endCoord σ * s) = -(endCoord σ * s) by ring]
        obtain ⟨b1, b2⟩ := endCoord_mul_mem σ hs0 ha.1.2
        have h1 := d.hi_pos c _ ⟨b1, b2⟩
        have h2 := d.lo_neg c (-(endCoord σ * s)) ⟨by linarith, by linarith⟩
        simp only [seamHeight]
        nlinarith [hv.1, hv.2]
      · rw [show (1 - v) * (endCoord σ * s) - -(v * (endCoord σ * s)) = endCoord σ * s by ring]
        obtain ⟨b1, b2⟩ := endCoord_mul_mem σ hs0 ha.1.2
        have h1 := d.hi_pos c _ ⟨b1, b2⟩
        have h2 := d.lo_neg c (-(endCoord σ * s)) ⟨by linarith, by linarith⟩
        simp only [seamHeight]
        nlinarith [hv.1, hv.2]
    set Td : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, range (d.disc i)
    have hTd : IsClosed Td := isClosed_iUnion_of_finite fun i =>
      (isCompact_range (d.isEmbedding_disc i).continuous).isClosed
    have hpTd : p (s, v) ∉ Td := fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact d.bandPoint_notMem_disc c i (endCoord_mul_mem σ hs0 ha.1.2)
        (Ioo_subset_Icc_self hv) (hp ▸ hi)
    set O := d.bandDomain c ∩ Tdᶜ
    have hO : O ∈ 𝓝 (p (s, v)) := (isOpen_bandDomain.inter hTd.isOpen_compl).mem_nhds ⟨hdom, hpTd⟩
    have hOF : ∀ q ∈ O, q ∈ F ↔ d.bandForm c q = 0 := by
      intro q ⟨hq, hqd⟩
      rw [← mem_band_iff_bandForm_eq_zero hq]
      refine ⟨fun h => ?_, fun h => d.surface_eq.superset (Or.inr (mem_iUnion.2 ⟨c, h⟩))⟩
      rcases d.surface_eq.subset h with h | h
      · exact absurd h hqd
      · obtain ⟨c', w, hw, rfl⟩ := mem_iUnion.1 h
        obtain rfl : c' = c := by_contra fun hc' => disjoint_left.1 (d.disjoint_box hc')
          ⟨_, bandBase_mem_square hw.1 hw.2, (groundPoint_bandPoint (d := d) (c := c') w).symm⟩
          ⟨_, openSquare_subset (coord_spec hq.1).1, (coord_spec hq.1).2⟩
        exact ⟨w, hw, rfl⟩
    have hpe : p (s, v) ∈ e.source := hes.symm ▸ hmem H (hz _ (hW₁ ha))
    have hpF : p (s, v) ∈ F := (hOF _ (mem_of_mem_nhds hO)).2 (by
      simp only [p, bandForm_seamPoint hsq, sub_self, mul_zero])
    obtain ⟨U, hUo, hpU, hUsub, hUp, hUn, -, -⟩ := exists_preconnected_halves e hpe
      ((heF _ (hes ▸ hpe).1).1 hpF) hO
    have hne : ∀ q ∈ U, (e q).2 ≠ 0 → d.bandForm c q ≠ 0 := fun q hq h h0 =>
      h ((heF q (hes ▸ (hUsub hq).2).1).1 ((hOF q (hUsub hq).1).2 h0))
    have hcf : ∀ q ∈ U, ContinuousAt (d.bandForm c) q := fun q hq =>
      continuousAt_bandForm (hUsub hq).1.1.1
    have hconst : ∀ T ⊆ U, IsPreconnected T → (∀ q ∈ T, d.bandForm c q ≠ 0) →
        (∀ q ∈ T, d.bandForm c q < 0) ∨ ∀ q ∈ T, 0 < d.bandForm c q := by
      intro T hTU hT hT0
      by_contra hh
      push Not at hh
      obtain ⟨⟨q, hq, hq0⟩, q', hq', hq'0⟩ := hh
      obtain ⟨x, hx, hx0⟩ := hT.intermediate_value₂ hq' hq
        (fun x hx => (hcf x (hTU hx)).continuousWithinAt) continuousOn_const hq'0 hq0
      exact hT0 x hx hx0
    have hsign : ∀ κ : ℝ, κ ≠ 0 → ∃ q ∈ U, q ∉ F ∧ 0 < κ * d.bandForm c q := by
      intro κ hκ
      have hg : Continuous fun t => d.seamPoint c σ ((s, v), H + t * (κ * (endCoord σ * s))) :=
        (d.continuous_seamPoint c σ).comp (by fun_prop)
      have h0 : ∀ᶠ t : ℝ in 𝓝 0, d.seamPoint c σ ((s, v), H + t * (κ * (endCoord σ * s))) ∈ U :=
        (hg.tendsto 0).eventually (eventually_mem_set.2 (hUo.mem_nhds (by simpa [p] using hpU)))
      obtain ⟨t, htU, (ht : 0 < t)⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hb : 0 < κ * (endCoord σ * s * (t * (κ * (endCoord σ * s)))) := by
        have hne : endCoord σ * s * κ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (endCoord_mem σ).2 hs0.ne') hκ
        have := mul_pos ht (mul_self_pos.2 hne)
        linarith
      have hb' : 0 < κ * d.bandForm c
          (d.seamPoint c σ ((s, v), H + t * (κ * (endCoord σ * s)))) := by
        rw [bandForm_seamPoint hsq, show H + t * (κ * (endCoord σ * s)) -
          d.seamHeight c σ (s, v) = t * (κ * (endCoord σ * s)) by ring]
        exact hb
      refine ⟨_, htU, fun hF' => ?_, hb'⟩
      rw [(hOF _ (hUsub htU).1).1 hF', mul_zero] at hb'
      exact lt_irrefl _ hb'
    have key : ∀ q ∈ U, q ∉ F → q ∈ U ∩ {q | 0 < (e q).2} ∨ q ∈ U ∩ {q | (e q).2 < 0} :=
      fun q hq hqF => by
        rcases lt_trichotomy (e q).2 0 with h | h | h
        · exact Or.inr ⟨hq, h⟩
        · exact absurd ((heF q (hes ▸ (hUsub hq).2).1).2 h) hqF
        · exact Or.inl ⟨hq, h⟩
    obtain ⟨qn, hqnU, hqnF, hqn⟩ := hsign (-1) (by norm_num)
    obtain ⟨qp, hqpU, hqpF, hqp⟩ := hsign 1 one_ne_zero
    rcases hconst _ inter_subset_left hUp fun q hq => hne q hq.1 (ne_of_gt hq.2) with hp' | hp' <;>
      rcases hconst _ inter_subset_left hUn fun q hq => hne q hq.1 (ne_of_lt hq.2) with hn' | hn'
    · rcases key qp hqpU hqpF with h | h
      · linarith [hp' _ h]
      · linarith [hn' _ h]
    · refine Or.inl ?_
      filter_upwards [hUo.mem_nhds hpU] with q hq hqF
      rcases key q hq hqF with h | h
      · exact iff_of_true h.2 (hp' q h)
      · exact iff_of_false (lt_asymm h.2) (lt_asymm (hn' q h))
    · refine Or.inr ?_
      filter_upwards [hUo.mem_nhds hpU] with q hq hqF
      rcases key q hq hqF with h | h
      · exact iff_of_false (lt_asymm h.2) (lt_asymm (hp' q h))
      · exact iff_of_true h.2 (hn' q h)
    · rcases key qn hqnU hqnF with h | h
      · linarith [hp' _ h]
      · linarith [hn' _ h]
  -- the choice is the same at all of them
  set A : Set (ℝ × ℝ) := {a | a ∈ W₁ ∧
    ∀ᶠ q in 𝓝 (p a), q ∉ F → (0 < (e q).2 ↔ d.bandForm c q < 0)}
  set B : Set (ℝ × ℝ) := {a | a ∈ W₁ ∧
    ∀ᶠ q in 𝓝 (p a), q ∉ F → ((e q).2 < 0 ↔ d.bandForm c q < 0)}
  have hpc : Continuous p :=
    (d.continuous_seamPoint c σ).comp (continuous_id.prodMk (d.continuous_seamHeight c σ))
  have hW₁o : IsOpen W₁ := isOpen_Ioo.prod isOpen_Ioo
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun a ⟨ha, h⟩ => by
    filter_upwards [hW₁o.mem_nhds ha, (hpc.tendsto a).eventually h.eventually_nhds]
      with x hx hx' using ⟨hx, hx'⟩
  have hB : IsOpen B := isOpen_iff_mem_nhds.2 fun a ⟨ha, h⟩ => by
    filter_upwards [hW₁o.mem_nhds ha, (hpc.tendsto a).eventually h.eventually_nhds]
      with x hx hx' using ⟨hx, hx'⟩
  have hAB : Disjoint A B := disjoint_left.2 fun a ⟨ha, h⟩ ⟨_, h'⟩ => by
    obtain ⟨hsq, -, -, hmem⟩ := hwin a (hW₁ ha)
    set T' : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, range (d.disc i)
    have hg : Continuous fun t => d.seamPoint c σ (a, d.seamHeight c σ a + t) :=
      (d.continuous_seamPoint c σ).comp (by fun_prop)
    have hTd : ∀ᶠ q in 𝓝 (p a), q ∉ T' := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (d.isEmbedding_disc i).continuous).isClosed).isOpen_compl.mem_nhds
        fun h => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact d.bandPoint_notMem_disc c i
            (endCoord_mul_mem σ (by linarith [ha.1.1]) ha.1.2)
            (Ioo_subset_Icc_self (hwin a (hW₁ ha)).2.1)
            (by rw [← seamPoint_seamHeight]; exact hi)
    have h0 := (hg.tendsto 0).eventually
      (p := fun q => (q ∉ F → (0 < (e q).2 ↔ d.bandForm c q < 0)) ∧
      (q ∉ F → ((e q).2 < 0 ↔ d.bandForm c q < 0)) ∧ q ∉ T' ∧ q ∈ e.source)
      (by
        rw [show d.seamPoint c σ (a, d.seamHeight c σ a + 0) = p a by simp [p]]
        exact h.and (h'.and (hTd.and (eventually_mem_set.2 (e.open_source.mem_nhds
          (hes.symm ▸ hmem _ (hz a (hW₁ ha)) : p a ∈ e.source))))))
    obtain ⟨t, ⟨ht1, ht2, ht3, ht4⟩, (ht : 0 < t)⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hF' : d.seamPoint c σ (a, d.seamHeight c σ a + t) ∉ F := by
      intro hF''
      rcases d.surface_eq.subset hF'' with h | h
      · exact ht3 h
      · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
        by_cases hcc : c' = c
        · subst hcc
          have := ((seamPoint_mem_band_iff hsq (by linarith [ha.1.1])
            (Ioo_subset_Icc_self (hwin a (hW₁ ha)).2.1)).1 hc').2
          linarith
        · exact seamPoint_notMem_band_of_ne hsq hcc hc'
    have h0' : (e (d.seamPoint c σ (a, d.seamHeight c σ a + t))).2 ≠ 0 := fun h0 =>
      hF' ((heF _ (hes ▸ ht4).1).2 h0)
    rcases h0'.lt_or_gt with h2 | h2
    · exact lt_asymm h2 ((ht1 hF').2 ((ht2 hF').1 h2))
    · exact lt_asymm h2 ((ht2 hF').2 ((ht1 hF').1 h2))
  have hpre : IsPreconnected W₁ := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hsplit : W₁ ⊆ A ∪ B := fun a ha => (hcases a ha).imp (fun h => ⟨ha, h⟩) fun h => ⟨ha, h⟩
  obtain ⟨e', he's, he'F, hag⟩ :
      ∃ e' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ), e'.source = e.source ∧
        (∀ q ∈ e'.source, q ∈ F ↔ (e' q).2 = 0) ∧
        ∀ a ∈ W₁, ∀ᶠ q in 𝓝 (p a), q ∉ F → (0 < (e' q).2 ↔ d.bandForm c q < 0) := by
    have hbe : ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0 := fun q hq => heF q (hes ▸ hq).1
    rcases (W₁ ∩ B).eq_empty_or_nonempty with hB0 | hB0
    · exact ⟨e, rfl, hbe, fun a ha => (hsplit ha).elim (fun h => h.2)
        fun h => absurd hB0 (nonempty_iff_ne_empty.1 ⟨a, ha, h⟩)⟩
    · have hsub : W₁ ⊆ B := hpre.subset_left_of_subset_union hB hA hAB.symm
        (by rwa [union_comm]) hB0
      refine ⟨e.transHomeomorph ((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)), by simp,
        fun q hq => by simpa using hbe q (by simpa using hq), fun a ha => ?_⟩
      filter_upwards [(hsub ha).2, e.open_source.mem_nhds
        (hes.symm ▸ (hwin a (hW₁ ha)).2.2.2 _ (hz a (hW₁ ha)) : p a ∈ e.source)] with q hq _ hqF
      have h1 : (e.transHomeomorph ((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)) q).2 =
          -(e q).2 := rfl
      rw [h1, neg_pos]
      exact hq hqF
  refine ⟨e', δ, η, ⟨hδ, hη, hδ1, himg, fun a ha => (hwin a ha).1, fun a ha => (hwin a ha).2.1,
    fun a ha => (hwin a ha).2.2.1, fun a ha z hz => he's ▸ hes.symm ▸ (hwin a ha).2.2.2 z hz,
    he'F, fun q hq i hi => by_contra fun hij =>
      (hes ▸ he's ▸ hq : q ∈ S).2 (Or.inr (mem_biUnion hij hi)),
    fun a ha h1 => hag a ⟨⟨ha.1.1, h1⟩, ha.2⟩⟩, ?_⟩
  rw [he's, hes]
  exact disjoint_left.2 fun q hq hqL => hq.2 (Or.inl hqL)

namespace IsSeamWindow

variable {d : Drawing L F V} {c : Fin C.numCrossings} {σ : Bool} {j : Fin d.numDiscs}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)} {u δ η : ℝ}
  (hW : d.IsSeamWindow c σ j e u δ η)

include hW

/-- In the window the first coordinate is positive. -/
theorem fst_pos {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) : 0 < a.1 := by
  linarith [ha.1.1, hW.δ_lt_one]

/-- In the window the height of the band is small. -/
theorem height_mem {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) :
    d.seamHeight c σ a ∈ Ioo (-η) η := by
  have := abs_lt.1 (hW.height_lt a ha)
  constructor <;> linarith [this.1, this.2, hW.η_pos]

/-- The surface in a window is the band and the disc. -/
theorem mem_surface_iff {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ))
    {z : ℝ} (hz : z ∈ Ioo (-η) η) :
    d.seamPoint c σ (a, z) ∈ F ↔
      (a.1 ≤ 1 ∧ z = d.seamHeight c σ a) ∨ d.seamPoint c σ (a, z) ∈ range (d.disc j) := by
  have hband := seamPoint_mem_band_iff (d := d) (c := c) (z := z) (hW.square_mem a ha)
    (hW.fst_pos ha) (Ioo_subset_Icc_self (hW.unit_mem a ha))
  constructor
  · intro hF'
    rcases d.surface_eq.subset hF' with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain rfl := hW.eq_disc _ (hW.mem_source a ha z hz) i hi
      exact Or.inr hi
    · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
      by_cases hcc : c' = c
      · subst hcc
        exact Or.inl (hband.1 hc')
      · exact absurd hc' (seamPoint_notMem_band_of_ne (hW.square_mem a ha) hcc)
  · rintro (h | h)
    · exact d.surface_eq.superset (Or.inr (mem_iUnion.2 ⟨c, hband.2 h⟩))
    · exact d.surface_eq.superset (Or.inl (mem_iUnion.2 ⟨j, h⟩))

/-- A point of a window at or above the plane is off the surface unless it is on the band or on
the seam. -/
theorem notMem_surface {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ))
    {z : ℝ} (hz : z ∈ Ioo (-η) η) (h0 : 0 < z ∨ z = 0 ∧ a.1 ≠ 1)
    (hne : a.1 ≤ 1 → z ≠ d.seamHeight c σ a) : d.seamPoint c σ (a, z) ∉ F := fun h =>
  ((hW.mem_surface_iff ha hz).1 h).elim (fun h => hne h.1 h.2)
    (seamPoint_notMem_disc (hW.square_mem a ha) (hW.fst_pos ha) h0 j)

/-- Off the surface the side is locally constant. -/
theorem eventually_below {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ e.source) (hqF : q ∉ F) :
    ∀ᶠ x in 𝓝 q, (0 < endCoord σ * (e x).2 ↔ 0 < endCoord σ * (e q).2) := by
  have h0 : endCoord σ * (e q).2 ≠ 0 :=
    mul_ne_zero (endCoord_mem σ).2 fun h => hqF ((hW.surface_iff q hq).2 h)
  have hc : ContinuousAt (fun x => endCoord σ * (e x).2) q :=
    (continuous_snd.continuousAt.comp (e.continuousAt hq)).const_mul _
  rcases h0.lt_or_gt with h | h
  · filter_upwards [hc.eventually (eventually_lt_nhds h)] with x hx
    exact iff_of_false (lt_asymm hx) (lt_asymm h)
  · filter_upwards [hc.eventually (eventually_gt_nhds h)] with x hx
    exact iff_of_true hx h

/-- Off the surface the nearby points are off the surface. -/
theorem eventually_notMem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ e.source) (hqF : q ∉ F) :
    ∀ᶠ x in 𝓝 q, x ∉ F := by
  filter_upwards [e.open_source.mem_nhds hq,
    (continuous_snd.continuousAt.comp (e.continuousAt hq)).eventually_ne
      fun h => hqF ((hW.surface_iff q hq).2 h)] with x hx hx0
  exact fun h => hx0 ((hW.surface_iff x hx).1 h)

/-- A connected piece of a window off the surface lies on one side. -/
theorem below_congr {T : Set ((ℝ × ℝ) × ℝ)} (hT : IsPreconnected T)
    (hTw : T ⊆ (Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ Ioo (-η) η)
    (hTF : ∀ w ∈ T, d.seamPoint c σ w ∉ F) {w w' : (ℝ × ℝ) × ℝ} (hw : w ∈ T) (hw' : w' ∈ T) :
    (0 < endCoord σ * (e (d.seamPoint c σ w)).2) ↔
      0 < endCoord σ * (e (d.seamPoint c σ w')).2 := by
  classical
  have h := hT.constant (f := fun w => decide (0 < endCoord σ * (e (d.seamPoint c σ w)).2))
    (fun x hx => ContinuousAt.continuousWithinAt <| continuousAt_const.congr <|
      EventuallyEq.symm (g := fun _ => decide (0 < endCoord σ * (e (d.seamPoint c σ x)).2)) <|
      ((d.continuous_seamPoint c σ).tendsto x).eventually
        (hW.eventually_below (hW.mem_source _ (hTw hx).1 _ (hTw hx).2) (hTF x hx)) |>.mono
          fun y hy => decide_eq_decide.2 hy) hw hw'
  exact decide_eq_decide.1 h

/-- Next to the band the side below it is the side below. -/
theorem eventually_below_iff_lt {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ))
    (h1 : a.1 < 1) : ∀ᶠ t in 𝓝 (d.seamHeight c σ a), d.seamPoint c σ (a, t) ∉ F →
      (0 < endCoord σ * (e (d.seamPoint c σ (a, t))).2 ↔ t < d.seamHeight c σ a) := by
  have hg : Continuous fun t : ℝ => d.seamPoint c σ (a, t) :=
    (d.continuous_seamPoint c σ).comp (by fun_prop)
  filter_upwards [(hg.tendsto _).eventually (hW.agree a ha h1),
    (hg.tendsto _).eventually (eventually_mem_set.2 (e.open_source.mem_nhds
      (hW.mem_source a ha _ (hW.height_mem ha))))] with t ht hts htF
  have h0 : (e (d.seamPoint c σ (a, t))).2 ≠ 0 := fun h => htF ((hW.surface_iff _ hts).2 h)
  have h2 := ht htF
  rw [bandForm_seamPoint (hW.square_mem a ha)] at h2
  have hs := hW.fst_pos ha
  have hne : t ≠ d.seamHeight c σ a := fun he => htF
    ((hW.mem_surface_iff ha (he.symm ▸ hW.height_mem ha)).2 (Or.inl ⟨h1.le, he⟩))
  rcases hne.lt_or_gt with hlt | hlt
  · have hm : a.1 * (t - d.seamHeight c σ a) < 0 := mul_neg_of_pos_of_neg hs (sub_neg.2 hlt)
    refine iff_of_true ?_ hlt
    cases σ <;> simp [endCoord] at h2 ⊢
    · exact h0.lt_or_gt.resolve_right fun h => by linarith [h2.1 h]
    · exact h2.2 (by linarith)
  · have hm : 0 < a.1 * (t - d.seamHeight c σ a) := mul_pos hs (sub_pos.2 hlt)
    refine iff_of_false ?_ hlt.not_gt
    cases σ <;> simp [endCoord] at h2 ⊢
    · exact (h2.2 (by linarith)).le
    · exact not_lt.1 fun h => by linarith [h2.1 h]

/-- Between the band and the plane below it: the side below. -/
theorem below_plane_of_pos {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ))
    (h1 : a.1 < 1) (hH : 0 < d.seamHeight c σ a) :
    0 < endCoord σ * (e (d.seamPoint c σ (a, 0))).2 := by
  set H := d.seamHeight c σ a
  obtain ⟨hHl, hHu⟩ := hW.height_mem ha
  have hT : IsPreconnected ({a} ×ˢ Ico 0 H : Set ((ℝ × ℝ) × ℝ)) :=
    isPreconnected_singleton.prod isPreconnected_Ico
  have hTw : ({a} ×ˢ Ico 0 H : Set ((ℝ × ℝ) × ℝ)) ⊆
      (Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) ×ˢ Ioo (-η) η := by
    rintro ⟨x, t⟩ ⟨rfl, ht⟩
    exact ⟨ha, by linarith [ht.1, hW.η_pos], by linarith [ht.2]⟩
  have hTF : ∀ w ∈ ({a} ×ˢ Ico 0 H : Set ((ℝ × ℝ) × ℝ)), d.seamPoint c σ w ∉ F := by
    rintro ⟨x, t⟩ ⟨rfl, ht⟩
    refine hW.notMem_surface ha (hTw ⟨rfl, ht⟩).2 ?_ fun _ => ht.2.ne
    exact (ht.1.lt_or_eq).imp id fun h => ⟨h.symm, h1.ne⟩
  obtain ⟨t, ht, ht0, htH⟩ := (((hW.eventually_below_iff_lt ha h1).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hH)).exists
  have hmem : (a, t) ∈ ({a} ×ˢ Ico 0 H : Set ((ℝ × ℝ) × ℝ)) := ⟨rfl, ht0.le, htH⟩
  exact (hW.below_congr hT hTw hTF (w := (a, 0)) ⟨rfl, le_rfl, hH⟩ hmem).2
    ((ht (hTF _ hmem)).2 htH)

/-- The points at half the height of a window are on one side. -/
theorem below_upper_congr {a a' : ℝ × ℝ}
    (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ))
    (ha' : a' ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ)) :
    (0 < endCoord σ * (e (d.seamPoint c σ (a, η / 2))).2) ↔
      0 < endCoord σ * (e (d.seamPoint c σ (a', η / 2))).2 := by
  have hη := hW.η_pos
  refine hW.below_congr (((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.prod
    (isPreconnected_singleton (x := η / 2))) ?_ ?_ ⟨ha, rfl⟩ ⟨ha', rfl⟩
  · rintro ⟨x, t⟩ ⟨hx, rfl⟩
    exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨x, t⟩ ⟨hx, rfl⟩
    exact hW.notMem_surface hx ⟨by linarith, by linarith⟩ (Or.inl (half_pos hη)) fun _ h =>
      absurd (abs_lt.1 (hW.height_lt x hx)).2 (not_lt.2 h.le)

/-- A point of the plane which is seen from above is on the side above. -/
theorem below_plane_congr {a : ℝ × ℝ} (ha : a ∈ Ioo (1 - δ) (1 + δ) ×ˢ Ioo (u - δ) (u + δ))
    (h : 1 < a.1 ∨ a.1 < 1 ∧ d.seamHeight c σ a < 0) :
    (0 < endCoord σ * (e (d.seamPoint c σ (a, 0))).2) ↔
      0 < endCoord σ * (e (d.seamPoint c σ (a, η / 2))).2 := by
  have hη := hW.η_pos
  refine hW.below_congr (T := {a} ×ˢ Icc 0 (η / 2))
    (isPreconnected_singleton.prod isPreconnected_Icc) ?_ ?_ ⟨rfl, le_rfl, (half_pos hη).le⟩
    ⟨rfl, (half_pos hη).le, le_rfl⟩
  · rintro ⟨x, t⟩ ⟨rfl, ht⟩
    exact ⟨ha, by linarith [ht.1], by linarith [ht.2]⟩
  · rintro ⟨x, t⟩ ⟨rfl, ht⟩
    refine hW.notMem_surface ha ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_ fun h1 => ?_
    · exact (ht.1.lt_or_eq).imp id fun h0 => ⟨h0.symm, h.elim ne_of_gt fun h => h.1.ne⟩
    · rcases h with h | h
      · linarith
      · linarith [ht.1, h.2]

end IsSeamWindow

end SkeinStructure.StateSurface.Drawing
