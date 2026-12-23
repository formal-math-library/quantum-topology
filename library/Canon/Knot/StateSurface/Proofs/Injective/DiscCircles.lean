import Canon.Knot.StateSurface.Proofs.Injective.CircleDiscs

/-!
# The disc at a circle of the all-A state

Between the boxes of successive visits a strand stays outside the open boxes, so the stretch
between them is on the rim of one disc. So ends of bands on one circle of the all-`A` state are
on one disc.

## Main results

* `SkeinStructure.StateSurface.Drawing.endDisc_eq_of_circleAt_eq`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}

/-- The end of the band at the corner segment through a slot. -/
def slotEndSide (i : Fin 4) : Bool := ![true, true, false, false] i

variable (d : Drawing L F V)

/-- Between the boxes of successive visits the ground of a strand is at height zero on the rims,
over no open box. -/
theorem exists_stretch (x : Fin C.numCrossings × Bool) :
    ∃ S : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected S ∧
      S ⊆ ⋃ j, d.disc j '' {z | ‖(z : ℂ)‖ = 1} ∧
      (∀ p ∈ S, ∀ c, groundPoint p ∉ d.box c '' openSquare) ∧
      planeHeightHomeomorph (d.box x.1 (axisBase x.2 (forward C x.1 x.2)), 0) ∈ S ∧
      planeHeightHomeomorph (d.box (V.nextVisit x).1 (axisBase (V.nextVisit x).2
        (-forward C (V.nextVisit x).1 (V.nextVisit x).2)), 0) ∈ S := by
  obtain ⟨t₀, t₁, k, htime, he₀, he₁, hin, hkδ, hown, horder⟩ := d.exists_windows
  set nx := V.nextVisit x
  have hground : ∀ i t, groundPoint (L.toPeriodOne.curve i t) = L.toPeriodOne.shadow i t :=
    L.toPeriodOne.groundPoint_curve
  -- a box meets the stretch only at the ends of its axes
  have hclear : ∀ t ∈ Icc (t₁ x) (t₀ nx + k x), ∀ c, ∀ u ∈ square,
      L.toPeriodOne.shadow (V.comp x) t = d.box c u → ∀ b, ∀ s : ℝ, u = axisBase b s →
        s ∉ Ioo (-1 : ℝ) 1 := by
    intro t ht c u hu he b' s' hub' hint'
    obtain ⟨b, s, hs, hub, hcurve⟩ := d.exists_axisPoint_eq c hu he
    have hint : s ∈ Ioo (-1 : ℝ) 1 := by
      rw [hub] at hub'
      cases b <;> cases b' <;>
        simp only [axisBase, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false] at hub'
      · exact hub'.2 ▸ hint'
      · exact hub'.2 ▸ ⟨by norm_num, by norm_num⟩
      · exact hub'.1 ▸ ⟨by norm_num, by norm_num⟩
      · exact hub'.1 ▸ hint'
    -- no open box comes between the boxes of successive visits
    set y : Fin C.numCrossings × Bool := (c, b)
    set ε := forward C c b
    have hεε : ε * ε = 1 := by rcases forward_eq c b with h | h <;> simp [ε, h]
    have hT : t₀ y ≤ t₁ y := ((htime y).1.trans (htime y).2).le
    have hsq : MapsTo (L.toPeriodOne.curve (V.comp y)) (Icc (t₀ y) (t₁ y))
        (groundPoint ⁻¹' (d.box c '' square)) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with h | h
      · refine ⟨axisBase b (-ε), axisBase_mem_square b ?_, ?_⟩
        · rcases forward_eq c b with h | h <;> norm_num [ε, h]
        · rw [← h, he₀ y, axisPoint, (groundPoint_planeHeightHomeomorph _).1]
      rcases eq_or_lt_of_le hr.2 with h' | h'
      · refine ⟨axisBase b ε, axisBase_mem_square b ?_, ?_⟩
        · rcases forward_eq c b with h | h <;> norm_num [ε, h]
        · rw [h', he₁ y, axisPoint, (groundPoint_planeHeightHomeomorph _).1]
      obtain ⟨r', hr', e⟩ := hin y r ⟨h, h'⟩
      refine ⟨axisBase b r', axisBase_mem_square b (Ioo_subset_Icc_self hr'), ?_⟩
      rw [e, axisPoint, (groundPoint_planeHeightHomeomorph _).1]
    have hcont : ContinuousOn (fun r => ε * d.axisCoord c b (L.toPeriodOne.curve (V.comp y) r))
        (Icc (t₀ y) (t₁ y)) :=
      continuousOn_const.mul ((d.continuousOn_axisCoord c b).comp
        (L.toPeriodOne.smooth _).continuous.continuousOn hsq)
    have hmem : ε * s ∈ Ioo (-1 : ℝ) 1 := by
      rcases forward_eq c b with h | h <;> simp only [ε, h] <;>
        constructor <;> linarith [hint.1, hint.2]
    obtain ⟨r, hr, her⟩ := intermediate_value_Ioo hT hcont
      (show ε * s ∈ Ioo _ _ by
        rw [he₀ y, he₁ y, d.axisCoord_axisPoint c b (by
          rcases forward_eq c b with h | h <;> norm_num [y, h]),
          d.axisCoord_axisPoint c b (by rcases forward_eq c b with h | h <;> norm_num [y, h])]
        have e1 : ε * -forward C y.1 y.2 = -1 := by
          rw [mul_neg]; exact neg_inj.2 hεε
        have e2 : ε * forward C y.1 y.2 = 1 := hεε
        rw [e1, e2]
        exact hmem)
    obtain ⟨s', hs', es'⟩ := hin y r hr
    have hss : s' = s := by
      have h := her
      simp only [] at h
      rw [es', d.axisCoord_axisPoint c b (Ioo_subset_Icc_self hs')] at h
      exact mul_left_cancel₀ (left_ne_zero_of_mul (hεε.trans_ne one_ne_zero)) h
    rw [hss] at es'
    obtain ⟨hcomp, m, hm⟩ := L.toPeriodOne.eq_imp _ _ _ _ (es'.trans hcurve.symm)
    rcases lt_trichotomy (V.time y + m) (V.time x) with h | h | h
    · obtain ⟨hxy, hm0⟩ := hown y x (-m) hcomp.symm
        ⟨by push_cast; linarith [(htime y).1], by
          push_cast; linarith [hr.2, ht.1, (htime x).2]⟩
      rw [hxy] at ht
      rw [neg_eq_zero.1 hm0] at hm
      push_cast at hm
      linarith [ht.1, hr.2]
    · obtain ⟨hxy, hm0⟩ := V.eq_of_time_eq (x := y) (y := x) (k := m) (k' := 0) hcomp
        (by push_cast; linarith)
      rw [← hxy] at ht
      rw [hm0] at hm
      push_cast at hm
      linarith [ht.1, hr.2]
    rcases lt_or_ge (V.time y + m) (V.time x + V.edgeLength x) with h' | h'
    · refine V.not_isDoublePoint_edge x (k := 0) (u := V.time y + m) ?_
        (hcomp ▸ V.isDoublePoint_time y m)
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    · obtain ⟨hxy, hm0⟩ := hown y nx (k x - m) ((V.comp_nextVisit x).trans hcomp.symm)
        ⟨by push_cast; linarith [hr.1, ht.2, (htime nx).1, hkδ x], by
          push_cast; linarith [(htime y).2, hkδ x]⟩
      rw [hxy] at ht
      rw [show k x = m by omega] at ht
      linarith [ht.2, hr.1]
  refine ⟨(fun t => planeHeightHomeomorph (L.toPeriodOne.shadow (V.comp x) t, (0 : ℝ))) ''
      Icc (t₁ x) (t₀ nx + k x), isPreconnected_Icc.image _
        (planeHeightHomeomorph.continuous.comp
          (((L.toPeriodOne.contDiff_shadow _).continuous).prodMk continuous_const)).continuousOn,
    ?_, ?_, ⟨t₁ x, ⟨le_rfl, horder x⟩, ?_⟩, ⟨t₀ nx + k x, ⟨horder x, le_rfl⟩, ?_⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine d.rims.symm.subset (mem_image_of_mem _ ?_)
    by_cases hbox : ∃ c, L.toPeriodOne.shadow (V.comp x) t ∈ d.box c '' square
    swap
    · refine Or.inl ⟨⟨_, ?_, hground _ t⟩, fun h => hbox (mem_iUnion.1 h)⟩
      rw [← Knot.Link.image_toPeriodOne]
      exact mem_iUnion.2 ⟨V.comp x, t, rfl⟩
    obtain ⟨c, u, hu, he⟩ := hbox
    obtain ⟨b, s, hs, hub, hcurve⟩ := d.exists_axisPoint_eq c hu he.symm
    have hint : s ∉ Ioo (-1 : ℝ) 1 := hclear t ht c u hu he.symm b s hub
    -- the ends of the axes are on the corner segments
    have hs1 : s = 1 ∨ s = -1 := by
      rcases eq_or_lt_of_le hs.1 with h | h
      · exact Or.inr h.symm
      · exact Or.inl (le_antisymm hs.2 (not_lt.1 fun h' => hint ⟨h, h'⟩))
    refine Or.inr (mem_iUnion.2 ⟨c, u, ?_, he⟩)
    rw [hub]
    cases b <;> rcases hs1 with rfl | rfl
    · exact ⟨-1, 1, Or.inr rfl, ⟨zero_le_one, le_rfl⟩, by norm_num [axisBase]⟩
    · exact ⟨1, 1, Or.inl rfl, ⟨zero_le_one, le_rfl⟩, by norm_num [axisBase]⟩
    · exact ⟨1, 0, Or.inl rfl, ⟨le_rfl, zero_le_one⟩, by norm_num [axisBase]⟩
    · exact ⟨-1, 0, Or.inr rfl, ⟨le_rfl, zero_le_one⟩, by norm_num [axisBase]⟩
  · rintro _ ⟨t, ht, rfl⟩ c hc
    simp only [(groundPoint_planeHeightHomeomorph _).1] at hc
    obtain ⟨u, hu, he⟩ := hc
    obtain ⟨b, s, -, hub, -⟩ := d.exists_axisPoint_eq c (openSquare_subset hu) he.symm
    refine hclear t ht c u (openSquare_subset hu) he.symm b s hub ?_
    rw [hub] at hu
    cases b
    exacts [hu.2, hu.1]
  · simp only []
    rw [← hground, he₁ x]
    exact congrArg (fun q => planeHeightHomeomorph (q, (0 : ℝ)))
      (groundPoint_planeHeightHomeomorph _).1
  · simp only []
    rw [← hground, show L.toPeriodOne.curve (V.comp x) (t₀ nx + k x) =
      L.toPeriodOne.curve (V.comp x) (t₀ nx) by
        simpa using (L.toPeriodOne.periodic (V.comp x)).int_mul (k x) (t₀ nx),
      ← V.comp_nextVisit x, he₀ nx]
    exact congrArg (fun q => planeHeightHomeomorph (q, (0 : ℝ)))
      (groundPoint_planeHeightHomeomorph _).1

variable {e : Fin C.numCrossings → Bool → Fin d.numDiscs}

/-- The end of an axis at a slot lies on the disc at the band end through the slot. -/
theorem slotPoint_mem_disc (he : d.IsEndDisc e) (c : Fin C.numCrossings) (b : Bool) :
    planeHeightHomeomorph (d.box c (axisBase b (forward C c b)), 0) ∈
        range (d.disc (e c (slotEndSide (C.outSlot c b)))) ∧
      planeHeightHomeomorph (d.box c (axisBase b (-forward C c b)), 0) ∈
        range (d.disc (e c (slotEndSide (C.inSlot c b)))) := by
  have h0 : ∀ σ, planeHeightHomeomorph (d.box c (bandBase (endCoord σ) 0), 0) ∈
      range (d.disc (e c σ)) := fun σ => by
    have := he c σ 0 ⟨le_rfl, zero_le_one⟩
    rwa [bandPoint_end] at this
  have h1 : ∀ σ, planeHeightHomeomorph (d.box c (bandBase (endCoord σ) 1), 0) ∈
      range (d.disc (e c σ)) := fun σ => by
    have := he c σ 1 ⟨zero_le_one, le_rfl⟩
    rwa [bandPoint_end] at this
  have a := h0 true; have b0 := h0 false; have a1 := h1 true; have b1 := h1 false
  simp only [bandBase, endCoord, if_true, Bool.false_eq_true, if_false] at a b0 a1 b1
  norm_num at a b0 a1 b1
  cases b <;> cases hp : C.isPositive c <;>
    norm_num [axisBase, forward, Canon.LinkDiagram.realSign, Canon.LinkDiagram.outSlot,
      Canon.LinkDiagram.inSlot, slotEndSide, hp] <;>
    constructor <;> assumption

/-- Ends of bands on one circle of the all-`A` state are on one disc. -/
theorem endDisc_eq_of_circleAt_eq (he : d.IsEndDisc e) {c c' : Fin C.numCrossings} {σ σ' : Bool}
    (h : C.toUnorientedDiagram.circleAt (c, if σ then 1 else 3) =
      C.toUnorientedDiagram.circleAt (c', if σ' then 1 else 3)) : e c σ = e c' σ' := by
  let U := C.toUnorientedDiagram
  let g : Fin C.numCrossings × Fin 4 → Fin d.numDiscs := fun z => e z.1 (slotEndSide z.2)
  have hout : ∀ x : Fin C.numCrossings × Bool,
      g (U.edge (x.1, C.outSlot x.1 x.2)) = g (x.1, C.outSlot x.1 x.2) := by
    intro x
    obtain ⟨S, hS, hcov, -, hx, hnx⟩ := d.exists_stretch x
    have hmem := (d.slotPoint_mem_disc he x.1 x.2).1
    have hmem' := (d.slotPoint_mem_disc he (V.nextVisit x).1 (V.nextVisit x).2).2
    rw [show U.edge (x.1, C.outSlot x.1 x.2) = _ from V.edge_outSlot x]
    by_contra hne
    set j := g (x.1, C.outSlot x.1 x.2)
    have hcl : ∀ i, IsClosed (range (d.disc i)) := fun i =>
      (isCompact_range (d.isEmbedding_disc i).continuous).isClosed
    obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 hS (range (d.disc j))
      (⋃ i ∈ {i | i ≠ j}, range (d.disc i)) (hcl j)
      ((toFinite _).isClosed_biUnion fun i _ => hcl i)
      (fun p hp => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hp)
        by_cases hij : i = j
        · exact Or.inl (hij ▸ image_subset_range _ _ hi)
        · exact Or.inr (mem_biUnion hij (image_subset_range _ _ hi)))
      ⟨_, hx, hmem⟩ ⟨_, hnx, mem_biUnion hne hmem'⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw'
    exact disjoint_left.1 (d.disjoint_disc hi) hwi hw
  have hedge : ∀ z, g (U.edge z) = g z := by
    intro z
    rcases Canon.LinkDiagram.exists_slot_eq z with ⟨b, hb⟩ | ⟨b, hb⟩
    · rw [hb]; exact hout (z.1, b)
    · obtain ⟨y, hy⟩ := V.nextVisit_injective.surjective_of_finite (Equiv.refl _) (z.1, b)
      have hzy : U.edge (y.1, C.outSlot y.1 y.2) = z := by
        rw [show U.edge (y.1, C.outSlot y.1 y.2) = _ from V.edge_outSlot y, hy, hb]
      rw [← hzy, U.edge_edge]
      exact (hout y).symm
  have harc : ∀ z, g (U.arcPartner false z) = g z := by
    rintro ⟨c₁, i⟩
    rw [Canon.UnorientedDiagram.arcPartner_false_apply]
    fin_cases i <;> rfl
  have hside : ∀ {z w}, U.side z = U.side w → g z = g w := fun {z w} hzw =>
    Canon.UnorientedDiagram.apply_eq_of_side_eq hzw fun v _ => by
      rw [Canon.UnorientedDiagram.nextSlot_apply, harc, hedge]
  have hg : ∀ c₁ σ₁, g (c₁, if σ₁ then 1 else 3) = e c₁ σ₁ := fun c₁ σ₁ => by
    cases σ₁ <;> rfl
  rw [← hg c σ, ← hg c' σ']
  rcases Canon.UnorientedDiagram.circleAt_eq_iff.1 h with h | h
  · exact (hside h).symm
  · rw [← hedge (c, _)]
    exact (hside h).symm

end SkeinStructure.StateSurface.Drawing
