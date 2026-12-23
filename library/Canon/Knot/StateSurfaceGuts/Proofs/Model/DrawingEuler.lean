/-
The Euler characteristic of an all-A state surface less its link, and of its coverings.
-/
import Canon.Knot.StateSurface.Proofs.CrossinglessDiagram
import Canon.Knot.StateSurface.Proofs.Injective.DiscCircles
import Canon.Knot.StateSurface.Proofs.Injective.Pi1
import Canon.Knot.StateSurface.Proofs.SurfaceConnected
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Lemmas.SkeinStructure.Guts.GraphCoverEuler

/-!
# The Euler characteristic of an all-`A` state surface

An all-`A` state surface less its link is covered along the state graph: the piece of a circle is
its disc with the nearer halves of the bands at it, the gate of a crossing is the middle of its
band. So a covering of it with `k` sheets has Euler characteristic `k` times the number of circles
less the number of crossings.

## Main results

* `SkeinStructure.StateSurface.exists_eulerCharacteristic_covering_surface`
-/

open scoped Manifold
open Set Metric Topology AlgebraicTopology

noncomputable section

namespace SkeinStructure.StateSurface

namespace Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {e : Fin C.numCrossings → Bool → Fin d.numDiscs}

/-- The middle of a band is contractible. -/
theorem contractibleSpace_gateSet (e : Fin C.numCrossings → Bool → Fin d.numDiscs)
    (c : Fin C.numCrossings) :
    ContractibleSpace ↥(Subtype.val ⁻¹' d.gateSet c : Set ↥(F \ L.carrier)) := by
  have hsub : Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1 ⊆ bandRect :=
    prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))
      Ioo_subset_Icc_self
  have : CompactSpace ↥bandRect :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hemb : IsEmbedding fun w : ↥(Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) =>
      d.bandPoint c w :=
    (Continuous.isClosedEmbedding (f := fun w : ↥bandRect => d.bandPoint c w)
      ((d.continuous_bandPoint c).comp continuous_subtype_val)
      fun a b h => Subtype.ext (bandPoint_inj a.2 b.2 h).2).isEmbedding.comp
      (IsEmbedding.inclusion hsub)
  have : ContractibleSpace ↥(Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).contractibleSpace
      ⟨(0, 1 / 2), by norm_num, by norm_num⟩
  let g : ↥(Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) → ↥(F \ L.carrier) := fun w =>
    ⟨d.bandPoint c w, (gateSet_subset (e := e) c true (mem_image_of_mem _ w.2)).1⟩
  have hg : IsEmbedding g := hemb.codRestrict _ _
  have hrange : range g = Subtype.val ⁻¹' d.gateSet c := by
    ext q
    exact ⟨fun ⟨w, hw⟩ => ⟨w.1, w.2, congrArg Subtype.val hw⟩,
      fun ⟨w, hw, hq⟩ => ⟨⟨w, hw⟩, Subtype.ext hq⟩⟩
  rw [← hrange]
  exact hg.toHomeomorph.symm.contractibleSpace

/-- The middle of a band is open in the surface less the link. -/
theorem isOpen_gateSet (he : d.IsEndDisc e) (c : Fin C.numCrossings) :
    IsOpen (Subtype.val ⁻¹' d.gateSet c : Set ↥(F \ L.carrier)) := by
  let B : Fin C.numCrossings → Set (ℝ × ℝ) := fun c' =>
    bandRect ∩ {w | c' = c → (1 / 2 : ℝ) ≤ |w.1|}
  let K := (⋃ j, range (d.disc j)) ∪ ⋃ c', d.bandPoint c' '' B c'
  have hK : IsClosed K := by
    refine (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (d.isEmbedding_disc j).continuous).isClosed).union
        (isClosed_iUnion_of_finite fun c' => ?_)
    refine (((isCompact_Icc.prod isCompact_Icc).inter_right ?_).image
      (d.continuous_bandPoint c')).isClosed
    by_cases h : c' = c
    · simpa [h] using isClosed_le continuous_const (continuous_fst (X := ℝ) (Y := ℝ)).abs
    · simp [h]
  suffices h : ∀ p ∈ F \ L.carrier, p ∈ d.gateSet c ↔ p ∉ K by
    rw [show (Subtype.val ⁻¹' d.gateSet c : Set ↥(F \ L.carrier)) = Subtype.val ⁻¹' Kᶜ from
      Set.ext fun p => h p.1 p.2]
    exact hK.isOpen_compl.preimage continuous_subtype_val
  rintro p ⟨hpF, hpL⟩
  constructor
  · rintro ⟨w, ⟨⟨s0, s1⟩, u0, u1⟩, rfl⟩ (hK | hK)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hK
      obtain ⟨σ, hs, -⟩ :=
        exists_end_of_mem_disc he (w := w) ⟨⟨by linarith, by linarith⟩, u0.le, u1.le⟩ hj
      cases σ <;> simp only [endCoord, if_true, Bool.false_eq_true, if_false] at hs <;> linarith
    · obtain ⟨c', v, ⟨hv, hB⟩, hvw⟩ := mem_iUnion.1 hK
      obtain ⟨rfl, rfl⟩ := bandPoint_inj hv ⟨⟨by linarith, by linarith⟩, u0.le, u1.le⟩ hvw
      exact (abs_lt.2 ⟨s0, s1⟩).not_ge (hB rfl)
  · intro h
    rw [d.surface_eq_union_band] at hpF
    rcases hpF with hp | hp
    · exact absurd (Or.inl hp) h
    · obtain ⟨c', w, hw, rfl⟩ := mem_iUnion.1 hp
      have hc : c' = c := by
        by_contra hne
        exact h (Or.inr (mem_iUnion.2 ⟨c', w, ⟨hw, fun h => absurd h hne⟩, rfl⟩))
      subst hc
      have hs : |w.1| < 1 / 2 := not_le.1 fun hle =>
        h (Or.inr (mem_iUnion.2 ⟨c', w, ⟨hw, fun _ => hle⟩, rfl⟩))
      have hu : w.2 ≠ 0 ∧ w.2 ≠ 1 := not_or.1 (mt (bandPoint_mem_carrier_iff hw).2 hpL)
      exact ⟨w, ⟨abs_lt.1 hs, hw.2.1.lt_of_ne hu.1.symm, hw.2.2.lt_of_ne hu.2⟩, rfl⟩

/-- The middles of two bands are disjoint. -/
theorem disjoint_gateSet {c c' : Fin C.numCrossings} (h : c ≠ c') :
    Disjoint (d.gateSet c) (d.gateSet c') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, ⟨⟨s0, s1⟩, u0, u1⟩, rfl⟩ ⟨v, ⟨⟨t0, t1⟩, v0, v1⟩, hv⟩
  exact h (bandPoint_inj ⟨⟨by linarith, by linarith⟩, u0.le, u1.le⟩
    ⟨⟨by linarith, by linarith⟩, v0.le, v1.le⟩ hv.symm).1

/-- With a band, every disc of a connected surface is at the end of a band. -/
theorem exists_endDisc_eq [PreconnectedSpace ↥(F \ L.carrier)] (he : d.IsEndDisc e)
    (c₀ : Fin C.numCrossings) (j : Fin d.numDiscs) : ∃ c σ, e c σ = j := by
  by_contra h
  push Not at h
  let Pj : Set ↥(F \ L.carrier) := Subtype.val ⁻¹' d.pieceSet e j
  let R : Set ↥(F \ L.carrier) := ⋃ i ∈ {i | i ≠ j}, Subtype.val ⁻¹' d.pieceSet e i
  obtain ⟨q, -, hqj, hqR⟩ := isPreconnected_univ Pj R (isOpen_pieceSet he j)
    (isOpen_biUnion fun i _ => isOpen_pieceSet he i)
    (fun q _ => by
      obtain ⟨i, hi⟩ := d.exists_mem_pieceSet e q.2.1
      by_cases hij : i = j
      exacts [Or.inl (show q.1 ∈ d.pieceSet e j from hij ▸ hi), Or.inr (mem_biUnion hij hi)])
    ⟨⟨_, disc_zero_mem j⟩, trivial, Or.inl (mem_range_self _)⟩
    ⟨⟨_, disc_zero_mem (e c₀ true)⟩, trivial,
      mem_biUnion (h c₀ true) (Or.inl (mem_range_self _))⟩
  obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 hqR
  obtain ⟨c, -, hc | hc⟩ :=
    exists_gateSet_of_mem_pieceSet he (show i ≠ j from hi) q.2.2 hqi hqj
  exacts [h c false hc.2, h c true hc.1]

end Drawing

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- In a connected code with crossings the discs at the ends of the bands are as many as the
circles of the all-`A` state. -/
theorem numDiscs_eq_natCard_circle (hc : P.IsConnected) (hn : P.numCrossings ≠ 0)
    [PreconnectedSpace ↥(F \ L.carrier)] {V : (P.toLinkDiagram o).Visits L.toPeriodOne}
    {d : Drawing L F V} {e : Fin (P.toLinkDiagram o).numCrossings → Bool → Fin d.numDiscs}
    (he : d.IsEndDisc e) :
    d.numDiscs = Nat.card (P.Circle fun _ : Fin P.numCrossings => false) := by
  have hfree : ∀ i, ∃ x, V.comp x = i := exists_comp_eq_of_isConnected hc hn V
  let slot : Fin P.numCrossings × Bool → Fin P.numCrossings × Fin 4 := fun x =>
    (x.1, if x.2 then 1 else 3)
  let f : Fin P.numCrossings × Bool → Fin d.numDiscs := fun x => e x.1 x.2
  let g : Fin P.numCrossings × Bool → P.Circle (fun _ : Fin P.numCrossings => false) := fun x =>
    P.dartCircle (fun _ => false) (P.slotDart o (slot x))
  have hfg : ∀ x y, f x = f y ↔ g x = g y := fun x y =>
    Iff.trans ⟨fun h => d.circleAt_eq_of_isEndDisc he hfree h,
      fun h => d.endDisc_eq_of_circleAt_eq he h⟩ (circleAt_eq_iff_dartCircle (slot x) (slot y))
  have hf : Function.Surjective f := fun j => by
    obtain ⟨c, σ, h⟩ := Drawing.exists_endDisc_eq he ⟨0, Nat.pos_of_ne_zero hn⟩ j
    exact ⟨(c, σ), h⟩
  have hg : Function.Surjective g := by
    have hloops : P.loops = 0 := by
      rcases hc with ⟨h, -⟩ | ⟨h, -⟩
      exacts [absurd h hn, h]
    rintro (⟨δ, hδ⟩ | l)
    swap
    · exact (hloops ▸ l).elim0
    obtain ⟨⟨c, s⟩, hs⟩ := (P.slotDart o).surjective δ
    refine ⟨(c, Drawing.slotEndSide s), ?_⟩
    have key : (P.toLinkDiagram o).circleAt (slot (c, Drawing.slotEndSide s)) =
        (P.toLinkDiagram o).circleAt (c, s) := by
      have h : (P.toLinkDiagram o).circleAt (c, ![1, 0, 3, 2] s) =
          (P.toLinkDiagram o).circleAt (c, s) :=
        (congrArg _ (Canon.UnorientedDiagram.arcPartner_false_apply
          (D := (P.toLinkDiagram o).toUnorientedDiagram) c s).symm).trans
          (Canon.UnorientedDiagram.circleAt_arcPartner
            (D := (P.toLinkDiagram o).toUnorientedDiagram) (c, s))
      fin_cases s
      exacts [h, rfl, h, rfl]
    refine ((circleAt_eq_iff_dartCircle (slot (c, Drawing.slotEndSide s)) (c, s)).1 key).trans ?_
    rw [hs]
    exact congrArg Sum.inl (Subtype.ext ((P.circleRoot_eq_self_iff _ δ).2 hδ))
  rw [← Nat.card_fin d.numDiscs, ← Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf),
    ← Nat.card_congr (Setoid.quotientKerEquivOfSurjective g hg),
    show Setoid.ker f = Setoid.ker g from Setoid.ext hfg]

/-- **The Euler characteristic of coverings of the surface.** A covering with `k` sheets of an
all-`A` state surface of a connected adequate code, less the link, has Euler characteristic `k`
times the number of circles less the number of crossings. -/
theorem exists_eulerCharacteristic_covering_surface (hD : P.Presents o D) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (hF : D.IsAllAStateSurface L F) {Y : Type} [TopologicalSpace Y]
    {q : Y → ↥(Knot.stereoInv '' F \ L.toSphere.carrier)} (hq : IsCoveringMap q) {k : ℕ}
    (hk : ∀ x, Nat.card (q ⁻¹' {x}) = k) (hk0 : k ≠ 0) :
    ∃ M, IsHomologyFinite Y M ∧ eulerCharacteristic Y =
      k * ((Nat.card (P.Circle fun _ : Fin P.numCrossings => false) : ℤ) - P.numCrossings) := by
  by_cases hn : P.numCrossings = 0
  · have := contractibleSpace_diff_of_crossingless hD hc hn hF
    obtain ⟨h1, h2⟩ := GraphEuler.isHomologyFinite_covering_of_contractible hq hk hk0
    refine ⟨1, h1, h2.trans ?_⟩
    have hcard : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) = 1 := by
      rcases hc with ⟨-, hl⟩ | ⟨-, hconn⟩
      · have : IsEmpty P.Dart := ⟨fun δ => by
          have := δ.1
          rw [Diagram.PD.Crossing, hn] at this
          exact this.elim0⟩
        have : IsEmpty {δ : P.Dart //
            P.IsFirstOnCircle (fun _ : Fin P.numCrossings => false) δ} :=
          ⟨fun δ => IsEmpty.false δ.1⟩
        show Nat.card ({δ : P.Dart // P.IsFirstOnCircle _ δ} ⊕ Fin P.loops) = 1
        simp [hl]
      · exact Fin.elim0 (hn ▸ hconn.nonempty.some)
    rw [hcard, hn]
    simp
  · have hA' := (Diagram.PD.isAAdequate_toLinkDiagram_iff P o).2 hA
    obtain ⟨V, ⟨d⟩⟩ := nonempty_drawing hD hF
    have hfree : ∀ i, ∃ x, V.comp x = i := exists_comp_eq_of_isConnected hc hn V
    obtain ⟨e, he⟩ := d.exists_isEndDisc
    have hne := fun c => Drawing.endDisc_ne d he hfree hA' c
    have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_diff_carrier hD hc hF).1
    let h : ↥(F \ L.carrier) ≃ₜ ↥(Knot.stereoInv '' F \ L.toSphere.carrier) :=
      (Knot.isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage _).trans
        (Homeomorph.setCongr (by
          rw [Knot.Link.carrier_toSphere, image_sdiff Knot.stereoInv_injective]))
    have hpiece : ∀ j, ContractibleSpace
        ↥(Subtype.val ⁻¹' d.pieceSet e j : Set ↥(F \ L.carrier)) := fun j => by
      have := Drawing.contractibleSpace_pieceSet he hne j
      exact ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr (by
        rw [image_preimage_eq_inter_range, Subtype.range_coe]))).contractibleSpace
    obtain ⟨M, h1, h2⟩ := GraphEuler.exists_eulerCharacteristic_covering
      (hq.homeomorph_comp h.symm) (k := k)
      (fun x => by rw [preimage_comp, ← h.image_eq_preimage_symm, image_singleton, hk])
      hk0 (src := (e · true)) (tgt := (e · false))
      (fun j => Drawing.isOpen_pieceSet he j) (fun c => Drawing.isOpen_gateSet he c) hpiece
      (fun c => Drawing.contractibleSpace_gateSet e c)
      (fun x => d.exists_mem_pieceSet e x.2.1) hne
      (fun c x hx => ⟨(Drawing.gateSet_subset c true hx).2, (Drawing.gateSet_subset c false hx).2⟩)
      (fun c c' hcc => (Drawing.disjoint_gateSet hcc).preimage _)
      fun i j x hij hi hj => Drawing.exists_gateSet_of_mem_pieceSet he hij x.2.2 hi hj
    refine ⟨M, h1, h2.trans ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, numDiscs_eq_natCard_circle hc hn he]
    rfl

end SkeinStructure.StateSurface

end
