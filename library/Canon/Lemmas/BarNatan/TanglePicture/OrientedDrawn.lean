/-
Every record of an oriented tangle diagram draws one.
-/
import Canon.Lemmas.BarNatan.TanglePicture.DirectedAxes

/-!
# Records draw oriented tangle diagrams

## Main results

* `BarNatan.OrientedTangleDiagram.exists_draws`
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan

variable {s : List Bool}

namespace HoledDisc

variable {ι : Type} [Fintype ι] {H : HoledDisc ι} {C C' : Set ℂ}

theorem spread_inter : H.spread C ∩ H.spread C' = H.spread (C ∩ C') := by
  ext z
  simp only [spread, mem_inter_iff, mem_ofPred_eq]
  tauto

theorem spread_sdiff : H.spread C \ H.spread C' = H.spread (C \ C') := by
  ext z
  simp only [spread, Set.mem_sdiff, mem_ofPred_eq]
  tauto

/-- A connected set of the surface stays connected when it is prolonged into the holes. -/
theorem isConnected_spread (hC : C ⊆ H.surface) (h : IsConnected C) : IsConnected (H.spread C) := by
  obtain ⟨z, hz⟩ := h.nonempty
  have hz' := subset_spread hC hz
  rw [← h.isPreconnected.connectedComponentIn (retract_eq (hC hz) ▸ hz),
    ← connectedComponentIn_spread hC hz']
  exact isConnected_connectedComponentIn_iff.2 hz'

end HoledDisc

/-- A drawing of a record whose parts are numbered as the record says is directed as the record
says. -/
theorem OrientedTangleDiagram.exists_picture_of_isNumbering {T : OrientedTangleDiagram s}
    {P : T.toTangleDiagram.Drawing} {L : Fin T.arcs.loops → Set ℂ} {R : Fin T.regions → Set ℂ}
    (h : P.IsNumbering T.toTangleDiagram.outside L R) :
    ∃ D : OrientedTanglePicture s, P.picture = D.toTanglePicture ∧
      (∀ x, T.start x ↔ ∀ᶠ z in P.tip x, z ∈ D.starts) ∧
        ∀ l, R (T.left l) ⊆ inside (L l) ↔ L l ∈ D.counterclockwise := by
  obtain ⟨δ, hδ⟩ := P.exists_hasCollar
  set M : Set ℂ := P.mark '' {x | T.start x} with hM
  have hmark : ∀ x, P.mark x ∈ M ↔ T.start x := fun x => P.mark_injective.mem_set_image
  have hmark' : ∀ x, P.mark x ∈ P.spread M ↔ T.start x := fun x => by
    rw [HoledDisc.mem_spread_iff (P.range_circleMap_subset_surface _ (P.mark_mem x)), hmark]
  have hout : ∀ q, P.mark (.inl q) = Circle.exp (markAngle s.length q) := fun q => by
    have h1 : P.angle (.inl q) = markAngle s.length q := P.isCollared.angle_eq none q
    rw [ArcPicture.mark, h1]
    simp [HoledDisc.point, ArcDiagram.circle, P.isCollared.start_none]
  refine ⟨{ P.picture with
    starts := P.spread M
    counterclockwise := L '' {l | R (T.left l) ⊆ inside (L l)}
    exists_directed_axes := ?_
    exists_ends := ⟨markAngle s.length, strictMono_markAngle _, fun q => ⟨markAngle_mem q, ?_, ?_⟩⟩
    closed_or_directed := fun A hA => ?_
    counterclockwise_subset := ?_ }, rfl, fun x => ?_, fun l => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact exists_directed_axes P c
  · exact ((TangleDiagram.Drawing.curve_inter_sphere hδ).symm.subset ⟨q, rfl⟩).1
  · rw [← hout, hmark', T.start_outer]
  · obtain ⟨B, hB, rfl⟩ := TangleDiagram.Drawing.mem_pieces_iff.1 hA
    have hBs := (subset_sUnion_of_mem hB).trans P.sUnion_arcs_subset
    refine (P.closed_or_ends B hB).imp (fun h1 => ?_) fun ⟨x, y, hxy, hin⟩ => ?_
    · rw [HoledDisc.spread_eq h1.2]
      exact h1.1
    have key : ∀ {x y}, IsArc B (P.mark x) (P.mark y) → B \ {P.mark x, P.mark y} ⊆ P.inner →
        T.start x → ¬T.start y →
          IsConnected (P.spread B ∩ P.spread M) ∧ IsConnected (P.spread B \ P.spread M) :=
      fun {x y} hxy hin hx hy => by
        have h1 : B ∩ M = {P.mark x} := by
          ext z
          constructor
          · rintro ⟨hz, x', hx', rfl⟩
            by_contra hne
            refine disjoint_left.1 (P.disjoint_inner_range _) (hin ⟨hz, ?_⟩) (P.mark_mem x')
            rintro (h1 | h1)
            exacts [hne h1, hy (P.mark_injective h1 ▸ hx')]
          · rintro rfl
            exact ⟨hxy.left_mem, mem_image_of_mem _ hx⟩
        rw [HoledDisc.spread_inter, HoledDisc.spread_sdiff, ← sdiff_self_inter, h1]
        exact ⟨HoledDisc.isConnected_spread (singleton_subset_iff.2 (hBs hxy.left_mem))
          isConnected_singleton, HoledDisc.isConnected_spread (sdiff_subset.trans hBs)
            ⟨⟨_, hxy.right_mem, hxy.ne.symm⟩, hxy.symm.isPreconnected_diff_right⟩⟩
    obtain ⟨B', hB', hxB'⟩ := h.pair x
    have h1 : T.start y = !T.start x := by
      rw [ArcPicture.partner_unique hB hB' hxy hxB']
      exact T.start_pair x
    by_cases h2 : T.start x
    · exact key hxy hin h2 (by rw [h1, h2]; decide)
    · exact key hxy.symm (by rwa [pair_comm]) (by rw [h1, eq_false_of_ne_true h2]; rfl) h2
  · rintro _ ⟨l, -, rfl⟩
    obtain ⟨hA, hJ⟩ := h.closed_arcs.mapsTo (mem_univ l)
    exact ⟨TangleDiagram.Drawing.mem_pieces_iff.2 ⟨L l, hA,
      HoledDisc.spread_eq (ArcPicture.subset_inner_of_isJordanCurve hA hJ)⟩, hJ⟩
  · rcases x with q | ⟨c, q⟩
    · exact (hmark' _).symm.trans eventually_pure.symm
    have h1 : ∀ r ∈ Ioo (0 : ℝ) 1, P.coord c (r * Circle.exp (markAngle 4 q)) ∈ P.spread M ↔
        T.start (.inr ⟨c, q⟩) := fun r hr => by
      have hn : ‖(r * Circle.exp (markAngle 4 q) : ℂ)‖ = r := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      rw [HoledDisc.coord_mem_spread_iff c (norm_pos_iff.1 (hn.symm ▸ hr.1)) (hn.trans_le hr.2.le),
        hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.1.ne'), ← P.point_eq_coord,
        ← TangleDiagram.Drawing.mark_eq_point, hmark]
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    refine ⟨fun h3 => eventually_map.2 (h2.mono fun r hr => (h1 r hr).2 h3), fun h3 => ?_⟩
    obtain ⟨r, hr, hr'⟩ := ((eventually_map.1 h3).and h2).exists
    exact (h1 r hr').1 hr
  · exact ((injOn_univ.1 h.closed_arcs.injOn).mem_set_image
      (s := {l | R (T.left l) ⊆ inside (L l)})).symm

/-- **Every record draws an oriented tangle diagram.** -/
theorem OrientedTangleDiagram.exists_draws (T : OrientedTangleDiagram s) : ∃ D, T.Draws D := by
  obtain ⟨P⟩ : Nonempty T.toTangleDiagram.Drawing := PlanarArcDiagram.nonempty_drawing _
  obtain ⟨L, R, h⟩ := P.isRecord
  obtain ⟨D, hD⟩ := exists_picture_of_isNumbering h
  exact ⟨D, P, hD.1, hD.2.1, L, R, h, hD.2.2⟩

end BarNatan
