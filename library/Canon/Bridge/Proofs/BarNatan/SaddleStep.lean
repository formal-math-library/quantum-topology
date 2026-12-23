/-
The reading of a saddle.
-/
import Canon.Bridge.Proofs.BarNatan.ActLoop
import Canon.Bridge.Proofs.BarNatan.BirthStep
import Canon.Bridge.Proofs.BarNatan.SaddleRelabelling
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DiagonalChainMaps

/-!
# Saddles

A saddle in a hole is read on the codes as a saddle along a band followed by a relabelling.

## Main results

* `BarNatan.MovieStep.hasReading_saddle`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Canon.LinkHomology

open CategoryTheory Canon.BarNatan

variable {D E : LinkDiagram} {band : D.SaddleBand}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hS : (VirtualTangleDiagram.ofLinkDiagram (D.saddle band)).IsPlanar)
  (hE : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar) (M : (D.saddle band).Relabelling E)

/-- The links of a saddle followed by a relabelling. -/
def saddleLink (p : MarkedPoint D.toUnorientedDiagram) (q : MarkedPoint E.toUnorientedDiagram) :
    Prop :=
  ∃ q₀, (q₀ = band.point p ∨ ((p = band.ends.1 ∨ p = band.ends.2) ∧
    (q₀ = band.newEnds.1 ∨ q₀ = band.newEnds.2))) ∧ q = M.point q₀

/-- The entries of a saddle followed by a relabelling that keeps the order of the crossings. -/
theorem saddleEntry_comp_relabelEntry (hM : StrictMono M.crossing)
    (S : Finset (Fin D.numCrossings)) (S₂ : Finset (Fin D.numCrossings)) :
    MovieStep.relabelEntry ℤ hD hD (identityRelabelling D) S
          (S.image (identityRelabelling D).crossing) ≫
        MovieStep.saddleEntry ℤ hD band hS (S.image (identityRelabelling D).crossing) S₂ ≫
          MovieStep.relabelEntry ℤ hS hE M S₂ (S₂.image M.crossing) =
      if S₂.image M.crossing = S.image M.crossing then
        pointSurface ℤ hD hE S (S₂.image M.crossing) (saddleLink M)
      else 0 := by
  classical
  rw [MovieStep.relabelEntry_image, MovieStep.relabelEntry_image,
    inversionsOn_of_strictMono (e := M.crossing) hM,
    inversionsOn_of_strictMono (e := (identityRelabelling D).crossing) strictMono_id, pow_zero,
    one_smul, one_smul]
  unfold MovieStep.saddleEntry
  by_cases h : S₂ = S
  · subst h
    rw [if_pos rfl, if_pos (show S₂ = S₂.image (identityRelabelling D).crossing from
      Finset.image_id.symm)]
    refine (congrArg (pointSurface ℤ hD hD _ _ _ ≫ ·)
      (pointSurface_comp_relabel ℤ hD hS hE M _ _ _ _)).trans ?_
    rw [relabel_comp_pointSurface]
    congr 1
    funext p q
    rcases p with x | k <;>
      simp [saddleLink, identityRelabelling, LinkDiagram.Relabelling.point] <;> exact Iff.rfl
  · rw [if_neg fun e => h (Finset.image_injective M.crossing.injective e),
      if_neg fun e : S₂ = S.image (identityRelabelling D).crossing => h (e.trans Finset.image_id),
      Limits.zero_comp, Limits.comp_zero]

include M in
/-- A saddle is planar when a code that relabels it is. -/
theorem isPlanar_saddle_of_relabelling (hE' : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar) :
    (VirtualTangleDiagram.ofLinkDiagram (D.saddle band)).IsPlanar :=
  (UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (VirtualTangleDiagram.ofLinkDiagram (D.saddle band)).toUnorientedVirtualTangleDiagram)).1
      ((Canon.LinkDiagram.Relabelling.between (identityRelabelling (D.saddle band)) M).isPlanar
        (isPlanar_of_ofLinkDiagram hE'))

end Canon.LinkHomology

namespace BarNatan.OrientedPlanarArcCode

open OrientedTangleDiagram (flat turnback)
open ArcDiagram CategoryTheory
open OrientedTangleDiagram (codeEntry)
open Canon.LinkHomology (MarkedPoint pointSurface saddleLink closedCircleOf_samePlace)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

variable {d : ℕ} {a : Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString (flatEnds a) ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (flat a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (flat a) T))) ≃
    D.SeamLoop (withActive (flat a) T))
  (hJ : D.IsRegionGluing (withActive (flat a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (turnback a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (turnback a) T))) ≃
    D.SeamLoop (withActive (turnback a) T))
  (hJ' : D.IsRegionGluing (withActive (turnback a) T) J')

section

variable {s₀ : List Bool} {ss₀ : Fin d → List Bool}
  (D₀ : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss₀) [])
  {L L' : OrientedTangleDiagram s₀} (T₀ : ∀ j, OrientedTangleDiagram (ss₀ j))
  {m₀ : ℕ} (K : D₀.PieceRegion (withActive L T₀) → Fin m₀)
  (μ : Fin (Fintype.card (D₀.SeamLoop (withActive L T₀))) ≃ D₀.SeamLoop (withActive L T₀))
  (hK : D₀.IsRegionGluing (withActive L T₀) K)
  {m₁ : ℕ} (K' : D₀.PieceRegion (withActive L' T₀) → Fin m₁)
  (μ' : Fin (Fintype.card (D₀.SeamLoop (withActive L' T₀))) ≃ D₀.SeamLoop (withActive L' T₀))
  (hK' : D₀.IsRegionGluing (withActive L' T₀) K')

/-- Beside a hole without crossings, an entry between states that differ at a crossing is zero. -/
theorem actEntry_eq_zero_of_image_ne (hn : L.numCrossings = L'.numCrossings)
    (hL : L.numCrossings = 0)
    (f : ∀ (x : L.State) (x' : L'.State), Cob3l.of (L.smoothing x) ⟶ Cob3l.of (L'.smoothing x'))
    (s : (D₀.composite (withActive L T₀) K μ hK).State)
    (t : (D₀.composite (withActive L' T₀) K' μ' hK').State)
    (hst : (D₀.composite (withActive L' T₀) K' μ' hK').stateSet t ≠
      ((D₀.composite (withActive L T₀) K μ hK).stateSet s).image
        (actCrossingEquiv (L := L) (L' := L') T₀ hn)) :
    D₀.actEntry f T₀ K μ hK K' μ' hK' s t = 0 := by
  obtain ⟨j, hj⟩ := exists_pieceState_succ_ne D₀ T₀ K μ hK K' μ' hK' s t hn hL
    fun ha => hst (OrientedTangleDiagram.image_stateSet_eq_iff.2 ha)
  exact D₀.actEntry_eq_zero_of_ne f T₀ K μ hK K' μ' hK' s t hj

end

/-! ### Colours -/

/-- The ends of the hole have one colour on their left. -/
theorem leftColour_portPoint_eq (k n : Fin 4) :
    (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ k) =
        (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ n) := by
  have hc : ∀ i, (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ i) =
      (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ (3 - i)) :=
      fun i =>
    (D.composite (withActive (flat a) T) J ν hJ).isLeftColouring_leftColour.eq_of_samePlace
      ((D.samePlace_placePoint_iff _ J ν hJ _ _).2 (D.onX_arc T i))
  have h01 : (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ 0) =
      (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ 1) := by
    have hflip : ∀ i : Fin 4, (D.composite (withActive (flat a) T) J ν hJ).regionColour
        (J (Sum.inr ⟨0, (flat a).region (Sum.inl (3 - i))⟩)) =
        !(D.composite (withActive (flat a) T) J ν hJ).regionColour
          (J (Sum.inr ⟨0, (flat a).region (Sum.inl i)⟩)) := fun i => by
      rw [← flat_pair]
      exact D.regionColour_flip_piece (withActive (flat a) T) J ν hJ 0
        (Sum.inl i)
    have key : ∀ i : Fin 4,
        (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ i) =
        if (flatEnds a).get i then
          (D.composite (withActive (flat a) T) J ν hJ).regionColour
            (J (Sum.inr ⟨0, (flat a).region (Sum.inl (3 - i))⟩))
        else (D.composite (withActive (flat a) T) J ν hJ).regionColour
          (J (Sum.inr ⟨0, (flat a).region (Sum.inl i)⟩)) := by
      intro i
      rw [portPoint, D.leftColour_placePoint, endPlace_port]
      unfold arcSides
      rw [show substArc D.toPlanarArcCode.toArcDiagram
          (fun j => (withActive (flat a) T j).arcs)
          (Sum.inr ⟨0, Sum.inl i⟩) = Sum.inr ⟨0, Sum.inl (3 - i : Fin 4)⟩ from
        congrArg (fun e => (Sum.inr ⟨0, e⟩ : Place (withActive (flat a) T)))
          (flat_pair i)]
      show (D.composite (withActive (flat a) T) J ν hJ).regionColour
          (if (flatEnds a).get i then _ else _ : Fin m × Fin m).2 = _
      split <;> rfl
    rw [key, key]
    have h0 := hflip 0
    have h2 := hflip 2
    revert h0 h2
    cases a
    · exact fun _ _ => rfl
    · exact fun h0 h2 => h0.trans h2.symm
  have hall : ∀ i,
      (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ i) =
      (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ 0) := by
    intro i
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ 3 - i = 0 ∨ 3 - i = 1) i with
      rfl | rfl | e | e
    · rfl
    · exact h01.symm
    · rw [hc i, e]
    · rw [hc i, e]
      exact h01.symm
  rw [hall k, hall n]

variable {b : (D.composite (withActive (flat a) T) J ν
    hJ).linkCode.SaddleBand} {k₁ k₂ l₁ l₂ : Fin 4}
  (h : D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂)

theorem leftColour_side (k : Fin 4) (l : Fin 4) :
    (D.composite (withActive (turnback a) T) J' ν' hJ').leftColour (D.portPoint T J' ν' hJ' l) =
        (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ k) := by
  have hY := (D.composite (withActive (turnback a) T) J' ν'
      hJ').isLeftColouring_leftColour.eq_of_samePlace
    ((D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2
      (D.onCurve_portEnd (L := turnback a) T l))
  have hX := (D.composite (withActive (flat a) T) J ν hJ).isLeftColouring_leftColour.eq_of_samePlace
    ((D.samePlace_placePoint_iff _ J ν hJ _ _).2
      (D.onCurve_portEnd (L := flat a) T l))
  exact hY.symm.trans ((D.leftColour_placePoint_inl_eq T J ν hJ J' ν' hJ' _).trans
    (hX.trans (D.leftColour_portPoint_eq T J ν hJ l k)))

include h

theorem compat_saddle :
    (Canon.LinkHomology.MovieStep.saddle _ b).Compat
    (D.composite (withActive (flat a) T) J ν hJ).leftColour
    fun q => (D.composite (withActive (turnback a) T) J' ν' hJ').leftColour (h.relabelling.point q)
        := by
  have hX := (D.composite (withActive (flat a) T) J ν hJ).isLeftColouring_leftColour
  have hY := (D.composite (withActive (turnback a) T) J' ν' hJ').isLeftColouring_leftColour
  have hside : ∀ e, (e = b.newEnds.1 ∨ e = b.newEnds.2) →
      (D.composite (withActive (turnback a) T) J' ν' hJ').leftColour (h.relabelling.point e) =
          (D.composite (withActive (flat a) T) J ν hJ).leftColour (D.portPoint T J ν hJ k₁) := by
    rintro e (rfl | rfl)
    · exact (hY.eq_of_samePlace h.samePlace_fst_side).trans
        (D.leftColour_side T J ν hJ J' ν' hJ' k₁ l₁)
    · exact (hY.eq_of_samePlace h.samePlace_snd_side).trans
        (D.leftColour_side T J ν hJ J' ν' hJ' k₁ l₂)
  refine ⟨fun p => ?_, ?_, (hside _ (.inl rfl)).trans (hside _ (.inr rfl)).symm⟩
  · show (D.composite (withActive (turnback a) T) J' ν' hJ').leftColour
      (h.relabelling.point (b.point p)) = (D.composite (withActive (flat a) T) J ν hJ).leftColour p
    rcases p with x | n
    · exact (congrArg _ (h.point_inl x)).trans
        (D.leftColour_crossing (L := flat a)
        (L' := turnback a) T J ν hJ J' ν' hJ' (numCrossings_flat_turnback a) rfl x)
    · by_cases hn : b.ends.1 = .inr n ∨ b.ends.2 = .inr n
      · obtain ⟨k, hk⟩ := (h.ends_iff n).1 hn
        rw [b.point_of_ends hn, ← hk, hside _ (.inl rfl)]
        exact D.leftColour_portPoint_eq T J ν hJ _ _
      · obtain ⟨n', hn'⟩ := D.exists_actLoop (L := flat a)
          (L' := turnback a) T J ν hJ J' ν' hJ' rfl rfl rfl (n := n)
          fun k e => hn ((h.ends_iff n).2 ⟨k, e⟩)
        exact (congrArg _ (h.point_of_actLoop hn')).trans
          (D.leftColour_actLoop T J ν hJ J' ν' hJ' hn')
  · exact ((hX.eq_of_samePlace h.fst_end).trans (D.leftColour_portPoint_eq T J ν hJ k₁ k₂)).trans
      (hX.eq_of_samePlace h.snd_end).symm

/-! ### Relations -/

theorem ends_onEdge_iff (x :
    Fin (D.composite (withActive (flat a) T) J ν hJ).numCrossings × Fin 4) :
    ((D.composite (withActive (flat a) T) J ν hJ).linkCode.OnEdge b.ends.1 x ∨
        (D.composite (withActive (flat a) T) J ν hJ).linkCode.OnEdge b.ends.2 x) ↔
      ∃ k, D.OnCurve (withActive (flat a) T)
        (endPlace T (flat a) (port T k))
        (D.slotPlace (withActive (flat a) T) J ν hJ x) := by
  have hiff : ∀ e, (D.composite (withActive (flat a) T) J ν hJ).linkCode.OnEdge e x ↔
      (D.composite (withActive (flat a) T) J ν hJ).linkCode.SamePlace e (Sum.inl x) :=
    fun e => ⟨fun he => Canon.LinkDiagram.samePlace_iff.2 he,
      fun he => Canon.LinkDiagram.samePlace_iff.1 he⟩
  rw [hiff, hiff]
  constructor
  · rintro (e | e)
    · exact ⟨k₁, (D.samePlace_placePoint_inl_iff _ J ν hJ _ x).1 (h.fst_end.symm.trans e)⟩
    · exact ⟨k₂, (D.samePlace_placePoint_inl_iff _ J ν hJ _ x).1 (h.snd_end.symm.trans e)⟩
  · rintro ⟨k, hk⟩
    exact (h.samePlace_port k).imp (fun e => e.trans
      ((D.samePlace_placePoint_inl_iff _ J ν hJ _ x).2
      hk)) fun e => e.trans ((D.samePlace_placePoint_inl_iff _ J ν hJ _ x).2 hk)

theorem side_onEdge_iff (y :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').numCrossings × Fin 4) :
    (∃ c, (((D.composite (withActive (flat a) T) J ν hJ).linkCode.saddle b).OnEdge b.newEnds.1 (c,
        y.2) ∨
        ((D.composite (withActive (flat a) T) J ν hJ).linkCode.saddle b).OnEdge b.newEnds.2 (c,
            y.2)) ∧ y.1 = (saddleCrossing T) c) ↔
      ∃ k, D.OnCurve (withActive (turnback a) T)
        (endPlace T (turnback a) (port T k))
        (D.slotPlace (withActive (turnback a) T) J' ν' hJ' y) := by
  have hiff : ∀ e (x : Fin (D.composite (withActive (flat a) T) J ν hJ).numCrossings × Fin 4),
      ((D.composite (withActive (flat a) T) J ν hJ).linkCode.saddle b).OnEdge e x ↔
      (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.SamePlace
          (h.relabelling.point e) (Sum.inl (Prod.map (saddleCrossing T) id x)) :=
    fun e x => ⟨fun he => (h.relabelling.samePlace_point_iff e (Sum.inl x)).2
        (Canon.LinkDiagram.samePlace_iff.2 he),
      fun he => Canon.LinkDiagram.samePlace_iff.1
        ((h.relabelling.samePlace_point_iff e (Sum.inl x)).1 he)⟩
  constructor
  · rintro ⟨c, he, hy⟩
    have hy' : (Prod.map (saddleCrossing T) id) (c, y.2) = y := Prod.ext hy.symm rfl
    rw [hiff, hiff, hy'] at he
    rcases he with e | e
    · exact ⟨l₁, (D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ y).1
        (h.samePlace_fst_side.symm.trans e)⟩
    · exact ⟨l₂, (D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ y).1
        (h.samePlace_snd_side.symm.trans e)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨c, hc⟩ := (saddleCrossing T).surjective y.1
    have hy : (Prod.map (saddleCrossing T) id) (c, y.2) = y := Prod.ext hc rfl
    refine ⟨c, ?_, hc.symm⟩
    rw [hiff, hiff, hy]
    exact (h.samePlace_side k).imp
      (fun e => e.trans ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ _).2 hk))
      fun e => e.trans ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ _).2 hk)

theorem side_inr_iff (n' : Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops) :
    (∃ q, (b.newEnds.1 = .inr q ∨ b.newEnds.2 = .inr q) ∧ n' = h.relabelling.circle q) ↔
      ∃ k, D.portPoint T J' ν' hJ' k = .inr n' := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hp : h.relabelling.point (.inr q) = .inr (h.relabelling.circle q) := rfl
    rcases hq with e | e
    · exact ⟨l₁, Canon.LinkDiagram.eq_of_samePlace_inr (hp ▸ e ▸ h.samePlace_fst_side)⟩
    · exact ⟨l₂, Canon.LinkDiagram.eq_of_samePlace_inr (hp ▸ e ▸ h.samePlace_snd_side)⟩
  · rintro ⟨k, hk⟩
    rcases h.samePlace_side k with e | e <;> rw [hk] at e <;>
      have e' := Canon.LinkDiagram.eq_of_samePlace_inr e.symm
    · rcases hq : b.newEnds.1 with x | q <;> rw [hq] at e'
      · exact absurd e' Sum.inl_ne_inr
      · exact ⟨q, .inl rfl, (Sum.inr_injective e').symm⟩
    · rcases hq : b.newEnds.2 with x | q <;> rw [hq] at e'
      · exact absurd e' Sum.inl_ne_inr
      · exact ⟨q, .inr rfl, (Sum.inr_injective e').symm⟩

theorem keptAs_iff (n : Fin (D.composite (withActive (flat a) T) J ν hJ).arcs.loops) (n' :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops) :
    actLoop D.toPlanarArcCode.toArcDiagram (flat a) (turnback a) T ν ν' n n' ↔ ∃ q,
        (b.ends.1 ≠ .inr n ∧ b.ends.2 ≠ .inr n ∧ b.point (.inr n) = .inr q) ∧
      n' = h.relabelling.circle q := by
  constructor
  · intro hn
    obtain ⟨q, hq, -, -⟩ := b.point_ne_newEnds (h.not_ends_of_keptAs hn)
    refine ⟨q, ⟨(h.not_ends_of_keptAs hn).1, (h.not_ends_of_keptAs hn).2, hq⟩, ?_⟩
    have e := h.point_of_actLoop hn
    rw [hq] at e
    exact (Sum.inr_injective e).symm
  · rintro ⟨q, ⟨h₁, h₂, hq⟩, rfl⟩
    obtain ⟨n', hn'⟩ := D.exists_actLoop (L := flat a)
      (L' := turnback a) T J ν hJ J' ν' hJ' rfl rfl rfl (n := n)
      fun k e => not_or.2 ⟨h₁, h₂⟩ ((h.ends_iff n).2 ⟨k, e⟩)
    have e := h.point_of_actLoop hn'
    rw [hq] at e
    rwa [show h.relabelling.circle q = n' from Sum.inr_injective e]

omit h in
theorem exists_common_port (k l : Fin 4) : ∃ i,
    D.OnCurve (withActive (flat a) T)
        (endPlace T (flat a) (port T i))
        (endPlace T (flat a) (port T k)) ∧
      D.OnCurve (withActive (turnback a) T)
        (endPlace T (turnback a) (port T i))
        (endPlace T (turnback a) (port T l)) := by
  obtain ⟨i, hk, hl⟩ := (by decide :
    ∀ k l : Fin 4, ∃ i, (k = i ∨ k = 3 - i) ∧ (l = i ∨ l = 1 - i)) k l
  refine ⟨i, ?_, ?_⟩
  · rcases hk with rfl | rfl
    exacts [(curveSetoid _ _).refl _, D.onX_arc T i]
  · rcases hl with rfl | rfl
    exacts [(curveSetoid _ _).refl _, D.onY_arc T i]

theorem loopOnStrand_before_iff (n : Fin (D.composite (withActive (flat a) T) J ν hJ).arcs.loops)
    (y : Fin (D.composite (withActive (turnback a) T) J' ν' hJ').numCrossings × Fin 4) :
    D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces (flat a) T)
        (pieces (turnback a) T) ν false n
        ((OrientedTangleDiagram.toPD (D.composite (withActive (turnback a) T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive (turnback a) T) J' ν' hJ'))
              y) ↔
      (b.ends.1 = .inr n ∨ b.ends.2 = .inr n) ∧
        ∃ c, (((D.composite (withActive (flat a) T) J ν hJ).linkCode.saddle b).OnEdge b.newEnds.1
            (c, y.2) ∨
          ((D.composite (withActive (flat a) T) J ν hJ).linkCode.saddle b).OnEdge b.newEnds.2 (c,
              y.2)) ∧ y.1 = (saddleCrossing T) c := by
  rw [D.side_onEdge_iff T J ν hJ J' ν' hJ' h, h.ends_iff,
    D.loopOnStrand_iff (L := flat a)
      (L' := turnback a) T J ν hJ J' ν' hJ' rfl n y]
  constructor
  · rintro ⟨k, hk, hy⟩
    exact ⟨⟨k, hk⟩, k, hy⟩
  · rintro ⟨⟨k, hk⟩, l, hl⟩
    obtain ⟨i, hiX, hiY⟩ := D.exists_common_port T k l
    refine ⟨i, Canon.LinkDiagram.eq_of_samePlace_inr ?_, (curveSetoid _ _).trans hiY hl⟩
    exact hk ▸ (D.samePlace_placePoint_iff _ J ν hJ _ _).2 ((curveSetoid _ _).symm hiX)

theorem loopOnStrand_after_iff (n' :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops)
    (x : Fin (D.composite (withActive (flat a) T) J ν hJ).numCrossings × Fin 4) :
    D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces (turnback a) T)
        (pieces (flat a) T) ν' false n'
        ((OrientedTangleDiagram.toPD (D.composite (withActive (flat a) T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive (flat a) T) J ν hJ)) x) ↔
      ∃ q, ((b.newEnds.1 = .inr q ∨ b.newEnds.2 = .inr q) ∧
          ((D.composite (withActive (flat a) T) J ν hJ).linkCode.OnEdge b.ends.1 x ∨
              (D.composite (withActive (flat a) T) J ν hJ).linkCode.OnEdge b.ends.2 x)) ∧
        n' = h.relabelling.circle q := by
  rw [D.ends_onEdge_iff T J ν hJ J' ν' hJ' h,
    D.loopOnStrand_iff (L := turnback a)
      (L' := flat a) T J' ν' hJ' J ν hJ rfl n' x]
  constructor
  · rintro ⟨k, hk, hx⟩
    obtain ⟨q, hq, hn⟩ := (D.side_inr_iff T J ν hJ J' ν' hJ' h n').2 ⟨k, hk⟩
    exact ⟨q, ⟨hq, k, hx⟩, hn⟩
  · rintro ⟨q, ⟨hq, k, hk⟩, hn⟩
    obtain ⟨l, hl⟩ := (D.side_inr_iff T J ν hJ J' ν' hJ' h n').1 ⟨q, hq, hn⟩
    obtain ⟨i, hiX, hiY⟩ := D.exists_common_port T k l
    refine ⟨i, Canon.LinkDiagram.eq_of_samePlace_inr ?_, (curveSetoid _ _).trans hiX hk⟩
    exact hl ▸ (D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 ((curveSetoid _ _).symm hiY)

/-! ### Entries -/

variable (hX : (D.composite (withActive (flat a) T) J ν
    hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive (turnback a) T) J' ν'
    hJ').linkTangle.IsPlanar)
  (u : (D.composite (withActive (flat a) T) J ν hJ).State)
  (v : (D.composite (withActive (turnback a) T) J' ν' hJ').State)
  (huv : ∀ c, v (actCrossingEquiv (L := flat a)
    (L' := turnback a) T (numCrossings_flat_turnback a) c) = u c)

omit h in
theorem circleLink_congr
    (P : MarkedPoint (D.composite (withActive (flat a) T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.toUnorientedDiagram
          → Prop)
    {p p' : MarkedPoint (D.composite (withActive (flat a) T) J ν hJ).linkCode.toUnorientedDiagram}
    {q q' : MarkedPoint
        (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.toUnorientedDiagram}
    (hp : (D.composite (withActive (flat a) T) J ν hJ).linkCode.SamePlace p p') (hq :
        (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.SamePlace q q')
    (hr : D.CircleLink T J ν hJ J' ν' hJ' u v hX hY P
      (Sum.inl (closedCircleOf hX ((D.composite (withActive (flat a) T) J ν hJ).stateSet u) p'))
      (Sum.inr (Sum.inl
          (closedCircleOf hY ((D.composite (withActive (turnback a) T) J' ν' hJ').stateSet v)
          q')))) :
    D.CircleLink T J ν hJ J' ν' hJ' u v hX hY P
      (Sum.inl (closedCircleOf hX ((D.composite (withActive (flat a) T) J ν hJ).stateSet u) p))
      (Sum.inr (Sum.inl
          (closedCircleOf hY ((D.composite (withActive (turnback a) T) J' ν' hJ').stateSet v) q)))
          := by
  rw [closedCircleOf_samePlace hX _ hp, closedCircleOf_samePlace hY _ hq]
  exact hr

omit h in
theorem circleLink_of_link
    {P : MarkedPoint (D.composite (withActive (flat a) T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.toUnorientedDiagram
          → Prop} {p q} (hpq : P p q) :
    D.CircleLink T J ν hJ J' ν' hJ' u v hX hY P
      (Sum.inl (closedCircleOf hX ((D.composite (withActive (flat a) T) J ν hJ).stateSet u) p))
      (Sum.inr (Sum.inl
          (closedCircleOf hY ((D.composite (withActive (turnback a) T) J' ν' hJ').stateSet v) q)))
          :=
  .rel _ _ ⟨_, _, rfl, rfl, p, q, hpq, rfl, rfl⟩

/-- Every end of the hole is linked to every end of the hole after the saddle. -/
theorem circleLink_ports (k l : Fin 4) :
    D.CircleLink T J ν hJ J' ν' hJ' u v hX hY (saddleLink h.relabelling)
      (Sum.inl (closedCircleOf hX ((D.composite (withActive (flat a) T) J ν hJ).stateSet u)
          (D.portPoint T J ν hJ k)))
      (Sum.inr (Sum.inl
          (closedCircleOf hY ((D.composite (withActive (turnback a) T) J' ν' hJ').stateSet v)
          (D.portPoint T J' ν' hJ' l)))) := by
  have aux : ∀ e, (e = b.ends.1 ∨ e = b.ends.2) → ∀ e', (e' = b.newEnds.1 ∨ e' = b.newEnds.2) →
      saddleLink h.relabelling e (h.relabelling.point e') :=
    fun e he e' he' => ⟨e', .inr ⟨he, he'⟩, rfl⟩
  rcases h.samePlace_port k with e | e <;> rcases h.samePlace_side l with e' | e' <;>
    refine D.circleLink_congr T J ν hJ J' ν' hJ' hX hY u v _ e.symm e'.symm
      (D.circleLink_of_link T J ν hJ J' ν' hJ' hX hY u v (aux _ ?_ _ ?_))
  all_goals first | exact .inl rfl | exact .inr rfl

/-- The marked points at a place outside the hole are linked. -/
theorem circleLink_placePoint
    (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString (flatEnds a) ss j).length) 0) :
    D.CircleLink T J ν hJ J' ν' hJ' u v hX hY (saddleLink h.relabelling)
      (Sum.inl (closedCircleOf hX ((D.composite (withActive (flat a) T) J ν hJ).stateSet u)
        (D.placePoint (withActive (flat a) T) J ν hJ (Sum.inl z))))
      (Sum.inr (Sum.inl
          (closedCircleOf hY ((D.composite (withActive (turnback a) T) J' ν' hJ').stateSet v)
        (D.placePoint (withActive (turnback a) T) J' ν' hJ' (Sum.inl z))))) :=
    by
  by_cases hr : Reaches D T (Sum.inl z)
  · obtain ⟨k, hk⟩ := hr
    exact D.circleLink_congr T J ν hJ J' ν' hJ' hX hY u v _
      ((D.samePlace_placePoint_iff _ J ν hJ _ _).2 (onCurve_liftPlace D T hk))
      ((D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 (onCurve_liftPlace D T hk))
      (D.circleLink_ports T J ν hJ J' ν' hJ' h hX hY u v k k)
  · cases hp : D.placePoint (withActive (flat a) T) J ν hJ (Sum.inl z) with
    | inl x =>
      obtain ⟨j, c, p, hxX, hxY⟩ := D.exists_outDart (L := flat a)
        (L' := turnback a) T J ν hJ J' ν' hJ' (numCrossings_flat_turnback a) rfl x
      have hon := (D.samePlace_placePoint_inl_iff _ J ν hJ _ x).1 (.inl hp)
      rw [hxX] at hon
      have honY := onCurve_liftPlace D T (L := turnback a)
        (openCurve_of_onCurve D T (L := flat a) rfl (z := Sum.inl z) hr hon)
      refine D.circleLink_congr T J ν hJ J' ν' hJ' hX hY u v _
        (Canon.LinkDiagram.samePlace_refl _)
        ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ (Prod.map (saddleCrossing T) id x)).2
            (hxY ▸ honY)) ?_
      exact D.circleLink_of_link T J ν hJ J' ν' hJ' hX hY u v ⟨_, .inl rfl, (h.point_inl x).symm⟩
    | inr n =>
      obtain ⟨γ, rfl⟩ := D.exists_seam_of_placePoint_eq_inr _ J ν hJ hp
      have hz := (D.placePoint_eq_seam_iff _ J ν hJ _ _).1 hp
      obtain ⟨γ', hγ'⟩ := D.exists_seam_of_not_reaches (L := flat a)
        (L' := turnback a) T rfl hz hr
      rw [(D.placePoint_eq_seam_iff _ J' ν' hJ' _ γ').2 hγ']
      refine D.circleLink_of_link T J ν hJ J' ν' hJ' hX hY u v
        ⟨_, .inl rfl, (h.point_of_actLoop (.inr (.inr ⟨ν.symm γ, ν'.symm γ', z,
          rfl, rfl, ?_, ?_, ?_⟩))).symm⟩
      · rw [Equiv.apply_symm_apply]; exact hz
      · rw [Equiv.apply_symm_apply]; exact hγ'
      · rw [Equiv.apply_symm_apply]
        exact (D.forall_portEnd_ne_iff T rfl z γ hz).2 hr

variable (C₀ : Cobordism
  ((flat a).smoothing
    (pieceState (withActive (flat a) T) u 0))
  ((turnback a).smoothing
    (pieceState (withActive (turnback a) T) v 0)))
  (hC : ∀ x y, C₀.rel.r x y)

omit h in
include hC in
/-- A connected surface in the hole joins all its ends. -/
theorem actCob_rel_ports (k l : Fin 4) :
    (D.actCob T J ν hJ J' ν' hJ' u v C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' u v hX (D.portPoint T J ν hJ k))
          (D.topAt T J ν hJ J' ν' hJ' u v hY (D.portPoint T J' ν' hJ' l)) := by
  have hk : ∀ i, D.botAt T J ν hJ J' ν' hJ' u v hX (D.portPoint T J ν hJ i) =
      D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inl i) := fun i =>
    D.botAt_eq T J ν hJ J' ν' hJ' u v hX ((D.worldCircle_curve _ J ν hJ u hX
      (Sum.inr ⟨0, i⟩)).trans (closedCircleOf_samePlace hX _
        ((D.samePlace_placePoint_iff _ J ν hJ _ _).2 (D.onCurve_portEnd T i))))
  refine (D.actCob T J ν hJ J' ν' hJ' u v C₀).rel.trans
    (b := D.botAt T J ν hJ J' ν' hJ' u v hX (D.portPoint T J ν hJ l)) ?_ ?_
  · rw [hk, hk]
    exact (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2
      (.rel _ _ (.inl ⟨0, Sum.inl k, Sum.inl l, hC _ _, rfl, rfl⟩))
  · have e := D.actCob_rel_curve T J ν hJ J' ν' hJ' u v C₀ hX hY (Sum.inr ⟨0, l⟩)
    unfold botAt topAt at e ⊢
    rw [closedCircleOf_samePlace hX _ ((D.samePlace_placePoint_iff _ J ν hJ _ _).2
        (D.onCurve_portEnd T l)),
      closedCircleOf_samePlace hY _ ((D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2
        (D.onCurve_portEnd T l))] at e
    exact e

include huv hC in
/-- The glued surface joins linked marked points. -/
theorem actCob_rel_of_saddleLink {p :
    MarkedPoint (D.composite (withActive (flat a) T) J ν hJ).linkCode.toUnorientedDiagram}
    {q : MarkedPoint
        (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.toUnorientedDiagram}
    (hpq : saddleLink h.relabelling p q) :
    (D.actCob T J ν hJ J' ν' hJ' u v C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' u v hX p) (D.topAt T J ν hJ J' ν' hJ' u v hY q) := by
  have hbot : ∀ {p p'}, (D.composite (withActive (flat a) T) J ν hJ).linkCode.SamePlace p p' →
      D.botAt T J ν hJ J' ν' hJ' u v hX p = D.botAt T J ν hJ J' ν' hJ' u v hX p' := fun e => by
    unfold botAt
    rw [closedCircleOf_samePlace hX _ e]
  have htop : ∀ {q q'},
      (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.SamePlace q q' →
      D.topAt T J ν hJ J' ν' hJ' u v hY q = D.topAt T J ν hJ J' ν' hJ' u v hY q' := fun e => by
    unfold topAt
    rw [closedCircleOf_samePlace hY _ e]
  have hside : ∀ k q₀, (q₀ = b.newEnds.1 ∨ q₀ = b.newEnds.2) →
      (D.actCob T J ν hJ J' ν' hJ' u v C₀).rel.r
          (D.botAt T J ν hJ J' ν' hJ' u v hX (D.portPoint T J ν hJ k))
        (D.topAt T J ν hJ J' ν' hJ' u v hY (h.relabelling.point q₀)) := by
    rintro k q₀ (rfl | rfl)
    · rw [htop h.samePlace_fst_side]
      exact D.actCob_rel_ports T J ν hJ J' ν' hJ' hX hY u v C₀ hC k l₁
    · rw [htop h.samePlace_snd_side]
      exact D.actCob_rel_ports T J ν hJ J' ν' hJ' hX hY u v C₀ hC k l₂
  obtain ⟨q₀, hq₀, rfl⟩ := hpq
  rcases hq₀ with rfl | ⟨hp, hq₀⟩
  · rcases p with x | n
    · rw [h.point_inl]
      exact D.actCob_rel_crossing T J ν hJ J' ν' hJ' u v C₀ hX hY
        (pieceState_succ_eq (L := flat a) (L' := turnback a)
          D T J ν hJ J' ν' hJ' u v (numCrossings_flat_turnback a) huv)
        (numCrossings_flat_turnback a) rfl x
    · by_cases hn : b.ends.1 = .inr n ∨ b.ends.2 = .inr n
      · obtain ⟨k, hk⟩ := (h.ends_iff n).1 hn
        rw [b.point_of_ends hn, ← hk]
        exact hside k _ (.inl rfl)
      · obtain ⟨n', hn'⟩ := D.exists_actLoop (L := flat a)
          (L' := turnback a) T J ν hJ J' ν' hJ' rfl rfl rfl (n := n)
          fun k e => hn ((h.ends_iff n).2 ⟨k, e⟩)
        rw [h.point_of_actLoop hn']
        exact D.actCob_rel_actLoop T J ν hJ J' ν' hJ' u v C₀ hX hY
          (pieceState_succ_eq (L := flat a) (L' := turnback a)
            D T J ν hJ J' ν' hJ' u v (numCrossings_flat_turnback a) huv) hn'
  · rcases hp with rfl | rfl
    · rw [hbot h.fst_end]
      exact hside k₁ q₀ hq₀
    · rw [hbot h.snd_end]
      exact hside k₂ q₀ hq₀

include huv in
/-- The entry of a saddle is the surface of its links. -/
theorem codeEntry_saddle :
    codeEntry hX hY (D.actEntry (LocalStep.saddle a).entry T J ν hJ J' ν' hJ' u v) =
      pointSurface ℤ (D := (D.composite (withActive (flat a) T) J ν hJ).linkCode) (D' :=
          (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode) hX hY
        ((D.composite (withActive (flat a) T) J ν hJ).stateSet u)
            ((D.composite (withActive (turnback a) T) J' ν' hJ').stateSet v)
            (saddleLink h.relabelling) := by
  classical
  unfold OrientedPlanarArcCode.actEntry
  have hsign : (((-1 : ℤ)) ^ (((flat a).numNegative +
      (turnback a).numNegative) * ∑ j : Fin d,
        cubeHeight (pieceState (withActive (flat a) T) u j.succ))) = 1 := by
    rw [show (flat a).numNegative = 0 from rfl,
      show (turnback a).numNegative = 0 from rfl]
    simp
  rw [hsign, one_smul]
  have hports : ∀ x : Port
      ((flat a).smoothing
        (pieceState (withActive (flat a) T) u 0))
      ((turnback a).smoothing
        (pieceState (withActive (turnback a) T) v 0)),
      ∃ k, x = Sum.inl k := by
    have key : ∀ (c : Bool) (s : (flat c).State)
        (t : (turnback c).State)
        (x : Port ((flat c).smoothing s)
          ((turnback c).smoothing t)), x.isLeft = true := by decide
    intro x
    exact Sum.isLeft_iff.1 (key a _ _ x)
  refine D.codeEntry_actCob T J ν hJ J' ν' hJ' u v _ hX hY
    (pieceState_succ_eq (L := flat a) (L' := turnback a)
      D T J ν hJ J' ν' hJ' u v (numCrossings_flat_turnback a) huv) _ rfl ∅
    (fun l _ => absurd (hports (Sum.inr l)).choose_spec Sum.inr_ne_inl) ?_
    (D.circleLink_placePoint T J ν hJ J' ν' hJ' h hX hY u v)
    (fun l => D.circleLink_of_link T J ν hJ J' ν' hJ' hX hY u v
      ⟨_, .inl rfl, (h.point_of_actLoop (.inl ⟨l.2, rfl⟩)).symm⟩)
    (fun j l => D.circleLink_of_link T J ν hJ J' ν' hJ' hX hY u v
      ⟨_, .inl rfl, (h.point_of_actLoop (.inr (.inl ⟨j, l, rfl, rfl⟩))).symm⟩)
    (fun j c p => D.circleLink_of_link T J ν hJ J' ν' hJ' hX hY u v
      ⟨_, .inl rfl, ?_⟩) (fun x y _ => ?_)
    fun p q hpq => D.actCob_rel_of_saddleLink T J ν hJ J' ν' hJ' h hX hY u v huv _
      (fun _ _ => rfl) hpq
  · have key : ∀ (c : Bool) (s : (flat c).State)
        (t : (turnback c).State),
        ((0 : ℤ) ≤ (Cobordism.ofLabel (O := (flat c).smoothing s)
            (O' := (turnback c).smoothing t)
            (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree + 1) := by decide
    exact key a _ _
  · exact ((h.point_inl _).trans (congrArg Sum.inl
      (D.map_dartSlot_succ (L := flat a)
        (L' := turnback a) T J ν hJ J' ν' hJ' (numCrossings_flat_turnback a) rfl j c p))).symm
  · obtain ⟨i, rfl⟩ := hports x
    obtain ⟨k, rfl⟩ := hports y
    have hat : ∀ i, D.actAtom T J ν hJ J' ν' hJ' u v hX hY
        (D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inl i)) =
          Sum.inl (closedCircleOf hX ((D.composite (withActive (flat a) T) J ν hJ).stateSet u)
              (D.portPoint T J ν hJ i)) := fun i =>
      congrArg Sum.inl ((D.worldCircle_curve _ J ν hJ u hX (Sum.inr ⟨0, i⟩)).trans
        (closedCircleOf_samePlace hX _
          ((D.samePlace_placePoint_iff _ J ν hJ _ _).2 (D.onCurve_portEnd T i))))
    rw [hat, hat]
    exact .trans _ _ _ (D.circleLink_ports T J ν hJ J' ν' hJ' h hX hY u v i 0)
      (.symm _ _ (D.circleLink_ports T J ν hJ J' ν' hJ' h hX hY u v k 0))

end BarNatan.OrientedPlanarArcCode

namespace BarNatan.MovieStep

open CategoryTheory
open OrientedTangleDiagram (codeMap chainEntry_codeMap codeEntry_zero image_stateSet_eq_iff)
open OrientedPlanarArcCode
open OrientedTangleDiagram (flat turnback)
open Canon.LinkHomology (DressedStep identityRelabelling pointSurface saddleLink layerState)

variable {d : ℕ} {a : Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString (flatEnds a) ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (flat a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (flat a) T))) ≃
    D.SeamLoop (withActive (flat a) T))
  (hJ : D.IsRegionGluing (withActive (flat a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (turnback a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (turnback a) T))) ≃
    D.SeamLoop (withActive (turnback a) T))
  (hJ' : D.IsRegionGluing (withActive (turnback a) T) J')

/-- The saddle along a band of the hole followed by its relabelling underlies the saddle. -/
theorem underlies_saddle {b : (D.composite (withActive (flat a) T) J ν hJ).linkCode.SaddleBand}
    {k₁ k₂ l₁ l₂ : Fin 4} (h : D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂) :
    (⟨_, _, identityRelabelling _, .saddle _ b, h.relabelling⟩ :
      DressedStep (D.composite (withActive (flat a) T) J ν hJ).linkCode
        (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode).Underlies
      (MovieStep.act D (.saddle a) T J ν hJ J' ν' hJ').toKnot := by
  refine ⟨rfl, fun x y => ?_, fun n n' => ?_, fun n y => ?_, fun x n' => ?_⟩
  · refine (D.actDart_iff (L := flat a)
      (L' := turnback a) (T := T) (h := numCrossings_flat_turnback a) J ν hJ J' ν' hJ'
      rfl x y).trans ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel, identityRelabelling]
    exact fun _ => Iff.rfl
  · refine (D.keptAs_iff T J ν hJ J' ν' hJ' h n n').trans ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel, identityRelabelling]
    exact Iff.rfl
  · refine (D.loopOnStrand_before_iff T J ν hJ J' ν' hJ' h n y).trans ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel, identityRelabelling]
    constructor
    · rintro ⟨he, c, hc, hy⟩
      exact ⟨c, ⟨he, hc⟩, hy⟩
    · rintro ⟨c, ⟨he, hc⟩, hy⟩
      exact ⟨he, c, hc, hy⟩
  · refine (D.loopOnStrand_after_iff T J ν hJ J' ν' hJ' h n' x).trans ?_
    simp [DressedStep.stepRel, Canon.LinkHomology.StepRel.comp, Canon.LinkHomology.relabelRel,
      Canon.LinkHomology.MovieStep.stepRel, identityRelabelling]
    exact Iff.rfl

/-- The saddle along a band of the hole followed by its relabelling keeps the colours. -/
theorem compat_saddleReading {b : (D.composite (withActive (flat a) T) J ν hJ).linkCode.SaddleBand}
    {k₁ k₂ l₁ l₂ : Fin 4} (h : D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂) :
    (⟨_, _, identityRelabelling _, .saddle _ b, h.relabelling⟩ :
      DressedStep (D.composite (withActive (flat a) T) J ν hJ).linkCode
        (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode).Compat
      (D.composite (withActive (flat a) T) J ν hJ).leftColour
      (D.composite (withActive (turnback a) T) J' ν' hJ').leftColour := by
  refine ⟨(D.composite _ J ν hJ).leftColour,
    fun q => (D.composite _ J' ν' hJ').leftColour (h.relabelling.point q), fun p => ?_,
    D.compat_saddle T J ν hJ J' ν' hJ' h, fun p => rfl⟩
  rcases p with x | k <;> rfl

/-- A saddle is read as a saddle along a band followed by a relabelling. -/
theorem hasReading_saddle : (MovieStep.act D (.saddle a) T J ν hJ J' ν' hJ').HasReading := by
  classical
  intro hX hY so so'
  obtain ⟨b, k₁, k₂, l₁, l₂, h⟩ := D.exists_isHoleBand T J ν hJ J' ν' hJ' hX hY
  let M := h.relabelling
  refine ⟨⟨_, _, identityRelabelling _, .saddle _ b, M⟩, ?_, ?_, ?_⟩
  · exact underlies_saddle D T J ν hJ J' ν' hJ' h
  · exact compat_saddleReading D T J ν hJ J' ν' hJ' h
  · have hS := Canon.LinkHomology.isPlanar_saddle_of_relabelling (M := M) hY
    obtain ⟨χ, hχ⟩ := Canon.LinkHomology.MovieStep.exists_saddle (k := ℤ)
      (D.composite _ J ν hJ).linkCode b hX hS
    refine DressedStep.isKobMap_of_entries _ hχ hχ fun r B B₁ B₂ B' h₁ h₂ => ?_
    refine (chainEntry_codeMap hX hY _ _
      (E := fun S S' => if S' = S.image M.crossing then
        pointSurface ℤ (D := (D.composite _ J ν hJ).linkCode)
          (D' := (D.composite _ J' ν' hJ').linkCode) hX hY S S' (saddleLink M) else 0)
      (fun s t => ?_) r B B').trans ?_
    · by_cases hst : (D.composite _ J' ν' hJ').stateSet t =
          ((D.composite _ J ν hJ).stateSet s).image M.crossing
      · exact (if_pos hst).trans (D.codeEntry_saddle T J ν hJ J' ν' hJ' h hX hY s t
          (image_stateSet_eq_iff.1 hst)).symm
      · refine (if_neg hst).trans ?_
        refine Eq.symm ?_
        show OrientedTangleDiagram.codeEntry hX hY (D.actEntry _ T J ν hJ J' ν' hJ' s t) = 0
        rw [D.actEntry_eq_zero_of_image_ne T J ν hJ J' ν' hJ' (numCrossings_flat_turnback a)
          rfl _ s t hst, codeEntry_zero]
    · generalize layerState B = S at h₁ ⊢
      generalize layerState B' = S' at h₂ ⊢
      subst h₁ h₂
      exact (Canon.LinkHomology.saddleEntry_comp_relabelEntry hX hS hY M
        (actCrossingEquiv_strictMono (L := flat a)
          (L' := turnback a) (T := T) (h := numCrossings_flat_turnback a)) S B₂).symm

end BarNatan.MovieStep
