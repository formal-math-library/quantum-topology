/-
The code after a saddle in a hole, as the code before it after a saddle along the band.
-/
import Canon.Bridge.Proofs.BarNatan.SaddleBandCircles
import Canon.Bridge.Proofs.BarNatan.SaddlePorts

/-!
# Relabelling after a saddle in a hole

The free circles after a band move correspond to those of the composite after the saddle: a circle
away from the band to the circle that it is kept as, a side of the band to the circle at the ends
of the hole.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.IsHoleBand.relabelling`: the relabelling;
* `BarNatan.OrientedPlanarArcCode.IsHoleBand.point_of_actLoop`, `samePlace_fst_side`,
  `samePlace_snd_side`: where it sends the circles and the sides;
* `BarNatan.OrientedPlanarArcCode.IsHoleBand.ends_iff`: the circles at the ends.
-/

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open OrientedTangleDiagram (flat turnback)
open ArcDiagram

variable {d : ℕ} {a : Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString (flatEnds a) ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (flat a) T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (flat a) T))) ≃
    D.SeamLoop (withActive (flat a) T)}
  {hJ : D.IsRegionGluing (withActive (flat a) T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (turnback a) T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (turnback a) T))) ≃
    D.SeamLoop (withActive (turnback a) T)}
  {hJ' : D.IsRegionGluing (withActive (turnback a) T) J'}

namespace IsHoleBand

variable {b : (D.composite (withActive (flat a) T) J ν
    hJ).linkCode.SaddleBand} {k₁ k₂ l₁ l₂ : Fin 4}
  (h : D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂)

include h

theorem samePlace_port (k : Fin 4) :
    (D.composite (withActive (flat a) T) J ν hJ).linkCode.SamePlace b.ends.1
        (D.portPoint T J ν hJ k) ∨
        (D.composite (withActive (flat a) T) J ν hJ).linkCode.SamePlace b.ends.2
        (D.portPoint T J ν hJ k) :=
  (h.cover k).imp
    (fun e => h.fst_end.trans
      ((D.samePlace_placePoint_iff _ J ν hJ _ _).2 ((curveSetoid _ _).symm e)))
    fun e => h.snd_end.trans
      ((D.samePlace_placePoint_iff _ J ν hJ _ _).2 ((curveSetoid _ _).symm e))

/-- The free circles at the ends of the band are those at the ends of the hole. -/
theorem ends_iff (n : Fin (D.composite (withActive (flat a) T) J ν hJ).arcs.loops) :
    (b.ends.1 = .inr n ∨ b.ends.2 = .inr n) ↔ ∃ k, D.portPoint T J ν hJ k = .inr n := by
  constructor
  · rintro (e | e)
    · exact ⟨k₁, Canon.LinkDiagram.eq_of_samePlace_inr (e ▸ h.fst_end)⟩
    · exact ⟨k₂, Canon.LinkDiagram.eq_of_samePlace_inr (e ▸ h.snd_end)⟩
  · rintro ⟨k, hk⟩
    exact (h.samePlace_port k).imp
      (fun e => Canon.LinkDiagram.eq_of_samePlace_inr (hk ▸ e).symm)
      fun e => Canon.LinkDiagram.eq_of_samePlace_inr (hk ▸ e).symm

theorem not_ends_of_keptAs {n : Fin (D.composite (withActive (flat a) T) J ν hJ).arcs.loops} {n' :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops}
    (hn : actLoop D.toPlanarArcCode.toArcDiagram (flat a) (turnback a) T ν ν' n n') :
        b.ends.1 ≠ .inr n ∧ b.ends.2 ≠ .inr n := by
  refine not_or.1 fun e => ?_
  obtain ⟨k, hk⟩ := (h.ends_iff n).1 e
  exact D.portPoint_ne_of_actLoop T J ν hJ J' ν' hJ' hn k hk

omit h in
theorem ptY_ne_of_keptAs {n : Fin (D.composite (withActive (flat a) T) J ν hJ).arcs.loops} {n' :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops}
    (hn : actLoop D.toPlanarArcCode.toArcDiagram (flat a) (turnback a) T ν ν' n n') (k : Fin 4) :
        D.portPoint T J' ν' hJ' k ≠ .inr n' :=
  D.portPoint_ne_of_actLoop T J' ν' hJ' J ν hJ
    (D.actLoop_swap T J ν hJ J' ν' hJ' rfl rfl hn) k

omit h in
/-- A free circle after the band move and the circle that it is in the composite after the
saddle. -/
def Corresponds (b : (D.composite (withActive (flat a) T) J ν hJ).linkCode.SaddleBand) (l₁ l₂ :
    Fin 4) (q : Fin b.numFreeCircles)
    (n' : Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops) : Prop :=
  (∃ n, (b.ends.1 ≠ .inr n ∧ b.ends.2 ≠ .inr n) ∧ b.point (.inr n) = .inr q ∧
      actLoop D.toPlanarArcCode.toArcDiagram (flat a) (turnback a) T ν ν' n n') ∨
    (b.newEnds.1 = .inr q ∧ D.portPoint T J' ν' hJ' l₁ = .inr n') ∨
        (b.newEnds.2 = .inr q ∧ D.portPoint T J' ν' hJ' l₂ = .inr n')

theorem exists_corresponds (q : Fin b.numFreeCircles) :
    ∃ n', Corresponds (J' := J') (ν' := ν') (hJ' := hJ') b l₁ l₂ q n' := by
  rcases b.exists_point_or_newEnds q with ⟨n, hn, hq⟩ | hq | hq
  · obtain ⟨n', hn'⟩ := D.exists_actLoop T J ν hJ J' ν' hJ' rfl rfl rfl (n := n) fun k hk =>
      not_or.2 hn ((h.ends_iff n).2 ⟨k, hk⟩)
    exact ⟨n', .inl ⟨n, hn, hq, hn'⟩⟩
  · obtain ⟨n', hn'⟩ := h.fst_circle q hq
    exact ⟨n', .inr (.inl ⟨hq, hn'⟩)⟩
  · obtain ⟨n', hn'⟩ := h.snd_circle q hq
    exact ⟨n', .inr (.inr ⟨hq, hn'⟩)⟩

theorem corresponds_unique {q : Fin b.numFreeCircles} {n' n'' :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops}
    (h' : Corresponds (J' := J') (ν' := ν') (hJ' := hJ') b l₁ l₂ q n')
    (h'' : Corresponds (J' := J') (ν' := ν') (hJ' := hJ') b l₁ l₂ q n'') : n' = n'' := by
  rcases h' with ⟨n, hn, hq, hk⟩ | ⟨hq, hk⟩ | ⟨hq, hk⟩ <;>
    rcases h'' with ⟨o, ho, hq', hk'⟩ | ⟨hq', hk'⟩ | ⟨hq', hk'⟩
  · obtain rfl := b.point_injOn hn ho (hq.trans hq'.symm)
    exact D.actLoop_unique T J ν hJ J' ν' hJ' rfl hk hk'
  · obtain ⟨r, hr, hne, -⟩ := b.point_ne_newEnds hn
    exact absurd (hq'.trans (hq.symm.trans hr)) hne
  · obtain ⟨r, hr, -, hne⟩ := b.point_ne_newEnds hn
    exact absurd (hq'.trans (hq.symm.trans hr)) hne
  · obtain ⟨r, hr, hne, -⟩ := b.point_ne_newEnds ho
    exact absurd (hq.trans (hq'.symm.trans hr)) hne
  · exact Sum.inr_injective (hk.symm.trans hk')
  · exact (Sum.inr_injective (((h.same_circle q n' hq hk).1 hq').symm.trans hk'))
  · obtain ⟨r, hr, -, hne⟩ := b.point_ne_newEnds ho
    exact absurd (hq.trans (hq'.symm.trans hr)) hne
  · exact (Sum.inr_injective (((h.same_circle q n'' hq' hk').1 hq).symm.trans hk)).symm
  · exact Sum.inr_injective (hk.symm.trans hk')

theorem corresponds_injective {q r : Fin b.numFreeCircles} {n' :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops}
    (h' : Corresponds (J' := J') (ν' := ν') (hJ' := hJ') b l₁ l₂ q n')
    (h'' : Corresponds (J' := J') (ν' := ν') (hJ' := hJ') b l₁ l₂ r n') : q = r := by
  rcases h' with ⟨n, hn, hq, hk⟩ | ⟨hq, hk⟩ | ⟨hq, hk⟩ <;>
    rcases h'' with ⟨o, ho, hq', hk'⟩ | ⟨hq', hk'⟩ | ⟨hq', hk'⟩
  · obtain rfl := D.actLoop_unique T J' ν' hJ' J ν hJ rfl
      (D.actLoop_swap T J ν hJ J' ν' hJ' rfl rfl hk)
      (D.actLoop_swap T J ν hJ J' ν' hJ' rfl rfl hk')
    exact Sum.inr_injective (hq.symm.trans hq')
  · exact absurd hk' (ptY_ne_of_keptAs (J := J) (hJ := hJ) hk _)
  · exact absurd hk' (ptY_ne_of_keptAs (J := J) (hJ := hJ) hk _)
  · exact absurd hk (ptY_ne_of_keptAs (J := J) (hJ := hJ) hk' _)
  · exact Sum.inr_injective (hq.symm.trans hq')
  · exact Sum.inr_injective (((h.same_circle q n' hq hk).2 hk').symm.trans hq')
  · exact absurd hk (ptY_ne_of_keptAs (J := J) (hJ := hJ) hk' _)
  · exact (Sum.inr_injective (((h.same_circle r n' hq' hk').2 hk).symm.trans hq)).symm
  · exact Sum.inr_injective (hq.symm.trans hq')

theorem corresponds_surjective (n' :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops) :
    ∃ q, Corresponds (J' := J') (ν' := ν') (hJ' := hJ') b l₁ l₂ q n' := by
  by_cases hk : ∃ k, D.portPoint T J' ν' hJ' k = .inr n'
  · obtain ⟨k, hk⟩ := hk
    rcases h.cover' k with e | e
    · have hl : D.portPoint T J' ν' hJ' l₁ = .inr n' := Canon.LinkDiagram.eq_of_samePlace_inr
        (hk ▸ (D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 e)
      rcases hq : b.newEnds.1 with x | q
      · have h0 := h.fst_side x hq
        rw [hl] at h0
        exact absurd (Canon.LinkDiagram.eq_of_samePlace_inr h0.symm) Sum.inl_ne_inr
      · exact ⟨q, .inr (.inl ⟨hq, hl⟩)⟩
    · have hl : D.portPoint T J' ν' hJ' l₂ = .inr n' := Canon.LinkDiagram.eq_of_samePlace_inr
        (hk ▸ (D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 e)
      rcases hq : b.newEnds.2 with x | q
      · have h0 := h.snd_side x hq
        rw [hl] at h0
        exact absurd (Canon.LinkDiagram.eq_of_samePlace_inr h0.symm) Sum.inl_ne_inr
      · exact ⟨q, .inr (.inr ⟨hq, hl⟩)⟩
  · obtain ⟨n, hn⟩ := D.exists_actLoop T J' ν' hJ' J ν hJ rfl rfl rfl (n := n')
      fun k e => hk ⟨k, e⟩
    have hn' := D.actLoop_swap T J' ν' hJ' J ν hJ rfl rfl hn
    obtain ⟨q, hq, -, -⟩ := b.point_ne_newEnds (h.not_ends_of_keptAs hn')
    exact ⟨q, .inl ⟨n, h.not_ends_of_keptAs hn', hq, hn'⟩⟩

/-- The free circles after the band move, as those of the composite after the saddle. -/
noncomputable def circle :
    Fin b.numFreeCircles ≃ Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops :=
  Equiv.ofBijective (fun q => (h.exists_corresponds q).choose)
    ⟨fun q r e => h.corresponds_injective (h.exists_corresponds q).choose_spec
        (Eq.mpr (congrArg _ e) (h.exists_corresponds r).choose_spec),
      fun n' =>
        let ⟨q, hq⟩ := h.corresponds_surjective n'
        ⟨q, h.corresponds_unique (h.exists_corresponds q).choose_spec hq⟩⟩

theorem circle_eq {q : Fin b.numFreeCircles} {n' :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops}
    (hq : Corresponds (J' := J') (ν' := ν') (hJ' := hJ') b l₁ l₂ q n') : h.circle q = n' :=
  h.corresponds_unique (h.exists_corresponds q).choose_spec hq

/-- The code of the band move relabelled to the code after the saddle. -/
noncomputable def relabelling :
    ((D.composite (withActive (flat a) T) J ν hJ).linkCode.saddle b).Relabelling
    (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode where
  crossing := actCrossingEquiv (L := flat a)
    (L' := turnback a) T (numCrossings_flat_turnback a)
  circle := h.circle
  isPositive_eq := D.isPositiveAt_actCrossingEquiv J ν hJ J' ν' hJ' rfl
  edge_eq := h.edge

theorem point_inl (x : Fin (D.composite (withActive (flat a) T) J ν hJ).numCrossings × Fin 4) :
    h.relabelling.point (b.point (.inl x)) = .inl (Prod.map (saddleCrossing T) id x) := by
  rw [b.point_inl]
  rfl

theorem point_of_actLoop {n : Fin (D.composite (withActive (flat a) T) J ν hJ).arcs.loops} {n' :
    Fin (D.composite (withActive (turnback a) T) J' ν' hJ').arcs.loops}
    (hn : actLoop D.toPlanarArcCode.toArcDiagram (flat a) (turnback a) T ν ν' n n') :
        h.relabelling.point (b.point (.inr n)) = .inr n' := by
  obtain ⟨q, hq, -, -⟩ := b.point_ne_newEnds (h.not_ends_of_keptAs hn)
  rw [hq]
  exact congrArg Sum.inr (h.circle_eq (.inl ⟨n, h.not_ends_of_keptAs hn, hq, hn⟩))

theorem samePlace_fst_side :
    (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.SamePlace
        (h.relabelling.point b.newEnds.1) (D.portPoint T J' ν' hJ' l₁) := by
  rcases hq : b.newEnds.1 with x | q
  · exact h.fst_side x hq
  · obtain ⟨n', hn'⟩ := h.fst_circle q hq
    rw [hn']
    exact .inl (congrArg Sum.inr (h.circle_eq (.inr (.inl ⟨hq, hn'⟩))))

theorem samePlace_snd_side :
    (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.SamePlace
        (h.relabelling.point b.newEnds.2) (D.portPoint T J' ν' hJ' l₂) := by
  rcases hq : b.newEnds.2 with x | q
  · exact h.snd_side x hq
  · obtain ⟨n', hn'⟩ := h.snd_circle q hq
    rw [hn']
    exact .inl (congrArg Sum.inr (h.circle_eq (.inr (.inr ⟨hq, hn'⟩))))

theorem samePlace_side (k : Fin 4) :
    (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.SamePlace
        (h.relabelling.point b.newEnds.1) (D.portPoint T J' ν' hJ' k) ∨
      (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.SamePlace
          (h.relabelling.point b.newEnds.2) (D.portPoint T J' ν' hJ' k) :=
  (h.cover' k).imp
    (fun e => h.samePlace_fst_side.trans
      ((D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 ((curveSetoid _ _).symm e)))
    fun e => h.samePlace_snd_side.trans
      ((D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 ((curveSetoid _ _).symm e))

end IsHoleBand

end BarNatan.OrientedPlanarArcCode
