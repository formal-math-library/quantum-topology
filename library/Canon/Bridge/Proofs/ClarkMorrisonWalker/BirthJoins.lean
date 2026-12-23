/-
The joins of a birth and of a death inside a diagram.
-/
import Canon.Bridge.Proofs.BarNatan.BirthStep
import Canon.Bridge.Proofs.ClarkMorrisonWalker.PlaceJoined

/-!
# The joins of a birth and of a death on the codes

A circle born in a hole is joined to nothing, and every point before the birth is connected with
its copy after it and with no more, as by the links of the birth of a free circle followed by the
relabelling of the codes.  A death is a birth read backwards.

## Main results

* `ClarkMorrisonWalker.placeJoined_birth_iff`, `placeJoined_death_iff`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (circles)
open Canon.LinkHomology (MarkedPoint)

variable {d : ℕ} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
  {m : ℕ} (J : D.PieceRegion (withActive (circles 0 Fin.elim0) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (circles 0 Fin.elim0) T))) ≃
    D.SeamLoop (withActive (circles 0 Fin.elim0) T))
  (hJ : D.IsRegionGluing (withActive (circles 0 Fin.elim0) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (circles 1 fun _ => b) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (circles 1 fun _ => b) T))) ≃
    D.SeamLoop (withActive (circles 1 fun _ => b) T))
  (hJ' : D.IsRegionGluing (withActive (circles 1 fun _ => b) T) J')

/-- The copy of the point at a marked point of the arc diagram is at that marked point. -/
theorem samePlace_bornPoint_placePoint
    (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString [] ss j).length) 0) :
    (D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ').linkCode.SamePlace
      (D.bornPoint T b J ν hJ J' ν' hJ'
        (D.placePoint (withActive (circles 0 Fin.elim0) T) J ν hJ (Sum.inl z)))
      (D.placePoint (withActive (circles 1 fun _ => b) T) J' ν' hJ' (Sum.inl z)) := by
  cases hp : D.placePoint (withActive (circles 0 Fin.elim0) T) J ν hJ (Sum.inl z) with
  | inl x =>
    obtain ⟨i, c, p, rfl⟩ := D.exists_dart_eq (withActive (circles 0 Fin.elim0) T) J ν hJ x
    cases i using Fin.cases with
    | zero => exact c.elim0
    | succ j =>
      have hon := (D.samePlace_placePoint_inl_iff _ J ν hJ _ _).1 (.inl hp)
      rw [D.slotPlace_dartSlot] at hon
      have hon' := curveSetoid_placeMap D (sameArcs_circles T b) hon
      rw [D.bornPoint_dart]
      refine ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ _).2 ?_).symm
      rw [D.slotPlace_dartSlot]
      exact hon'
  | inr n =>
    obtain ⟨γ, rfl⟩ := D.exists_seam_of_placePoint_eq_inr _ J ν hJ hp
    rw [D.bornPoint_seam]
    exact .inl ((D.placePoint_eq_seam_iff _ J' ν' hJ' _ _).2
      (seamLoopEquiv_mk D (sameArcs_circles T b)
        ((D.placePoint_eq_seam_iff _ J ν hJ _ γ).1 hp))).symm

/-- The joined pairs of marked points of the codes of a birth. -/
abbrev BirthJoin
    (p : MarkedPoint
      (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode.toUnorientedDiagram)
    (q : MarkedPoint
      (D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ').linkCode.toUnorientedDiagram) :
    Prop :=
  ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (Sum.inl (codePoint _ p))
    (Sum.inr (codePoint _ q))

/-- Joined points are at the place of the copy. -/
theorem samePlace_of_birthJoin {p q} (h : BirthJoin D T b J ν hJ J' ν' hJ' p q) :
    (D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ').linkCode.SamePlace
      (D.bornPoint T b J ν hJ J' ν' hJ' p) q := by
  rcases h with ⟨u, v, z, hu, hv, hp, hq⟩ | ⟨x, hx, hy⟩ | ⟨_, _, hf, -, -⟩
  · obtain rfl := Sum.inl_injective hu
    obtain rfl := Sum.inr_injective hv
    rw [isAtMarkedPoint_iff] at hp hq
    refine Canon.LinkDiagram.SamePlace.trans ?_ hq
    rcases p with x | n
    · obtain ⟨i, c, v, rfl⟩ := D.exists_dart_eq (withActive (circles 0 Fin.elim0) T) J ν hJ x
      cases i using Fin.cases with
      | zero => exact c.elim0
      | succ j =>
        have hon := (D.samePlace_placePoint_inl_iff _ J ν hJ _ _).1 hp
        rw [D.slotPlace_dartSlot] at hon
        have hon' := curveSetoid_placeMap D (sameArcs_circles T b) hon
        rw [D.bornPoint_dart]
        refine ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ _).2 ?_).symm
        rw [D.slotPlace_dartSlot]
        exact hon'
    · rw [← Canon.LinkDiagram.eq_of_samePlace_inr hp.symm]
      exact samePlace_bornPoint_placePoint D T b J ν hJ J' ν' hJ' z
  · rw [outsidePoint_eq] at hx hy
    rw [(codePoint _).injective (Sum.inl_injective hx),
      (codePoint _).injective (Sum.inr_injective hy)]
    refine .inl ?_
    rcases x with ⟨j, c, v⟩ | l | ⟨j, l⟩
    · exact D.bornPoint_dart T b J ν hJ J' ν' hJ' j c v
    · exact D.bornPoint_arcLoop T b J ν hJ J' ν' hJ' l
    · exact D.bornPoint_pieceLoop T b J ν hJ J' ν' hJ' j l
  · exact hf.elim

/-- A point is connected with its copy by the joins. -/
theorem birthJoin_bornPoint (p) :
    ∃ q, (D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ').linkCode.SamePlace
        (D.bornPoint T b J ν hJ J' ν' hJ' p) q ∧ BirthJoin D T b J ν hJ J' ν' hJ' p q := by
  have outside : ∀ x, BirthJoin D T b J ν hJ J' ν' hJ' (D.kindPoint T J ν hJ (outsideKind D T x))
      (D.kindPoint T J' ν' hJ' (outsideKind D T x)) := fun x =>
    .inr (.inl ⟨x, congrArg Sum.inl (outsidePoint_eq D T J ν hJ x).symm,
      congrArg Sum.inr (outsidePoint_eq D T J' ν' hJ' x).symm⟩)
  rcases p with x | n
  · obtain ⟨i, c, v, rfl⟩ := D.exists_dart_eq (withActive (circles 0 Fin.elim0) T) J ν hJ x
    cases i using Fin.cases with
    | zero => exact c.elim0
    | succ j =>
      exact ⟨_, .inl (D.bornPoint_dart T b J ν hJ J' ν' hJ' j c v), outside (.inl ⟨j, c, v⟩)⟩
  · rcases D.exists_bornLoop_cases T J ν hJ n with ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨γ, rfl⟩
    · exact ⟨_, .inl (D.bornPoint_arcLoop T b J ν hJ J' ν' hJ' l), outside (.inr (.inl l))⟩
    · exact ⟨_, .inl (D.bornPoint_pieceLoop T b J ν hJ J' ν' hJ' j l),
        outside (.inr (.inr ⟨j, l⟩))⟩
    · obtain ⟨z, hz⟩ := D.exists_inl_of_seamLoop γ
      have hz₀ := (D.placePoint_eq_seam_iff _ J ν hJ _ γ).2 hz
      rw [← hz₀]
      exact ⟨_, samePlace_bornPoint_placePoint D T b J ν hJ J' ν' hJ' z, .inl ⟨_, _, z, rfl, rfl,
        (isAtMarkedPoint_iff D T J ν hJ _ _).2 (Canon.LinkDiagram.samePlace_refl _),
        (isAtMarkedPoint_iff D T J' ν' hJ' _ _).2 (Canon.LinkDiagram.samePlace_refl _)⟩⟩

/-- **The joins of a birth** connect each point with its copy and no more. -/
theorem placeJoined_birth_iff (u v) :
    PlaceJoined (BirthJoin D T b J ν hJ J' ν' hJ') u v ↔
      PlaceJoined (fun p q => q = D.bornPoint T b J ν hJ J' ν' hJ' p) u v := by
  refine ⟨PlaceJoined.mono fun p q h => ?_, PlaceJoined.mono ?_⟩
  · exact .of_samePlace (Canon.LinkDiagram.samePlace_refl _)
      (samePlace_of_birthJoin D T b J ν hJ J' ν' hJ' h).symm
      (.rel _ _ (.inr ⟨_, _, rfl, rfl, rfl⟩))
  · rintro p _ rfl
    obtain ⟨q, hq, hj⟩ := birthJoin_bornPoint D T b J ν hJ J' ν' hJ' p
    exact .of_samePlace (Canon.LinkDiagram.samePlace_refl _) hq
      (.rel _ _ (.inr ⟨_, _, rfl, rfl, hj⟩))

/-- **The joins of a death** connect each point after it with its copy before it and no more. -/
theorem placeJoined_death_iff (u v) :
    PlaceJoined (fun q p => ActJoin D T J' ν' hJ' J ν hJ (fun _ _ => False)
        (Sum.inl (codePoint _ q)) (Sum.inr (codePoint _ p))) u v ↔
      PlaceJoined (fun q p => q = D.bornPoint T b J ν hJ J' ν' hJ' p) u v := by
  refine ⟨PlaceJoined.mono fun q p h => ?_, PlaceJoined.mono ?_⟩
  · exact .of_samePlace (samePlace_of_birthJoin D T b J ν hJ J' ν' hJ'
      (actJoin_swap D T J' ν' hJ' J ν hJ h)).symm (Canon.LinkDiagram.samePlace_refl _)
      (.rel _ _ (.inr ⟨_, _, rfl, rfl, rfl⟩))
  · rintro _ p rfl
    obtain ⟨q, hq, hj⟩ := birthJoin_bornPoint D T b J ν hJ J' ν' hJ' p
    exact .of_samePlace hq (Canon.LinkDiagram.samePlace_refl _)
      (.rel _ _ (.inr ⟨_, _, rfl, rfl, actJoin_swap D T J ν hJ J' ν' hJ' hj⟩))

end ClarkMorrisonWalker
