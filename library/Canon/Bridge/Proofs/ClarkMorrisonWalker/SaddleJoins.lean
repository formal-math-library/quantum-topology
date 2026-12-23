/-
The joins of a saddle inside a diagram are the links of a saddle along a band.
-/
import Canon.Bridge.Proofs.BarNatan.SaddleStep
import Canon.Bridge.Proofs.ClarkMorrisonWalker.PlaceJoined

/-!
# The joins of a saddle on the codes

A saddle in a hole without joins of its own joins the four ends of the hole, each to itself after
the saddle.  With the arcs of the hole before and after it these joins connect the same points as
the links of the saddle along a band: each point with its copy, and both ends of the band with
both its sides.

## Main results

* `ClarkMorrisonWalker.placeJoined_saddle_iff`: the joins of a saddle.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (flat turnback)
open Canon.LinkHomology (MarkedPoint saddleLink)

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

/-- The joined pairs of marked points of the codes. -/
abbrev SaddleJoin
    (p : MarkedPoint (D.composite (withActive (flat a) T) J ν hJ).linkCode.toUnorientedDiagram)
    (q : MarkedPoint
      (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.toUnorientedDiagram) : Prop :=
  ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (Sum.inl (codePoint _ p))
    (Sum.inr (codePoint _ q))

/-- An end of the hole is joined to itself after the saddle. -/
theorem saddleJoin_portPoint (k : Fin 4) :
    PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ') (.inl (D.portPoint T J ν hJ k))
      (.inr (D.portPoint T J' ν' hJ' k)) :=
  .rel _ _ (.inr ⟨_, _, rfl, rfl, .inl ⟨_, _, Sum.inr ⟨0, k⟩, rfl, rfl,
    (isAtMarkedPoint_iff D T J ν hJ _ _).2
      ((D.samePlace_placePoint_iff _ J ν hJ _ _).2 (D.onCurve_portEnd T k)),
    (isAtMarkedPoint_iff D T J' ν' hJ' _ _).2
      ((D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 (D.onCurve_portEnd T k))⟩⟩)

/-- With the arcs of the hole the joins connect all its ends. -/
theorem saddleJoin_ports (k l : Fin 4) :
    PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ') (.inl (D.portPoint T J ν hJ k))
      (.inr (D.portPoint T J' ν' hJ' l)) := by
  refine .trans _ _ _ ?_ (saddleJoin_portPoint D T J ν hJ J' ν' hJ' l)
  have hX : ∀ i, PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ') (.inl (D.portPoint T J ν hJ i))
      (.inl (D.portPoint T J ν hJ (3 - i))) := fun i =>
    .rel _ _ (.inl (.inl ((D.samePlace_placePoint_iff _ J ν hJ _ _).2 (D.onX_arc T i))))
  have hY : ∀ i, PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ') (.inl (D.portPoint T J ν hJ i))
      (.inl (D.portPoint T J ν hJ (1 - i))) := fun i =>
    .trans _ _ _ (saddleJoin_portPoint D T J ν hJ J' ν' hJ' i) (.trans _ _ _
      (.rel _ _ (.inl (.inr ((D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 (D.onY_arc T i)))))
      (.symm _ _ (saddleJoin_portPoint D T J ν hJ J' ν' hJ' (1 - i))))
  have h0 : ∀ i, PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ') (.inl (D.portPoint T J ν hJ 0))
      (.inl (D.portPoint T J ν hJ i)) := by
    intro i
    fin_cases i
    · exact .refl _
    · exact hY 0
    · exact .trans _ _ _ (hY 0) (hX 1)
    · exact hX 0
  exact .trans _ _ _ (.symm _ _ (h0 k)) (h0 l)

variable {b : (D.composite (withActive (flat a) T) J ν hJ).linkCode.SaddleBand}
  {k₁ k₂ l₁ l₂ : Fin 4}
  (h : D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂)

/-- The links of the band connect all ends of the hole. -/
theorem saddleLink_ports (k l : Fin 4) :
    PlaceJoined (saddleLink h.relabelling) (.inl (D.portPoint T J ν hJ k))
      (.inr (D.portPoint T J' ν' hJ' l)) := by
  rcases h.samePlace_port k with e | e <;> rcases h.samePlace_side l with e' | e'
  · exact .of_samePlace e.symm e'.symm
      (.rel _ _ (.inr ⟨_, _, rfl, rfl, _, .inr ⟨.inl rfl, .inl rfl⟩, rfl⟩))
  · exact .of_samePlace e.symm e'.symm
      (.rel _ _ (.inr ⟨_, _, rfl, rfl, _, .inr ⟨.inl rfl, .inr rfl⟩, rfl⟩))
  · exact .of_samePlace e.symm e'.symm
      (.rel _ _ (.inr ⟨_, _, rfl, rfl, _, .inr ⟨.inr rfl, .inl rfl⟩, rfl⟩))
  · exact .of_samePlace e.symm e'.symm
      (.rel _ _ (.inr ⟨_, _, rfl, rfl, _, .inr ⟨.inr rfl, .inr rfl⟩, rfl⟩))

/-- The links of the band connect the points at a marked point outside. -/
theorem saddleLink_placePoint
    (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString (flatEnds a) ss j).length) 0) :
    PlaceJoined (saddleLink h.relabelling)
      (.inl (D.placePoint (withActive (flat a) T) J ν hJ (Sum.inl z)))
      (.inr (D.placePoint (withActive (turnback a) T) J' ν' hJ' (Sum.inl z))) := by
  by_cases hr : Reaches D T (Sum.inl z)
  · obtain ⟨k, hk⟩ := hr
    exact .of_samePlace ((D.samePlace_placePoint_iff _ J ν hJ _ _).2 (onCurve_liftPlace D T hk))
      ((D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 (onCurve_liftPlace D T hk))
      (saddleLink_ports D T J ν hJ J' ν' hJ' h k k)
  · cases hp : D.placePoint (withActive (flat a) T) J ν hJ (Sum.inl z) with
    | inl x =>
      obtain ⟨j, c, p, hxX, hxY⟩ := D.exists_outDart (L := flat a)
        (L' := turnback a) T J ν hJ J' ν' hJ' (numCrossings_flat_turnback a) rfl x
      have hon := (D.samePlace_placePoint_inl_iff _ J ν hJ _ x).1 (.inl hp)
      rw [hxX] at hon
      have honY := onCurve_liftPlace D T (L := turnback a)
        (openCurve_of_onCurve D T (L := flat a) rfl (z := Sum.inl z) hr hon)
      exact .of_samePlace (Canon.LinkDiagram.samePlace_refl _)
        ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ (Prod.map (saddleCrossing T) id x)).2
          (hxY ▸ honY))
        (.rel _ _ (.inr ⟨_, _, rfl, rfl, _, .inl rfl, (h.point_inl x).symm⟩))
    | inr n =>
      obtain ⟨γ, rfl⟩ := D.exists_seam_of_placePoint_eq_inr _ J ν hJ hp
      have hz := (D.placePoint_eq_seam_iff _ J ν hJ _ _).1 hp
      obtain ⟨γ', hγ'⟩ := D.exists_seam_of_not_reaches (L := flat a)
        (L' := turnback a) T rfl hz hr
      rw [(D.placePoint_eq_seam_iff _ J' ν' hJ' _ γ').2 hγ']
      refine .rel _ _ (.inr ⟨_, _, rfl, rfl, _, .inl rfl,
        (h.point_of_actLoop (.inr (.inr ⟨ν.symm γ, ν'.symm γ', z, rfl, rfl, ?_, ?_, ?_⟩))).symm⟩)
      · rw [Equiv.apply_symm_apply]; exact hz
      · rw [Equiv.apply_symm_apply]; exact hγ'
      · rw [Equiv.apply_symm_apply]
        exact (D.forall_portEnd_ne_iff T rfl z γ hz).2 hr

/-- Joined points are connected by the links of the band. -/
theorem saddleLink_of_saddleJoin {p q} (hpq : SaddleJoin D T J ν hJ J' ν' hJ' p q) :
    PlaceJoined (saddleLink h.relabelling) (.inl p) (.inr q) := by
  rcases hpq with ⟨u, v, z, hu, hv, hp, hq⟩ | ⟨x, hx, hy⟩ | ⟨_, _, hf, -, -⟩
  · obtain rfl := Sum.inl_injective hu
    obtain rfl := Sum.inr_injective hv
    rw [isAtMarkedPoint_iff] at hp hq
    exact .of_samePlace hp.symm hq.symm (saddleLink_placePoint D T J ν hJ J' ν' hJ' h z)
  · rw [outsidePoint_eq] at hx hy
    rw [(codePoint _).injective (Sum.inl_injective hx),
      (codePoint _).injective (Sum.inr_injective hy)]
    refine .rel _ _ (.inr ⟨_, _, rfl, rfl, _, .inl rfl, ?_⟩)
    rcases x with ⟨j, c, v⟩ | l | ⟨j, l⟩
    · exact ((h.point_inl _).trans (congrArg Sum.inl
        (D.map_dartSlot_succ (L := flat a) (L' := turnback a) T J ν hJ J' ν' hJ'
          (numCrossings_flat_turnback a) rfl
          j c v))).symm
    · exact (h.point_of_actLoop (.inl ⟨l.2, rfl⟩)).symm
    · exact (h.point_of_actLoop (.inr (.inl ⟨j, l, rfl, rfl⟩))).symm
  · exact hf.elim

/-- A dart outside the hole is joined to the same dart after the saddle. -/
theorem saddleJoin_dart (j : Fin d) (c : Fin (T j).numCrossings) (v : Fin 4) :
    PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ')
      (.inl (D.kindPoint T J ν hJ (.dart j c v)))
      (.inr (h.relabelling.point (b.point (D.kindPoint T J ν hJ (.dart j c v))))) :=
  (h.point_inl _).trans (congrArg Sum.inl (D.map_dartSlot_succ (L := flat a) (L' := turnback a)
    T J ν hJ J' ν' hJ' (numCrossings_flat_turnback a) rfl j c v)) ▸
    .rel _ _ (.inr ⟨_, _, rfl, rfl, .inr (.inl ⟨.inl ⟨j, c, v⟩,
      congrArg Sum.inl (outsidePoint_eq D T J ν hJ (.inl ⟨j, c, v⟩)).symm,
      congrArg Sum.inr (outsidePoint_eq D T J' ν' hJ' (.inl ⟨j, c, v⟩)).symm⟩)⟩)

/-- Linked points are connected by the joins. -/
theorem saddleJoin_of_saddleLink {p q} (hpq : saddleLink h.relabelling p q) :
    PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ') (.inl p) (.inr q) := by
  have outside : ∀ x, PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ')
      (.inl (D.kindPoint T J ν hJ (outsideKind D T x)))
      (.inr (D.kindPoint T J' ν' hJ' (outsideKind D T x))) := fun x =>
    .rel _ _ (.inr ⟨_, _, rfl, rfl, .inr (.inl ⟨x,
      congrArg Sum.inl (outsidePoint_eq D T J ν hJ x).symm,
      congrArg Sum.inr (outsidePoint_eq D T J' ν' hJ' x).symm⟩)⟩)
  have hside : ∀ k q₀, (q₀ = b.newEnds.1 ∨ q₀ = b.newEnds.2) →
      PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ') (.inl (D.portPoint T J ν hJ k))
        (.inr (h.relabelling.point q₀)) := by
    rintro k q₀ (rfl | rfl)
    · exact .of_samePlace (Canon.LinkDiagram.samePlace_refl _) h.samePlace_fst_side
        (saddleJoin_ports D T J ν hJ J' ν' hJ' k l₁)
    · exact .of_samePlace (Canon.LinkDiagram.samePlace_refl _) h.samePlace_snd_side
        (saddleJoin_ports D T J ν hJ J' ν' hJ' k l₂)
  obtain ⟨q₀, hq₀, rfl⟩ := hpq
  rcases hq₀ with rfl | ⟨hp, hq₀⟩
  · rcases p with x | n
    · obtain ⟨i, c, v, rfl⟩ := D.exists_dart_eq (withActive (flat a) T) J ν hJ x
      cases i using Fin.cases with
      | zero => exact c.elim0
      | succ j => exact saddleJoin_dart D T J ν hJ J' ν' hJ' h j c v
    · by_cases hn : b.ends.1 = .inr n ∨ b.ends.2 = .inr n
      · obtain ⟨k, hk⟩ := (h.ends_iff n).1 hn
        rw [b.point_of_ends hn, ← hk]
        exact hside k _ (.inl rfl)
      · obtain ⟨n', hn'⟩ := D.exists_actLoop (L := flat a)
          (L' := turnback a) T J ν hJ J' ν' hJ' rfl rfl rfl (n := n)
          fun k e => hn ((h.ends_iff n).2 ⟨k, e⟩)
        rw [h.point_of_actLoop hn']
        rcases D.eq_numbers_of_actLoop T J ν hJ J' ν' hJ' hn' with
          ⟨l, rfl, rfl⟩ | ⟨j, l, rfl, rfl⟩ | ⟨z, e, e'⟩
        · exact outside (.inr (.inl l))
        · exact outside (.inr (.inr ⟨j, l⟩))
        · rw [e, e']
          exact .rel _ _ (.inr ⟨_, _, rfl, rfl, .inl ⟨_, _, z, rfl, rfl,
            (isAtMarkedPoint_iff D T J ν hJ _ _).2 (Canon.LinkDiagram.samePlace_refl _),
            (isAtMarkedPoint_iff D T J' ν' hJ' _ _).2 (Canon.LinkDiagram.samePlace_refl _)⟩⟩)
  · rcases hp with rfl | rfl
    · exact .of_samePlace h.fst_end (Canon.LinkDiagram.samePlace_refl _) (hside k₁ q₀ hq₀)
    · exact .of_samePlace h.snd_end (Canon.LinkDiagram.samePlace_refl _) (hside k₂ q₀ hq₀)

/-- **The joins of a saddle** connect the same points as the links of the saddle along its band. -/
theorem placeJoined_saddle_iff (u v) :
    PlaceJoined (SaddleJoin D T J ν hJ J' ν' hJ') u v ↔
      PlaceJoined (saddleLink h.relabelling) u v :=
  ⟨PlaceJoined.mono fun _ _ => saddleLink_of_saddleJoin D T J ν hJ J' ν' hJ' h,
    PlaceJoined.mono fun _ _ => saddleJoin_of_saddleLink D T J ν hJ J' ν' hJ' h⟩

end ClarkMorrisonWalker
