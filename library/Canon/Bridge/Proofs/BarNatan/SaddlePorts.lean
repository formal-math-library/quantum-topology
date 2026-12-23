/-
The band on the code that a saddle in a hole makes.
-/
import Canon.Bridge.Proofs.BarNatan.CrossinglessHole
import Canon.Other.Proofs.Lemmas.Knot.Band.Face
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DiagonalChainMaps

/-!
# The band of a saddle in a hole

Outside the hole of a saddle each of the four ends leads to a dart or to another end.  In every
case the saddle is a band on the code of the composite with the two arcs before it: between two
edges, between an edge and a free circle, from an edge to itself, between two free circles, or
from a free circle to itself.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.IsHoleBand`: a band that is the saddle in the hole;
* `BarNatan.OrientedPlanarArcCode.exists_isHoleBand`: there is one.
-/

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open OrientedTangleDiagram (flat turnback)
open ArcDiagram

variable {d : ℕ} {a : Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString (flatEnds a) ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))

section Ports

variable {L : OrientedTangleDiagram (flatEnds a)}
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J) (hL : L.numCrossings = 0)
  (f : Fin 4 → Fin 4) (hf : ∀ k, L.arcs.pair (Sum.inl k) = Sum.inl (f k))
  (s : Set (Fin 4)) (hs : ∀ k ∈ s, ∃ n ∈ s, outPair D T (port T k) = port T n)
  (hsf : ∀ k ∈ s, f k ∈ s)

theorem port_injective : Function.Injective (port T) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj h).2

theorem endPlace_injective : Function.Injective (endPlace T L) := by
  intro w w' h
  rcases openSlot_cases T w with ⟨k, rfl⟩ | ⟨j, c, p, rfl⟩ <;>
    rcases openSlot_cases T w' with ⟨k', rfl⟩ | ⟨j', c', p', rfl⟩
  · rw [endPlace_port, endPlace_port] at h
    exact congrArg (port T) (Sum.inl_injective (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2))
  · rw [endPlace_port, endPlace_outDart] at h
    exact absurd (Sigma.mk.inj (Sum.inr_injective h)).1.symm (Fin.succ_ne_zero j')
  · rw [endPlace_port, endPlace_outDart] at h
    exact absurd (Sigma.mk.inj (Sum.inr_injective h)).1 (Fin.succ_ne_zero j)
  · rw [endPlace_outDart, endPlace_outDart] at h
    obtain ⟨hj, hy⟩ := Sigma.mk.inj (Sum.inr_injective h)
    obtain rfl := Fin.succ_injective _ hj
    have := Sum.inr_injective (eq_of_heq hy)
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj this
    obtain rfl := eq_of_heq hp
    rfl

include hL hf hs hsf in
/-- Ends that the outside and the arcs in the hole join only with one another lie on curves of
their own. -/
theorem port_mem_of_onCurve {k : Fin 4} (hk : k ∈ s) {w : OpenSlot T}
    (h : D.OnCurve (withActive L T) (endPlace T L (port T k)) (endPlace T L w)) :
    ∃ n ∈ s, w = port T n := by
  refine mem_of_onCurve D T hL (S := {w | ∃ n ∈ s, w = port T n}) ?_ ?_ ⟨k, hk, rfl⟩ h
  · rintro w ⟨n, hn, rfl⟩
    obtain ⟨n', hn', he⟩ := hs n hn
    exact ⟨n', hn', he⟩
  · rintro i j hij ⟨n, hn, he⟩
    obtain rfl := port_injective T he
    exact ⟨j, Sum.inl_injective ((hf i).symm.trans hij) ▸ hsf i hn, rfl⟩

include hL hf hs hsf in
theorem not_onCurve_slot {k : Fin 4} (hk : k ∈ s)
    (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) :
    ¬D.OnCurve (withActive L T) (endPlace T L (port T k))
      (D.slotPlace (withActive L T) J ν hJ x) := by
  obtain ⟨i, c, p, rfl⟩ := D.exists_dart_eq (withActive L T) J ν hJ x
  cases i using Fin.cases with
  | zero => exact (hL ▸ c : Fin 0).elim0
  | succ j =>
    rw [D.slotPlace_dartSlot (withActive L T) J ν hJ]
    intro h
    obtain ⟨n, -, hn⟩ := D.port_mem_of_onCurve T hL f hf s hs hsf hk (w := outDart T j c p) h
    exact Fin.succ_ne_zero j (congrArg (fun w : OpenSlot T => w.1.1) hn)

include hL hf hs hsf in
/-- Such an end lies on a free circle. -/
theorem exists_portPoint_eq_inr {k : Fin 4} (hk : k ∈ s) :
    ∃ n, D.portPoint T J ν hJ k = Sum.inr n :=
  let ⟨_, _, h⟩ := D.exists_seam_of_not_onCurve (withActive L T) J ν hJ
    (D.not_onCurve_slot T J ν hJ hL f hf s hs hsf hk)
  ⟨_, h⟩

/-- The direction at a slot. -/
theorem isOutgoing_slot (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) :
    (D.composite (withActive L T) J ν hJ).linkCode.isOutgoing x =
      Sum.elim (fun _ => false) (fun y => (withActive L T y.1).start y.2)
        (D.slotPlace (withActive L T) J ν hJ x) :=
  ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).out_slotDart
    (OrientedTangleDiagram.toOrientation _) x).symm

end Ports

theorem flat_pair (k : Fin 4) :
    (flat a).arcs.pair (Sum.inl k) = Sum.inl (3 - k) := by
  fin_cases k <;> rfl

theorem turnback_pair (k : Fin 4) :
    (turnback a).arcs.pair (Sum.inl k) = Sum.inl (1 - k) := by
  fin_cases k <;> rfl

variable {m : ℕ} (J : D.PieceRegion (withActive (flat a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (flat a) T))) ≃
    D.SeamLoop (withActive (flat a) T))
  (hJ : D.IsRegionGluing (withActive (flat a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (turnback a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (turnback a) T))) ≃
    D.SeamLoop (withActive (turnback a) T))
  (hJ' : D.IsRegionGluing (withActive (turnback a) T) J')

/-- The diagrams before and after a saddle have the same number of crossings, none.  (A named
lemma: the kernel compares the two diagrams slowly, and each with none quickly.) -/
theorem numCrossings_flat_turnback (a : Bool) :
    (flat a).numCrossings = (turnback a).numCrossings :=
  Eq.trans (b := 0) rfl rfl

omit D in
/-- The crossings before a saddle in the hole as crossings after it. -/
abbrev saddleCrossing :
    Fin (∑ i, (withActive (flat a) T i).numCrossings) ≃
      Fin (∑ i, (withActive (turnback a) T i).numCrossings) :=
  actCrossingEquiv (L := flat a) (L' := turnback a) T (numCrossings_flat_turnback a)

/-- A band is the saddle in the hole: after a renumbering of the free circles it gives the edges
after the saddle, its ends are at the ends `k₁`, `k₂` of the hole before and its sides at `l₁`,
`l₂` after. -/
structure IsHoleBand
    (b : (D.composite (withActive (flat a) T) J ν hJ).linkCode.SaddleBand) (k₁ k₂ l₁ l₂ : Fin 4) :
    Prop where
  edge : ∀ x,
    Prod.map (saddleCrossing T) id
        (b.rewire ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x)) =
      (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
        (Prod.map (saddleCrossing T) id x)
  cover : ∀ k,
    D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T k))
        (endPlace T (flat a) (port T k₁)) ∨
      D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T k))
        (endPlace T (flat a) (port T k₂))
  cover' : ∀ k,
    D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T k))
        (endPlace T (turnback a) (port T l₁)) ∨
      D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T k))
        (endPlace T (turnback a) (port T l₂))
  fst_end : (D.composite (withActive (flat a) T) J ν hJ).linkCode.SamePlace b.ends.1
      (D.portPoint T J ν hJ k₁)
  snd_end : (D.composite (withActive (flat a) T) J ν hJ).linkCode.SamePlace b.ends.2
      (D.portPoint T J ν hJ k₂)
  fst_side : ∀ x, b.newEnds.1 = .inl x →
    (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.SamePlace
        (.inl (Prod.map (saddleCrossing T) id x)) (D.portPoint T J' ν' hJ' l₁)
  snd_side : ∀ x, b.newEnds.2 = .inl x →
    (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.SamePlace
        (.inl (Prod.map (saddleCrossing T) id x)) (D.portPoint T J' ν' hJ' l₂)
  fst_circle : ∀ q, b.newEnds.1 = .inr q → ∃ n, D.portPoint T J' ν' hJ' l₁ = .inr n
  snd_circle : ∀ q, b.newEnds.2 = .inr q → ∃ n, D.portPoint T J' ν' hJ' l₂ = .inr n
  same_circle : ∀ q n, b.newEnds.1 = .inr q → D.portPoint T J' ν' hJ' l₁ = .inr n →
    (b.newEnds.2 = .inr q ↔ D.portPoint T J' ν' hJ' l₂ = .inr n)

theorem onX_arc (k : Fin 4) :
    D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T k))
    (endPlace T (flat a) (port T (3 - k))) :=
  onCurve_endPlace_port D T k _ (flat_pair k)

theorem onY_arc (k : Fin 4) :
    D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T k))
    (endPlace T (turnback a) (port T (1 - k))) :=
  onCurve_endPlace_port D T k _ (turnback_pair k)

/-- An end that the outside leads to a dart has a slot on its arc in both composites. -/
theorem exists_portSlot {k : Fin 4} (hk : ∀ n, outPair D T (port T k) ≠ port T n) :
    ∃ x, D.slotPlace (withActive (flat a) T) J ν hJ x =
        endPlace T (flat a) (outPair D T (port T k)) ∧
      D.slotPlace (withActive (turnback a) T) J' ν' hJ' (Prod.map (saddleCrossing T) id x) =
          endPlace T (turnback a) (outPair D T (port T k)) := by
  rcases openSlot_cases T (outPair D T (port T k)) with ⟨n, hn⟩ | ⟨j, c, p, hj⟩
  · exact absurd hn (hk n)
  · rw [hj]
    exact D.exists_slot (L := flat a)
      (L' := turnback a) T J ν hJ J' ν' hJ' (numCrossings_flat_turnback a) rfl j c p

theorem edge_eq_of_onX {x y :
    Fin (D.composite (withActive (flat a) T) J ν hJ).numCrossings × Fin 4} (hne : y ≠ x)
    (h : D.OnCurve (withActive (flat a) T) (D.slotPlace (withActive (flat a) T) J ν hJ x)
        (D.slotPlace (withActive (flat a) T) J ν hJ y)) :
        (D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x = y :=
  (((D.onCurve_slotPlace_iff _ J ν hJ x y).1 h).resolve_left hne).symm

theorem edge_eq_of_onY {x y :
    Fin (D.composite (withActive (flat a) T) J ν hJ).numCrossings × Fin 4} (hne : y ≠ x)
    (h : D.OnCurve (withActive (turnback a) T) (D.slotPlace (withActive (turnback a) T) J' ν' hJ'
        (Prod.map (saddleCrossing T) id x)) (D.slotPlace (withActive (turnback a) T) J' ν' hJ'
        (Prod.map (saddleCrossing T) id y))) :
    (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
        (Prod.map (saddleCrossing T) id x) = (Prod.map (saddleCrossing T) id) y :=
  (((D.onCurve_slotPlace_iff _ J' ν' hJ' _ _).1 h).resolve_left
    fun e => hne ((((actCrossingEquiv (L := flat a)
      (L' := turnback a) T (numCrossings_flat_turnback a)).injective.prodMap
        Function.injective_id) e) :)).symm

/-- Away from the hole the edges agree. -/
theorem edge_saddle_of_not_reach (b :
    (D.composite (withActive (flat a) T) J ν hJ).linkCode.SaddleBand)
    (x : Fin (D.composite (withActive (flat a) T) J ν hJ).numCrossings × Fin 4) (hx : ∀ k,
        ¬D.OnCurve (withActive (flat a) T) (D.slotPlace (withActive (flat a) T) J ν hJ x)
        (endPlace T (flat a) (port T k)))
    (hb : b.rewire ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x) =
        (D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x) :
    (Prod.map (saddleCrossing T) id)
        (b.rewire ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x)) =
        (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
        (Prod.map (saddleCrossing T) id x) := by
  rw [hb]
  exact (D.edge_of_not_onCurve (L := flat a)
    (L' := turnback a) T J ν hJ J' ν' hJ' (numCrossings_flat_turnback a) rfl x hx).symm

include J' ν' hJ' in
/-- When the outside joins no two ends, the band lies between two edges. -/
theorem exists_isHoleBand_none (hX :
    (D.composite (withActive (flat a) T) J ν hJ).linkTangle.IsPlanar)
    (hY : (D.composite (withActive (turnback a) T) J' ν' hJ').linkTangle.IsPlanar)
    (hd : ∀ k n, outPair D T (port T k) ≠ port T n) :
    ∃ b k₁ k₂ l₁ l₂, D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂ := by
  classical
  choose s hs hs' using fun k => D.exists_portSlot T J ν hJ J' ν' hJ' (hd k)
  have hnX : ∀ k,
      D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T k))
      (D.slotPlace (withActive (flat a) T) J ν hJ (s k)) := fun k => by
    rw [hs]
    exact onCurve_outPair D T _
  have hnY : ∀ k,
      D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T k))
      (D.slotPlace (withActive (turnback a) T) J' ν' hJ' (Prod.map (saddleCrossing T) id (s k))) :=
      fun k => by
    rw [hs']
    exact onCurve_outPair D T _
  have hinj : Function.Injective s := fun k n e => port_injective T
    ((Function.LeftInverse.injective (outPair_outPair D T))
      (endPlace_injective T ((hs k).symm.trans ((congrArg _ e).trans (hs n)))))
  have h3 : ∀ k : Fin 4, 3 - k ≠ k := by decide
  have h1 : ∀ k : Fin 4, 1 - k ≠ k := by decide
  have hedgeX : ∀ k, (D.composite (withActive (flat a) T) J ν hJ).linkCode.edge (s k) =
      s (3 - k) := fun k =>
    D.edge_eq_of_onX T J ν hJ (hinj.ne (h3 k)) ((curveSetoid _ _).trans
      ((curveSetoid _ _).symm (hnX k)) ((curveSetoid _ _).trans (D.onX_arc T k) (hnX _)))
  have hedgeY : ∀ k,
      (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
      (Prod.map (saddleCrossing T) id (s k)) = (Prod.map (saddleCrossing T) id) (s (1 - k)) :=
      fun k =>
    D.edge_eq_of_onY T J ν hJ J' ν' hJ' (hinj.ne (h1 k)) ((curveSetoid _ _).trans
      ((curveSetoid _ _).symm (hnY k)) ((curveSetoid _ _).trans (D.onY_arc T k) (hnY _)))
  have hreach : ∀ x k,
      D.OnCurve (withActive (flat a) T) (D.slotPlace (withActive (flat a) T) J ν hJ x)
      (endPlace T (flat a) (port T k)) → ∃ n, x = s n := by
    intro x k hk
    rcases (D.onCurve_slotPlace_iff _ J ν hJ (s k) x).1
      ((curveSetoid _ _).symm ((curveSetoid _ _).trans hk (hnX k))) with rfl | rfl
    · exact ⟨k, rfl⟩
    · exact ⟨_, hedgeX k⟩
  have hout : ∀ k, (D.composite (withActive (flat a) T) J ν hJ).linkCode.isOutgoing (s k) =
      (flatEnds a).get k := by
    intro k
    rw [D.isOutgoing_slot T J ν hJ, hs]
    have ho : openStart (a := a) T (outPair D T (port T k)) = (flatEnds a).get k :=
      (openStart_outPair D T _).trans (Bool.not_not _)
    rcases openSlot_cases T (outPair D T (port T k)) with ⟨n, hn⟩ | ⟨j, c, p, hj⟩
    · exact absurd hn (hd k n)
    · rw [hj] at ho ⊢
      exact ho
  obtain ⟨k₀, hk₀', hfour⟩ : ∃ k₀ : Fin 4,
      ((flatEnds a).get k₀ = true ∧ (flatEnds a).get (k₀ + 2) = true) ∧
        ∀ n : Fin 4, n = k₀ ∨ n = k₀ + 2 ∨ n = 3 - k₀ ∨ n = 3 - (k₀ + 2) := by
    cases a
    exacts [⟨3, ⟨rfl, rfl⟩, by decide⟩, ⟨0, ⟨rfl, rfl⟩, by decide⟩]
  have hx : (D.composite (withActive (flat a) T) J ν hJ).linkCode.isOutgoing (s k₀) = true :=
      (hout _).trans hk₀'.1
  have hu : (D.composite (withActive (flat a) T) J ν hJ).linkCode.isOutgoing (s (k₀ + 2)) = true :=
      (hout _).trans hk₀'.2
  have hne : s k₀ ≠ s (k₀ + 2) :=
    hinj.ne ((by decide : ∀ k : Fin 4, k ≠ k + 2) k₀)
  let e := actCrossingEquiv (L := flat a)
    (L' := turnback a) T (numCrossings_flat_turnback a)
  let φ : Fin (D.composite (withActive (flat a) T) J ν hJ).linkCode.numCrossings × Fin 4 ≃
      Fin (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.numCrossings × Fin 4 :=
    e.prodCongr (Equiv.refl _)
  have heq : ∀ y, y ≠ s k₀ → y ≠ s (k₀ + 2) →
      y ≠ (D.composite (withActive (flat a) T) J ν hJ).linkCode.edge (s k₀) →
      y ≠ (D.composite (withActive (flat a) T) J ν hJ).linkCode.edge (s (k₀ + 2)) → ∀ k,
          ¬D.OnCurve (withActive (flat a) T) (D.slotPlace (withActive (flat a) T) J ν hJ y)
          (endPlace T (flat a) (port T k)) := by
    intro y h₁ h₂ h₃ h₄ k hk
    rw [hedgeX] at h₃ h₄
    obtain ⟨n, rfl⟩ := hreach y k hk
    rcases hfour n with rfl | rfl | rfl | rfl
    exacts [h₁ rfl, h₂ rfl, h₃ rfl, h₄ rfl]
  have hswap : ∀ k : Fin 4, 3 - (k + 2) = 1 - k ∧ 1 - (k + 2) = 3 - k := by decide
  have hband : (D.composite (withActive (flat a) T) J ν hJ).linkCode.CanBand (s k₀) (s (k₀ + 2)) :=
      by
    refine Canon.LinkDiagram.canBand_of_exists_potential
      (e' := fun y =>
          φ.symm ((D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge (φ y)))
      (Canon.LinkHomology.isPlanar_of_ofLinkDiagram hX) hx hu ?_ ?_
      (fun y => by
        show φ.symm ((D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
            (φ (φ.symm ((D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge (φ y)))))
            = y
        rw [Equiv.apply_symm_apply,
            (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge_edge,
            Equiv.symm_apply_apply]) ?_ ?_
    · refine φ.symm_apply_eq.2 ?_
      show (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
          (Prod.map (saddleCrossing T) id (s k₀)) = (Prod.map (saddleCrossing T) id) _
      exact (hedgeY k₀).trans
          (congrArg (Prod.map (saddleCrossing T) id) ((congrArg s (hswap k₀).1.symm).trans
        (hedgeX (k₀ + 2)).symm))
    · refine φ.symm_apply_eq.2 ?_
      show (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
          (Prod.map (saddleCrossing T) id (s (k₀ + 2))) = (Prod.map (saddleCrossing T) id) _
      exact (hedgeY _).trans
          (congrArg (Prod.map (saddleCrossing T) id) ((congrArg s (hswap k₀).2).trans
        (hedgeX k₀).symm))
    · intro y h₁ h₂ h₃ h₄
      refine φ.symm_apply_eq.2 ?_
      exact D.edge_of_not_onCurve (L := flat a)
        (L' := turnback a) T J ν hJ J' ν' hJ' (numCrossings_flat_turnback a) rfl y
        (heq y h₁ h₂ h₃ h₄)
    · intro z hz hz'
      obtain ⟨ψ, hψ, hψ'⟩ := (Canon.LinkHomology.isPlanar_of_ofLinkDiagram hY).exists_potential
        (z := fun y => z (φ.symm y))
        (fun y => by
          have := hz (φ.symm y)
          rw [Equiv.apply_symm_apply] at this
          exact this) fun c => by
          have := hz' (e.symm c)
          exact this
      refine ⟨fun y => ψ (φ y), fun y => ?_, fun y => ?_⟩
      · have h := hψ (φ y)
        refine (congrArg ψ ?_).trans h
        show φ ((D.composite (withActive (flat a) T) J ν hJ).linkCode.turn
            (φ.symm ((D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge (φ y)))) = _
        refine Eq.trans ?_
            (congrArg (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.turn
            (φ.apply_symm_apply _))
        rfl
      · show ψ (φ
          (φ.symm ((D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge (φ y)))) - ψ
          (φ y) = z y
        rw [Equiv.apply_symm_apply, hψ', Equiv.symm_apply_apply]
  have hrew : ∀ n, (Canon.LinkDiagram.SaddleBand.betweenEdges _ _ hx hu hne hband).rewire (s n) =
      s (n + 2) := by
    intro n
    show Equiv.swap (s k₀) (s (k₀ + 2))
        (Equiv.swap ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge (s k₀))
      ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge (s (k₀ + 2))) (s n)) = s (n + 2)
    rw [hedgeX, hedgeX]
    erw [hinj.swap_apply, hinj.swap_apply]
    exact congrArg s ((by decide : ∀ k n : Fin 4,
      Equiv.swap k (k + 2) (Equiv.swap (3 - k) (3 - (k + 2)) n) = n + 2) k₀ n)
  refine ⟨.betweenEdges _ _ hx hu hne hband, k₀, k₀ + 2, k₀, k₀ + 2, ⟨fun x => ?_, fun k => ?_,
    fun k => ?_, ?_, ?_, ?_, ?_, fun q h => absurd h Sum.inl_ne_inr,
    fun q h => absurd h Sum.inl_ne_inr, fun q n h => absurd h Sum.inl_ne_inr⟩⟩
  · by_cases hr : ∃ k,
      D.OnCurve (withActive (flat a) T) (D.slotPlace (withActive (flat a) T) J ν hJ x)
      (endPlace T (flat a) (port T k))
    · obtain ⟨k, hk⟩ := hr
      obtain ⟨n, rfl⟩ := hreach x k hk
      rw [hedgeX, hrew, hedgeY, (by decide : ∀ k : Fin 4, 3 - k + 2 = 1 - k) n]
    · refine D.edge_saddle_of_not_reach T J ν hJ J' ν' hJ' _ x (not_exists.1 hr) ?_
      have hr' : ∀ n, (D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x ≠ s n := by
        intro n he
        have : x = s (3 - n) :=
            by rw [← hedgeX, ← he, (D.composite (withActive (flat a) T) J ν hJ).linkCode.edge_edge]
        exact hr ⟨_, this ▸ (curveSetoid _ _).symm (hnX (3 - n))⟩
      show Equiv.swap _ _ (Equiv.swap _ _ _) = _
      rw [hedgeX, hedgeX, Equiv.swap_apply_of_ne_of_ne (hr' _) (hr' _),
        Equiv.swap_apply_of_ne_of_ne (hr' _) (hr' _)]
  · rcases hfour k with rfl | rfl | rfl | rfl
    · exact .inl ((curveSetoid _ _).refl _)
    · exact .inr ((curveSetoid _ _).refl _)
    · exact .inl ((curveSetoid _ _).symm (D.onX_arc T k₀))
    · exact .inr ((curveSetoid _ _).symm (D.onX_arc T (k₀ + 2)))
  · rcases hfour k with rfl | rfl | rfl | rfl
    · exact .inl ((curveSetoid _ _).refl _)
    · exact .inr ((curveSetoid _ _).refl _)
    · rw [← (hswap k₀).2]
      exact .inr ((curveSetoid _ _).symm (D.onY_arc T (k₀ + 2)))
    · rw [(hswap k₀).1]
      exact .inl ((curveSetoid _ _).symm (D.onY_arc T k₀))
  · exact ((D.samePlace_placePoint_inl_iff _ J ν hJ _ _).2 (hnX k₀)).symm
  · exact ((D.samePlace_placePoint_inl_iff _ J ν hJ _ _).2 (hnX _)).symm
  · intro x e
    obtain rfl := Sum.inl_injective e
    exact ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ _).2 (hnY k₀)).symm
  · intro x e
    obtain rfl := Sum.inl_injective e
    exact ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ _).2 (hnY _)).symm

/-- An end joined outside to the next, and the two others led to darts. -/
theorem exists_isHoleBand_one {k : Fin 4} (hk : outPair D T (port T k) = port T (k + 1))
    (h2 : ∀ n, outPair D T (port T (k + 2)) ≠ port T n)
    (h3 : ∀ n, outPair D T (port T (k + 3)) ≠ port T n) :
    ∃ b k₁ k₂ l₁ l₂, D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂ := by
  classical
  obtain ⟨x, hx, hx'⟩ := D.exists_portSlot T J ν hJ J' ν' hJ' h2
  obtain ⟨u, hu, hu'⟩ := D.exists_portSlot T J ν hJ J' ν' hJ' h3
  have hxX : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T (k + 2)))
      (D.slotPlace (withActive (flat a) T) J ν hJ x) := hx ▸ onCurve_outPair D T _
  have hxY : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T (k + 2)))
      (D.slotPlace (withActive (turnback a) T) J' ν' hJ' (Prod.map (saddleCrossing T) id x)) :=
      hx' ▸ onCurve_outPair D T _
  have huX : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T (k + 3)))
      (D.slotPlace (withActive (flat a) T) J ν hJ u) := hu ▸ onCurve_outPair D T _
  have huY : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T (k + 3)))
      (D.slotPlace (withActive (turnback a) T) J' ν' hJ' (Prod.map (saddleCrossing T) id u)) :=
      hu' ▸ onCurve_outPair D T _
  have hne : u ≠ x := by
    rintro rfl
    exact (by decide : ∀ k : Fin 4, k + 2 ≠ k + 3) k (port_injective T
      (Function.LeftInverse.injective (outPair_outPair D T)
        (endPlace_injective T (hx.symm.trans hu))))
  have hkX : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T k))
      (endPlace T (flat a) (port T (k + 1))) := hk ▸ onCurve_outPair D T _
  have hkY : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T k))
      (endPlace T (turnback a) (port T (k + 1))) := hk ▸ onCurve_outPair D T _
  have hk' : outPair D T (port T (k + 1)) = port T k := by rw [← hk, outPair_outPair]
  have hs : ∀ n ∈ ({k, k + 1} : Set (Fin 4)), ∃ n' ∈ ({k, k + 1} : Set (Fin 4)),
      outPair D T (port T n) = port T n' := by
    rintro n (rfl | rfl)
    exacts [⟨_, .inr rfl, hk⟩, ⟨_, .inl rfl, hk'⟩]
  have hall : ∀ k n : Fin 4, n = k ∨ n = k + 1 ∨ n = k + 2 ∨ n = k + 3 := by decide
  by_cases hev : k + k = 0
  · -- the two arcs before are one curve, an arc after closes with the outside
    obtain ⟨ha, hb, hc, hd⟩ :=
      (by decide : ∀ k : Fin 4, k + k = 0 →
        3 - (k + 2) = k + 1 ∧ 3 - k = k + 3 ∧ 1 - k = k + 1 ∧ 1 - (k + 2) = k + 3) k hev
    have hX1 : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T (k + 1)))
        (endPlace T (flat a) (port T (k + 2))) :=
      (curveSetoid _ _).symm (ha ▸ D.onX_arc T (k + 2))
    have hX0 : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T k))
        (endPlace T (flat a) (port T (k + 2))) := (curveSetoid _ _).trans hkX hX1
    have hX3 : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T (k + 3)))
        (endPlace T (flat a) (port T (k + 2))) :=
      (curveSetoid _ _).trans ((curveSetoid _ _).symm (hb ▸ D.onX_arc T k)) hX0
    have hcov : ∀ n,
        D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T n))
        (endPlace T (flat a) (port T (k + 2))) := by
      intro n
      rcases hall k n with rfl | rfl | rfl | rfl
      exacts [hX0, hX1, (curveSetoid _ _).refl _, hX3]
    have hY3 : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T (k + 2)))
        (endPlace T (turnback a) (port T (k + 3))) := hd ▸ D.onY_arc T (k + 2)
    have hclosed : ∀ n ∈ ({k, k + 1} : Set (Fin 4)), 1 - n ∈ ({k, k + 1} : Set (Fin 4)) := by
      rintro n (rfl | rfl)
      · exact .inr hc
      · rw [← hc]
        exact .inl ((by decide : ∀ k : Fin 4, 1 - (1 - k) = k) k)
    have hEX : (D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x = u :=
        D.edge_eq_of_onX T J ν hJ hne
      ((curveSetoid _ _).trans ((curveSetoid _ _).symm hxX)
        ((curveSetoid _ _).trans ((curveSetoid _ _).symm hX3) huX))
    have hEY : (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
        (Prod.map (saddleCrossing T) id x) = (Prod.map (saddleCrossing T) id) u :=
      D.edge_eq_of_onY T J ν hJ J' ν' hJ' hne
      ((curveSetoid _ _).trans ((curveSetoid _ _).symm hxY) ((curveSetoid _ _).trans hY3 huY))
    refine ⟨.onEdge x, k + 2, k + 2, k + 2, k, ⟨fun y => ?_, fun n => .inl (hcov n), fun n => ?_,
      ?_, ?_, fun y e => ?_, fun y e => absurd e Sum.inr_ne_inl,
      fun q e => absurd e Sum.inl_ne_inr, fun q _ => ?_, fun q n e => absurd e Sum.inl_ne_inr⟩⟩
    · by_cases hr : ∃ n,
        D.OnCurve (withActive (flat a) T) (D.slotPlace (withActive (flat a) T) J ν hJ y)
        (endPlace T (flat a) (port T n))
      · obtain ⟨n, hn⟩ := hr
        rcases (D.onCurve_slotPlace_iff _ J ν hJ x y).1 ((curveSetoid _ _).symm
          ((curveSetoid _ _).trans hn ((curveSetoid _ _).trans (hcov n) hxX))) with rfl | rfl
        · exact (congrArg (Prod.map (saddleCrossing T) id) hEX).trans hEY.symm
        · show (Prod.map (saddleCrossing T) id)
            ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge
            ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x)) = _
          rw [(D.composite (withActive (flat a) T) J ν hJ).linkCode.edge_edge, hEX, ← hEY,
              (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge_edge]
      · exact D.edge_saddle_of_not_reach T J ν hJ J' ν' hJ' _ y (not_exists.1 hr) rfl
    · rcases hall k n with rfl | rfl | rfl | rfl
      exacts [.inr ((curveSetoid _ _).refl _), .inr ((curveSetoid _ _).symm hkY),
        .inl ((curveSetoid _ _).refl _), .inl ((curveSetoid _ _).symm hY3)]
    · exact ((D.samePlace_placePoint_inl_iff _ J ν hJ _ _).2 hxX).symm
    · exact ((D.samePlace_placePoint_inl_iff _ J ν hJ _ _).2 hxX).symm
    · obtain rfl := Sum.inl_injective e
      exact ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ _).2 hxY).symm
    · exact D.exists_portPoint_eq_inr T J' ν' hJ' rfl (fun n => 1 - n) turnback_pair _ hs hclosed
        (.inl rfl)
  · -- an arc before closes with the outside, the two arcs after are one curve
    obtain ⟨ha, hb, hc, hd⟩ :=
      (by decide : ∀ k : Fin 4, k + k ≠ 0 →
        3 - k = k + 1 ∧ 3 - (k + 2) = k + 3 ∧ 1 - k = k + 3 ∧ 1 - (k + 1) = k + 2) k hev
    have hclosed : ∀ n ∈ ({k, k + 1} : Set (Fin 4)), 3 - n ∈ ({k, k + 1} : Set (Fin 4)) := by
      rintro n (rfl | rfl)
      · exact .inr ha
      · rw [← ha]
        exact .inl ((by decide : ∀ k : Fin 4, 3 - (3 - k) = k) k)
    obtain ⟨i, hi⟩ := D.exists_portPoint_eq_inr T J ν hJ rfl (fun n => 3 - n) flat_pair _ hs
      hclosed (k := k) (.inl rfl)
    have hX3 : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T (k + 2)))
        (endPlace T (flat a) (port T (k + 3))) := hb ▸ D.onX_arc T (k + 2)
    have hY1 : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T (k + 1)))
        (endPlace T (turnback a) (port T (k + 2))) := hd ▸ D.onY_arc T (k + 1)
    have hY0 : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T k))
        (endPlace T (turnback a) (port T (k + 2))) := (curveSetoid _ _).trans hkY hY1
    have hY3 : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T (k + 3)))
        (endPlace T (turnback a) (port T (k + 2))) :=
      (curveSetoid _ _).trans ((curveSetoid _ _).symm (hc ▸ D.onY_arc T k)) hY0
    have hEX : (D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x = u :=
        D.edge_eq_of_onX T J ν hJ hne
      ((curveSetoid _ _).trans ((curveSetoid _ _).symm hxX) ((curveSetoid _ _).trans hX3 huX))
    have hEY : (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
        (Prod.map (saddleCrossing T) id x) = (Prod.map (saddleCrossing T) id) u :=
      D.edge_eq_of_onY T J ν hJ J' ν' hJ' hne
      ((curveSetoid _ _).trans ((curveSetoid _ _).symm hxY)
        ((curveSetoid _ _).trans ((curveSetoid _ _).symm hY3) huY))
    refine ⟨.edgeCircle x i, k + 2, k, k + 2, k + 2, ⟨fun y => ?_, fun n => ?_, fun n => .inl ?_,
      ?_, .inl hi.symm, fun y e => ?_, fun y e => ?_, fun q e => absurd e Sum.inl_ne_inr,
      fun q e => absurd e Sum.inl_ne_inr, fun q n e => absurd e Sum.inl_ne_inr⟩⟩
    · by_cases hr : ∃ n,
        D.OnCurve (withActive (flat a) T) (D.slotPlace (withActive (flat a) T) J ν hJ y)
        (endPlace T (flat a) (port T n))
      · obtain ⟨n, hn⟩ := hr
        have hn' : D.OnCurve (withActive (flat a) T) (D.slotPlace (withActive (flat a) T) J ν hJ y)
            (D.slotPlace (withActive (flat a) T) J ν hJ x) := by
          rcases hall k n with rfl | rfl | rfl | rfl
          · exact absurd ((curveSetoid _ _).symm hn) (D.not_onCurve_slot T J ν hJ rfl
              (fun n => 3 - n) flat_pair _ hs hclosed (.inl rfl) y)
          · exact absurd ((curveSetoid _ _).symm hn) (D.not_onCurve_slot T J ν hJ rfl
              (fun n => 3 - n) flat_pair _ hs hclosed (.inr rfl) y)
          · exact (curveSetoid _ _).trans hn hxX
          · exact (curveSetoid _ _).trans hn
              ((curveSetoid _ _).trans ((curveSetoid _ _).symm hX3) hxX)
        rcases (D.onCurve_slotPlace_iff _ J ν hJ x y).1 ((curveSetoid _ _).symm hn') with
          rfl | rfl
        · exact (congrArg (Prod.map (saddleCrossing T) id) hEX).trans hEY.symm
        · show (Prod.map (saddleCrossing T) id)
            ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge
            ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge x)) = _
          rw [(D.composite (withActive (flat a) T) J ν hJ).linkCode.edge_edge, hEX, ← hEY,
              (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge_edge]
      · exact D.edge_saddle_of_not_reach T J ν hJ J' ν' hJ' _ y (not_exists.1 hr) rfl
    · rcases hall k n with rfl | rfl | rfl | rfl
      exacts [.inr ((curveSetoid _ _).refl _), .inr ((curveSetoid _ _).symm hkX),
        .inl ((curveSetoid _ _).refl _), .inl ((curveSetoid _ _).symm hX3)]
    · rcases hall k n with rfl | rfl | rfl | rfl
      exacts [hY0, hY1, (curveSetoid _ _).refl _, hY3]
    · exact ((D.samePlace_placePoint_inl_iff _ J ν hJ _ _).2 hxX).symm
    · obtain rfl := Sum.inl_injective e
      exact ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ _).2 hxY).symm
    · obtain rfl := Sum.inl_injective e
      exact ((D.samePlace_placePoint_inl_iff _ J' ν' hJ' _ _).2 hxY).symm

/-- When the outside joins the ends in two pairs, the band lies on free circles. -/
theorem exists_isHoleBand_two {k : Fin 4} (hk : outPair D T (port T k) = port T (k + 1))
    (hk2 : outPair D T (port T (k + 2)) = port T (k + 3)) :
    ∃ b k₁ k₂ l₁ l₂, D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂ := by
  classical
  have hk' : outPair D T (port T (k + 1)) = port T k := by rw [← hk, outPair_outPair]
  have hk2' : outPair D T (port T (k + 3)) = port T (k + 2) := by rw [← hk2, outPair_outPair]
  have hall : ∀ k n : Fin 4, n = k ∨ n = k + 1 ∨ n = k + 2 ∨ n = k + 3 := by decide
  have hs : ∀ n ∈ (Set.univ : Set (Fin 4)), ∃ n' ∈ (Set.univ : Set (Fin 4)),
      outPair D T (port T n) = port T n' := by
    intro n _
    rcases hall k n with rfl | rfl | rfl | rfl
    exacts [⟨_, trivial, hk⟩, ⟨_, trivial, hk'⟩, ⟨_, trivial, hk2⟩, ⟨_, trivial, hk2'⟩]
  have hedge : ∀ (b : (D.composite (withActive (flat a) T) J ν hJ).linkCode.SaddleBand), b.rewire =
      1 → ∀ y,
      (Prod.map (saddleCrossing T) id)
          (b.rewire ((D.composite (withActive (flat a) T) J ν hJ).linkCode.edge y)) =
          (D.composite (withActive (turnback a) T) J' ν' hJ').linkCode.edge
          (Prod.map (saddleCrossing T) id y) :=
    fun b hb y => D.edge_saddle_of_not_reach T J ν hJ J' ν' hJ' b y
      (fun n hn => D.not_onCurve_slot T J ν hJ rfl (fun n => 3 - n) flat_pair _ hs
        (fun _ _ => trivial) (k := n) trivial y ((curveSetoid _ _).symm hn))
      (by rw [hb]; rfl)
  have hpair : ∀ {n n'}, outPair D T (port T n) = port T n' →
      D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T n))
          (endPlace T (flat a) (port T n')) ∧
          D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T n))
          (endPlace T (turnback a) (port T n')) :=
    fun hn => ⟨hn ▸ onCurve_outPair D T _, hn ▸ onCurve_outPair D T _⟩
  obtain ⟨i₀, hi₀⟩ := D.exists_portPoint_eq_inr T J ν hJ rfl (fun n => 3 - n) flat_pair _ hs
    (fun _ _ => trivial) (k := 0) trivial
  obtain ⟨i₁, hi₁⟩ := D.exists_portPoint_eq_inr T J ν hJ rfl (fun n => 3 - n) flat_pair _ hs
    (fun _ _ => trivial) (k := 1) trivial
  have hcirc := fun n => D.exists_portPoint_eq_inr T J' ν' hJ' rfl (fun n => 1 - n) turnback_pair _
    hs (fun _ _ => trivial) (k := n) trivial
  by_cases hev : k + k = 0
  · obtain ⟨h01, h23⟩ : outPair D T (port T 0) = port T 1 ∧ outPair D T (port T 2) = port T 3 := by
      rcases (by decide : ∀ k : Fin 4, k + k = 0 → k = 0 ∨ k = 2) k hev with rfl | rfl
      exacts [⟨hk, hk2⟩, ⟨hk2, hk⟩]
    have hX1 : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T 1))
        (endPlace T (flat a) (port T 0)) := (curveSetoid _ _).symm (hpair h01).1
    have hX3 : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T 3))
        (endPlace T (flat a) (port T 0)) :=
      (curveSetoid _ _).symm (D.onX_arc T 0)
    refine ⟨.onCircle i₀, 0, 0, 0, 2, ⟨hedge _ rfl, fun n => .inl ?_, fun n => ?_, .inl hi₀.symm,
      .inl hi₀.symm, fun y e => absurd e Sum.inr_ne_inl, fun y e => absurd e Sum.inr_ne_inl,
      fun q _ => hcirc 0, fun q _ => hcirc 2, fun q n e hn => iff_of_false ?_ ?_⟩⟩
    · fin_cases n
      exacts [(curveSetoid _ _).refl _, hX1,
        (curveSetoid _ _).trans (hpair h23).1 hX3, hX3]
    · fin_cases n
      exacts [.inl ((curveSetoid _ _).refl _), .inl ((curveSetoid _ _).symm (D.onY_arc T 0)),
        .inr ((curveSetoid _ _).refl _), .inr ((curveSetoid _ _).symm (D.onY_arc T 2))]
    · intro e'
      exact (Fin.castSucc_lt_last i₀).ne (Sum.inr_injective (e.trans e'.symm))
    · intro e'
      have h02 : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T 0))
          (endPlace T (turnback a) (port T 2)) :=
        (D.samePlace_placePoint_iff _ J' ν' hJ' _ _).1 (.inl (hn.trans e'.symm))
      obtain ⟨n', hn', he⟩ := D.port_mem_of_onCurve T (L := turnback a) rfl
        (fun n => 1 - n) turnback_pair {0, 1} (by
          rintro n (rfl | rfl)
          exacts [⟨1, .inr rfl, h01⟩, ⟨0, .inl rfl, by rw [← h01, outPair_outPair]⟩])
        (by rintro n (rfl | rfl) <;> simp) (.inl rfl) h02
      obtain rfl := port_injective T he
      simp at hn'
  · obtain ⟨h03, h12⟩ : outPair D T (port T 0) = port T 3 ∧ outPair D T (port T 1) = port T 2 := by
      rcases (by decide : ∀ k : Fin 4, k + k ≠ 0 → k = 1 ∨ k = 3) k hev with rfl | rfl
      exacts [⟨hk2', hk⟩, ⟨hk', hk2⟩]
    have hne : i₀ ≠ i₁ := by
      intro e
      have h' : D.OnCurve (withActive (flat a) T) (endPlace T (flat a) (port T 0))
          (endPlace T (flat a) (port T 1)) :=
        (D.samePlace_placePoint_iff _ J ν hJ _ _).1
          (.inl (hi₀.trans ((congrArg Sum.inr e).trans hi₁.symm)))
      obtain ⟨n', hn', he⟩ := D.port_mem_of_onCurve T (L := flat a) rfl
        (fun n => 3 - n) flat_pair {0, 3} (by
          rintro n (rfl | rfl)
          exacts [⟨3, .inr rfl, h03⟩, ⟨0, .inl rfl, by rw [← h03, outPair_outPair]⟩])
        (by rintro n (rfl | rfl) <;> simp) (.inl rfl) h'
      obtain rfl := port_injective T he
      simp at hn'
    have hY3 : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T 3))
        (endPlace T (turnback a) (port T 0)) := (curveSetoid _ _).symm (hpair h03).2
    have hY2 : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T 2))
        (endPlace T (turnback a) (port T 0)) :=
      (curveSetoid _ _).trans (D.onY_arc T 2) hY3
    have hY1 : D.OnCurve (withActive (turnback a) T) (endPlace T (turnback a) (port T 1))
        (endPlace T (turnback a) (port T 0)) := (curveSetoid _ _).symm (D.onY_arc T 0)
    obtain ⟨n₀, hn₀⟩ := hcirc 0
    have h20 : D.portPoint T J' ν' hJ' 2 = .inr n₀ := Canon.LinkDiagram.eq_of_samePlace_inr
      (hn₀ ▸ (D.samePlace_placePoint_iff _ J' ν' hJ' _ _).2 ((curveSetoid _ _).symm hY2))
    refine ⟨.betweenCircles i₀ i₁ hne, 0, 1, 0, 2, ⟨hedge _ rfl, fun n => ?_, fun n => .inl ?_,
      .inl hi₀.symm, .inl hi₁.symm, fun y e => absurd e Sum.inr_ne_inl,
      fun y e => absurd e Sum.inr_ne_inl, fun q _ => hcirc 0, fun q _ => hcirc 2,
      fun q n e hn => iff_of_true e ?_⟩⟩
    · fin_cases n
      exacts [.inl ((curveSetoid _ _).refl _), .inr ((curveSetoid _ _).refl _),
        .inr ((curveSetoid _ _).symm (D.onX_arc T 1)),
        .inl ((curveSetoid _ _).symm (D.onX_arc T 0))]
    · fin_cases n
      exacts [(curveSetoid _ _).refl _, hY1, hY2, hY3]
    · rw [h20, ← hn₀, hn]

include J' ν' hJ' in
/-- Every saddle in a hole is a band. -/
theorem exists_isHoleBand (hX : (D.composite (withActive (flat a) T) J ν hJ).linkTangle.IsPlanar)
    (hY : (D.composite (withActive (turnback a) T) J' ν' hJ').linkTangle.IsPlanar) :
    ∃ b k₁ k₂ l₁ l₂, D.IsHoleBand T J ν hJ J' ν' hJ' b k₁ k₂ l₁ l₂ := by
  by_cases hd : ∀ k n, outPair D T (port T k) ≠ port T n
  · exact D.exists_isHoleBand_none T J ν hJ J' ν' hJ' hX hY hd
  push Not at hd
  obtain ⟨k₀, n₀, h₀⟩ := hd
  have hnext : ∀ k n, outPair D T (port T k) = port T n → n = k + 1 ∨ n = k + 3 := by
    intro k n hn
    rcases (by decide : ∀ k n : Fin 4, n = k ∨ n = k + 1 ∨ n = k + 2 ∨ n = k + 3) k n with
      rfl | h | rfl | h
    · exact absurd hn (outPair_ne D T _)
    · exact .inl h
    · exact absurd hn (port_outPair_ne_opposite D T k)
    · exact .inr h
  obtain ⟨k, hk⟩ : ∃ k, outPair D T (port T k) = port T (k + 1) := by
    rcases hnext k₀ n₀ h₀ with rfl | rfl
    · exact ⟨k₀, h₀⟩
    · refine ⟨k₀ + 3, ?_⟩
      rw [(by decide : ∀ k : Fin 4, k + 3 + 1 = k) k₀, ← h₀, outPair_outPair]
  have hk' : outPair D T (port T (k + 1)) = port T k := by rw [← hk, outPair_outPair]
  have hinj := (Function.LeftInverse.injective (outPair_outPair D T))
  have hpt := port_injective T
  by_cases h2 : ∀ n, outPair D T (port T (k + 2)) ≠ port T n
  · refine D.exists_isHoleBand_one T J ν hJ J' ν' hJ' hk h2 fun n hn => ?_
    rcases hnext _ _ hn with rfl | rfl
    · rw [(by decide : ∀ k : Fin 4, k + 3 + 1 = k) k, ← hk'] at hn
      exact (by decide : ∀ k : Fin 4, k + 3 ≠ k + 1) k (hpt (hinj hn))
    · rw [(by decide : ∀ k : Fin 4, k + 3 + 3 = k + 2) k] at hn
      exact h2 (k + 3) (by rw [← hn, outPair_outPair])
  · push Not at h2
    obtain ⟨n, hn⟩ := h2
    rcases hnext _ _ hn with rfl | rfl
    · rw [(by decide : ∀ k : Fin 4, k + 2 + 1 = k + 3) k] at hn
      exact D.exists_isHoleBand_two T J ν hJ J' ν' hJ' hk hn
    · rw [(by decide : ∀ k : Fin 4, k + 2 + 3 = k + 1) k, ← hk] at hn
      exact absurd (hpt (hinj hn)) ((by decide : ∀ k : Fin 4, k + 2 ≠ k) k)

end BarNatan.OrientedPlanarArcCode
