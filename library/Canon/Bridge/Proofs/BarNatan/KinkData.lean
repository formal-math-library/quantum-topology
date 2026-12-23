/-
The codes of the two composites of a first move, as a first move between codes.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeSlots
import Canon.Bridge.Proofs.BarNatan.HoleCircles
import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Normalise

/-!
# A curl placed into a diagram, on the codes

The composite with a curl in the hole `0` has one crossing more than the composite with a strand
there, and erasing it gives the latter.  With that crossing numbered last, and the free circles
of the composite with the strand numbered so that the one through the hole, if there is one, comes
last, the two codes are the two sides of a first move in the form of the other part of the library.

## Main definitions

* `BarNatan.kinkRetraction`: the strand in the hole retracts the curl;
* `BarNatan.OrientedPlanarArcCode.kinkData`: the first move between the codes;
* `BarNatan.OrientedPlanarArcCode.kinkImage`: the points of the second code at those of the first.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BarNatan

open ArcDiagram
open Canon.LinkHomology (MarkedPoint SameThrough ReidemeisterOneData)
open OrientedTangleDiagram (kink strand)

/-- The strand retracts the curl: the darts `0` and `1` lead to the end `0`. -/
def kinkRetraction (b a : Bool) : HoleRetraction (strand a) (kink b a) where
  noCrossing := inferInstanceAs (IsEmpty (Fin 0))
  loops := rfl
  loops' := rfl
  pair_end q := ⟨(0 : Fin 1), if (q : ℕ) = 0 then 0 else 3, by revert q b a; decide +kernel⟩
  through := by revert b a; decide +kernel
  rep := Sum.elim id fun y => if (y.2 : ℕ) < 2 then (0 : Fin 2) else (1 : Fin 2)
  rep_end _ := rfl
  rep_leads := by revert b a; decide +kernel
  rep_pair := by revert b a; decide +kernel
  rep_opp := by revert b a; decide +kernel

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')

/-- The crossing of the curl among those of the composite. -/
def kinkCrossing : Fin ((D.composite (withActive (kink b a) T) J' ν' hJ')).numCrossings :=
  finSigmaFinEquiv (⟨0, (0 : Fin 1)⟩ : Σ i, Fin (withActive (kink b a) T i).numCrossings)

/-- A crossing of the composite with the strand in that with the curl. -/
abbrev keptKinkCrossing
    (k : Fin ((D.composite (withActive (strand a) T) J ν hJ)).numCrossings) : Fin
    ((D.composite (withActive (kink b a) T) J' ν' hJ')).numCrossings :=
  D.crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ' k

/-- A free circle of the composite with the curl in that with the strand. -/
abbrev keptCircle (l : Fin ((D.composite (withActive (kink b a) T) J' ν' hJ')).arcs.loops) : Fin
    ((D.composite (withActive (strand a) T) J ν hJ)).arcs.loops :=
  D.circleIncl (kinkRetraction b a) T J ν hJ J' ν' hJ' l

theorem crossingsIn_zero :
    D.crossingsIn (withActive (kink b a) T) J' ν' hJ' {0} = {D.kinkCrossing T J' ν' hJ'} := by
  ext k
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  refine (@Finset.mem_filter _ _ _ _ _).trans ?_
  erw [Equiv.symm_apply_apply, Finset.mem_singleton, Finset.mem_singleton]
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨Finset.mem_univ _, ?_⟩⟩
  · obtain rfl : i = 0 := h
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    rfl
  · exact congrArg Sigma.fst (finSigmaFinEquiv.injective h)

theorem mem_range_keptKinkCrossing_iff (k : Fin ((D.composite (withActive (kink b a) T) J' ν'
    hJ')).numCrossings) :
    k ∈ Set.range (D.keptKinkCrossing T J ν hJ J' ν' hJ') ↔ k ≠ D.kinkCrossing T J' ν' hJ' := by
  rw [mem_range_crossIncl_iff, crossingsIn_zero, Finset.mem_singleton]

/-- The crossings with that of the curl last. -/
def kinkOrder : Fin (((D.composite (withActive (strand a) T) J ν hJ)).numCrossings + 1) ≃ Fin
    ((D.composite (withActive (kink b a) T) J' ν' hJ')).numCrossings :=
  Equiv.ofBijective (Fin.lastCases (D.kinkCrossing T J' ν' hJ')
      (D.keptKinkCrossing T J ν hJ J' ν' hJ'))
    ⟨fun i j h => by
      have hne : ∀ k, D.keptKinkCrossing T J ν hJ J' ν' hJ' k ≠ D.kinkCrossing T J' ν'
          hJ' := fun k =>
        (D.mem_range_keptKinkCrossing_iff T J ν hJ J' ν' hJ' _).1 ⟨k, rfl⟩
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j => exact absurd (by simpa using h.symm) (hne j)
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd (by simpa using h) (hne i)
        | cast j =>
          refine congrArg Fin.castSucc
            ((D.strictMono_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ').injective ?_)
          simpa using h,
    fun k => by
      by_cases hk : k = D.kinkCrossing T J' ν' hJ'
      · exact ⟨Fin.last _, by simp [hk]⟩
      · obtain ⟨j, rfl⟩ := (D.mem_range_keptKinkCrossing_iff T J ν hJ J' ν' hJ' k).2 hk
        exact ⟨Fin.castSucc j, by simp⟩⟩

theorem kinkOrder_last :
    D.kinkOrder T J ν hJ J' ν' hJ' (Fin.last _) = D.kinkCrossing T J' ν' hJ' :=
  Fin.lastCases_last (motive := fun _ => Fin ((D.composite (withActive (kink b a) T) J' ν'
      hJ')).numCrossings)

theorem kinkOrder_castSucc (k : Fin ((D.composite (withActive (strand a) T) J ν hJ)).numCrossings) :
    D.kinkOrder T J ν hJ J' ν' hJ' k.castSucc = D.keptKinkCrossing T J ν hJ J' ν' hJ' k :=
  Fin.lastCases_castSucc (motive := fun _ => Fin ((D.composite (withActive (kink b a) T) J' ν'
      hJ')).numCrossings) k

/-! ### The slots of the curl -/

/-- The slot at the crossing of the curl at which its loop starts. -/
def kinkSlot : Fin 4 :=
  (((D.composite (withActive (kink b a) T) J' ν' hJ')).dartSlot (D.kinkCrossing T J' ν' hJ') 1).2

theorem kinkSlot_parity : (D.kinkSlot T J' ν' hJ' : ℕ) % 2 = 0 ↔ b = false := by
  have key : ∀ b a : Bool, (((1 : Fin 4) - inPosition ((kink b a).oddOver (0 : Fin 1))
      ((kink b a).start (Sum.inr ⟨(0 : Fin 1), 0⟩))
      ((kink b a).start (Sum.inr ⟨(0 : Fin 1), 1⟩)) : Fin 4) : ℕ) % 2 = 0 ↔ b = false := by
    decide +kernel
  have h : D.kinkSlot T J' ν' hJ' = _ := congrArg Prod.snd
    (D.dartSlot_composite (withActive (kink b a) T) J' ν' hJ' 0 (0 : Fin 1) 1)
  rw [h]
  exact key b a

theorem dartSlot_kinkCrossing (p : Fin 4) :
    ((D.composite (withActive (kink b a) T) J' ν' hJ')).dartSlot (D.kinkCrossing T J' ν' hJ') p =
      (D.kinkCrossing T J' ν' hJ', D.kinkSlot T J' ν' hJ' + (p - 1)) := by
  have key : ∀ u v : Fin 4, v - u = (1 - u) + (v - 1) := by decide
  have h : D.kinkSlot T J' ν' hJ' = _ := congrArg Prod.snd
    (D.dartSlot_composite (withActive (kink b a) T) J' ν' hJ' 0 (0 : Fin 1) 1)
  rw [h]
  exact (D.dartSlot_composite (withActive (kink b a) T) J' ν' hJ' 0 (0 : Fin 1) p).trans
    (Prod.ext rfl (key _ p))

theorem isKink_composite :
    ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode.IsKink (D.kinkCrossing T J' ν'
        hJ') (D.kinkSlot T J' ν' hJ') := by
  have hp : (kink b a).arcs.pair (Sum.inr ⟨(0 : Fin 1), 1⟩) = Sum.inr ⟨(0 : Fin 1), 2⟩ :=
    (show ∀ b a : Bool, (kink b a).arcs.pair (Sum.inr ⟨(0 : Fin 1), 1⟩) =
      Sum.inr ⟨(0 : Fin 1), 2⟩ by decide +kernel) b a
  have h := D.edge_dartSlot_subst (withActive (kink b a) T) J' ν' hJ'
    (D.subst_pair_of_pair (withActive (kink b a) T) 0 (0 : Fin 1) (0 : Fin 1) 1 2 hp)
  show ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode.edge _ = _
  have h1 := D.dartSlot_kinkCrossing T J' ν' hJ' 1
  have h2 := D.dartSlot_kinkCrossing T J' ν' hJ' 2
  rw [show (1 : Fin 4) - 1 = 0 from rfl, add_zero] at h1
  rw [show (2 : Fin 4) - 1 = 1 from rfl] at h2
  rw [← h1, ← h2]
  exact h

/-- The code of the composite with the curl, its crossing numbered last. -/
abbrev kinkCode : Canon.LinkDiagram :=
  ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode.renumber (D.kinkOrder T J ν hJ J' ν'
      hJ').symm

/-- **The first move between the codes.** -/
def kinkData : ReidemeisterOneData ((D.composite (withActive (strand a) T) J ν hJ)).linkCode
    (D.kinkCode T J ν hJ J' ν' hJ') where
  numCrossings_eq := rfl
  s := D.kinkSlot T J' ν' hJ'
  isKink := by
    have hlast : (D.kinkOrder T J ν hJ J' ν' hJ').symm (D.kinkCrossing T J' ν' hJ') = Fin.last _ :=
      (Equiv.symm_apply_eq _).2 (D.kinkOrder_last T J ν hJ J' ν' hJ').symm
    have h := Canon.LinkDiagram.renumber_edge (D := ((D.composite (withActive (kink b a) T) J' ν'
        hJ')).linkCode)
      (D.kinkOrder T J ν hJ J' ν' hJ').symm (D.kinkCrossing T J' ν' hJ', D.kinkSlot T J' ν' hJ')
    rw [show ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode.edge (D.kinkCrossing T J'
        ν' hJ', D.kinkSlot T J' ν' hJ') = _
      from D.isKink_composite T J' ν' hJ'] at h
    simp only [Prod.map, id] at h
    erw [hlast] at h
    exact h
  isErasure := by
    have h := Canon.LinkDiagram.isErasure_renumber (D.kinkOrder T J ν hJ J' ν' hJ').symm
      (D.isErasure_hole (kinkRetraction b a) T J ν hJ J' ν' hJ')
    have hlast : (D.kinkOrder T J ν hJ J' ν' hJ').symm.toEmbedding (D.kinkCrossing T J' ν' hJ') =
        Fin.last _ := (Equiv.symm_apply_eq _).2 (D.kinkOrder_last T J ν hJ J' ν' hJ').symm
    rw [crossingsIn_zero, Finset.map_singleton] at h
    erw [hlast] at h
    have he : (D.kinkOrder T J ν hJ J' ν' hJ').symm ∘ D.keptKinkCrossing T J ν hJ J' ν' hJ' =
        fun k => k.castSucc := funext fun k =>
      (Equiv.symm_apply_eq _).2 (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' k).symm
    erw [he] at h
    exact h
  isPositive_eq k := by
    show _ = ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode.isPositive (D.kinkOrder T
        J ν hJ J' ν' hJ' k.castSucc)
    rw [kinkOrder_castSucc]
    exact (D.isPositive_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ' k).symm

/-! ### The numbering of the free circles -/

theorem loops_le : ((D.composite (withActive (kink b a) T) J' ν' hJ')).arcs.loops ≤ ((D.composite
    (withActive (strand a) T) J ν hJ)).arcs.loops := by
  simpa using Fintype.card_le_of_injective _
    (D.circleIncl_injective (kinkRetraction b a) T J ν hJ J' ν' hJ')

theorem exists_circleOrder : ∃ σ : Equiv.Perm (Fin ((D.composite (withActive (strand a) T) J ν
    hJ)).arcs.loops),
    (∀ l, (σ (D.keptCircle T J ν hJ J' ν' hJ' l) : ℕ) = l) ∧
      ∀ n, n ∉ Set.range (D.keptCircle T J ν hJ J' ν' hJ') → ¬(σ n : ℕ) < ((D.composite (withActive
          (kink b a) T) J' ν' hJ')).arcs.loops := by
  classical
  have hinj := D.circleIncl_injective (kinkRetraction b a) T J ν hJ J' ν' hJ'
  let e : {n // n ∈ Set.range (D.keptCircle T J ν hJ J' ν' hJ')} ≃
      {n : Fin ((D.composite (withActive (strand a) T) J ν hJ)).arcs.loops // (n : ℕ) <
          ((D.composite (withActive (kink b a) T) J' ν' hJ')).arcs.loops} :=
    (Equiv.ofInjective _ hinj).symm.trans
      ⟨fun l => ⟨Fin.castLE (D.loops_le T J ν hJ J' ν' hJ') l, l.2⟩, fun n => ⟨n.1, n.2⟩,
        fun _ => rfl, fun _ => rfl⟩
  refine ⟨e.extendSubtype, fun l => ?_, fun n hn => e.extendSubtype_not_mem n hn⟩
  rw [e.extendSubtype_apply_of_mem _ ⟨l, rfl⟩]
  show ((Equiv.ofInjective _ hinj).symm ⟨_, _⟩ : ℕ) = l
  exact congrArg Fin.val ((Equiv.symm_apply_eq _).2 (Subtype.ext rfl))

/-- The numbering of the free circles with the kept ones first, in their order. -/
def circleOrder : Equiv.Perm (Fin ((D.composite (withActive (strand a) T) J ν hJ)).arcs.loops) :=
  (D.exists_circleOrder T J ν hJ J' ν' hJ').choose

/-- The code of the composite with the strand, its free circles renumbered. -/
def circleRelabelling : ((D.composite (withActive (strand a) T) J ν hJ)).linkCode.Relabelling
    ((D.composite (withActive (strand a) T) J ν hJ)).linkCode where
  crossing := Equiv.refl _
  circle := D.circleOrder T J ν hJ J' ν' hJ'
  isPositive_eq _ := rfl
  edge_eq _ := rfl

/-- The same renumbering undone. -/
def circleRelabellingBack : ((D.composite (withActive (strand a) T) J ν hJ)).linkCode.Relabelling
    ((D.composite (withActive (strand a) T) J ν hJ)).linkCode where
  crossing := Equiv.refl _
  circle := (D.circleOrder T J ν hJ J' ν' hJ').symm
  isPositive_eq _ := rfl
  edge_eq _ := rfl

/-- The code with the curl, its crossing numbered first again. -/
abbrev orderBack : (D.kinkCode T J ν hJ J' ν' hJ').Relabelling ((D.composite (withActive (kink b a)
    T) J' ν' hJ')).linkCode :=
  ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode.renumberRelabellingBack (D.kinkOrder
      T J ν hJ J' ν' hJ').symm

/-- The point of the composite with the curl at a point of the composite with the strand. -/
def kinkImage (p : MarkedPoint ((D.composite (withActive (strand a) T) J ν
    hJ)).linkCode.toUnorientedDiagram) :
    MarkedPoint ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode.toUnorientedDiagram :=
  (D.orderBack T J ν hJ J' ν' hJ').point ((D.kinkData T J ν hJ J' ν' hJ').curlPoint
    ((D.circleRelabelling T J ν hJ J' ν' hJ').point p))

theorem kinkImage_inl (x : Fin ((D.composite (withActive (strand a) T) J ν hJ)).numCrossings × Fin
    4) :
    D.kinkImage T J ν hJ J' ν' hJ' (Sum.inl x) =
      Sum.inl (Prod.map (D.keptKinkCrossing T J ν hJ J' ν' hJ') id x) :=
  congrArg Sum.inl (Prod.ext (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' x.1) rfl)

theorem kinkImage_keptCircle (l : Fin ((D.composite (withActive (kink b a) T) J' ν'
    hJ')).arcs.loops) :
    D.kinkImage T J ν hJ J' ν' hJ' (Sum.inr (D.keptCircle T J ν hJ J' ν' hJ' l)) = Sum.inr l := by
  have h := (D.exists_circleOrder T J ν hJ J' ν' hJ').choose_spec.1 l
  have hlt : (D.circleOrder T J ν hJ J' ν' hJ' (D.keptCircle T J ν hJ J' ν' hJ' l) : ℕ) <
      ((D.composite (withActive (kink b a) T) J' ν' hJ')).arcs.loops := lt_of_eq_of_lt h l.2
  show (D.orderBack T J ν hJ J' ν' hJ').point (Canon.LinkHomology.kinkPoint
    (D := ((D.composite (withActive (strand a) T) J ν hJ)).linkCode.toUnorientedDiagram)
    (D' := (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram) _ _
      (D.circleOrder T J ν hJ J' ν' hJ' (D.keptCircle T J ν hJ J' ν' hJ' l))) = _
  unfold Canon.LinkHomology.kinkPoint
  erw [dif_pos hlt]
  exact congrArg Sum.inr (Fin.ext h)

theorem kinkImage_of_not_mem {n : Fin ((D.composite (withActive (strand a) T) J ν hJ)).arcs.loops}
    (hn : n ∉ Set.range (D.keptCircle T J ν hJ J' ν' hJ')) :
    D.kinkImage T J ν hJ J' ν' hJ' (Sum.inr n) =
      Sum.inl (((D.composite (withActive (kink b a) T) J' ν' hJ')).dartSlot (D.kinkCrossing T J' ν'
          hJ') 3) := by
  have h := (D.exists_circleOrder T J ν hJ J' ν' hJ').choose_spec.2 n hn
  show (D.orderBack T J ν hJ J' ν' hJ').point (Canon.LinkHomology.kinkPoint
    (D := ((D.composite (withActive (strand a) T) J ν hJ)).linkCode.toUnorientedDiagram)
    (D' := (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram) _ _
      (D.circleOrder T J ν hJ J' ν' hJ' n)) = _
  unfold Canon.LinkHomology.kinkPoint
  erw [dif_neg h]
  rw [D.dartSlot_kinkCrossing T J' ν' hJ' 3]
  exact congrArg Sum.inl (Prod.ext (D.kinkOrder_last T J ν hJ J' ν' hJ') rfl)

theorem point_loopPoint :
    (D.orderBack T J ν hJ J' ν' hJ').point (D.kinkData T J ν hJ J' ν' hJ').loopPoint =
      Sum.inl (((D.composite (withActive (kink b a) T) J' ν' hJ')).dartSlot (D.kinkCrossing T J' ν'
          hJ') 1) :=
  congrArg Sum.inl (Prod.ext (D.kinkOrder_last T J ν hJ J' ν' hJ') rfl)

theorem point_strandPoint :
    (D.orderBack T J ν hJ J' ν' hJ').point (D.kinkData T J ν hJ J' ν' hJ').strandPoint =
      Sum.inl (((D.composite (withActive (kink b a) T) J' ν' hJ')).dartSlot (D.kinkCrossing T J' ν'
          hJ') 3) := by
  rw [D.dartSlot_kinkCrossing T J' ν' hJ' 3]
  exact congrArg Sum.inl (Prod.ext (D.kinkOrder_last T J ν hJ J' ν' hJ') rfl)

end OrientedPlanarArcCode

end BarNatan
