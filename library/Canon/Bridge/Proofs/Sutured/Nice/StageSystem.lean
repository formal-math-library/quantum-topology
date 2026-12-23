/-
The curve system of a stage, seen from either family.
-/
import Canon.Bridge.Proofs.Sutured.Nice.PairMap
import Canon.Bridge.Proofs.Sutured.Nice.DualSystem
import Canon.Bridge.Proofs.Sutured.Nice.StageCovering
import Canon.Bridge.Proofs.Sutured.Nice.NiceOfStage
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FrameChange

/-!
# The curve system of a stage

Seen from the family `c`, a stage is a curve system with that family as beta, on the closed
surface oriented so that the parities agree.  With base points in exactly the regions that leave
the surface, its map is the map of the stage, whatever the frame of the system.

## Main definitions and results

* `Sutured.Nice.viewOrientation`: the orientation seen from a family.
* `Sutured.Nice.Stage.nonempty_systemIso`: the map of a system with the circles of a stage.
* `Sutured.Nice.Stage.exists_system`: such a system exists.
-/

noncomputable section

open Set Filter Topology Function Canon.Floer.Heegaard
open scoped Manifold ContDiff

namespace Sutured.Nice

section Frames

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- The map of a system with fixed lines does not depend on the frame. -/
def frameIso (G G' : H.CurveFrame o) {A B A' B' : H.Dart → Prop} (hA : ∀ d, A' d ↔ A d)
    (hB : ∀ d, B' d ↔ B d) :
    LineMap.Iso ⟨G.toSquareMap, A, B⟩ ⟨G'.toSquareMap, A', B'⟩ where
  toEquiv := Equiv.refl _
  sA := fun (d : H.Dart) =>
    congrFun (CurveSystem.CurveFrame.edgeStep_congr G' G true) d
  sB := fun (d : H.Dart) =>
    congrFun (CurveSystem.CurveFrame.edgeStep_congr G' G false) d
  fA _ := rfl
  fB _ := rfl
  parity _ := rfl
  marked _ := Iff.rfl
  fixedA := hA
  fixedB := hB

end Frames

variable {M : Type*}

/-- The orientation of the closed surface with which the family `c` is seen as beta. -/
def viewOrientation (F : Frame M) (c : Bool) : Canon.ManifoldOrientation (𝓡 2) F.Closed :=
  bif c then F.orientation else -F.orientation

variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

namespace Stage

variable (s : Stage F Q)

/-- A region is marked just when its closure leaves the surface. -/
theorem isMarked_iff (e : s.fine.Dart) :
    s.fine.IsMarked s.marked e ↔ ¬ closure (s.fine.cornerRegion e) ⊆ F.surface := by
  refine ⟨fun h hsub => h (Set.disjoint_left.2 fun q hq hm => hm.2 ?_), fun h => ?_⟩
  · rwa [FloerAnalysis.Cells.CurvePair.regionOf, ← connectedComponentIn_eq hq]
  · refine Set.not_disjoint_iff.2 ⟨s.fine.cornerPoint e, ?_, s.fine.cornerPoint_mem_off e, h⟩
    exact mem_connectedComponentIn (s.fine.cornerPoint_mem_off e)

/-- The map of a system with the circles of a stage and base points in just the regions that
leave the surface is the map of the stage. -/
theorem nonempty_systemIso (c : Bool) {n k : ℕ} {H : CurveSystem F.Closed n k}
    (G : H.CurveFrame (viewOrientation F c)) (hn : n = s.diagram.size + F.num)
    (hcirc : ∀ a i, H.circle a i = range (s.fine.curve (Bool.xor a c) (Fin.cast hn i)))
    (hw : ∀ d, (∃ l, H.base l ∈ H.regionSet (CurveSystem.dartRegion G.isTransverse d)) ↔
      ¬ closure (H.regionSet (CurveSystem.dartRegion G.isTransverse d)) ⊆ F.surface) :
    Nonempty ((s.lineMapOf c).Iso ⟨G.toSquareMap, fun d => (d.1 : F.Closed) ∈ s.addedUnion (!c),
      fun d => (d.1 : F.Closed) ∈ s.addedUnion c⟩) := by
  subst hn
  simp only [Fin.cast_eq_self] at hcirc
  obtain ⟨al, be, w⟩ := H
  obtain ⟨Gp, hcore⟩ := exists_pairFrame s.fine w s.contMDiff_path
  cases c
  · obtain rfl : al = fun i => range (s.fine.curve true i) := funext fun i => hcirc true i
    obtain rfl : be = fun i => range (s.fine.curve false i) := funext fun i => hcirc false i
    have hmk : ∀ e, (∃ l, w l ∈ s.fine.cornerRegion e) ↔ s.fine.IsMarked s.marked e := fun e => by
      have h := hw (dualDart Gp (pairDart s.fine w Gp.isTransverse e))
      have he : (pairSystem s.fine w).swap.regionSet (CurveSystem.dartRegion G.isTransverse
          (dualDart Gp (pairDart s.fine w Gp.isTransverse e))) = s.fine.cornerRegion e :=
        (regionSet_dualDart Gp _).trans (regionSet_pairDart Gp hcore e)
      rw [s.isMarked_iff, ← he]
      exact h
    exact ⟨(((pairIso Gp hcore s.marked hmk (fun p => s.IsAdded false p)
      (fun p => s.IsAdded true p)).trans (frameIso Gp Gp (fun _ => s.isAdded_iff.symm)
        fun _ => s.isAdded_iff.symm)).swap.trans
      (dualIso Gp (· ∈ s.addedUnion false) (· ∈ s.addedUnion true))).trans
      (frameIso _ G (fun _ => Iff.rfl) fun _ => Iff.rfl)⟩
  · obtain rfl : al = fun i => range (s.fine.curve false i) := funext fun i => hcirc true i
    obtain rfl : be = fun i => range (s.fine.curve true i) := funext fun i => hcirc false i
    have hmk : ∀ e, (∃ l, w l ∈ s.fine.cornerRegion e) ↔ s.fine.IsMarked s.marked e := fun e => by
      have h := hw (pairDart s.fine w Gp.isTransverse e)
      have he : (pairSystem s.fine w).regionSet (CurveSystem.dartRegion G.isTransverse
          (pairDart s.fine w Gp.isTransverse e)) = s.fine.cornerRegion e :=
        regionSet_pairDart Gp hcore e
      rw [s.isMarked_iff, ← he]
      exact h
    exact ⟨(pairIso Gp hcore s.marked hmk (fun p => s.IsAdded false p)
      (fun p => s.IsAdded true p)).trans
      (frameIso Gp G (fun _ => s.isAdded_iff.symm) fun _ => s.isAdded_iff.symm)⟩

/-- Seen from each family a stage has a system with base points in just the regions that leave
the surface. -/
theorem exists_system (c : Bool) :
    ∃ (k : ℕ) (H : CurveSystem F.Closed (s.diagram.size + F.num) k)
      (G : H.CurveFrame (viewOrientation F c)),
      (∀ a i, H.circle a i = range (s.fine.curve (Bool.xor a c) i)) ∧
      (∀ l, H.base l ∈ H.complement) ∧ H.complement = s.fine.off ∧
      ∀ d, (∃ l, H.base l ∈ H.regionSet (CurveSystem.dartRegion G.isTransverse d)) ↔
        ¬ closure (H.regionSet (CurveSystem.dartRegion G.isTransverse d)) ⊆ F.surface := by
  obtain ⟨k, w, hwo, hw⟩ := exists_basePoints s.fine s.marked
  obtain ⟨Gp, hcore⟩ := exists_pairFrame s.fine w s.contMDiff_path
  have hmk : ∀ d, (∃ l, w l ∈ (pairSystem s.fine w).regionSet
      (CurveSystem.dartRegion Gp.isTransverse d)) ↔
      ¬ closure ((pairSystem s.fine w).regionSet
        (CurveSystem.dartRegion Gp.isTransverse d)) ⊆ F.surface := fun d => by
    obtain ⟨e, rfl⟩ := (pairDartEquiv Gp hcore).surjective d
    show (∃ l, w l ∈ (pairSystem s.fine w).regionSet
      (CurveSystem.dartRegion Gp.isTransverse (pairDart s.fine w Gp.isTransverse e))) ↔ _
    rw [regionSet_pairDart Gp hcore]
    exact (hw e).trans ((s.isMarked_iff e).trans (by
      show _ ↔ ¬ closure ((pairSystem s.fine w).regionSet (CurveSystem.dartRegion Gp.isTransverse
        (pairDart s.fine w Gp.isTransverse e))) ⊆ F.surface
      rw [regionSet_pairDart Gp hcore]))
  cases c
  · refine ⟨k, _, dualFrame Gp, fun a i => ?_, fun l => ?_, ?_, fun d => ?_⟩
    · rw [circle_swap, circle_pairSystem]
      cases a <;> rfl
    · rw [(pairSystem s.fine w).complement_swap, complement_pairSystem]
      exact hwo l
    · rw [(pairSystem s.fine w).complement_swap, complement_pairSystem]
    · obtain ⟨d, rfl⟩ := (dualEquiv Gp).surjective d
      have he := regionSet_dualDart Gp d
      show (∃ l, w l ∈ (pairSystem s.fine w).swap.regionSet
        (CurveSystem.dartRegion (dualFrame Gp).isTransverse (dualDart Gp d))) ↔
        ¬ closure ((pairSystem s.fine w).swap.regionSet
          (CurveSystem.dartRegion (dualFrame Gp).isTransverse (dualDart Gp d))) ⊆ F.surface
      rw [he]
      exact hmk d
  · refine ⟨k, _, Gp, fun a i => ?_, fun l => ?_, complement_pairSystem _ _, hmk⟩
    · rw [circle_pairSystem]
      cases a <;> rfl
    · rw [complement_pairSystem]
      exact hwo l

end Stage

end Sutured.Nice
