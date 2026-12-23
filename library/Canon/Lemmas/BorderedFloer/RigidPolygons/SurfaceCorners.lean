/-
Functions on the regions of a torus diagram as functions on the corners of its code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Count
import Canon.Lemmas.FurtherTheory.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.FloerTheory.BorderedPairing.ChartTransfer
import Canon.Lemmas.FloerTheory.BorderedPairing.RigidDomains
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Pieces
import Canon.Lemmas.FloerAnalysis.HAT.CrossingSign

/-!
# Domains on the corners of a code

A function that is constant on the regions of a nice diagram of the torus is known by its values at
the corners of any code of the diagram, and every function on the corners that is constant on the
circuits and zero at the marked ones comes from it.  The sectors at the puncture are the corners at
the extra point, clockwise, and the jumps at the crossings are those in the charts of the code.

## Main definitions

* `BorderedFloer.RigidPolygons.atCorners`: the values at the corners.

## Main results

* `BorderedFloer.RigidPolygons.apply_sectorPoint`: the sectors at the puncture.
* `BorderedFloer.RigidPolygons.hasCornerJumps_iff`: the jumps at the crossings.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer Manifold3 FloerAnalysis BorderedFloer.CodeGluing BorderedFloer.Gluing
open FloerTheory.BorderedPairing FloerTheory.BorderedUniqueness
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace BorderedFloer.RigidPolygons

variable {H : AnalyticBorderedDiagram torusCircle} {m : ℕ}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {n : H.Surface → ℤ}

/-- The values of a function on the surface at the corners of a code. -/
def atCorners (c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (n : H.Surface → ℤ)
    (d : Fin m × ZMod 4) : ℤ :=
  n (quadrantPoint (c d.1) d.2)

/-- The two loops of the torus leave and arrive on one arc. -/
theorem matching_loopEnds (s : Fin 2) :
    torusCircle.matching (frontEnd s) = torusCircle.matching (backEnd s) := by
  rw [matching_frontEnd, matching_backEnd]

variable {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)
  (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)

include hγ h

/-- The middle of a corner is off the curves. -/
theorem quadrantPoint_notMem (d : Fin m × ZMod 4) :
    quadrantPoint (c d.1) d.2 ∉ H.alphaSet ∪ H.betaSet :=
  CodeDomain.cornerSet_subset h (hγ.union_eq H) (iUnion_range_upperCircles H) d
    ⟨_, CornerChart.middle_mem_sector d.2, rfl⟩

/-- The crossings of the code other than the extra point are those of the diagram. -/
theorem mem_crossings {p : Fin m} (hp : p ≠ p₀) : pt p ∈ H.alphaSet ∩ H.betaSet := by
  obtain ⟨hinj, hp₀, -, hr⟩ := h.1
  rw [hγ.union_eq H, iUnion_range_upperCircles H] at hr
  exact ((hr (pt p)).1 ⟨p, rfl⟩).resolve_left fun e => hp (hinj (e.trans hp₀.symm))

/-- Every crossing of the diagram is one of the code. -/
theorem exists_eq_of_mem {a : H.Surface} (ha : a ∈ H.alphaSet ∩ H.betaSet) :
    ∃ p, p ≠ p₀ ∧ pt p = a := by
  obtain ⟨-, -, hnB, hr⟩ := h.1
  have hA := hγ.union_eq H
  have hB := iUnion_range_upperCircles H
  rw [hA, hB] at hr
  rw [hB] at hnB
  obtain ⟨p, hp⟩ := (hr a).2 (.inr ha)
  exact ⟨p, fun e => hnB (e ▸ hp ▸ ha.2), hp⟩

include hn

/-- A function on the regions has one value in the region of a corner. -/
theorem apply_of_mem {d : Fin m × ZMod 4} {a : H.Surface} (ha : a ∈ cornerComponent c d) :
    n a = atCorners c n d :=
  hn _ (quadrantPoint_notMem hγ h d) _ ha

/-- The values at the corners are constant on the circuits. -/
theorem atCorners_faceNext (d : Fin m × ZMod 4) :
    atCorners c n (faceNext edge d) = atCorners c n d := by
  refine apply_of_mem hγ h hn ?_
  rw [← cornerComponent_faceNext (isLoopPairAt_iff.2 hγ) matching_loopEnds h]
  exact mem_connectedComponentIn (quadrantPoint_notMem hγ h _)

/-- **The sectors at the puncture** are the corners at the extra point, clockwise. -/
theorem apply_sectorPoint (i : Fin (4 * 1 + 1)) :
    n (H.sectorPoint i) = atCorners c n (p₀, -(i.val : ZMod 4)) := by
  obtain ⟨hbase, hsec⟩ :=
    sectors_subset_cornerComponent (isLoopPairAt_iff.2 hγ) matching_loopEnds h
  have h0 : n (H.sectorPoint 0) = atCorners c n (p₀, 0) := by
    have ha : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay :=
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [← apply_baseRay H hn ha]
    exact apply_of_mem hγ h hn (hbase ha)
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key : ∀ (q q' : Fin (4 * 1)), q'.val = q.val + 1 →
      Gluing.endPoint H q q' (1 / 2) (1 / 2) = H.sectorPoint q'.castSucc := by
    intro q q' hq
    have h1 : (q'.castSucc : ℕ) ≠ 0 := by rw [Fin.val_castSucc]; omega
    have h2 : (q'.castSucc : ℕ) ≠ 4 * 1 := by rw [Fin.val_castSucc]; omega
    rw [Gluing.endPoint, AnalyticBorderedDiagram.sectorPoint]
    simp only [dif_neg h1, dif_neg h2]
    have e1 : (⟨(q'.castSucc : ℕ) - 1, by omega⟩ : Fin (4 * 1)) = q :=
      Fin.ext (by simp [hq])
    have e2 : (⟨(q'.castSucc : ℕ), by omega⟩ : Fin (4 * 1)) = q' := Fin.ext (by simp)
    rw [e1, e2]
    congr 1
    push_cast
    ring_nf
  have hj : ∀ (j : ZMod 4) (q' : Fin (4 * 1)), j ≠ 0 → q'.val = (cornerEnd j).val + 1 →
      n (H.sectorPoint q'.castSucc) = atCorners c n (p₀, j) := fun j q' hj hq => by
    rw [← key _ _ hq]
    exact apply_of_mem hγ h hn (hsec j hj q' hq _ hmid _ hmid)
  fin_cases i
  · exact h0
  · exact hj 3 1 (by decide) rfl
  · exact hj 2 2 (by decide) rfl
  · exact hj 1 3 (by decide) rfl
  · exact (apply_sectorPoint_last H hn).trans h0

omit hn in
/-- The middle of a sector at the puncture is in the region of its corner. -/
theorem sectorPoint_mem (i : Fin (4 * 1 + 1)) :
    H.sectorPoint i ∈ cornerComponent c (p₀, -(i.val : ZMod 4)) := by
  classical
  set d : Fin m × ZMod 4 := (p₀, -(i.val : ZMod 4))
  have hR : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a,
        (if b ∈ cornerComponent c d then 1 else 0 : ℤ) =
          if a ∈ cornerComponent c d then 1 else 0 := fun a ha b hb => by
    refine if_congr ⟨fun hb' => ?_, fun ha' => ?_⟩ rfl rfl
    · rw [← cornerComponent_eq hb', ← connectedComponentIn_eq hb]
      exact mem_connectedComponentIn ha
    · rw [← cornerComponent_eq ha']
      exact hb
  by_contra hi
  have := (apply_sectorPoint hγ h hR i).trans
    (if_pos (mem_connectedComponentIn (quadrantPoint_notMem hγ h d)))
  simp [hi] at this

/-- **The jumps at the crossings** are those in the charts of the code. -/
theorem hasCornerJumps_iff {x y : H.Generator} :
    IndexAdditivity.HasCornerJumps n x y ↔ ∀ p, p ≠ p₀ →
      atCorners c n (p, 0) - atCorners c n (p, 1) + atCorners c n (p, 2) - atCorners c n (p, 3) =
        x.1.indicator 1 (pt p) - y.1.indicator 1 (pt p) := by
  have key : ∀ p, p ≠ p₀ → ∀ Ψ : OpenPartialHomeomorph H.Surface ℂ, IsStraightening 1 (pt p) Ψ →
      (∀ z ∈ Ψ.source, (z ∈ H.alphaSet ↔ (Ψ z).im = 0) ∧ (z ∈ H.betaSet ↔ (Ψ z).re = 0)) →
      CornerChart.alternatingSum n (CornerChart.onUniv Ψ) =
        atCorners c n (p, 0) - atCorners c n (p, 1) + atCorners c n (p, 2) -
          atCorners c n (p, 3) := fun p hp Ψ hΨ hax =>
    (CodeOrientation.alternatingSum_eq_of_localSign hn
      (CodeDomain.isCrossingChart h (hγ.union_eq H) (iUnion_range_upperCircles H) hp)
      (localSign_chart_eq_one (isLoopPairAt_iff.2 hγ) matching_loopEnds h p) hΨ hax).symm
  constructor
  · intro hj p hp
    obtain ⟨Ψ, hΨ, hax, he⟩ := hj _ (mem_crossings hγ h hp)
    rw [← key p hp Ψ hΨ hax, he]
  · intro hj a ha
    obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem hγ h ha
    obtain ⟨Ψ, hΨ, hax⟩ := exists_straightening H ha
    exact ⟨Ψ, hΨ, hax, (key p hp Ψ hΨ hax).trans (hj p hp)⟩

end BorderedFloer.RigidPolygons

end
