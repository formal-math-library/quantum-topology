import Canon.Kontsevich.LoopExpansion.Proofs.RingFactor
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.AxisValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.Components
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.Winding
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.ZeroFramedEdges
import Canon.Lemmas.SkeinStructure.LoopExpansion.AxisDiagram

/-!
# A link round an axis as a series with free legs

A link with an unknotted first component and vanishing linking numbers has a diagram in which that
component is a ring round a band.  For an associator with rational coefficients the value of the
diagram at framing zero is the closed symmetrization of the wheels at the axis times a series with
free legs, whose marks are exponentials of integers.

## Main results

* `SkeinStructure.LoopExpansion.edgesValue_ringElement_axis`: the value of a ring round a band.
* `SkeinStructure.LoopExpansion.exists_axisSeries`: the diagram and the series.
-/

open scoped Manifold
open Jacobi Jacobi.TangleSpace StrandChord GradedCompletion Kontsevich

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {m : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- **The value of an element of a ring round a band of pieces of zero winding.** -/
theorem edgesValue_ringElement_axis {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Bool}
    {comp : ι → Fin (m + 1)} {o : Fin (m + 1) → List ι} (hc : IsCutting o)
    (ho : ∀ s, s ∈ o (comp s)) {a b : ι} (hab : a ≠ b) (hcomp : ∀ s, comp s = 0 ↔ s = a ∨ s = b)
    (hua : u a = true) (hub : u b = false) {cab : ι → Option (Fin 3)} (hca : cab a = some 2)
    (hcb : cab b = some 1) (hcab : ∀ s, s ≠ a → s ≠ b → cab s = some 0 ∨ cab s = none)
    (hΦ : IsAssociator ℚ Φ) (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hcs : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ))
    {b₀ : CompletedChordAlgebra ℚ (Fin 1)}
    (hb₀ : circleClosure ℚ b₀ = Ring.inverse (ParenthesizedDiagram.humpValue Φ))
    {S : Finset ι} (hS : ∀ s, s ∈ S ↔ cab s = some 0)
    (hsum : ∀ i : Fin m, ∑ s ∈ S with comp s = i.succ, (if u s then (-1 : ℤ) else 1) = 0)
    (A B : CompletedChordAlgebra ℚ {s // comp s ≠ 0}) (d : ℕ) :
    edgesValue u comp o d
        (CompletedChordAlgebra.pull ℚ (fun s => if h : comp s ≠ 0 then some ⟨s, h⟩ else none) A *
          (CompletedChordAlgebra.pull ℚ cab (ringElement hΦ true).val *
            CompletedChordAlgebra.pull ℚ (beadOn b) b₀) *
          CompletedChordAlgebra.pull ℚ (fun s => if h : comp s ≠ 0 then some ⟨s, h⟩ else none) B) =
      closedSymmetrization ℚ m (axisSeries ℚ (isCutting_offAxisList hc ho)
        (fun t : {s // comp s ≠ 0} => u t.1) (fun t => if t.1 ∈ S then 1 else 0) A B d) := by
  have hone : ∀ s, cab s = some 1 ↔ s = b := fun s => by
    refine ⟨fun hs => by_contra fun hne => ?_, fun e => e ▸ hcb⟩
    by_cases hsa : s = a
    · simp [hsa, hca] at hs
    · rcases hcab s hsa hne with h | h <;> simp [h] at hs
  have hoff : ∀ t : {s // comp s ≠ 0}, cab t.1 = some 0 ∨ cab t.1 = none := fun t =>
    hcab _ (fun e => t.2 ((hcomp _).2 (Or.inl e))) fun e => t.2 ((hcomp _).2 (Or.inr e))
  rw [← pull_mul_pull_beadOn hone]
  refine edgesValue_axis (e := Subtype.val)
    (b := fun t : {s // comp s ≠ 0} => if cab t.1 = some 0 then some (0 : Fin 1) else none) hc ho
    (isRingPieces_offRing hc ho 0) (isRotated_of_two_pieces hc ho hab hcomp) hub hua hcb hca
    (fun t => ?_) _ (ringClass_ringElement_sub_mem hΦ h1 hcs hb₀) (isCutting_offAxisList hc ho)
    (map_offAxisList hc ho) (fun t => ?_) (sum_halfWinding_eq_zero hc ho u hsum) A B d
  · by_cases h : cab t.1 = some 0
    · simp [h]
    · simp [(hoff t).resolve_left h]
  · by_cases h : cab t.1 = some 0 <;> simp [hS, h]

/-- **The series of a link round an axis.** The value at framing zero of some diagram of the link
is the closed symmetrization of the series of two group-like series on the pieces off the axis,
with integral windings. -/
theorem exists_axisSeries (hm : 0 < m)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (hL : (L.component 0).IsotopicB Knot.unknot)
    (hlk : ∀ a b, a ≠ b → L.linkingNumber a b = 0)
    (hΦ : IsAssociator ℚ Φ) (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hsq : CompletedChordAlgebra.IsComulSquare ℚ Φ)
    (hcs : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ)) :
    ∃ D : ParenthesizedDiagram (m + 1), D.Presents ⟨L, fun c => D.selfWrithe c⟩ ∧
      ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (c : Fin m → List T) (hc : IsCutting c)
        (r : T → Bool) (w : T → ℚ) (A B : CompletedChordAlgebra ℚ T),
        component (ChordAlgebra.degreePart ℚ T) 0 A = 1 ∧
        component (ChordAlgebra.degreePart ℚ T) 0 B = 1 ∧
        CompletedChordAlgebra.IsComulSquare ℚ A ∧ CompletedChordAlgebra.IsComulSquare ℚ B ∧
        (∀ t, w t ∈ (Int.castRingHom ℚ).range) ∧
        ∀ d, circleClass ℚ (m + 1) (zeroFramedValue D Φ d : ChordDiagram.Space ℚ (m + 1)) =
          closedSymmetrization ℚ m (axisSeries ℚ hc r w A B d) := by
  classical
  obtain ⟨D, P, R, up, down, H, G, -, hD, hl, -, -, -, -, hwalk, hup⟩ :=
    exists_presents_ringBundle hm L hL
  obtain ⟨p, hp⟩ : ∃ p : Fin (m + 1) → D.Strand, ∀ c, D.componentOf (p c) = c :=
    ⟨fun c => (D.strandsAlong c).head
        (by simp [ParenthesizedDiagram.strandsAlong, hD.walk_ne_nil c]),
      fun c => (D.mem_strandsAlong_iff _ c).1 (List.head_mem _)⟩
  have hf := D.isBase_pairBelow p hp
  have hc : IsCutting (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c)) :=
    ⟨hf.nodup_order, fun i j hij e hei hej =>
      hij (((hf.mem_order_iff e i).1 hei).symm.trans ((hf.mem_order_iff e j).1 hej)),
      fun e => ⟨hf.comp e, (hf.mem_order_iff e _).2 rfl⟩⟩
  have ho : ∀ s, s ∈ StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) (hf.comp s) :=
    fun s => (hf.mem_order_iff s _).2 rfl
  obtain ⟨a, b, q, cab, A, B, b₀, hab, hba, hua, hcomp, hca, hcb, hcab, hcab₀, hq, hqu, hA0,
      hB0, -, hA, hB, -, hb₀, -, hval⟩ :=
    exists_edgesValue_zeroFramed_ringBundleLeft hl hwalk hΦ hsq p hp
  have hau : StrandChord.Plat.isUp a = true := hua.trans hup
  obtain rfl : q = b := hq.resolve_left fun e => by simp [e, hau] at hqu
  have hsum : ∀ i : Fin m, ∑ s ∈ Finset.univ.filter (fun e => cab e = some 0) with
      hf.comp s = i.succ, (if StrandChord.Plat.isUp s then (-1 : ℤ) else 1) = 0 := fun i =>
    sum_bundle_edges_eq_zero hl hwalk hD (Fin.succ_ne_zero i).symm
      (hlk _ _ (Fin.succ_ne_zero i).symm) p hp fun e => by
        rw [Finset.mem_filter, hcab₀]
        simp
  refine ⟨D, hD, _, inferInstance, inferInstance, _, isCutting_offAxisList hc ho,
    fun t => StrandChord.Plat.isUp t.1,
    fun t => if t.1 ∈ Finset.univ.filter (fun e => cab e = some 0) then 1 else 0, A, B, hA0, hB0,
    hA, hB, fun t => ?_, fun d => (hval d).trans ?_⟩
  · by_cases h : cab t.1 = some 0
    exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
  exact edgesValue_ringElement_axis hc ho hab hcomp hau hqu hca hcb hcab hΦ h1 hcs hb₀
    (fun s => by simp) hsum A B d

end SkeinStructure.LoopExpansion

end
