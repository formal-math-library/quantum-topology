/-
Bands changed inside, with the same axis.
-/
import Canon.Bridge.Proofs.Skein.Marked.Flatten
import Canon.Bridge.Proofs.Skein.Marked.StrandFrame

/-!
# Bands changed inside

New bands with the cores of a good link, which near their ends are thin bands of the old ones and
along the cores are transversal to the framings of the axis, form a good link with the same axis.

## Main results

* `Skein.MarkedBridge.isGoodParam_of_bands`: the good link.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] {B : Set F} {n m : ℕ}
  {c c' : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ}
  {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}

/-- **Bands changed inside.**  New bands along the axis of a good link, transversal to its
framings, which are thin bands of it near the ends, form a good link with this axis. -/
theorem isGoodParam_of_bands (o : ManifoldOrientation (𝓡∂ 2) F) (h : IsGoodParam B c a)
    (hT : IsAxis B c a loop arc) (h0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0))
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (hb : IsBandSystem thickeningModel c' a')
    (hc0 : ∀ i t, c' i (t, 0) = (loop i t).proj)
    (ha0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a' j (t, 0) = (arc j t).proj)
    (hcT : ∀ i t, LinearIndependent ℝ
      ![loopVel (c' i) (t, 0), loopAcross (c' i) (t, 0), (loop i t).vector])
    (haT : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![bandVel (a' j) (t, 0), bandAcross (a' j) (t, 0), (arc j t).vector])
    (hend : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a' j =ᶠ[𝓝[bandRect] p] thinArc r 0 a j) :
    IsGoodParam B c' a' ∧ IsAxis B c' a' loop arc := by
  have hB : ∀ j b, (a j (endTime b, 0)).1 ∈ B := fun j b => by
    rw [← h0 j _ (endTime_mem b)]
    exact hT.1.end_mem j b
  have hthin := isGoodParam_thin h hB hr hr2 (e := 0) (fun j => by simp)
  obtain ⟨⟨-, hlev, huniq, -⟩, hgood⟩ := hthin
  have heq : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a' j p = thinArc r 0 a j p :=
    fun j p hp he => (hend j p hp he).self_of_nhdsWithin hp
  have hvel : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      bandVel (a' j) p = bandVel (thinArc r 0 a j) p := fun j p hp he => by
    unfold bandVel
    rw [(hend j p hp he).mfderivWithin_eq (heq j p hp he)]
    rfl
  have huniq' : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a' j p).1 ∈ B := by
    intro j t ht
    obtain ⟨p, ⟨hp, hpt, hpB⟩, hu⟩ := huniq j t ht
    have he : ∀ q : ℝ × ℝ, q.1 = t → q.1 = 0 ∨ q.1 = 1 := fun q hq => hq ▸ ht
    refine ⟨p, ⟨hp, hpt,
        by rwa [heq j p hp (he p hpt)]⟩, fun q ⟨hq, hqt, hqB⟩ => hu q ⟨hq, hqt, ?_⟩⟩
    rwa [← heq j q hq (he q hqt)]
  have hlev0 : ∀ j, coreLevel B (a' j) = fun _ => 0 := fun j =>
    coreLevel_eq_zero (huniq' j) fun b => by
      rw [ha0 j _ (endTime_mem b)]
      exact hT.1.end_mem j b
  have hnormal : ∀ j, IsNormal (a' j) (fun _ => 0) fun t => (arc j t).vector := fun j => by
    refine ⟨(hT.1.smooth j).congr fun t ht => ?_, haT j, hT.1.vertical j⟩
    show (⟨a' j (t, 0), (arc j t).vector⟩ : FramedPoint F) = arc j t
    rw [ha0 j t ht]
    rfl
  have hlev' : ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      (a' j p).2 = (a' j q).2 := fun j p hp q hq e he => by
    rw [heq j p hp he, heq j q hq (e ▸ he)]
    exact hlev j p hp q hq e he
  have hgood' : ∀ j, IsGood (a' j) := fun j p hp he => by
    rw [hvel j p hp he]
    exact hgood j p hp he
  refine ⟨⟨⟨hb, hlev', huniq', fun j => ?_⟩, hgood'⟩, hT.1, fun i t => (hc0 i t).symm, hcT,
    fun j t ht => by rw [hlev0 j, ha0 j t ht], fun j => by rw [hlev0 j]; exact hnormal j⟩
  have hone : IsBandSystem thickeningModel (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) ![a' j] :=
    isBandSystem_single_iff.2
      ⟨hb.2.1 j, hb.2.2.1 j, fun p hp q hq e => (hb.2.2.2.1 j j p hp q hq e).2, hb.2.2.2.2.1 j⟩
  refine isUntwistedBand_of_isNormal o hone (hlev' j) (hgood' j)
    (s₀ := 0) (s₁ := 0) (by norm_num) (by norm_num) (w := fun t => (arc j t).vector) ?_
  have : levelLine 0 0 = fun _ => (0 : ℝ) := by funext t; simp [levelLine]
  rw [this]
  exact hnormal j

end Skein.MarkedBridge
