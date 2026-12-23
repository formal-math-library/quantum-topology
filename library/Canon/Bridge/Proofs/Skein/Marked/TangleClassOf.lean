/-
The classes of tangles of classes of links of a marked surface.
-/
import Canon.Bridge.Proofs.Skein.Marked.CurveClass
import Canon.Bridge.Proofs.Skein.Marked.PinnedClass
import Canon.Bridge.Proofs.Skein.Marked.Stack
import Canon.Lemmas.Skein.TangleStack

/-!
# The tangle of a class of links

When `B` is dual to the marked points, a class of links of `(F, B)` has a class of tangles of the
marked surface, that of the lowered axis of good bands of one of its links.  The upper factor of a
product is on the left for links and on the right for tangles.

## Main definitions and results

* `Skein.MarkedBridge.tangleClassOf`, `Skein.MarkedBridge.tangleClassOf_mul`.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- The class of tangles of a class of links. -/
def tangleClassOf (hB : IsDual S B) (x : MarkedLinkClass (𝓡∂ 2) B) : S.linkClasses :=
  lowerClass hB (curveClass S.orientation hB.finite x)

/-- On a link with good bands it is the tangle of an axis. -/
theorem coe_tangleClassOf_mk (hB : IsDual S B) {n m : ℕ} {c : Fin n → ℝ × ℝ → S.carrier × ℝ}
    {a : Fin m → ℝ × ℝ → S.carrier × ℝ} (h : IsGoodParam B c a) {L : MarkedLink (𝓡∂ 2) B}
    (hL : L.1 = bandSystemSet c a) {loop : Fin n → ℝ → FramedPoint S.carrier}
    {arc : Fin m → ℝ → FramedPoint S.carrier} (hT : IsAxis B c a loop arc) :
    (tangleClassOf hB (MarkedLinkClass.mk L) : TangleClass S.punctured) =
      TangleClass.mk ((⟨n, m, loop, arc, hT.1⟩ : MarkedCurves S.carrier B).toTangle hB) := by
  rw [tangleClassOf, curveClass_mk_of_isGoodParam S.orientation hB.finite h hL hT,
    coe_lowerClass_mk]

/-- Every class of links contains one with good bands. -/
theorem exists_goodRep {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] {B : Set F}
    (o : ManifoldOrientation (𝓡∂ 2) F) (x : MarkedLinkClass (𝓡∂ 2) B) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ)
      (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F)
      (L : MarkedLink (𝓡∂ 2) B), IsGoodParam B c a ∧ IsAxis B c a loop arc ∧
        L.1 = bandSystemSet c a ∧ MarkedLinkClass.mk L = x := by
  induction x using Quot.ind with
  | _ L =>
    obtain ⟨y, n, m, c, A, loop, arc, hT, hd, h, hL, hg, -⟩ := exists_isCurveClassOf o L
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    exact ⟨n, m, c, A 1, loop, arc, ⟨bandSystemSet c (A 1), n, m, _, _, h 1 i1, rfl⟩,
      ⟨h 1 i1, hg⟩, hT, rfl, (markedLinkClass_eq_of_family hd h hL rfl).symm⟩

/-- **A product goes to the product in the other order.** -/
theorem tangleClassOf_mul (hB : IsDual S B) (x y : MarkedLinkClass (𝓡∂ 2) B) :
    tangleClassOf hB (x * y) = tangleClassOf hB y * tangleClassOf hB x := by
  obtain ⟨n, m, c, a, loop, arc, L, h, hT, hL, rfl⟩ := exists_goodRep S.orientation x
  obtain ⟨n', m', c', a', loop', arc', L', h', hT', hL', rfl⟩ := exists_goodRep S.orientation y
  have hne : ∀ s t, Height.up s ≠ Height.down t := Height.up_ne_down
  have hG := h'.stack h Height.contDiff_up Height.deriv_up_pos Height.contDiff_down
    Height.deriv_down_pos hne
  have hA := IsAxis.stack h' h hT' hT Height.contDiff_up Height.deriv_up_pos Height.contDiff_down
    Height.deriv_down_pos hne
  refine Subtype.ext ?_
  show (tangleClassOf hB (MarkedLinkClass.mk (MarkedLink.stack L L')) :
    TangleClass S.punctured) = _
  rw [coe_tangleClassOf_mk hB hG (L := MarkedLink.stack L L') ?_ hA]
  · rw [Submonoid.coe_mul, coe_tangleClassOf_mk hB h' hL' hT', coe_tangleClassOf_mk hB h hL hT]
    exact mk_toTangle_stacked hB ⟨n', m', loop', arc', hT'.1⟩ ⟨n, m, loop, arc, hT.1⟩
  · show Prod.map id Height.up '' L'.1 ∪ Prod.map id Height.down '' L.1 = _
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, hL, hL']

end Skein.MarkedBridge
