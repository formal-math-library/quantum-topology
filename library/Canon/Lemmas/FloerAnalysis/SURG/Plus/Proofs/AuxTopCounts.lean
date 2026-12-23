/-
The triangles at the tops without the middle family are counted oddly.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.AuxTopRegions

/-!
# The counts at the tops without the middle family

Once the linearised equation of a triangle is Fredholm with the index of the class, the triangles
of index zero at the tops of the auxiliary family, the meridian and the longitude that vanish off
the regions of a corner are odd in number.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.AuxTopRegions.hasOddCountAt`: the odd count.
-/

open Set HeegaardFloer Manifold3
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame.AuxTopRegions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {σ c : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The count at the tops**, at the points off the four families and off the regions. -/
theorem hasOddCountAt (T : F.AuxTopRegions hε hε' σ c) (hε20 : ε < 1 / 20) (hε8 : ε < 1 / 8)
    (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))
    (hfred : HasTriangleFredholm (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 0)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 0)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    {x : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator 0 1}
    {y : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator 1 3}
    {v : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator 0 3}
    (hx : x.1 = F.auxTopFirst ε) (hy : y.1 = F.topThird) (hv : v.1 = F.auxTopThird ε) :
    HasOddCountAt Δ 0 1 3 x.1 y.1 v.1
      ((⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T.K k)ᶜ) :=
  T.toEdgeRegions.hasOddCountAt (M := F.auxQuadruple hε hε' hε8 hr hS hc) (i := 0) (j := 1)
    (l := 3) (by decide) (by decide) (by decide) (T.disjoint hε20 hr hσc)
    (F.auxQuadruple_isAdmissible hS hε hε' hε8 hr hc) hp hp' Δ hfred hindex x y v
    (hx.trans T.top₁) (hy.trans T.top₂) (hv.trans T.top₃)
    (range_subset_iff.2 fun _ => ⟨fun h => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr a ha),
      T.base_notMem hε20 hr hσc⟩)
    ((F.auxQuadruple hε hε' hε8 hr hS hc).dense_compl_curves.open_subset_closure_inter
      T.toEdgeRegions.isClosed_iUnion.isOpen_compl |>.trans (closure_mono fun q hq =>
        ⟨hq.2, hq.1⟩))
    (fun q hq => ⟨fun h => hq.1 (mem_iUnion.2 ⟨0, h⟩), fun h => hq.1 (mem_iUnion.2 ⟨1, h⟩),
      fun h => hq.1 (mem_iUnion.2 ⟨3, h⟩)⟩)
    (fun q hq k h => hq.2 (mem_iUnion.2 ⟨k, h⟩))

end FloerAnalysis.Surgery.TriangleFrame.AuxTopRegions

end
