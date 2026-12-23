/-
The triangles on the regions at the tops are counted oddly.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopRegions
import Canon.Lemmas.FloerAnalysis.SURG.TriangleInstance

/-!
# The counts at the tops

The product of the regions at the tops is the only triangle of `Sym^d(j)` at the tops in the
classes that vanish at a set dense outside the regions.  The regions are crossed by no curve, so
such a set meets every region of each pair of the three upper families, and once the linearised
equation of a triangle is Fredholm with the index of the class the triangle is counted oddly.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.TopRegions.hasOddCountAt`: the odd count.
-/

open Set Filter Complex HeegaardFloer Manifold3
open scoped Manifold Topology ENNReal

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame.TopRegions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} {σ : ℝ} {m : ℤ} {c : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The count at the tops**, at points dense outside the regions and off the three families. -/
theorem hasOddCountAt (T : F.TopRegions hε hε' σ m c) (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hε4 : ε < 1 / 4) (hσmc : IsCorner σ m c) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (hadm : (F.quadruple h hS hc).IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤)
    (Δ : MultiAnalyticData (F.quadruple h hS hc))
    (hfred : HasTriangleFredholm (range ∘ (F.quadruple h hS hc).curve 1)
      (range ∘ (F.quadruple h hS hc).curve 2) (range ∘ (F.quadruple h hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (F.quadruple h hS hc).curve 1)
      (range ∘ (F.quadruple h hS hc).curve 2) (range ∘ (F.quadruple h hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    {v : (F.quadruple h hS hc).Generator 1 3} (hv : v.1 = F.topThird) {D : Set S}
    (hbase : F.base ∈ D) (hdense : (⋃ k, T.K k)ᶜ ⊆ closure D)
    (hoff : ∀ q ∈ D, q ∉ circleSet F.meridianSystem ∧ q ∉ circleSet (F.middleSystem hε hε') ∧
      q ∉ circleSet (F.longitudeSystem ε))
    (hDK : ∀ q ∈ D, ∀ k, q ∉ T.K k) :
    HasOddCountAt Δ 1 2 3 (h.topFirst hS hc).1 (h.topSecond hS hc).1 v.1 D := by
  exact T.toEdgeRegions.hasOddCountAt (M := F.quadruple h hS hc) (i := 1) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) (T.disjoint hε4 h.le_radius hσmc) hadm hp hp' Δ hfred
    hindex (h.topFirst hS hc) (h.topSecond hS hc) v T.top₁ T.top₂ (hv.trans T.top₃)
    (range_subset_iff.2 fun _ => hbase) hdense hoff hDK

end FloerAnalysis.Surgery.TriangleFrame.TopRegions
