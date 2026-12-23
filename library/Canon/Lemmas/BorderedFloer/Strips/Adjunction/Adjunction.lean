/-
The adjunction for simple curves of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.DomainCornerJumps
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.CircleIdentity
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EndSum
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Interior
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.BorderedFloer.Strips.Ramification.Basic

/-!
# The adjunction

For a simple curve the index of its domain is fixed by the Euler characteristic of the source, the
quadrant sums at the two generators and the sequence of chords, up to eight times a number that
counts double points and critical points and vanishes exactly when the curve is embedded and
immersed.  For an embedded curve it vanishes.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_adjunction_localCounts`: with the counts over discs.
* `BorderedFloer.Strips.Adjunction.exists_adjunction`: the adjunction for simple curves.
* `BorderedFloer.Strips.Adjunction.adjunction_of_isCurve`: the identity for embedded curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric AlgebraicTopology HeegaardFloer SymmetricProductSpace FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField BorderedRiemannSurface
  BorderedFloer.IndexAdditivity

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {N : Set H.Surface} {V : H.Surface → ℂ} {n m : H.Surface → ℤ}

/-- **The adjunction, with the counts over discs.** The defect of embeddedness and immersion is
the sum of the local defects that are read on small discs of the strip. -/
theorem exists_adjunction_localCounts (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (hn : H.IsDomain u n) (hjump : HasCornerJumps n x y)
    (hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a)) :
    ∃ (C : Finset ℂ) (δ : ℂ → ℕ), HasLocalCounts H V Pm Pp v w C δ ∧
      2 * maslovNumber H V n x y + 8 * ∑ c ∈ C, (δ c : ℤ) =
        4 * (eulerCharacteristic X - H.genus) +
          (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) + 2 * twiceIotaSequence ρs ∧
      (∑ c ∈ C, δ c = 0 ↔ InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ ∧
        ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → IsImmersedOver u v c) := by
  have hwc : ContinuousOn (diskExtension w) (closedBall 0 1) :=
    MultiplicityUnique.continuousOn_diskExtension w
  obtain ⟨FR, hFRc, hFR⟩ := exists_isGlued (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht) hwc hwc
    (loc := fun φ z => selfIncidence V φ.1 (diskExtension w z))
    (fun φ z hz hh => continuousWithinAt_comp_points hwc φ.1.open_source
      (continuousOn_selfIncidence hV.continuous φ) hz hh.1)
    fun φ ψ z _ hh hh' => selfIncidence_change V φ ψ hh.1 hh'.1
  obtain ⟨ρ₀, W, C, δ, hρ₀, hcounts, hzero, hW, hWsum, hδ⟩ :=
    exists_interior_count h hw hJ hV hn hFRc hFR
  have hbd := winding_identity h hw hV hN (fun s hs a ha b => (hJ.2 s hs).2 a ha b)
    (fun a ha => hasWindingAt_domain h hw hJ hn ha) hn.1 hjump hm hFR hρ₀ hzero hW
  have hχ := h.eulerCharacteristic_eq
  have hend := two_mul_endSum h hN (fun s hs a ha b => (hJ.2 s hs).2 a ha b) hn
  refine ⟨C, δ, hcounts, ?_, hδ⟩
  rw [maslovNumber]
  push_cast at hWsum
  linarith

/-- **The adjunction.** The index of the domain of a simple curve, with eight times the defect of
embeddedness and immersion added, is read from the Euler characteristic, the quadrant sums and the
chords. -/
theorem exists_adjunction (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (hn : H.IsDomain u n) (hjump : HasCornerJumps n x y)
    (hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a)) :
    ∃ δ : ℕ, 2 * maslovNumber H V n x y + 8 * δ = 4 * (eulerCharacteristic X - H.genus) +
        (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) + 2 * twiceIotaSequence ρs ∧
      (δ = 0 ↔ InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ ∧
        ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → IsImmersedOver u v c) := by
  obtain ⟨w, hw, -⟩ := h.exists_isTautological
  obtain ⟨C, δ, -, hid, hδ⟩ := exists_adjunction_localCounts h hw hN hJ hV hn hjump hm
  exact ⟨∑ c ∈ C, δ c, by push_cast; exact hid, hδ⟩

/-- **The identity for embedded curves.** -/
theorem adjunction_of_isCurve (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (hn : H.IsDomain u n)
    (hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a)) :
    2 * maslovNumber H V n x y = 4 * (eulerCharacteristic X - H.genus) +
      (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) + 2 * twiceIotaSequence ρs := by
  have hpos : DomainCount.IsPositive J := fun s hs => (hJ.2 s hs).1
  obtain ⟨δ, hid, hδ⟩ := exists_adjunction (isSimpleCurve_of_isCurve h) hN hJ hV hn
    (DomainCorners.hasCornerJumps (isSimpleCurve_of_isCurve h) hJ.1 hpos hn) hm
  have h0 : δ = 0 := hδ.2 ⟨h.embedded, fun c _ e he z hz ht _ =>
    ((h.holomorphic e he).2.2 z ⟨hz, ht⟩).2⟩
  simpa [h0] using hid

end BorderedFloer.Strips.Adjunction
