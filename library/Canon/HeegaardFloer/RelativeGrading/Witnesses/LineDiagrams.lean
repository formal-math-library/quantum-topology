/-
The diagrams of two lines on a Heegaard torus: admissible, with one generator in each structure.
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensDomains
import Canon.HeegaardFloer.Invariance.Sanity
import Canon.Lemmas.FurtherTheory.LensDegree.Diagrams
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedOfFrame
import Canon.Lemmas.StatementNotions.LensInvolution.SlopedDisks

/-!
# The diagrams of genus one of the lens spaces

On a Heegaard torus the circles `y = 0` and `y = m x + π / 2`, `m ≠ 0`, have different slopes.  So a
class of disks leads from a generator to itself, and as no periodic domain is left its index is
twice its multiplicity at the basepoint.  The diagram is admissible, and a structure has at most one
generator.

## Main results

* `FloerAnalysis.LensDomains.IsLineDiagram.isAdmissibleFor`: the diagram is admissible.
* `FloerAnalysis.LensDomains.IsLineDiagram.index_eq`: the index of a class of disks.
* `FloerAnalysis.LensDomains.IsLineDiagram.eq_of_mem_spinGenerators`: a structure has at most one
  generator.
-/

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.LensDomains

section Null

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- Without periodic domains a class from a generator to itself has twice its multiplicity at the
basepoint as index. -/
theorem index_sub_eq_zero (hg : 0 < D.genus)
    (hnull : ∀ φ : D.Surface → ℤ, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper)
      {D.basepoint} φ → ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, φ p = 0)
    {x : D.Generator} (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) x) {μ n : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint ψ n) : μ - 2 * n = 0 := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Subsingleton (Fin (AnalyticBridge.pointed D hd).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hw : range (AnalyticBridge.pointed D hd).w = {D.basepoint} := range_unique
  obtain ⟨N, hN⟩ := PointedDiagram.exists_grading_of_periodic_null (AnalyticBridge.pointed D hd)
    ⟨0, Nat.one_pos⟩ fun φ hφ => hnull φ (hw ▸ hφ)
  exact (hN x x ψ μ n hμ hn).trans (sub_self _)

end Null

section Lines

open FramedUnknot LensDiagram StatementNotions.LensInvolution

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {m : ℤ} {D : AnalyticDiagram o}

/-- The diagram is that of the circles `y = 0` and `y = m x + π / 2` on a Heegaard torus. -/
def IsLineDiagram (m : ℤ) (D : AnalyticDiagram o) : Prop :=
  ∃ (H₁ H₂ : Set M) (K : EuclideanSpace ℝ (Fin 3) → M) (hK : IsPlaneCollar o H₁ H₂ K) (huv : _)
    (hd : _) (hz : _), D = hK.straightDiagram isStraight_curveA (isStraight_curveC m)
      injective_curveA (injective_curveC m) (z := point) huv hd hz

/-- The diagram is admissible in every flavour for every structure. -/
theorem IsLineDiagram.isAdmissibleFor [CompactSpace M] (h : IsLineDiagram m D) (hm : m ≠ 0)
    (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) M) : D.IsAdmissibleFor f s := by
  obtain ⟨H₁, H₂, K, hK, huv, hd, hz, rfl⟩ := h
  refine InvarianceSanity.isAdmissibleFor_of_eq_zero _ s (fun φ hφ y hy => ?_) f
  have hS := hK.isSurfaceComplexStructure
  change IsPeriodicDomain (H₁ ∩ H₂) (circleSet fun i => inclusion K ∘ curveA i)
    (circleSet fun i => inclusion K ∘ curveC m i) {inclusion K point} φ at hφ
  change y ∈ (H₁ ∩ H₂) \ (circleSet (fun i => inclusion K ∘ curveA i) ∪
    circleSet fun i => inclusion K ∘ curveC m i) at hy
  rw [← hS.range_eq, ← image_univ, ← image_singleton, circleSet_comp, circleSet_comp] at hφ
  rw [← hS.range_eq, circleSet_comp, circleSet_comp] at hy
  obtain ⟨⟨q, rfl⟩, hq⟩ := hy
  exact eq_zero_of_isPeriodicDomain hm (hφ.comp hS.isEmbedding) fun hq' =>
    hq (hq'.imp (mem_image_of_mem _) (mem_image_of_mem _))

/-- A class of disks joins a common point of the two circles to itself. -/
theorem eq_of_whitneyClass (hm : m ≠ 0) {x y : SymmetricProductSpace AngleTorus 1}
    (φ : WhitneyClass (torus (range ∘ curveA)) (torus (range ∘ curveC m)) x y) : x = y := by
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep φ
  refine eq_of_isWhitneyDisk_symmetric (a := 0) (b := 1) (c := -m) (d := 1) (s := 1)
    (t := Circle.exp (π / 2)) (by simpa using hm) ?_ ?_ hu
  · rintro _ ⟨u, rfl⟩
    show u ^ (0 : ℤ) * (1 : Circle) ^ (1 : ℤ) = 1
    simp
  · rintro _ ⟨u, rfl⟩
    show u ^ (-m) * (Circle.exp (π / 2) * u ^ m) ^ (1 : ℤ) = _
    rw [zpow_one, mul_left_comm, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- A class of disks joins a generator to itself. -/
theorem IsLineDiagram.eq_of_whitneyClass (h : IsLineDiagram m D) (hm : m ≠ 0) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) : x = y := by
  obtain ⟨H₁, H₂, K, hK, huv, hd, hz, rfl⟩ := h
  exact Subtype.ext (LensDomains.eq_of_whitneyClass hm φ)

/-- The index of a class is twice its multiplicity at the basepoint. -/
theorem IsLineDiagram.index_eq (h : IsLineDiagram m D) (hm : m ≠ 0) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ n) : μ - 2 * n = 0 := by
  obtain rfl := h.eq_of_whitneyClass hm φ
  obtain ⟨H₁, H₂, K, hK, huv, hd, hz, rfl⟩ := h
  exact index_sub_eq_zero one_pos (fun φ hφ p hp => eq_zero_of_isPeriodicDomain hm hφ hp) φ hμ hn

/-- Each structure has at most one generator on the diagram. -/
theorem IsLineDiagram.eq_of_mem_spinGenerators [CompactSpace M] (h : IsLineDiagram m D) (hm : m ≠ 0)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {t : Manifold.VectorFieldClass (𝓡 3) M} {x y : D.Generator} (hx : x ∈ D.spinGenerators t)
    (hy : y ∈ D.spinGenerators t) : x = y :=
  (SpinClass.joined_of_isLocalFrameOn he D hx hy).elim (h.eq_of_whitneyClass hm)

end Lines

end FloerAnalysis.LensDomains

end
