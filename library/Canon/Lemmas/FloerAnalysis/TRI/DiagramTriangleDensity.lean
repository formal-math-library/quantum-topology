/-
Generic regularity of the triangles of a multi-diagram from its inputs.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePiecesFamily

/-!
# Generic regularity of the triangles of a multi-diagram

In a multi-diagram with analytic data the tori of two families meet in finitely many points, those
of three in none and none meets the closure of `V`, and the pieces of triangles form compact
families.  So given chart families, coefficients, Fredholm linearisations, nearby sections and
persistence of regularity in the pieces, regularity of all triangles of three families is generic.

## Main results

* `FloerAnalysis.MultiDiagram.torus_inter_inter_eq_empty`: no point lies on three tori.
* `FloerAnalysis.MultiAnalyticData.holdsForGenericTriangleFamily_of_inputs`: the genericity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- No point lies on the tori of three families of a multi-diagram. -/
theorem MultiDiagram.torus_inter_inter_eq_empty {N : ℕ} (D : MultiDiagram N) {i j l : Fin N}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x ⟨⟨ha, hb⟩, hc⟩ => ?_
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨s, hs, hst⟩ := hb
  obtain ⟨r, hr, hrt⟩ := hc
  have hk : t ⟨0, D.d_pos⟩ ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk t) :=
    SymmetricProductSpace.mem_points_mk.2 ⟨_, rfl⟩
  obtain ⟨k, hks⟩ := SymmetricProductSpace.mem_points_mk.1 (hst ▸ hk)
  obtain ⟨k', hkr⟩ := SymmetricProductSpace.mem_points_mk.1 (hrt ▸ hk)
  have hmem : t ⟨0, D.d_pos⟩ ∈ range (D.curve i ⟨0, D.d_pos⟩) ∩ range (D.curve j k) ∩
      range (D.curve l k') := ⟨⟨ht _, hks ▸ hs k⟩, hkr ▸ hr k'⟩
  rwa [D.no_triple_point i j l hij hjl hil] at hmem

/-- **Generic regularity of the triangles of three families.**  A property that follows from the
regularity of all triangles between common points of the tori holds for a generic family. -/
theorem MultiAnalyticData.holdsForGenericTriangleFamily_of_inputs {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcharts : ∀ T, 1 ≤ T → HasTriangleCharts (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
    (hcoef : ∀ T, 1 ≤ T → HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T)
    (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
    (hsec : ∀ T, 1 ≤ T → ∀ k : ℕ, HasNearbySections (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p fun J =>
        trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) e (k + 1) J.1)
    (hopen : ∀ T, 1 ≤ T → ∀ k : ℕ, TR.IsRegularityOpen
      (fun J : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T =>
        trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) e (k + 1) J.1)
      fun J => IsRegularPieceTriangle (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) p J.1)
    {P : (ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : ∀ T, 1 ≤ T → ∀ J : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T,
      (∀ k : ℕ, ∀ u ∈ trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) e (k + 1) J.1,
        IsRegularPieceTriangle (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p
          J.1 u) → P J.1) :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac P := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  exact FloerAnalysis.holdsForGenericTriangleFamily_of_inputs (hJ₀ i j).1 (hJ₀ j l).1 hab hbc
    hac hp hp' (he j i hij.symm).finite_inter (he l j hjl.symm).finite_inter
    (he l i hil.symm).finite_inter (D.torus_inter_inter_eq_empty hij hjl hil)
    (Δ.disjoint_closure i)
    (fun _ k J => trianglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e (k + 1) J.1)
    (fun _ _ _ _ ⟨x, _, y, _, v, _, hW, hs, heq, _⟩ => ⟨x, y, v, hW, hs, heq⟩)
    hcharts hcoef hfred hsec
    (fun _ _ k => Δ.isSeqCompactFamily_trianglePieceSet hij hjl hil he (by positivity))
    hopen hP

end FloerAnalysis
