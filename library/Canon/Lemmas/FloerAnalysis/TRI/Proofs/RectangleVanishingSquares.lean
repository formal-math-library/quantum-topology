/-
Small squares of rectangles of bounded multiplicity at heights tending to zero.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleFlippedExclusion
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquaresUpTo

/-!
# Small squares at heights tending to zero

With one basepoint and discs of positive index, rectangles of index at most zero that wind at
most `β` times about the basepoint do not bubble in a family flipped from two families over
triangles without triangles of negative index, as their height tends to zero.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasSmallFlippedSquares_of_vanishingUpTo`: no bubbles.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **No bubbles at heights tending to zero.** -/
theorem hasSmallFlippedSquares_of_vanishingUpTo [Subsingleton (Fin D.k)] (m : Fin D.k)
    (hij : i < j) (hjl : j < l) (hlo : l < o) {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b)) {K₃ K₄ : D.FamilyOn}
    (hlow₃ : ∀ (p : D.Generator j l) (r : D.Generator l o) (s : D.Generator j o)
      (c : D.TriClass p r s), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ c).Nonempty →
      D.IndexAtLeast c 0)
    (hlow₄ : ∀ (p : D.Generator i j) (r : D.Generator j o) (s : D.Generator i o)
      (c : D.TriClass p r s), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ c).Nonempty →
      D.IndexAtLeast c 0)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {T lo : ℝ} {Jr : RectangleFields D.Surface D.d}
    (hK₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
    (hK₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄)
    (hJT : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h K₃ K₄ z)
    {β : ℕ} {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} {E : ℝ≥0}
    {q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hseq : D.IsSequenceUpTo Jr β x y z v q) (hh : Tendsto (fun n => (q n).1) atTop (𝓝 0))
    (hle : ∀ n, 2 * |T| + 10 ≤ 2 * dualModulus ((q n).1 / 2) ∧ (q n).1 ≤ min lo 1)
    (hE : ∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) :
    HasSmallFlippedSquares e (fun n => (q n).1) (fun n => 2 * dualModulus ((q n).1 / 2))
      fun n => (q n).2 := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  have hjo := hjl.trans hlo
  choose R hR hβ μ hμ hμR using hseq
  exact Δ.hasSmallFlippedSquares_of_index_le_zero hij.ne hjl.ne hlo.ne hio.ne hil.ne
    hjo.ne (P := ![J i j, J j l, J l o, J i o]) (fun a => by fin_cases a <;> exact hJ _ _)
    (hJ j o) (hpos i j hij) (hpos j l hjl) (hpos l o hlo) (hpos i o hio) (hpos j o hjo) hK₃ hK₄
    (fun a b c ψ ν hne hν => by
      obtain ⟨ν', hν', h0⟩ := hlow₃ a b c ψ hne
      rwa [(Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse j l hjl.ne)
        (D.transverse l o hlo.ne) (D.transverse j o hjo.ne) ψ).unique hν hν'])
    (fun a b c ψ ν hne hν => by
      obtain ⟨ν', hν', h0⟩ := hlow₄ a b c ψ hne
      rwa [(Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.isCurveFamily_curve o) (D.transverse i j hij.ne)
        (D.transverse j o hjo.ne) (D.transverse i o hio.ne) ψ).unique hν hν'])
    G he m hh (fun n => (hle n).2.trans (min_le_right _ _)) (fun n => (hle n).1)
    (fun n w hw => hJT _ hw.1 ((hle n).2.trans (min_le_left _ _)) w hw) (R := R) hR
    (fun n s hs => hβ n m s hs)
    (fun n ν hν => (rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne hν (hμR n)).trans_le
      (hμ n)) hE

end FloerAnalysis.MultiAnalyticData
