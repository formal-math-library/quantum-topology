/-
Small squares of rectangles of bounded multiplicity at growing heights.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleNeckExclusion
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquaresUpTo

/-!
# Small squares at growing heights

With one basepoint and discs of positive index, rectangles of index at most zero that wind at
most `β` times about the basepoint do not bubble in a family plumbed from two families over
triangles without triangles of negative index, as their height grows.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasSmallRectangleSquares_of_growingUpTo`: no bubbles.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **No bubbles at growing heights.** -/
theorem hasSmallRectangleSquares_of_growingUpTo [Subsingleton (Fin D.k)] (m : Fin D.k)
    (hij : i < j) (hjl : j < l) (hlo : l < o) {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b)) {K₁ K₂ : D.FamilyOn}
    (hlow₁ : ∀ (p : D.Generator i j) (r : D.Generator j l) (s : D.Generator i l)
      (c : D.TriClass p r s), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c).Nonempty →
      D.IndexAtLeast c 0)
    (hlow₂ : ∀ (p : D.Generator i l) (r : D.Generator l o) (s : D.Generator i o)
      (c : D.TriClass p r s), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c).Nonempty →
      D.IndexAtLeast c 0)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {T TJ : ℝ} {Jr : RectangleFields D.Surface D.d}
    (hK₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
    (hK₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z)
    {β : ℕ} {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} {E : ℝ≥0}
    {q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hseq : D.IsSequenceUpTo Jr β x y z v q) (hh : Tendsto (fun n => (q n).1) atTop atTop)
    (hge : ∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (q n).1)
    (hE : ∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) :
    HasSmallRectangleSquares e (fun n => (q n).1) (fun _ => 0) fun n => (q n).2 := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  have hjo := hjl.trans hlo
  have hJ' : ∀ n w, ((q n).1, w) ∈ rectangleDomain →
      Jr ((q n).1, w) = rectangleFamily ((q n).1 / 2) K₁ K₂ w := fun n w hw => by
    have hS : TJ < (q n).1 / 2 := by linarith [le_max_left (2 * TJ + 1) (2 * |T| + 10), hge n]
    have h2 : 2 * ((q n).1 / 2) = (q n).1 := by ring
    simpa [h2] using hJT _ hS w (by rwa [h2])
  choose R hR hβ μ hμ hμR using hseq
  exact Δ.hasSmallRectangleSquares_of_neck_of_index_le_zero hij.ne hjl.ne hlo.ne hio.ne hil.ne
    hjo.ne (P := ![J i j, J j l, J l o, J i o]) (fun a => by fin_cases a <;> exact hJ _ _)
    (hJ i l) (hpos i j hij) (hpos j l hjl) (hpos l o hlo) (hpos i o hio) (hpos i l hil) hK₁ hK₂
    (fun a b c ψ ν hne hν => by
      obtain ⟨ν', hν', h0⟩ := hlow₁ a b c ψ hne
      rwa [(Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij.ne)
        (D.transverse j l hjl.ne) (D.transverse i l hil.ne) ψ).unique hν hν'])
    (fun a b c ψ ν hne hν => by
      obtain ⟨ν', hν', h0⟩ := hlow₂ a b c ψ hne
      rwa [(Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse i l hil.ne)
        (D.transverse l o hlo.ne) (D.transverse i o hio.ne) ψ).unique hν hν'])
    G he m hh (fun n => (le_max_right _ _).trans (hge n))
    hJ' (R := R) hR (fun n s hs => hβ n m s hs)
    (fun n ν hν => (rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne hν (hμR n)).trans_le
      (hμ n)) hE

end FloerAnalysis.MultiAnalyticData
