/-
The pieces of the space of pairs of a parameter and a triangle of a path of families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyFamily
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePiecesFamily

/-!
# The pieces of the parametrised spaces of triangles

For a perturbed path of families over the triangle, the pairs of a `τ ∈ [0, 1]` and a holomorphic
triangle at `τ` in the piece of level `K` form a sequentially compact family over the parameters of
the perturbation, and every such pair lies in a piece of natural level.

## Main definitions and results

* `FloerAnalysis.TriangleHomotopy.pieceSet`: the pairs in a piece.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.isSeqCompactFamily_pieceSet`: compactness.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.exists_mem_pieceSet`: the pieces exhaust.
-/

open Set Filter Metric Topology
open HeegaardFloer (IsNearlySymmetricPathFor EndomorphismPath torus)
open FloerAnalysis.FamilySpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.TriangleHomotopy

/-- The pairs of a `τ ∈ [0, 1]` and a triangle of the family `F τ` in the piece of level `K`. -/
def pieceSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (Tα Tβ Tγ : Set X) (e : X → W) (K : ℝ) (F : ℝ → Family E X) :
    Set (ℝ × C(closedBall (0 : ℂ) 1, X)) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ trianglePieceSet Tα Tβ Tγ e K (F q.1)}

namespace IsPerturbation

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {m : ℕ} {J : ℝ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℂ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  (H : IsPerturbation (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T J Y δ h O)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

include H hij hjl hil

/-- **The pieces form a compact family over the parameters of the perturbation.** -/
theorem isSeqCompactFamily_pieceSet [FiniteDimensional ℝ W]
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) {K : ℝ} (hK : 0 < K) :
    TR.IsSeqCompactFamily fun θ : ℕ → Fin m → ℝ =>
      pieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) e K (member J Y h θ) := by
  intro θ θ₀ hθ q hq
  obtain ⟨τ₀, hτ₀, σ, hσ, hστ⟩ := isCompact_Icc.tendsto_subseq fun n => (hq n).1
  have hlim := (H.continuous_member_subtype.tendsto (θ₀, τ₀)).comp
    (((hθ.comp hσ.tendsto_atTop).prodMk_nhds hστ) :
      Tendsto (fun n => (θ (σ n), (q (σ n)).1)) atTop (𝓝 (θ₀, τ₀)))
  obtain ⟨φ, u₀, hφ, hu₀, hu⟩ :=
    Δ.isSeqCompactFamily_trianglePieceSet hij hjl hil he hK _ _ hlim (fun n => (q (σ n)).2)
      fun n => (hq (σ n)).2
  exact ⟨σ ∘ φ, (τ₀, u₀), hσ.comp hφ, ⟨hτ₀, hu₀⟩,
    (hστ.comp hφ.tendsto_atTop).prodMk_nhds hu⟩

/-- **The pieces exhaust** the pairs of a `τ ∈ [0, 1]` and a triangle at `τ`. -/
theorem exists_mem_pieceSet
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) (θ : ℕ → Fin m → ℝ)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1}
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (member J Y h θ τ) ψ) :
    ∃ k : ℕ, (τ, u) ∈ pieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e (k + 1) (member J Y h θ) :=
  (Δ.exists_mem_trianglePieceSet hij hjl hil hab hbc hac (H.isTriangleFamily_member θ τ) he
    hu).imp fun _ hk => ⟨hτ, hk⟩

end IsPerturbation

end FloerAnalysis.TriangleHomotopy
