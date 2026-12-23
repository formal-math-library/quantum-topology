/-
The pieces of the discs of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.FloerAnalysis.TR.PiecesFamily

/-!
# The pieces on a pointed diagram

On a pointed diagram both tori are totally real for every path of the data, so for every natural
number `k` the discs in the piece of level `k + 1` between generators form a sequentially compact
family over these paths.  They are non-constant holomorphic Whitney discs, and every such disc
that is smooth up to the boundary and converges exponentially at its ends is in one of the pieces.
A disc of a piece is regular when its linearised equation is onto in some chart family.

## Main definitions and results

* `FloerAnalysis.TR.diagramPiece A e k`: the pieces.
* `FloerAnalysis.TR.IsRegularPieceDisc A p`: regularity of a disc between some generators.
* `FloerAnalysis.TR.isSeqCompactFamily_diagramPiece`: compactness over the paths.
* `FloerAnalysis.TR.exists_mem_diagramPiece`, `FloerAnalysis.TR.exists_isDisc_of_mem_diagramPiece`,
  `FloerAnalysis.TR.exists_ne_of_mem_diagramPiece`: which discs are in the pieces.
-/

open Set Filter Metric Topology HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.TR

variable {D : PointedDiagram} (A : AnalyticData D) {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The discs of a path of the data between generators in the piece of level `k + 1`. -/
def diagramPiece (e : SymmetricProductSpace D.Surface D.d → W) (k : ℕ) (J : A.PathsOf) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  pieceSet (lowerTorus D) (upperTorus D) e (k + 1) J.1

/-- The disc `u` is a disc of the path `J` between some generators and is regular. -/
def IsRegularPieceDisc (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : A.PathsOf)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∃ x y : D.Generator, IsDisc A J x y u ∧
    IsRegularDisc p J.1 (lowerTorus D) (upperTorus D) x.1 y.1 u

variable {A} {e : SymmetricProductSpace D.Surface D.d → W}

/-- A member of a piece is a disc of the path between generators. -/
theorem exists_isDisc_of_mem_diagramPiece {k : ℕ} {J : A.PathsOf}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ diagramPiece A e k J) : ∃ x y : D.Generator, IsDisc A J x y u := by
  obtain ⟨x, hx, y, hy, hW, hhol, -, -⟩ := hu
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hW, hhol⟩

/-- A disc has the generators it joins as values at the two punctures. -/
theorem IsDisc.generators_eq {J J' : A.PathsOf} {x y x' y' : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (h : IsDisc A J x y u)
    (h' : IsDisc A J' x' y' u) : x = x' ∧ y = y' :=
  ⟨Subtype.ext ((h.1.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (h'.1.1 ⟨-Complex.I, by simp⟩ rfl)),
    Subtype.ext ((h.1.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (h'.1.2.1 ⟨Complex.I, by simp⟩ rfl))⟩

/-- A member of a piece is not constant. -/
theorem exists_ne_of_mem_diagramPiece {k : ℕ} {J : A.PathsOf}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ diagramPiece A e k J) : ∃ z z', u z ≠ u z' := by
  obtain ⟨x, -, y, -, hW, -, -, hp⟩ := hu
  obtain ⟨w, hw⟩ := hp.exists_far
  refine ⟨w, ⟨-Complex.I, by simp⟩, fun h => ?_⟩
  rw [h, hW.1 _ rfl, dist_self] at hw
  exact (one_div_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)).not_ge hw

/-- Every non-constant disc that is smooth up to the boundary and converges exponentially at its
ends is in a piece. -/
theorem exists_mem_diagramPiece (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e)
    (hinj : Function.Injective e) {J : A.PathsOf} {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : IsDisc A J x y u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1) (hne : ∃ z z', u z ≠ u z') :
    ∃ k : ℕ, u ∈ diagramPiece A e k J :=
  exists_mem_pieceSet he hinj x.2 y.2 J.2.1 hu.1 hu.2 hsm hends hne

/-- **The pieces form compact families** over the paths of the data. -/
theorem isSeqCompactFamily_diagramPiece [FiniteDimensional ℝ W]
    (T : IsStripTarget (E := Fin D.d → ℂ) (upperTorus D) (lowerTorus D) e) (k : ℕ) :
    IsSeqCompactFamily (diagramPiece A e k) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) := compactSpace_symmetricProduct D
  exact isSeqCompactFamily_pieceSet T (𝒥 := {J | A.IsPath J}) (fun J hJ => hJ.1)
    (fun φ L hφ J hJ y hy hyL v hv hmem =>
      A.toNearlySymmetricData.totallyReal_upper hJ hφ hy hyL hv hmem)
    (fun φ L hφ J hJ y hy hyL v hv hmem =>
      A.toNearlySymmetricData.totallyReal_lower hJ hφ hy hyL hv hmem)
    (by positivity)

end FloerAnalysis.TR
