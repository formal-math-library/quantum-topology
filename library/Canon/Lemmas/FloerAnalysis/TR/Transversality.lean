/-
Transversality for the discs of a pointed diagram, from regularity near every disc.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.TR.DiagramPieces
import Canon.Lemmas.FloerAnalysis.TR.Genericity
import Canon.Lemmas.FloerAnalysis.TR.RegularManifold

/-!
# Transversality from its three local inputs

If regularity persists in every piece and near every disc of a piece finitely many directions of
perturbation make the singular parameters null, then for a generic path every non-constant disc
of every class is regular.  For such a path the non-constant discs of every class form a manifold
of the dimension of the Maslov index, on which the translations act freely and properly.

## Main results

* `FloerAnalysis.TR.holdsForGenericPath_isRegularDisc`: generic regularity, in every class.
* `FloerAnalysis.TR.moduli_of_regular`: what regularity gives for one class.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every disc of every path is smooth up to the boundary with exponential ends. -/
def HasSmoothDiscs (A : AnalyticData D) : Prop :=
  ∀ (x y : D.Generator) (J : A.PathsOf)
    (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
    IsDisc A J x y v → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1

/-- Near every disc of a piece finitely many directions make the singular parameters null. -/
def HasNullSingularDirections (A : AnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ {N : ℕ} (e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)),
    IsStripTarget (E := Fin D.d → ℂ) (upperTorus D) (lowerTorus D) e →
    ∀ k (J : A.PathsOf), ∀ u ∈ diagramPiece A e k J,
      ∃ Ys : Finset A.toNearlySymmetricData.DirectionOf, ∃ M ∈ 𝓝 u,
        ∀ {m : ℕ} (Y : Fin m → A.toNearlySymmetricData.DirectionOf), (↑Ys ⊆ range Y) →
          ∀ v ∈ diagramPiece A e k J ∩ M, IsNullSingularAt (diagramPiece A e k)
            (IsRegularPieceDisc A p) (A.toNearlySymmetricData.directionFamily J Y) v

/-- Regularity of the discs in a piece persists near a path. -/
def HasOpenRegularity (A : AnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ {N : ℕ} (e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)),
    IsStripTarget (E := Fin D.d → ℂ) (upperTorus D) (lowerTorus D) e →
    ∀ k, IsRegularityOpen (diagramPiece A e k) (IsRegularPieceDisc A p)

/-- **Generic regularity of all discs.**  A property that follows from the regularity of every
non-constant disc, in whatever class, holds for a generic path. -/
theorem holdsForGenericPath_isRegularDisc (hsmooth : HasSmoothDiscs A)
    (hopen : HasOpenRegularity A p) (hpert : HasNullSingularDirections A p)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : ∀ J : A.PathsOf,
      (∀ x y u, IsDisc A J x y u → (∃ z z', u z ≠ u z') →
        IsRegularDisc p J.1 (lowerTorus D) (upperTorus D) x.1 y.1 u) → P J.1) :
    A.HoldsForGenericPath P := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  have := compactSpace_symmetricProduct D
  have := secondCountableTopology_diskMaps D
  refine A.toNearlySymmetricData.holdsForGenericPath_of_pieces (diagramPiece A e)
    (IsRegularPieceDisc A p) (isSeqCompactFamily_diagramPiece T) (hopen e T) (hpert e T)
    fun J hJ => hP J fun x y u hu hne => ?_
  obtain ⟨hsm, hends⟩ := hsmooth x y J u hu
  obtain ⟨k, hk⟩ :=
    exists_mem_diagramPiece T.contMDiff T.isClosedEmbedding.injective hu hsm hends hne
  obtain ⟨x', y', hu', hr⟩ := hJ k u hk
  obtain ⟨rfl, rfl⟩ := hu.generators_eq hu'
  exact hr

/-- **Regular moduli spaces.**  For a path all whose non-constant discs are regular, the
non-constant discs of a class with Maslov index `μ` are empty for `μ ≤ 0` and form a `μ`-manifold
on which the translations act freely and properly. -/
theorem moduli_of_regular (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : HasDiscIndex A p) (hsmooth : HasSmoothDiscs A) {J : A.PathsOf}
    (hreg : ∀ x y u, IsDisc A J x y u → (∃ z z', u z ≠ u z') →
      IsRegularDisc p J.1 (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (x y : D.Generator) (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1) :
    ∃ μ : ℤ, (∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = μ) ∧
      (μ ≤ 0 → nonconstantDiscs J x y φ = ∅) ∧
      (∀ n : ℕ, μ = n → T2Space (nonconstantDiscs J x y φ) ∧
        SecondCountableTopology (nonconstantDiscs J x y φ) ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (nonconstantDiscs J x y φ))) ∧
      (∀ τ : ℝ, ∀ u ∈ nonconstantDiscs J x y φ, translate τ u = u → τ = 0) ∧
      ∃ h : ∀ τ : ℝ, ∀ u ∈ nonconstantDiscs J x y φ, translate τ u ∈ nonconstantDiscs J x y φ,
        IsProperMap fun q : ℝ × nonconstantDiscs J x y φ =>
          ((⟨translate q.1 q.2, h q.1 q.2 q.2.2⟩ : nonconstantDiscs J x y φ), q.2) := by
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_isMaslovIndex φ
  obtain ⟨h0, hchart⟩ := regular_moduli hp hp' hindex (hsmooth x y)
    (fun u hu => hreg x y u (mem_moduliSpace_iff_isDisc.1 hu.1).1 hu.2) hμ
  have hinv : ∀ τ : ℝ, ∀ u ∈ nonconstantDiscs J x y φ,
      translate τ u ∈ nonconstantDiscs J x y φ :=
    fun τ u hu => translate_mem_nonconstantDiscs hu τ
  refine ⟨μ, fun ν => ⟨huniq ν, fun h => h ▸ hμ⟩, h0, fun n hn => ?_,
    fun τ u hu h => translate_free hu.2 h, hinv,
    isProperMap_translate (fun u hu => hu.2) hinv⟩
  have := secondCountableTopology_diskMaps D
  exact ⟨inferInstance, inferInstance, nonempty_chartedSpace (hchart n hn)⟩

end FloerAnalysis.TR
