/-
Regularity in countably many compact pieces holds for a generic nearly symmetric path.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TR.NearlySymmetricFamily

/-!
# Generic regularity on the paths of a diagram

The families of nearly symmetric paths in given directions are chosen once, and the abstract
genericity argument is applied to the space of paths of the data: if countably many pieces of
solutions are sequentially compact over the paths, regularity persists in them and finitely many
directions make the singular parameters null, then for a generic path every solution in every
piece is regular.

## Main definitions and results

* `FloerAnalysis.NearlySymmetricData.directionFamily A J y`: the family in the directions `y`.
* `FloerAnalysis.NearlySymmetricData.holdsForGenericPath_of_pieces`: the conclusion.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- The directions of perturbation of the data. -/
abbrev DirectionOf : Type :=
  {Y : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) //
    A.IsDirection Y}

/-- The open set of parameters of the family in given directions. -/
def directionDomain (J : A.PathsOf) {m : ℕ} (y : Fin m → A.DirectionOf) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  (A.exists_family J fun i => (y i).2).choose

/-- The family through `J` in the directions `y`. -/
def directionFamily (J : A.PathsOf) {m : ℕ} (y : Fin m → A.DirectionOf) :
    EuclideanSpace ℝ (Fin m) → A.PathsOf :=
  (A.exists_family J fun i => (y i).2).choose_spec.choose

/-- The family in given directions has the properties of `exists_family`. -/
theorem directionFamily_spec (J : A.PathsOf) {m : ℕ} (y : Fin m → A.DirectionOf) :
    IsOpen (A.directionDomain J y) ∧ 0 ∈ A.directionDomain J y ∧
      A.directionFamily J y 0 = J ∧ ContinuousAt (A.directionFamily J y) 0 ∧
      (∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
        (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) =>
          coefficients (A.directionFamily J y b.1).1 x₀ b.2)
        (A.directionDomain J y ×ˢ
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) ∧
      (∀ c ∈ A.directionDomain J y, ∀ (s : ℝ) (x : SymmetricProductSpace D.Surface D.d),
        (∀ i, (y i).1 s x = 0) → (A.directionFamily J y c).1 s x = J.1 s x) ∧
      ∀ (x₀ : SymmetricProductSpace D.Surface D.d) (p : ℝ × (Fin D.d → ℂ)),
        p ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target →
        ∀ a : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun r : ℝ => coefficients (A.directionFamily J y (r • a)).1 x₀ p)
            (∑ i, a i • ((coefficients (y i).1 x₀ p).comp (coefficients J.1 x₀ p) -
              (coefficients J.1 x₀ p).comp (coefficients (y i).1 x₀ p))) 0 :=
  (A.exists_family J fun i => (y i).2).choose_spec.choose_spec

/-- **Generic regularity.**  If countably many pieces of solutions are sequentially compact over
the paths, regularity persists in them and near every solution finitely many directions of
perturbation make the singular parameters null, then a property implied by the regularity of all
solutions in all pieces holds for a generic path. -/
theorem holdsForGenericPath_of_pieces
    (pieces : ℕ → A.PathsOf →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (Reg : A.PathsOf → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → Prop)
    [SecondCountableTopology C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)]
    [RegularSpace C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)]
    [T0Space C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)]
    (hcpt : ∀ k, TR.IsSeqCompactFamily (pieces k))
    (hreg : ∀ k, TR.IsRegularityOpen (pieces k) Reg)
    (hpert : ∀ k J, ∀ u ∈ pieces k J, ∃ Ys : Finset A.DirectionOf, ∃ N ∈ 𝓝 u,
      ∀ {m : ℕ} (y : Fin m → A.DirectionOf), (↑Ys ⊆ range y) → ∀ v ∈ pieces k J ∩ N,
        TR.IsNullSingularAt (pieces k) Reg (A.directionFamily J y) v)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : ∀ J : A.PathsOf, (∀ k, ∀ u ∈ pieces k J, Reg J u) → P J.1) :
    A.HoldsForGenericPath P := by
  have : BaireSpace A.PathsOf :=
    baireSpace_isNearlySymmetricPathFor A.isOpen_nearDiagonal A.diagonal_subset
  have : FirstCountableTopology A.PathsOf := firstCountableTopology_isNearlySymmetricPathFor
  obtain ⟨G, hGδ, hGd, hG⟩ := TR.exists_isGδ_dense_regular (Reg := Reg) (pieces := pieces)
    (fun J {_} y => A.directionFamily J y) (fun J {_} y => (A.directionFamily_spec J y).2.2.1)
    (fun J {_} y => (A.directionFamily_spec J y).2.2.2.1) hcpt hreg hpert
  have hmem := A.nearlySymmetricPaths_eq
  let e : nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
      {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
        A.metric F} ≃ₜ A.PathsOf :=
    Homeomorph.setCongr hmem
  exact ⟨e ⁻¹' G, hGδ.preimage e.continuous, hGd.preimage e.isOpenMap,
    fun J hJ => hP (e J) (hG (e J) hJ)⟩

end FloerAnalysis.NearlySymmetricData
