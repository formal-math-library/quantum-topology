/-
The conclusions for knots with L-space surgeries, from triangles.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.KnotInvariance
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.HatTriangleOfFredholm
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryOfTriangles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LSpaceAssembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# Knots with L-space surgeries from triangles

The linearised equation of triangles is Fredholm with the index of the class, long necks give
the invariance of the minus complex under stabilisation, and the systems have their parity.  So
isotopies, handleslides, the exact triangle and the large surgery isomorphism follow from the
theorem on triangles, and with them the consequences of an L-space surgery on a knot.

## Main results

* `FloerAnalysis.Surgery.lSpace_conclusions_of_triangles`: the rank and the shape of the
  polynomial.
-/

open Set Function Module HeegaardFloer KnotFloer
open scoped Manifold ContDiff DirectSum LaurentPolynomial ENNReal

open Metric (sphere)

noncomputable section

namespace FloerAnalysis.Surgery

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- **The conclusions for knots with L-space surgeries**, given the theorem on triangles. -/
theorem lSpace_conclusions_of_triangles
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ z, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ z, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K) {p : ℤ}
    (hp : 1 ≤ p) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    ((∃ (n : ℕ) (E : Grid.Diagram n), E.Presents K) ∧
      ∀ (n : ℕ) (E : Grid.Diagram n), E.Presents K → ∀ (i : Fin n) (j : ℤ),
        Module.Finite (ZMod 2)
            (⨁ d : ℤ, E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ∧
          finrank (ZMod 2)
            (⨁ d : ℤ, E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ≤ 1) ∧
      (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ →
        (∀ i, Δ.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
          (∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
            (∀ c, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0) ∧
          ∃ t, IsGreatest {i : ℤ | Δ.coeff i ≠ 0} t ∧ Δ.coeff t = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hfred := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4)
      (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath h2 h3 hij hjl hil 1
  refine lSpace_conclusions_of_inputs
    (Isotopy.areEquivalent_of_triangles_and_models htri
      (Isotopy.hasBandModels_of_fredholm h2 h3 hfred))
    (fun D D' z z' hz hD hD' h => HS.areEquivalent_of_triangles h2 h3 hfred htri D D' z z' hz hD
      hD' h)
    (fun _ _ _ _ _ _ _ h₀ _ _ _ _ _ _ h₁ =>
      (exists_hat_triangle_of_fredholm h2 h3 hfred htri h₀ h₁).2)
    (exists_linearEquiv_hatSurgeryHomology_of_triangles htri
      (MinusLaws.exists_minusComplex_invariant_of_triangles htri K))
    T hp hY hL

end FloerAnalysis.Surgery

end
