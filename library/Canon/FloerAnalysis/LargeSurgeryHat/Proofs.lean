/-
Large surgeries on a knot and the hat Floer homology: proof.
-/
import Canon.FloerAnalysis.LargeSurgeryHat.Statements
import Canon.FloerAnalysis.TrianglesAndAssociativity.Proofs
import Canon.Lemmas.FloerAnalysis.HS.TriangleTheorem
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.KnotInvariance
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryOfTriangles

/-!
# Large surgeries, hat version, proved

The theorem on triangles gives the invariance along moves and that of the minus complex.  On the
diagrams of a frame that winds the longitude about the meridian the middle classes of the large
surgeries are the hooks of the knot complex and no class drops from one winding to the next.

## Main results

* `FloerAnalysis.exists_linearEquiv_hatSurgeryHomology_of_large_proved`: the theorem.
-/

open scoped Manifold ContDiff DirectSum

open Metric (sphere)

namespace FloerAnalysis

open HeegaardFloer

-- The statement's imports find the norm of `ℂ` through `NormedField`; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2500] Real.semiring Real.normedCommRing

/-- **Large surgeries, hat version**, proved.

Route: Ozsváth and Szabó, *Holomorphic disks and knot invariants*, Theorem 4.4, the proof of
Theorem 4.1 modified.  Invariance of the knot complex is
`FloerAnalysis.MinusLaws.exists_minusComplex_invariant_of_triangles`, invariance of the hat groups
`FloerAnalysis.Surgery.moveInputs_of_triangles` along the moves of
`FloerAnalysis.moves_connect_pointed_diagrams_proved`, admissibility of the wound diagrams
`FloerAnalysis.Surgery.isAdmissible_of_isOrientedDehnSurgery`, and the map by small triangles
`FloerAnalysis.Surgery.WindingFrame.exists_middle_hooks`.  Departures: only the middle classes of a
winding diagram are found by that map, and all Spin^c classes are summed: one quadruple for each
step of the winding (`FloerAnalysis.Surgery.WindingFrame.exists_step_classes`) compares the other
classes with middle ones, and all but finitely many hooks have rank one. -/
theorem exists_linearEquiv_hatSurgeryHomology_of_large_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus ∧
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) ∧
    ∃ N : ℤ, ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3))
        (z : D.Surface),
      0 < D.genus →
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K →
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        (∃ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∧
            IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
        ∀ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J →
          IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ)) →
          ∀ p : ℤ, N ≤ p → ∀ T : Knot.Tube K, T.IsZeroFramed →
          ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
            (o : Manifold.Orientation (𝓡 3) Y),
            Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
              (fun _ => 1) o →
            (∃ D' : PointedDiagram,
              D'.k = 1 ∧ D'.IsAdmissible ∧ D'.IsDiagramOf o ∧ Nonempty (AnalyticData D')) ∧
              ∀ D' : PointedDiagram, D'.k = 1 → D'.IsAdmissible → D'.IsDiagramOf o →
                ∀ A : AnalyticData D',
                  letI := SymmetricProductSpace.holomorphicStructure D'.Surface D'.d
                  A.HoldsForGenericPath fun
                    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
                      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ]
                        TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x) =>
                  Nonempty (hatFloerHomology (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) D'.w J'
                    ≃ₗ[ZMod 2]
                      ⨁ s : {s : ℤ // -p < 2 * s ∧ 2 * s ≤ p}, hatSurgeryHomology C (s : ℤ)) := by
  have htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ z, q ∉ ⋃ i, ⋃ c, Set.range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ z, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L :=
    fun M Δ z hadm hz hv =>
      HS.holdsForGenericPaths_triangleFacts
        (triangles_and_associativity_proved M Δ z hz hadm hv).2.2
  exact Surgery.exists_linearEquiv_hatSurgeryHomology_of_triangles htri
    (MinusLaws.exists_minusComplex_invariant_of_triangles htri K)

end FloerAnalysis
