/-
The theorem for a diagram without circles, from a diagram of genus one.
-/
import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.Grid.Complex
import Canon.Grid.Homology
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.GridLinkDiagram
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation
import Canon.Lemmas.FloerAnalysis.LINK.GenusZero
import Canon.Lemmas.FloerAnalysis.LINK.OneGenerator
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Mathlib.Data.ZMod.Basic

/-!
# Diagrams without circles

A knot with a diagram of genus zero has a diagram of genus one with one generator.  Both link
complexes have one generator in bidegree zero and vanishing differentials, so the theorem of
Manolescu, Ozsváth and Sarkar for diagrams with circles gives it for diagrams without.

## Main results

* `FloerAnalysis.Link.exists_isGrading_and_comparison_genus_zero`: both parts without circles.
-/

open Set Metric HeegaardFloer
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {n : ℕ} {G : Diagram n} {start : Fin 1 → Fin n}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The theorem without circles**, given it for doubly pointed diagrams with circles. -/
theorem exists_isGrading_and_comparison_genus_zero
    (hcore : ∀ (D : PointedDiagram) (i₀ : Fin D.k) (z : Fin D.k → D.Surface), D.k = 1 →
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → ∀ A : NearlySymmetricData D,
      Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) →
      A.HoldsForGenericPath fun J =>
        ∃ (M : D.Generator → ℤ) (A' : D.Generator → Fin 1 → ℚ),
          ∃ hMA : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀)
            (fun _ : Fin 1 => z i₀) J id M A',
          (2 ≤ n → ∀ (d : ℤ) (s : G.Component → ℚ),
            Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun q : ℤ × (Fin 1 → ℚ) => hatLinkHomology (range ∘ D.lower) (range ∘ D.upper)
                  (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => z i₀) J hMA q.1 q.2)
                (fun q : ℤ × (Fin 1 → ℚ) => vSpacePower (fun _ : Fin 1 => n - 1) q.1 q.2)
                (d, fun i => s (G.comp (start i))))) ∧
          letI := (MvPolynomial.rename start : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
            MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
          Grid.FilteredQuasiIsomorphic
            (fun i : Fin 1 => Pi.single (G.comp (start i)) (1 : ℚ))
            (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
            (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
              (MvPolynomial (Fin 1) (ZMod 2)))
            ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
              (MvPolynomial (Fin 1) (ZMod 2)))
            (maslovPiece M)
            (fun s => alexanderLevel id A' fun i => s (G.comp (start i)))
            (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J))
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w z : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hL : Manifold3.IsLinkDiagram 0 1 H₁ H₂ α β w z K)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {a b : Fin 0 → Circle → S} {w' z' : Fin 1 → S}
    (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 0 1 H₁ H₂ α β w ι)
    (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i)
    (J : ℝ → ∀ x : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x) :
    ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
      (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin 1 → ℚ),
      ∃ hMA : IsGrading (range ∘ a) (range ∘ b) w' z' J id M A,
      (2 ≤ n → ∀ (d : ℤ) (s : G.Component → ℚ),
        Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
          GradedModule.GradedTensor (ZMod 2)
            (fun q : ℤ × (Fin 1 → ℚ) =>
              hatLinkHomology (range ∘ a) (range ∘ b) w' z' J hMA q.1 q.2)
            (fun q : ℤ × (Fin 1 → ℚ) => vSpacePower (fun _ : Fin 1 => n - 1) q.1 q.2)
            (d, fun i => s (G.comp (start i))))) ∧
      letI := (MvPolynomial.rename start : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      Grid.FilteredQuasiIsomorphic
        (fun i : Fin 1 => Pi.single (G.comp (start i)) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin 1) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin 1) (ZMod 2)))
        (maslovPiece M)
        (fun s => alexanderLevel id A fun i => s (G.comp (start i)))
        (minusDifferential (range ∘ a) (range ∘ b) w' J) := by
  classical
  -- the genus one diagram of the knot
  have hone : ∀ (v : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ![v 0] = v := fun v =>
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hK : IsKnotFilteredComplex.IsDiagramOf (fun i : Fin 0 => (i.elim0 : Set S))
      (fun i : Fin 0 => (i.elim0 : Set S)) (w' 0) (z' 0) K := by
    refine ⟨H₁, H₂, α, β, ι, ?_, ?_, fun k => k.elim0, fun k => k.elim0⟩
    · rw [(hwz 0).1, (hwz 0).2, hone, hone]
      exact Grid.isKnotDiagram_of_isLinkDiagram hL
    · rw [(hwz 0).1, hone]
      exact hc
  obtain ⟨D, zD, hk, -, hD, -, hsub⟩ := Grid.exists_isKnotDiagramOf_genus_one_of_isDiagramOf hK
  obtain ⟨AD⟩ := Diag.nonempty_analyticData D
  obtain ⟨JD, -, -, MD, A'D, hMAD, hpart, hfqi⟩ :=
    AD.toNearlySymmetricData.exists_generic_near_complexStructure
      (hcore D ⟨0, by omega⟩ zD hk hD AD.toNearlySymmetricData AD.disjoint_closure) Filter.univ_mem
  obtain ⟨hDminus, hDhat, ⟨x₁⟩, hM0, hA0⟩ := OneGenerator.eq_zero hMAD
  obtain ⟨hu⟩ := PointModel.nonempty_unique_torus_inter (range ∘ a) (range ∘ b)
  let σ : D.Generator ≃ ↥(torus (range ∘ a) ∩ torus (range ∘ b)) :=
    { toFun := fun _ => hu.default
      invFun := fun _ => x₁
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun y => (hu.uniq y).symm }
  have hMA := isGrading_zero_of_genus_zero (range ∘ a) (range ∘ b) w' z' J
  refine ⟨fun _ => 0, fun _ _ => 0, hMA, fun hn d s => ?_, ?_⟩
  · obtain ⟨e⟩ := hpart hn d s
    refine ⟨e.trans (DFinsupp.mapRange.linearEquiv fun p =>
      TensorProduct.congr ?_ (LinearEquiv.refl _ _))⟩
    refine bigradedHomologyEquiv σ (fun x => (hM0 x).symm) (fun x => (hA0 x).symm) (fun c => ?_)
      p.1.1.1 p.1.1.2
    rw [hDhat]
    refine (map_zero _).trans ?_
    exact (LinearMap.congr_fun (hatFloerDifferential_eq_zero_of_genus_zero _ _ w' z' J) _).symm
  · let _ := (MvPolynomial.rename start : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
    refine filteredQuasiIsomorphic_relabel σ (fun x => (hM0 x).symm) (fun x => (hA0 x).symm)
      (fun c => ?_) hfqi
    rw [hDminus, minusDifferential_eq_zero_of_genus_zero]
    exact map_zero _

end FloerAnalysis.Link
