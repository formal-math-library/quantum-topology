/-
The grid τ-invariant is the τ-invariant, from the analytic inputs.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleKnotExists
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FloerAnalysis.Grid.GridToTau
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroTau
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.MinusSquare
import Canon.Lemmas.FloerAnalysis.Grid.TauToGrid

/-!
# The agreement of the two τ-invariants

Every grid presentation of a knot has a grid τ-invariant, and it is the only value of `τ` of the
knot (Manolescu, Ozsváth and Sarkar, Corollary 3.4).  The analytic theorems that this rests on
are hypotheses: the counts in nice diagrams, the effect of extra pairs of basepoints and
independence of the analytic data.  The index formula, the classes joining the generators,
admissibility, the existence of a diagram with data and the square of the minus differential up to
a multiple of `U` are proved.

## Main results

* `FloerAnalysis.Grid.exists_class_multiplicity_of_isDiagramOf`: the classes joining generators.
* `FloerAnalysis.Grid.exists_isHatTau_and_isTau_iff_of`: the agreement.
-/

open Set HeegaardFloer KnotFloer
open GridConcordance (tildeComplex wPower shiftComplex)
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

/-- On a diagram of the three-sphere two generators are joined by a class with one multiplicity
at all basepoints. -/
theorem exists_class_multiplicity_of_isDiagramOf {D : PointedDiagram}
    (h : D.IsDiagramOf (Manifold.sphereOrientation 3 :
      Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (x y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
      ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨φ, f, c, hf, hc⟩ :=
    PointedDiagram.exists_isDomain_of_span (PointedDiagram.IsDiagramOf.degree_eq_sum h) x y
  exact ⟨φ, c, fun i => (hf (D.w i) (D.w_notMem i) c).2 (hc i).symm⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (hnice : ∀ (D : PointedDiagram) (A : AnalyticData D),
    Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
    A.HoldsForGenericPath fun J => ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
          (¬ (D.genus = 2 ∧ D.k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
              x.1 y.1) (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ = ∅))
  (hBP : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface),
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
    ∀ (data : AnalyticData D) (D' : PointedDiagram), D'.k = 1 →
    ∀ z' : Fin D'.k → D'.Surface,
    D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
    ∀ data' : AnalyticData D',
    ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
        (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
          ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
        ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
          IsHatComplex D' J' (Set.finite_range z').toFinset C' →
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
          ∃ μ a : ℤ,
            C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) μ a) ∧
            (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + μ) (s + a) ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                  fun _ => (p.2 : ℚ)) (e, s))) ∧
            ∀ e : ℤ, Nonempty (degreeHomology C (e + μ) ≃ₗ[ZMod 2]
              degreeHomology (vPower (D.k - 1)) e))
  (hindep : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface), D.IsPointedDiffeomorphism D' e →
    D.IsAdmissible → ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding))

include hnice hBP hindep in
/-- **The grid τ-invariant is the τ-invariant.** -/
theorem exists_isHatTau_and_isTau_iff_of {n : ℕ} (G : Diagram n) (hG : G.Presents K) :
    (∃ t : ℤ, G.IsHatTau t) ∧ ∀ t : ℤ, IsTau K t ↔ G.IsHatTau t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := by
    obtain ⟨start, -, -⟩ := id hG
    exact ⟨n - 2, by have := _root_.Grid.Diagram.two_le_of_column G (start 0); omega⟩
  have hindex := fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ
  obtain ⟨hG', hcmp⟩ := exists_gridComparison hG hindex hnice hBP
  refine ⟨G.exists_isHatTau hG.comp_eq, fun t => ?_⟩
  rw [← isHatTau_transpose_iff hG t]
  refine ⟨fun h => isHatTau_of_isTau hcmp hindep (fun D z hk hK =>
    ⟨isAdmissible_of_isKnotDiagramOf_sphere hk hK,
      vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hK⟩)
    (fun D _ hD => exists_class_multiplicity_of_isDiagramOf hD)
    (fun S _ _ _ _ a b w z hd =>
      isHatTau_zero_of_isDiagramOf hcmp hindep
        (fun D z i hk hK A => holdsForGenericPath_sq_single_eq i A hk hK) hG' hd) hG' h,
    fun h => ?_⟩
  obtain ⟨D, z, hk, hK, hadm, hdiag, ⟨A⟩⟩ := Diag.exists_tauData K
  have hvp := vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hK
  refine isTau_of_isHatTau hG' D hk z hdiag A hvp (hcmp D z hk hK hadm A) ?_
    (exists_class_multiplicity_of_isDiagramOf
      (by obtain ⟨H₁, H₂, ι, hι, -⟩ := hK; exact ⟨H₁, H₂, ι, hι⟩))
    (fun i => holdsForGenericPath_sq_single_eq i A hk hK) h
  simpa using hindep D D (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
    (BP.isPointedDiffeomorphism_refl D) hadm A A (Set.finite_range z).toFinset fun p hp i =>
      ⟨fun h => hvp.mem_offCurves hp (Or.inl (mem_iUnion.2 ⟨i, h⟩)),
        fun h => hvp.mem_offCurves hp (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩

end FloerAnalysis.Grid
