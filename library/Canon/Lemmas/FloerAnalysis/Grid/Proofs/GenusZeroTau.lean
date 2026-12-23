/-
A knot with a diagram of genus zero has grid τ-invariant zero.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.ClassesAtBasepoint
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.GridToTau
import Canon.Lemmas.FloerAnalysis.Grid.OneGeneratorTau
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotDiagramData
import Canon.Lemmas.Grid.HatTauExists

/-!
# Knots with a diagram of genus zero

A knot with a diagram of genus zero has a diagram of genus one with at most one generator.  On
that diagram the least level of the link complex is zero, and the comparison with a grid diagram
of the knot makes it the grid τ-invariant.

## Main results

* `FloerAnalysis.Grid.isHatTau_zero_of_isDiagramOf`: the grid τ-invariant is zero.
-/

open Set HeegaardFloer KnotFloer
open GridConcordance (tildeComplex wPower shiftComplex)
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : Diagram (m + 1)}
  (hcmp : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
    ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
        IsHatComplex D J (Set.finite_range z).toFinset C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
  (hindep : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface), D.IsPointedDiffeomorphism D' e →
    D.IsAdmissible → ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding))
  (hsq : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface) (i : Fin D.k), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → ∀ A : AnalyticData D,
      A.HoldsForGenericPath fun J => ∀ x : D.Generator, ∃ a : ZMod 2,
        minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i) J
          (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i) J
            (Finsupp.single x 1)) =
          Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0))

include hcmp hindep hsq in
/-- **A knot with a diagram of genus zero has grid τ-invariant zero.** -/
theorem isHatTau_zero_of_isDiagramOf (hG : G.Presents K') {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {a b : Fin 0 → Set S} {w₀ z₀ : S}
    (h : IsKnotFilteredComplex.IsDiagramOf a b w₀ z₀ K) : G.IsHatTau 0 := by
  classical
  obtain ⟨D, z, hk, -, hD, hadm, hone⟩ := exists_isKnotDiagramOf_genus_one_of_isDiagramOf h
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := hone
  let i₀ : Fin D.k := ⟨0, by omega⟩
  have hvp := vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hD
  have hZ : (Set.finite_range z).toFinset = {z i₀} := finite_range_toFinset_eq i₀ z
  rw [hZ] at hvp
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  have hp := hvp.mem_offCurves (Finset.mem_singleton_self (z i₀))
  have hself : AreHatEquivalentForGenericPaths A {z i₀} A {z i₀} := by
    have := hindep D D (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (BP.isPointedDiffeomorphism_refl D) hadm A A {z i₀} fun p hp' i => by
      rw [Finset.mem_singleton.1 hp']
      exact ⟨fun h => hp (Or.inl (mem_iUnion.2 ⟨i, h⟩)), fun h => hp (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩
    simpa using this
  have hconn : ∀ x y : D.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c := fun x y => by
    obtain ⟨φ, f, c, -, hf, -, hc, -⟩ := PointedDiagram.exists_class_of_isKnotDiagramOf hD x y
    exact ⟨φ, c, fun i => (hf (D.w i) (D.w_notMem i) c).2 (hc i).symm⟩
  have hgen : A.HoldsForGenericPath fun J => ∀ n : Fin 3, ![
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ), IsHatComplex D J {z i₀} C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ),
      AreHatEquivalent D J {z i₀} D J {z i₀},
      ∀ x : D.Generator, ∃ a : ZMod 2,
        minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
          (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
            (Finsupp.single x 1)) =
          Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0)] n :=
    A.holdsForGenericPath_forall fun n => by
      fin_cases n
      · exact hZ ▸ hcmp D z hk hD hadm A
      · exact areEquivalent_self_of_independence A hself
      · exact hsq D z i₀ hk hD A
  obtain ⟨J, -, -, hJ⟩ := A.exists_generic_near_complexStructure hgen Filter.univ_mem
  obtain ⟨C, μ, κ, hC, hdeg, e⟩ := hJ 0
  obtain ⟨M, A', hMA⟩ := exists_isGrading_of_tildeComplex i₀ hG hC hp hdeg e (hJ 2)
  have key := isLeastLevel_iff_isHatTau i₀ hG hC e (hJ 1) hvp hvp hconn hconn hMA
  -- the grid diagram has some value, and on one generator it is zero
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
    ⟨m - 1, by have := _root_.Grid.Diagram.two_le_of_column G 0; omega⟩
  obtain ⟨t, ht⟩ := G.exists_isHatTau hG.comp_eq
  obtain rfl := ofPath_eq_zero_of_subsingleton (a := range ∘ D.lower) (b := range ∘ D.upper)
    ⟨M, A', hMA, (key t).2 ht⟩
  exact ht

end FloerAnalysis.Grid
