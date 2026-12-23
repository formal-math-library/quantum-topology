/-
The grid τ-invariant is a value of the τ-invariant.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Grid.GradingExists
import Canon.Lemmas.FloerAnalysis.Grid.GradingUnique
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# The grid τ-invariant is a value of τ

On an admissible doubly pointed diagram of a knot with analytic data, a generic path carries a
copy of the hat complex that is compared with the tilde complex of the grid diagram.  This gives
the gradings of the link complex in their normalised form, and their least level is the grid
τ-invariant.  So the grid τ-invariant is a value of `τ(K)`.

The theorems that this rests on are hypotheses: the comparison with the grid diagram,
independence of the data, the classes joining the generators, and that the square of the minus
differential is a multiple of `U`.

## Main results

* `FloerAnalysis.Grid.isTau_of_isHatTau`: the grid τ-invariant is a value of `τ(K)`.
-/

open Set HeegaardFloer KnotFloer
open GridConcordance (tildeComplex wPower shiftComplex)
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : Diagram (m + 1)}

/-- Independence of the paths makes a hat complex equivalent to itself. -/
theorem areEquivalent_self_of_independence {D : PointedDiagram} (A : AnalyticData D)
    {z : Finset D.Surface} (h : AreHatEquivalentForGenericPaths A z A z) :
    A.HoldsForGenericPath fun J => AreHatEquivalent D J z D J z := by
  obtain ⟨P, P', hP, hP', he⟩ := h
  obtain ⟨J', -, -, hJ'⟩ := A.exists_generic_near_complexStructure hP' Filter.univ_mem
  obtain ⟨U, hU, hUd, hUP⟩ := hP
  exact ⟨U, hU, hUd, fun J hJ =>
    (he _ J' (hUP J hJ) hJ').trans (he _ J' (hUP J hJ) hJ').symm⟩

/-- **The grid τ-invariant is a value of `τ(K)`**, given an admissible doubly pointed diagram of
the knot with analytic data. -/
theorem isTau_of_isHatTau (hG : G.Presents K') (D : PointedDiagram) (hk : D.k = 1)
    (z : Fin D.k → D.Surface)
    (hdiag : ∀ i, IsKnotFilteredComplex.IsDiagramOf (range ∘ D.lower) (range ∘ D.upper)
      (D.w i) (z i) K)
    (A : AnalyticData D) (hvp : D.VanishesOnPeriodic (Set.finite_range z).toFinset)
    (hcmp : A.HoldsForGenericPath fun J =>
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
        IsHatComplex D J (Set.finite_range z).toFinset C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    (hindep : AreHatEquivalentForGenericPaths A (Set.finite_range z).toFinset A
      (Set.finite_range z).toFinset)
    (hconn : ∀ x y : D.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c)
    (hsq : ∀ i, A.HoldsForGenericPath fun J => ∀ x : D.Generator, ∃ a : ZMod 2,
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i) J
        (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i) J
          (Finsupp.single x 1)) =
        Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0))
    {t : ℤ} (ht : G.IsHatTau t) : IsTau K t := by
  classical
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  let i₀ : Fin D.k := ⟨0, by omega⟩
  have hZ : (Set.finite_range z).toFinset = {z i₀} := finite_range_toFinset_eq i₀ z
  rw [hZ] at hcmp hindep hvp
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
      · exact hcmp
      · exact areEquivalent_self_of_independence A hindep
      · exact hsq i₀
  obtain ⟨U, hU, hUd, hUP⟩ := hgen
  refine ⟨D.Surface, inferInstance, inferInstance, inferInstance, inferInstance, D.d,
    range ∘ D.lower, range ∘ D.upper, D.w i₀, z i₀, A.marked, A.nearDiagonal, A.metric,
    hdiag i₀, A.meetsEveryRegion, A.disjoint_closure, A.exists_isNearlySymmetric,
    U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨C, μ, κ, hC, hdeg, e⟩ := hUP J hJ 0
  have hp := hvp.mem_offCurves (Finset.mem_singleton_self (z i₀))
  obtain ⟨M, A', hMA⟩ := exists_isGrading_of_tildeComplex i₀ hG hC hp hdeg e (hUP J hJ 2)
  exact ⟨M, A', hMA,
    (isLeastLevel_iff_isHatTau i₀ hG hC e (hUP J hJ 1) hvp hvp hconn hconn hMA t).2 ht⟩

end FloerAnalysis.Grid
