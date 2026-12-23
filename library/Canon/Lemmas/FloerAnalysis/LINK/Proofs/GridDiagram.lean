/-
The numbered torus diagram of a grid presentation and its minus complex.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.Grid.CliffordDiagram
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FloerAnalysis.Grid.GridCurtains
import Canon.Lemmas.FloerAnalysis.Grid.GridLinkRolled
import Canon.Lemmas.FloerAnalysis.Grid.MinusRectangle
import Canon.Lemmas.FloerAnalysis.Grid.TorusAdmissible
import Canon.Lemmas.FloerAnalysis.LINK.GridDiagramComplex

/-!
# The grid complex is the minus complex of the torus diagram

For a presentation `G` of a link both points of a pair of the torus diagram of the transpose of
`G` lie on one component of the rolled link.  For data marked at the centres of all squares and a
generic path the grid complex of `G` is the minus complex of that diagram (Manolescu, Ozsváth and
Sarkar, Theorem 3.3).

## Main results

* `FloerAnalysis.Link.gridPointed_mem_range`: the components of the points.
* `FloerAnalysis.Link.exists_data_filteredQuasiIsomorphicAlong_gridPointed`: the complexes.
-/

noncomputable section

namespace FloerAnalysis.Link

open Set Metric HeegaardFloer
open FloerAnalysis.Grid (rollMap squareCentre cliffordInclusion)
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

variable {n l : ℕ} {G : Diagram n} {start : Fin l → Fin n}

open FloerAnalysis.Grid _root_.Grid _root_.Grid.Diagram in
/-- The rolled link passes through both decorations of a column on that column's component. -/
theorem rollMap_mem_range_of_comp_eq {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hL : G.IsGridLink L start) (hroll : ∀ k t, L' k t = rollMap n (L k t)) {j : Fin n}
    {k : Fin l} (hk : G.comp j = G.comp (start k)) :
    rollMap n (squareMid j (G.O j)) ∈ range (L' k) ∧
      rollMap n (squareMid j (G.X j)) ∈ range (L' k) := by
  obtain ⟨q, rfl⟩ := (G.comp_eq_comp_iff).1 hk.symm
  have h := hL.2 k
  have hc := (L.contDiff k).continuous
  refine ⟨⟨(2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k)), ?_⟩,
    ⟨2 * q * (Real.pi / Function.minimalPeriod G.next (start k)), ?_⟩⟩
  all_goals rw [hroll]; refine congrArg _ ?_; ext i; fin_cases i
  · simpa [squareMid] using (h.apply_odd q).1
  · simpa [squareMid] using (h.apply_odd q).2
  · simpa [squareMid] using h.apply_two_odd hc q
  · simpa [squareMid] using (h.apply_even q).1
  · simpa [squareMid] using (h.apply_even q).2
  · simpa [squareMid] using h.apply_two_even hc q

/-- Both points of the pair `k` of the torus diagram of the transpose are, rolled to the sphere, on
the component of the column of the `O` in the row `k`. -/
theorem gridPointed_mem_range {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} (hn : n ≠ 0)
    (hL : G.IsGridLink L start) (hroll : ∀ k t, L' k t = rollMap n (L k t))
    (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i) (k : Fin n) :
    cliffordInclusion ((gridPointed G.transpose hn).w k) ∈
        range (L' (e (G.comp (G.O.symm k)))) ∧
      cliffordInclusion ((gridPointed G.transpose hn).z k) ∈
        range (L' (e (G.comp (G.O.symm k)))) := by
  have hcol : ∀ j, G.comp j = G.comp (start (e (G.comp j))) := fun j =>
    e.injective (he _).symm
  constructor
  · have := (rollMap_mem_range_of_comp_eq hL hroll (hcol (G.O.symm k))).1
    rw [Equiv.apply_symm_apply, Grid.rollMap_squareMid] at this
    exact this
  · have hk : G.comp (G.O.symm k) = G.comp (G.X.symm k) := (G.comp_X_symm k).symm
    have := (rollMap_mem_range_of_comp_eq hL hroll (hcol (G.X.symm k))).2
    rw [Equiv.apply_symm_apply, Grid.rollMap_squareMid, ← hk] at this
    exact this

/-- **The grid complex is the minus complex of a diagram of the link**, for some data and a
generic path. -/
theorem exists_data_filteredQuasiIsomorphicAlong_gridPointed (hn : n ≠ 0) (G : Diagram n)
    (start : Fin l → Fin n) (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i) :
    (gridPointed G.transpose hn).D.IsAdmissible ∧
    ∃ A : AnalyticData (gridPointed G.transpose hn).D, A.HoldsForGenericPath fun J =>
      ∃ (M : (gridPointed G.transpose hn).D.Generator → ℤ)
        (A' : (gridPointed G.transpose hn).D.Generator → Fin l → ℚ),
        (gridPointed G.transpose hn).IsRelativeGrading (fun k => e (G.comp (G.O.symm k))) M A' ∧
        _root_.Grid.FilteredQuasiIsomorphicAlong (fun i : Fin l => Pi.single i (1 : ℚ)) start
          (G.O ∘ start) (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
          (fun s : Fin l → ℚ => G.alexanderFiltration (ZMod 2) fun c => s (e c))
          (G.gridDifferential (ZMod 2) fun _ => 1) (maslovPiece M)
          (alexanderLevel (fun k => e (G.comp (G.O.symm k))) A')
          ((gridPointed G.transpose hn).differential J) := by
  refine ⟨Grid.isAdmissible_torusDiagram G.transpose hn, ?_⟩
  obtain ⟨A, hA⟩ := Grid.exists_analyticData G.transpose hn
  have hmark : ∀ i j : Fin n, squareCentre n i j ∈ (A.marked : Set AngleTorus) := fun i j => by
    rw [hA]
    exact ⟨(i, j), rfl⟩
  have hindex := fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ
  obtain ⟨U, hU, hUd, hUP⟩ := Grid.holdsForGenericPath_minusDifferential_eq G.transpose hn hindex
    counts_in_nice_diagrams_polygonDomain A hmark
  refine ⟨A, U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨eT, heT, hqi⟩ :=
    exists_filteredQuasiIsomorphicAlong_gridPointed G start e (hUP J hJ)
  have hcomp : (fun k => eT (G.transpose.comp k)) = fun k => e (G.comp (G.O.symm k)) :=
    funext fun k => by rw [← heT, Equiv.apply_symm_apply]
  simp only [he] at hqi
  rw [hcomp] at hqi
  refine ⟨gridMaslov G.transpose, gridAlexander G.transpose eT, ?_, hqi⟩
  have hrel := isRelativeGrading_gridPointed G.transpose hn (fun x y φ =>
    (hindex (Grid.torusDiagram G.transpose hn) (Grid.gridGenerators n x)
      (Grid.gridGenerators n y) φ).2.2) eT
  rwa [hcomp] at hrel

end FloerAnalysis.Link
