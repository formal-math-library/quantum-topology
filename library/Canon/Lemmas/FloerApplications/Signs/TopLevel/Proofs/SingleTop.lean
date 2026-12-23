/-
Lemmas only: the top group of a fibred knot from the signed moves and the signed rectangles.
-/
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.Assembly
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.TopGroup
import Canon.Lemmas.Knot.SeifertInvariance

/-!
# The top group of a fibred knot

The signed route, put together.  If moves keep a line at the greatest level and the signed discs
of the torus diagram of a grid are its empty rectangles, signed so that squares anticommute, then
a knot has an infinite cyclic top group once its reverse has a doubly pointed diagram with one
generator of greatest level.  A grid of the knot is the transpose of one of the reverse, so the
torus diagram of that grid has the line, and the levels there are the Alexander gradings up to a
constant.

## Main results

* `FarFloer.Signs.nonempty_top_addEquiv_int_of_ungraded`: a line at a top level without degrees.
* `FarFloer.Signs.nonempty_top_addEquiv_int_of_hasSingleTop`: the assembly.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP Finsupp
open _root_.Grid (Diagram SignAssignment EmptyRectB avoidingBoundary)
open _root_.Grid.Diagram (avoidingBoundary_mem)
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FarFloer.Signs

/-- **One line at the top level, without degrees**, gives an infinite cyclic top group. -/
theorem nonempty_top_addEquiv_int_of_ungraded
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {l : ℕ} (H : Diagram l) (hH : H.Presents K) (S₁ : SignAssignment l) {a : ℤ}
    (habove : ∀ b, a < b → Subsingleton
      (supportedHomology (avoidingBoundary ℤ S₁.sign H.markCells)
        {x | H.alexander x = fun _ => (b : ℚ)} {x | H.alexander x = fun _ => (b : ℚ)}))
    (htop : Nonempty (supportedHomology (avoidingBoundary ℤ S₁.sign H.markCells)
      {x | H.alexander x = fun _ => (a : ℚ)} {x | H.alexander x = fun _ => (a : ℚ)} ≃+ ℤ))
    {m : ℕ} (G : Diagram m) (hG : G.Presents K) (S : SignAssignment m) (i : Fin m)
    (hne : ∃ d, Nontrivial (G.gridHomology ℤ S.sign {i} d
      fun _ => ((Knot.genus K : ℤ) : ℚ))) :
    Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ) := by
  have hQ := H.containsMarks_markCells
  have key : ∀ b : ℤ, Nonempty ((⨁ d, H.avoidingHomology ℤ S₁.sign H.markCells
      {x | H.alexander x = fun _ => (b : ℚ)} d) ≃+
      supportedHomology (avoidingBoundary ℤ S₁.sign H.markCells)
        {x | H.alexander x = fun _ => (b : ℚ)} {x | H.alexander x = fun _ => (b : ℚ)}) :=
    fun b => nonempty_directSum_supportedHomology_addEquiv (deg := H.maslov) fun x hx =>
      avoidingBoundary_mem hQ S₁.sign
        (fun r hr hr' => by
          rw [Set.mem_ofPred_eq] at hr' ⊢
          rw [(hQ.grading_tgt r hr).2, hr'])
        (single_mem_supported ℤ (1 : ℤ) ⟨hx, rfl⟩)
  refine nonempty_top_addEquiv_int_of_topLevel H hH S₁ (a := a) (fun b hb d => ?_)
    ⟨(key a).some.trans htop.some⟩ G hG S i hne
  have := habove b hb
  have := (key b).some.toEquiv.subsingleton
  exact (DirectSum.of_injective (β := fun d => H.avoidingHomology ℤ S₁.sign H.markCells
    {x | H.alexander x = fun _ => (b : ℚ)} d) d).subsingleton

/-- **The top group from one generator of greatest level.**  If moves keep a line at the greatest
level and the torus diagrams of grids count signed rectangles, a knot whose reverse has a doubly
pointed diagram with one generator of greatest level has infinite cyclic top group in every grid
diagram with a non-zero group at the genus. -/
theorem nonempty_top_addEquiv_int_of_hasSingleTop
    (hmove : IsKeptByRigidMoves fun P _ => HasTopLine P)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD : ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 ∧
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K.reverse ∧ D.IsAdmissible ∧
      HasSingleTop D (Set.finite_range z).toFinset)
    {n : ℕ} (G : Diagram n) (hG : G.Presents K)
    (hrect : ∀ hn : n ≠ 0, HasRectangleCounts G hn) (S : SignAssignment n) (i : Fin n)
    (hne : ∃ d, Nontrivial (G.gridHomology ℤ S.sign {i} d
      fun _ => ((Knot.genus K : ℤ) : ℚ))) :
    Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ) := by
  classical
  obtain ⟨D, z, hk, hK, hadm, htop⟩ := hD
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => (Fin.cast h i).elim0
  have hn := Nat.succ_ne_zero m
  obtain ⟨S₁⟩ := _root_.Grid.nonempty_signAssignment (m + 1)
  have htt : G.transpose.transpose = G := by
    cases G
    simp [_root_.Grid.Diagram.transpose]
  have hGt := GridConcordance.presents_transpose hG
  have hF := hasTopLine_torusDiagram hmove K.reverse D z hk hK hadm htop hGt
  have hj := classesJoin_of_isKnotDiagramOf K.reverse (Grid.isKnotDiagramOf_torusDiagram hn hGt)
  erw [Grid.finite_range_squareCentre_toFinset] at hj
  rw [htt] at hF hj
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le
  obtain ⟨A, hA⟩ := exists_lineGroup_addEquiv_markCells G hn hj (hrect hn) S₁
  obtain ⟨J, ⟨o, L, a, hL, habove, htopa⟩, hJ⟩ := hA (hF A)
  obtain ⟨c, hc⟩ := hJ o L hL
  refine nonempty_top_addEquiv_int_of_ungraded G hG S₁ (a := a - c) (fun b hb => ?_) ?_ G hG S i hne
  · have := habove (b + c) (by omega)
    exact (hc b).some.symm.toEquiv.subsingleton
  · have h := hc (a - c)
    rw [sub_add_cancel] at h
    exact ⟨h.some.symm.trans htopa.some⟩

end FarFloer.Signs

end
