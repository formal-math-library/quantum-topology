/-
Dowlin's results from the bound on one designed grid per knot.
-/
import Canon.Diagram.Presents
import Canon.Knot.SphereMirror
import Canon.Lemmas.Dowlin.DeltaGrading
import Canon.Lemmas.Dowlin.Parity

/-!
# Assembly of Dowlin's results

Two inputs give the spectral sequence and the rank inequality for every diagram, marked arc, grid
diagram, sign assignment and column.  The first is the invariance of the `δ`-graded dimensions
of rational reduced Khovanov homology among the diagrams of one knot and their arcs.  The second
is, for each knot, one diagram and one grid diagram of the mirror image whose tilde homology is,
in every `δ`-grading up to one shift, at most `2 ^ (n - 1)` times the reduced Khovanov homology.

## Main results

* `KnotFloer.finrank_deltaGraded_le_of_bound`: the bound for all diagrams of one knot.
* `KnotFloer.spectralSequence_of_bound`: the spectral sequence.
* `KnotFloer.rankInequality_of_bound`: the rank inequality.
-/

open scoped Manifold DirectSum

namespace KnotFloer

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  (hkhr : ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
    D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' K → ∀ (p : D.Edge) (p' : D'.Edge) (δ : ℤ),
      Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
          KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2) =
        Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
          KhovanovB.reducedHomology ℚ D' o' p' hq.1.1 hq.1.2))
  (hcore : ∃ (D : Diagram.PD) (o : D.Orientation) (p : D.Edge) (n : ℕ) (G : Grid.Diagram n)
    (S : Grid.SignAssignment n) (s : ℤ), D.IsDiagramOfSphere o K ∧ G.Presents K.sphereMirror ∧
      ∀ δ : ℤ, Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
          G.gridHomology ℚ S.sign Finset.univ MA.1.1 fun _ => (MA.1.2 : ℚ)) ≤
        2 ^ (n - 1) * Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
          KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2))

include hkhr hcore in
/-- The bound for one diagram and one grid gives the inequality of `δ`-graded dimensions for all
diagrams and all grids of the mirror image. -/
theorem finrank_deltaGraded_le_of_bound {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (p : D.Edge) {n : ℕ} {G : Grid.Diagram n}
    (hG : G.Presents K.sphereMirror) (S : Grid.SignAssignment n) (c : Fin n) :
    ∃ s : ℤ, ∀ δ : ℤ,
      Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
          G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) ≤
        Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
          KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2) := by
  obtain ⟨D₀, o₀, p₀, n₀, G₀, S₀, s, hD₀, hG₀, hb⟩ := hcore
  refine ⟨s, fun δ => ?_⟩
  rw [hkhr D D₀ o o₀ hD hD₀ p p₀ δ]
  exact finrank_deltaGraded_le_of_tilde_bound hG₀ hG S₀ S c s
    (fun δ => Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
      KhovanovB.reducedHomology ℚ D₀ o₀ p₀ hq.1.1 hq.1.2)) hb δ

include hkhr hcore in
/-- **Dowlin's spectral sequence from the bound.** -/
theorem spectralSequence_of_bound :
    (∃ (D : Diagram.PD) (o : D.Orientation) (_ : D.Edge), D.IsDiagramOfSphere o K) ∧
      (∃ (n : ℕ) (G : Grid.Diagram n),
        G.Presents K.sphereMirror ∧ Nonempty (Grid.SignAssignment n)) ∧
      ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ (p : D.Edge)
        (n : ℕ) (G : Grid.Diagram n), G.Presents K.sphereMirror →
        ∀ (S : Grid.SignAssignment n) (c : Fin n),
          ∃ (k : ℤ → ℤ)
            (E : CategoryTheory.SpectralSequence (ModuleCat.{0} ℚ)
              (fun r => ComplexShape.up' (k r)) 2),
            (∀ (r : ℤ) (hr : 2 ≤ r), Module.Finite ℚ (⨁ δ : ℤ, (E.page r hr).X δ)) ∧
            (∀ δ : ℤ, Nonempty ((E.page 2).X δ ≃ₗ[ℚ]
              ⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
                KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2)) ∧
            ∃ s N : ℤ, E.CollapsesAt N ∧ ∀ (r : ℤ) (hr : 2 ≤ r), N ≤ r →
              ∀ δ : ℤ, Nonempty ((E.page r hr).X δ ≃ₗ[ℚ]
                ⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
                  G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) := by
  refine ⟨exists_diagram_with_arc K, exists_grid_with_signs K.sphereMirror,
    fun D o hD p n G hG S c => ?_⟩
  obtain ⟨s, hle⟩ := finrank_deltaGraded_le_of_bound K hkhr hcore hD p hG S c
  exact exists_spectralSequence_of_finrank_le hG s hle (even_finrank_add_finrank hD p hG S c)

include hkhr hcore in
/-- **The rank inequality from the bound.** -/
theorem rankInequality_of_bound :
    (∃ (D : Diagram.PD) (o : D.Orientation) (_ : D.Edge), D.IsDiagramOfSphere o K) ∧
      (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K ∧ Nonempty (Grid.SignAssignment n)) ∧
      ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ (p : D.Edge)
        (n : ℕ) (G : Grid.Diagram n), G.Presents K →
        ∀ (S : Grid.SignAssignment n) (c : Fin n),
          Module.Finite ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) ∧
          Module.Finite ℚ
            (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ∧
          Module.finrank ℚ
              (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ≤
            Module.finrank ℚ
              (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) :=
  ⟨exists_diagram_with_arc K, exists_grid_with_signs K,
    fun _ o hD p _ _ hG S c => ⟨finite_directSum_reducedHomology o p,
      GridConcordance.finite_directSum_gridHomology hG S c,
      finrank_hatHomology_le_of_finrank_mirror_le hD p hG S c
        fun _ _ hD' p' _ _ hG' S' c' =>
          finrank_deltaGraded_le_of_bound K hkhr hcore hD' p' hG' S' c'⟩⟩

end KnotFloer
