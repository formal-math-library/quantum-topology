/-
Dowlin's results from the cube models of the designed grids.
-/
import Canon.Lemmas.Dowlin.Assembly
import Canon.Lemmas.Dowlin.DesignedModel
import Canon.Lemmas.Dowlin.DesignedPresents
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Khovanov.ReducedKnotInvariance

/-!
# Dowlin's results from the designed cubes

Every knot has a braid word whose designed grid presents the mirror image while the closure
diagram of the changed word is a diagram of the knot.  So once designed grids presenting knots
carry cube data, Dowlin's spectral sequence and the rank inequality follow for every diagram and
every grid, by the invariance of reduced Khovanov homology and of hat grid homology.

## Main results

* `KnotFloer.spectralSequence_of_designedCube`, `KnotFloer.rankInequality_of_designedCube`.
-/

open scoped Manifold DirectSum
open Grid Grid.BraidGrid

namespace KnotFloer

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  (H : ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (hm : 0 < m) (S : SignAssignment (size w)),
    (diagram w (crossings w)).Presents K.sphereMirror →
      ∃ g shift base gen, IsDesignedCube w hm S g shift base gen ∧
        ∃ C : ℤ, ∀ x, g (sgn w) x = (diagram w (crossings w)).maslov x -
          (diagram w (crossings w)).totalAlexander x + C)

include H in
/-- One diagram and one grid of the mirror image satisfy the bound on tilde homology. -/
theorem exists_core_of_designedCube :
    ∃ (D : _root_.Diagram.PD) (o : D.Orientation) (p : D.Edge) (n : ℕ) (G : Grid.Diagram n)
      (S : Grid.SignAssignment n) (s : ℤ), D.IsDiagramOfSphere o K ∧ G.Presents K.sphereMirror ∧
      ∀ δ : ℤ, Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
          G.gridHomology ℚ S.sign Finset.univ MA.1.1 fun _ => (MA.1.2 : ℚ)) ≤
        2 ^ (n - 1) * Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
          KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2) := by
  obtain ⟨m, w, hD, hG⟩ := exists_designed_mirror K
  obtain ⟨k, hk⟩ := hG.exists_add_two
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rcases w with _ | ⟨a, w⟩
      · simp [size] at hk
      · exact a.1.elim0
    · exact h
  obtain ⟨S⟩ := nonempty_signAssignment (size w)
  obtain ⟨g, shift, base, gen, hcube, hC⟩ := H m w hm S hG
  obtain ⟨s, hs⟩ := hcube.exists_tilde_bound hG hC (Braid.closureOrientation (flipWord w))
    ⟨0, by omega⟩
  exact ⟨_, _, _, _, _, S, s, hD, hG, hs⟩

include H in
/-- **The spectral sequence from the designed cubes.** -/
theorem spectralSequence_of_designedCube :
    (∃ (D : _root_.Diagram.PD) (o : D.Orientation) (_ : D.Edge), D.IsDiagramOfSphere o K) ∧
      (∃ (n : ℕ) (G : Grid.Diagram n),
        G.Presents K.sphereMirror ∧ Nonempty (Grid.SignAssignment n)) ∧
      ∀ (D : _root_.Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ (p : D.Edge)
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
                  G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) :=
  spectralSequence_of_bound K
    (fun _ _ _ _ hD hD' p p' δ =>
      KhovanovB.finrank_reducedDiagonal_eq_of_isDiagramOfSphere ℚ hD hD' p p' δ)
    (exists_core_of_designedCube K H)

include H in
/-- **The rank inequality from the designed cubes.** -/
theorem rankInequality_of_designedCube :
    (∃ (D : _root_.Diagram.PD) (o : D.Orientation) (_ : D.Edge), D.IsDiagramOfSphere o K) ∧
      (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K ∧ Nonempty (Grid.SignAssignment n)) ∧
      ∀ (D : _root_.Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ (p : D.Edge)
        (n : ℕ) (G : Grid.Diagram n), G.Presents K →
        ∀ (S : Grid.SignAssignment n) (c : Fin n),
          Module.Finite ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) ∧
          Module.Finite ℚ
            (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ∧
          Module.finrank ℚ
              (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ≤
            Module.finrank ℚ
              (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) :=
  rankInequality_of_bound K
    (fun _ _ _ _ hD hD' p p' δ =>
      KhovanovB.finrank_reducedDiagonal_eq_of_isDiagramOfSphere ℚ hD hD' p p' δ)
    (exists_core_of_designedCube K H)

end KnotFloer
