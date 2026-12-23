/-
Reduction of Dowlin's spectral sequence and of the rank inequality to an inequality of dimensions.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PointedExists
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.GridConcordance.Mirror.SignedHatMirror
import Canon.Lemmas.Homology.SyntheticSpectralSequence
import Canon.Lemmas.Khovanov.ReducedRank
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Reduction of Dowlin's theorem to an inequality of `δ`-graded dimensions

Let `K` be a knot.  Suppose that for every diagram of `K` with a marked arc and every grid diagram
of the mirror image there is a shift `s` such that the hat grid homology over `ℚ` of `δ`-grading
`δ + s` is at most as large as the reduced Khovanov homology of `δ`-grading `δ`, and that the
two total dimensions have the same parity.  Then there is a spectral sequence from the one to
the other, and the total reduced Khovanov homology is at least as large as the total hat grid
homology of the knot itself, whose mirror image has hat homology of the same size.

## Main results

* `KnotFloer.exists_diagram_with_arc`, `KnotFloer.exists_grid_with_signs`: the diagrams exist.
* `KnotFloer.exists_spectralSequence_of_finrank_le`: the spectral sequence.
* `KnotFloer.finrank_hatHomology_le_of_finrank_mirror_le`: the rank inequality.
-/

open scoped Manifold DirectSum

namespace KnotFloer

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- A knot in the 3-sphere has a diagram with a marked arc. -/
theorem exists_diagram_with_arc :
    ∃ (D : Diagram.PD) (o : D.Orientation) (_ : D.Edge), D.IsDiagramOfSphere o K := by
  obtain ⟨D, o, h⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  obtain ⟨p, -⟩ := h.exists_isPointedDiagramOfSphere 0
  exact ⟨D, o, p, h⟩

/-- A knot in the 3-sphere has a grid diagram with a sign assignment. -/
theorem exists_grid_with_signs :
    ∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K ∧ Nonempty (Grid.SignAssignment n) := by
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  exact ⟨n, G, hG, Grid.nonempty_signAssignment n⟩

/-- The total reduced Khovanov homology over a field is finite-dimensional. -/
theorem finite_directSum_reducedHomology {D : Diagram.PD} (o : D.Orientation) (p : D.Edge) :
    Module.Finite ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) := by
  obtain ⟨e⟩ := KhovanovB.nonempty_directSum_reducedHomology_equiv_total p ℚ o
  exact Module.Finite.equiv e.symm

/-- A direct sum is the direct sum over `δ` of the sums over the indices of grading `δ`. -/
theorem nonempty_directSum_fibre_equiv {ι : Type} [DecidableEq ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] (P : ℤ → ι → Prop) (f : ι → ℤ)
    (hP : ∀ δ i, P δ i ↔ f i = δ) :
    Nonempty ((⨁ i, M i) ≃ₗ[ℚ] ⨁ δ : ℤ, ⨁ i : {i // P δ i}, M i.1) := by
  classical
  let e : ι ≃ Σ δ : ℤ, {i // P δ i} :=
    { toFun := fun i => ⟨f i, i, (hP _ i).2 rfl⟩
      invFun := fun x => x.2.1
      left_inv := fun i => rfl
      right_inv := fun x => by
        obtain ⟨δ, i, hi⟩ := x
        obtain rfl := (hP δ i).1 hi
        rfl }
  exact ⟨(DirectSum.lequivCongrLeft ℚ e).trans
    (DirectSum.sigmaLcurryEquiv (R := ℚ) (δ := fun δ (i : {i // P δ i}) => M i.1))⟩

section Comparison

variable {K} {D : Diagram.PD} {o : D.Orientation} {p : D.Edge} {n : ℕ} {G : Grid.Diagram n}
  {S : Grid.SignAssignment n} {c : Fin n}

/-- **The spectral sequence from the inequality of dimensions.** -/
theorem exists_spectralSequence_of_finrank_le (hG : G.Presents K) (s : ℤ)
    (hle : ∀ δ : ℤ,
      Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
          G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) ≤
        Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
          KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2))
    (hpar : Even (Module.finrank ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) +
      Module.finrank ℚ (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)))) :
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
  obtain ⟨eK⟩ := nonempty_directSum_fibre_equiv
    (fun hq : ℤ × ℤ => KhovanovB.reducedHomology ℚ D o p hq.1 hq.2)
    (fun δ hq => hq.2 - 2 * hq.1 = δ) (fun hq => hq.2 - 2 * hq.1) fun _ _ => Iff.rfl
  obtain ⟨eH⟩ := nonempty_directSum_fibre_equiv
    (fun MA : ℤ × ℤ => G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ))
    (fun δ MA => 2 * MA.1 - 2 * MA.2 = δ + s) (fun MA => 2 * MA.1 - 2 * MA.2 - s)
    fun δ MA => sub_eq_iff_eq_add.symm
  have := finite_directSum_reducedHomology o p
  have := GridConcordance.finite_directSum_gridHomology hG S c
  have := Module.Finite.equiv eK
  have := Module.Finite.equiv eH
  rw [eK.finrank_eq, eH.finrank_eq] at hpar
  obtain ⟨k, E, hfin, h2, N, hN, hE⟩ := SyntheticSpectralSequence.exists_spectralSequence
    (K := ℚ)
    (fun δ => ⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
      KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2)
    (fun δ => ⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
      G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) hle hpar
  exact ⟨k, E, hfin, h2, s, N, hN, hE⟩

/-- The total hat grid homology is at most the total reduced Khovanov homology when this holds
in every `δ`-grading up to a shift. -/
theorem finrank_directSum_le_of_finrank_le (hG : G.Presents K) (s : ℤ)
    (hle : ∀ δ : ℤ,
      Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
          G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) ≤
        Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
          KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2)) :
    Module.finrank ℚ (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ≤
      Module.finrank ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) := by
  obtain ⟨eK⟩ := nonempty_directSum_fibre_equiv
    (fun hq : ℤ × ℤ => KhovanovB.reducedHomology ℚ D o p hq.1 hq.2)
    (fun δ hq => hq.2 - 2 * hq.1 = δ) (fun hq => hq.2 - 2 * hq.1) fun _ _ => Iff.rfl
  obtain ⟨eH⟩ := nonempty_directSum_fibre_equiv
    (fun MA : ℤ × ℤ => G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ))
    (fun δ MA => 2 * MA.1 - 2 * MA.2 = δ + s) (fun MA => 2 * MA.1 - 2 * MA.2 - s)
    fun δ MA => sub_eq_iff_eq_add.symm
  have := finite_directSum_reducedHomology o p
  have := GridConcordance.finite_directSum_gridHomology hG S c
  have := Module.Finite.equiv eK
  have := Module.Finite.equiv eH
  have := SyntheticSpectralSequence.finite_summand ℚ (fun δ : ℤ =>
    ⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
      KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2)
  have := SyntheticSpectralSequence.finite_summand ℚ (fun δ : ℤ =>
    ⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
      G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ))
  obtain ⟨t, ht⟩ := SyntheticSpectralSequence.exists_finset_subsingleton ℚ (fun δ : ℤ =>
    ⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
      KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2)
  rw [eK.finrank_eq, eH.finrank_eq,
    Module.finrank_directSum_of_subsingleton (R := ℚ) _ t ht,
    Module.finrank_directSum_of_subsingleton (R := ℚ) _ t fun δ hδ => by
      refine (Module.finrank_zero_iff (R := ℚ)).1 (Nat.le_zero.1 ?_)
      have := ht δ hδ
      exact (hle δ).trans Module.finrank_zero_of_subsingleton.le]
  exact Finset.sum_le_sum fun δ _ => hle δ

end Comparison

variable {K}

/-- **The rank inequality from the inequality of `δ`-graded dimensions.** -/
theorem finrank_hatHomology_le_of_finrank_mirror_le {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (p : D.Edge) {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K)
    (S : Grid.SignAssignment n) (c : Fin n)
    (hcore : ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ (p : D.Edge)
      (n : ℕ) (G : Grid.Diagram n), G.Presents K.sphereMirror →
      ∀ (S : Grid.SignAssignment n) (c : Fin n), ∃ s : ℤ, ∀ δ : ℤ,
        Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s},
            G.gridHomology ℚ S.sign {c} MA.1.1 fun _ => (MA.1.2 : ℚ)) ≤
          Module.finrank ℚ (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
            KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2)) :
    Module.finrank ℚ (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ≤
      Module.finrank ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  have hG' := GridConcordance.presents_reflectCols hG
  let S' := GridConcordance.reflectSignAssignment S
  obtain ⟨s, hle⟩ := hcore D o hD p _ _ hG' S' c
  obtain ⟨e⟩ := GridConcordance.nonempty_directSum_gridHomology_equiv_sphereMirror hG hG' S S' c c
  rw [e.finrank_eq]
  exact finrank_directSum_le_of_finrank_le hG' s hle

end KnotFloer
