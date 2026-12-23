/-
Homologous fields correspond to the same Euler structure.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer
import Canon.Other.Proofs.Manifold.Torsion.StiefelField

/-!
# Homologous fields

* `Canon.SmoothTriangulation.Corresponds.of_isHomologous`: homologous fields correspond to the
  same Euler structure.
-/

open Set Topology
open scoped Manifold ContDiff

/-- The correspondence of a combinatorial Euler structure depends on the field only through its
homology class. -/
theorem Canon.SmoothTriangulation.Corresponds.of_isHomologous {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [Nonempty N] [T2Space N] [ConnectedSpace N]
    [CWComplex (univ : Set N)] [RelCWComplex.Finite (univ : Set N)]
    {K : Canon.SmoothTriangulation n N} {E : Canon.EulerStructure N}
    {v w : Canon.NonsingularVectorField n N} (h : K.Corresponds E v) (hvw : v.IsHomologous w) :
    K.Corresponds E w := by
  obtain ⟨hK, f, x₀, s, hf, hx₀, hs, hγ, hh⟩ := h
  exact ⟨hK, f, x₀, s, hf, hx₀, hs, hγ, hh.trans
    ((hvw.areHomotopicOn x₀).mono (compl_subset_compl.2 (singleton_subset_iff.2 hx₀)))⟩
