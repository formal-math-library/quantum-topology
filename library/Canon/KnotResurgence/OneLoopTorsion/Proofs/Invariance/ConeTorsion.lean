import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Homotopy
import Canon.Lemmas.SpineCalculus.Torsion.Composition
import Canon.Lemmas.SpineCalculus.Torsion.QuasiIso

/-!
# The torsion of a comparison

For a local system of vector spaces `F ^ r` and two triangulations, the torsion of the cone of the
comparison does not depend on the number of subdivisions, is not zero, and composes up to signs
that do not depend on the local system, so that such signs cancel between two local systems.

## Main definitions

* `SpineCalculus.Singular.LocalSystem.coneTorsion`

## Main results

* `SpineCalculus.Singular.LocalSystem.coneTorsion_eq`, `coneTorsion_ne_zero`
* `SpineCalculus.Singular.exists_coneTorsion_trans`
-/

noncomputable section

namespace SpineCalculus.Singular

open SpineCalculus.Torsion (matTorsion coneMat)

variable {X : Type*} [TopologicalSpace X] {F : Type} [Field F] {r : ℕ}

/-- There are no pairs of a simplex and an index in dimensions above the number of vertices. -/
theorem isEmpty_simplex_prod (T : TriangulationB X) (r : ℕ) {i : ℕ} (h : T.numVertices ≤ i) :
    IsEmpty (T.Simplex i × Fin r) :=
  ⟨fun q => absurd (LocalSystem.lt_numVertices q.1) (not_lt.2 h)⟩

namespace LocalSystem

variable (ℒ : LocalSystem F (Fin r → F) X) (T T' : TriangulationB X)

/-- The torsion of the cone of the comparison of two triangulations. -/
def coneTorsion : F :=
  matTorsion (coneMat (ℒ.boundaryMatrix T') (ℒ.boundaryMatrix T)
    (ℒ.comparisonMatrix T T' (ℒ.eventually_isFineFor T T').exists.choose))

/-- The number of subdivisions does not matter. -/
theorem coneTorsion_eq {N : ℕ} (h : ℒ.IsFineFor T T' N) :
    matTorsion (coneMat (ℒ.boundaryMatrix T') (ℒ.boundaryMatrix T)
      (ℒ.comparisonMatrix T T' N)) = ℒ.coneTorsion T T' := by
  obtain ⟨k, hk0, hk⟩ := (isHomotopic_comparison
    (ℒ.eventually_isFineFor T T').exists.choose_spec h).exists_matrix
  exact Torsion.matTorsion_coneMat_eq_of_homotopy k hk0 hk
    (m := T.numVertices + T'.numVertices)
    (fun i hi => isEmpty_simplex_prod T' r (by omega))
    (fun i hi => isEmpty_simplex_prod T r (by omega))

/-- The torsion of a comparison is not zero. -/
theorem coneTorsion_ne_zero : ℒ.coneTorsion T T' ≠ 0 := by
  obtain ⟨N, hN⟩ := (ℒ.eventually_isFineFor T T').exists
  rw [← ℒ.coneTorsion_eq T T' hN]
  obtain ⟨hs0, hs⟩ := ℒ.comparisonMatrix_surjective hN
  obtain ⟨hi0, hi⟩ := ℒ.comparisonMatrix_injective hN
  exact Torsion.matTorsion_coneMat_ne_zero (ℒ.boundaryMatrix_mul_boundaryMatrix T')
    (ℒ.boundaryMatrix_mul_boundaryMatrix T) (ℒ.boundaryMatrix_mul_comparisonMatrix hN) hs0 hi0 hs
    hi (m := T.numVertices + T'.numVertices) (fun i hi => isEmpty_simplex_prod T' r (by omega))
    (fun i hi => isEmpty_simplex_prod T r (by omega))

/-- The torsion of a chain map homotopic to a comparison is that of the comparison. -/
theorem coneTorsion_eq_of_isHomotopic {N : ℕ} (h : ℒ.IsFineFor T T' N)
    {g : ∀ k, (T.Simplex k →₀ (Fin r → F)) →ₗ[F] (T'.Simplex k →₀ (Fin r → F))}
    (H : ℒ.IsHomotopic T T' (fun k => ℒ.comparison T T' N k) g) :
    matTorsion (coneMat (ℒ.boundaryMatrix T') (ℒ.boundaryMatrix T) fun k => chainMatrix (g k)) =
      ℒ.coneTorsion T T' := by
  obtain ⟨k, hk0, hk⟩ := H.exists_matrix
  rw [← ℒ.coneTorsion_eq T T' h]
  exact Torsion.matTorsion_coneMat_eq_of_homotopy k hk0 hk
    (m := T.numVertices + T'.numVertices)
    (fun i hi => isEmpty_simplex_prod T' r (by omega))
    (fun i hi => isEmpty_simplex_prod T r (by omega))

end LocalSystem

variable (F r)

/-- **Composition.** The torsions of comparisons multiply, up to a sign that does not depend on
the local system. -/
theorem exists_coneTorsion_trans (T T' T'' : TriangulationB X) :
    ∃ s : ℤˣ, ∀ ℒ : LocalSystem F (Fin r → F) X, ℒ.coneTorsion T T'' =
      ((s : ℤ) : F) * (ℒ.coneTorsion T' T'' * ℒ.coneTorsion T T') := by
  obtain ⟨s, hs⟩ := Torsion.exists_matTorsion_coneMat_mul (F := F)
    (α := fun n => T.Simplex n × Fin r) (β := fun n => T'.Simplex n × Fin r)
    (δ := fun n => T''.Simplex n × Fin r)
    (m := T.numVertices + T'.numVertices + T''.numVertices)
    (fun i hi => isEmpty_simplex_prod T r (by omega))
    (fun i hi => isEmpty_simplex_prod T' r (by omega))
    (fun i hi => isEmpty_simplex_prod T'' r (by omega))
  refine ⟨s, fun ℒ => ?_⟩
  obtain ⟨N, hN⟩ := (ℒ.eventually_isFineFor T T').exists
  obtain ⟨M, hM⟩ := (ℒ.eventually_isFineFor T T'').exists
  obtain ⟨N', hN', hhom⟩ := (ℒ.eventually_isHomotopic_comparison_comp hN hM).exists
  rw [← ℒ.coneTorsion_eq_of_isHomotopic T T'' hM hhom.symm, ← ℒ.coneTorsion_eq T' T'' hN',
    ← ℒ.coneTorsion_eq T T' hN]
  simp only [chainMatrix_comp]
  exact hs _ _ _ (ℒ.comparisonMatrix T T' N) (ℒ.comparisonMatrix T' T'' N')
    (ℒ.boundaryMatrix_mul_boundaryMatrix T) (ℒ.boundaryMatrix_mul_boundaryMatrix T')
    (ℒ.boundaryMatrix_mul_boundaryMatrix T'') (ℒ.boundaryMatrix_mul_comparisonMatrix hN)
    (ℒ.boundaryMatrix_mul_comparisonMatrix hN')
    (by rw [ℒ.coneTorsion_eq T T' hN]; exact ℒ.coneTorsion_ne_zero T T')

end SpineCalculus.Singular
