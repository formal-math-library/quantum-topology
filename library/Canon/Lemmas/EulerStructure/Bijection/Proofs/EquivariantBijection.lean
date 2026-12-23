/-
Turaev's correspondence is a bijection which respects the action of first homology.
-/
import Canon.Lemmas.EulerStructure.Bijection.BoundaryEquivariance
import Canon.Lemmas.EulerStructure.Bijection.Proofs.ExistsTranslate

/-!
# Turaev's bijection is equivariant

On a compact connected three-manifold with a `C¹` triangulation, with or without boundary, the
combinatorial Euler structures correspond one to one to the smooth ones, and the action of first
homology on the former is translation of the latter.

## Main results

* `SmoothEulerStructure.exists_equiv_isTranslate_iff`: the equivariant bijection.
* `SmoothEulerStructure.existsUnique_isTranslate`: every class has exactly one translate.
* `SmoothEulerStructure.existsUnique_isTranslate_class`: translation is free and transitive.
-/

open Set AlgebraicTopology Module Topology Topology.CWComplex
open scoped Manifold ContDiff

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  [ConnectedSpace M] {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
  [fin : CWComplex.Finite (univ : Set M)] (hE : finrank ℝ E = 3) {ℓ : E →L[ℝ] ℝ}
  (hI : range I = {y | 0 ≤ ℓ y}) (hT : T.IsOfClass I 1)
  (hcell : ∀ n (i : cell (univ : Set M) n), ∃ s ∈ T.complex.faces,
    s.card = n.succ ∧ closedCell n i = T.simplex s)
  (hface : ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set M) n),
    s.card = n.succ ∧ closedCell n i = T.simplex s)

include hE hI hT hcell hface

/-- **Turaev's bijection is equivariant.**  The correspondence between the combinatorial and the
smooth Euler structures of a compact connected three-manifold, with or without boundary, is a
bijection that carries the action of first homology to translation. -/
theorem exists_equiv_isTranslate_iff :
    ∃ Θ : EulerStructure M ≃ SmoothEulerStructure I M, (∀ e σ, IsCanonical I T e σ ↔ Θ e = σ) ∧
      ∀ h e σ, IsTranslate h (Θ e) σ ↔ Θ (h +ᵥ e) = σ := by
  have : T2Space M := T.toHomeomorph.t2Space
  have : FiniteDimensional ℝ E := .of_finrank_pos (hE ▸ three_pos)
  obtain ⟨Θ, hΘ⟩ := exists_equiv_isCanonical_iff_of_boundary (by omega) hI hT hcell hface
  have key {h e σ} (hs : IsTranslate h (Θ e) σ) : Θ (h +ᵥ e) = σ :=
    (hΘ _ _).1 (hs.isCanonical hI ((hΘ _ _).2 rfl))
  refine ⟨Θ, hΘ, fun h e σ => ⟨key, ?_⟩⟩
  rintro rfl
  obtain ⟨t, ht⟩ := exists_isTranslate hE h (Θ e)
  rwa [key ht]

/-- A smooth Euler structure has exactly one translate by each class of first homology. -/
theorem existsUnique_isTranslate
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) (s : SmoothEulerStructure I M) :
    ∃! t, IsTranslate h s t := by
  obtain ⟨Θ, -, hΘ⟩ := exists_equiv_isTranslate_iff hE hI hT hcell hface
  obtain ⟨e, rfl⟩ := Θ.surjective s
  simp only [hΘ, existsUnique_eq']

/-- Exactly one class of first homology translates one given smooth Euler structure to another. -/
theorem existsUnique_isTranslate_class (s t : SmoothEulerStructure I M) :
    ∃! h, IsTranslate h s t := by
  obtain ⟨Θ, -, hΘ⟩ := exists_equiv_isTranslate_iff hE hI hT hcell hface
  obtain ⟨e, rfl⟩ := Θ.surjective s
  obtain ⟨e', rfl⟩ := Θ.surjective t
  simpa only [hΘ, Θ.injective.eq_iff] using EulerStructure.existsUnique_vadd_eq e e'

end SmoothEulerStructure
