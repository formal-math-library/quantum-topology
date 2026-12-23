import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.Finiteness

/-!
# Comparing a system with a graded Čech system

The ordered complex only sees non-empty sets of indices, so a map of systems that is invertible
there gives isomorphic complexes. A system receiving such a map from the system of a finitely
presented graded module has finitely generated cohomology.

## Main results

* `GradedCech.isIso_map_of_isIso_app`: the criterion on non-empty sets.
* `GradedCech.finite_homology_of_comparison`: finiteness for a compared system.
* `GradedCech.isZero_homology_of_comparison`: vanishing for a compared system.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace GradedCech

variable {B : Type u} [CommRing B] {ι : Type} [Fintype ι] [LinearOrder ι]
  {G G' : Finset ι ⥤ ModuleCat.{u} B}

/-- A map of systems invertible on non-empty sets gives an isomorphism of complexes. -/
theorem isIso_map_of_isIso_app (α : G ⟶ G') (h : ∀ s : Finset ι, s.Nonempty → IsIso (α.app s)) :
    IsIso (FinsetComplex.map α) := by
  have (n : ℕ) : IsIso ((FinsetComplex.map α).f n) := by
    have (s : FinsetComplex.Simplex ι n) : IsIso (α.app s.1) :=
      h s.1 (Finset.card_pos.1 (by rw [s.2]; omega))
    exact inferInstanceAs (IsIso (Limits.Pi.map fun s : FinsetComplex.Simplex ι n ↦ α.app s.1))
  exact HomologicalComplex.Hom.isIso_of_components _

variable {J J' : Type} {d : J → ℤ} {d' : J' → ℤ} {g : J' → (J × (ι → ℤ)) →₀ B} {m : ℤ}

/-- A system isomorphic on non-empty sets to that of a finitely presented graded module has finite
cohomology. -/
theorem finite_homology_of_comparison [IsNoetherianRing B] [Finite J] [Finite J']
    (hg : ∀ j, g j ∈ terms B d ∅ (d' j)) (α : system B d d' g m ⟶ G)
    (h : ∀ s : Finset ι, s.Nonempty → IsIso (α.app s)) (q : ℕ) :
    Module.Finite B ((FinsetComplex.complex G).homology q) :=
  have := isIso_map_of_isIso_app α h
  have : Module.Finite B ((HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (.up ℕ) q).obj
      (FinsetComplex.complex (system B d d' g m))) := finite_homology d d' g hg m q
  Module.Finite.equiv
    ((HomologicalComplex.homologyFunctor _ _ q).mapIso
      (asIso (FinsetComplex.map α))).toLinearEquiv

/-- Where the cohomology of a graded module vanishes, so does that of a compared system. -/
theorem isZero_homology_of_comparison (α : system B d d' g m ⟶ G)
    (h : ∀ s : Finset ι, s.Nonempty → IsIso (α.app s)) {q : ℕ}
    (hq : IsZero ((FinsetComplex.complex (system B d d' g m)).homology q)) :
    IsZero ((FinsetComplex.complex G).homology q) :=
  have := isIso_map_of_isIso_app α h
  hq.of_iso ((HomologicalComplex.homologyFunctor _ _ q).mapIso (asIso (FinsetComplex.map α))).symm

end GradedCech
