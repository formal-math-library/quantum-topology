/-
The Hodge classes as the one system that satisfies their conditions.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.Integral
import Canon.Lemmas.GromovWitten.ChernClass.CurveBundle
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Unstable

/-!
# The Hodge classes for all numbers of marked points

`StableNodalCurve.IsHodgeClasses` holds for the classes `hodgeClass g n j` and for no others, also
for the pairs `(g, n)` without stable curves, where the moduli space is empty.
-/

open FurtherTheory FurtherTheory.DeligneMumford StableMappingClass.Moduli StableMappingClass.Recon
  StableNodalCurve

namespace GromovWitten

variable {g n : ℕ}

/-- **The Hodge bundle** is a complex vector bundle over the orbifold of stable curves. -/
theorem isComplexOrbibundle_hodgeBundle (g n : ℕ) :
    IsComplexOrbibundle (HodgeBundle.proj g n) g := by
  by_cases hg : 2 < 2 * g + n
  · simpa only [Fintype.card_fin] using (hodgeBundle g n).isComplexOrbibundle (fun _ => rfl) hg
      (hodgeBundleHomeomorph g n) hodgeBundleHomeomorph_smul proj_hodgeBundleHomeomorph
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hg)
    exact ⟨fun _ => Unit, fun _ => inferInstance, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim⟩

/-- The classes `hodgeClass g n j` are the Hodge classes, also where there are no stable curves. -/
theorem isHodgeClasses_hodgeClass (g n : ℕ) :
    IsHodgeClasses fun j => (hodgeClass g n j : ComplexCohomology (Moduli g n)) := by
  by_cases hg : 2 < 2 * g + n
  · exact (isHodgeClasses_iff hg).2 fun _ => rfl
  have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hg)
  have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
  have hV : IsEmpty (HodgeBundle g n) := ⟨fun x => isEmptyElim (HodgeBundle.proj g n x)⟩
  have hP : IsEmpty (ProjectiveCompletion (HodgeBundle g n)) :=
    ⟨fun x => Quot.ind (β := fun _ => False) (fun q => isEmptyElim q.1.1) x⟩
  exact ⟨isComplexOrbibundle_hodgeBundle g n, Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩,
    ⟨isEmptyElim, by fun_prop⟩, 0, fun x => isEmptyElim x,
    ⟨0, map_zero _, Submodule.zero_mem _, fun x => isEmptyElim x⟩,
    (subsingleton_cohomology_of_isEmpty (X := ProjectiveCompletion (HodgeBundle g n))).elim _ _⟩

/-- There is one system of Hodge classes. -/
theorem eq_hodgeClass_of_isHodgeClasses {c : ℕ → ComplexCohomology (Moduli g n)}
    (hc : IsHodgeClasses c) (j : ℕ) : c j = hodgeClass g n j := by
  by_cases hg : 2 < 2 * g + n
  · exact (isHodgeClasses_iff hg).1 hc j
  have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hg)
  exact (subsingleton_cohomology_of_isEmpty (X := Moduli g n)).elim _ _

end GromovWitten
