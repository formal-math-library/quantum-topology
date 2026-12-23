import Canon.Lemmas.ClassicalLanglands.Acyclic.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque

/-!
# Hypercohomology through resolutions

The hypercohomology of a bounded below complex of sheaves is the cohomology of the global sections
of a resolution by flasque sheaves. Injective sheaves are flasque, and injective resolutions exist.

## Main results

* `ClassicalLanglands.nonempty_hypercohomologyIso_of_quasiIso`
-/

open CategoryTheory

universe u

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : TopCat.{u}}
  {K I : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)}

/-- **Hypercohomology is the cohomology of the global sections of a resolution.** If `f` is a
quasi-isomorphism from `K` to a complex `I` of flasque or of injective sheaves, then the
hypercohomology of `K` is the cohomology of the global sections of `I`. -/
theorem nonempty_hypercohomologyIso_of_quasiIso (f : K ⟶ I) (hf : QuasiIso f.hom)
    (hI : (∀ i, TopCat.Sheaf.IsFlasque (I.obj.X i)) ∨ ∀ i, Injective (I.obj.X i)) (n : ℤ) :
    Nonempty ((hypercohomology k X n).obj K ≅
      (((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj).homology n) := by
  have := isIso_hypercohomology_map_of_quasiIso (k := k) n f hf
  obtain ⟨e⟩ := nonempty_hypercohomologyIso_of_isFlasque I (hI.elim id fun h i =>
    have := h i
    (isAcyclicClass_isFlasque (k := k) (X := X)).of_injective (I.obj.X i)) n
  exact ⟨asIso ((hypercohomology k X n).map f) ≪≫ e⟩

end ClassicalLanglands
