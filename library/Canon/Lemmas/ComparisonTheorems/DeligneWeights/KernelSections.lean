/-
The sections of the canonical resolution of a kernel.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.Godement
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The sections of the canonical resolution of a kernel

They are the sections of the resolution that the map takes to zero.
-/

open CategoryTheory Limits Opposite TopCat TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FurtherNotions.Godement

variable {S : TopCat.{0}}

/-- The sections of the kernel of a map of presheaves are the kernel on the sections. -/
lemma exact_kernel_app (W : Opens S) {A B : Coefficients S} (d : A ⟶ B) :
    Function.Exact ((kernel.ι d).app (op W)).hom (d.app (op W)).hom := by
  let E : Coefficients S ⥤ ModuleCat.{0} ℚ := (evaluation _ _).obj (op W)
  have : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : PreservesFiniteLimits E :=
    inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens S)ᵒᵖ (ModuleCat.{0} ℚ)).obj (op W)))
  have : PreservesFiniteColimits E :=
    inferInstanceAs
      (PreservesFiniteColimits ((evaluation (Opens S)ᵒᵖ (ModuleCat.{0} ℚ)).obj (op W)))
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((ShortComplex.exact_kernel d).map E)

/-- The sections of the resolution of a kernel are the sections that go to zero. -/
lemma mem_range_kernel_iff {A B : Coefficients S} (d : A ⟶ B) (n : ℕ) (V : Opens S)
    (x : ((power (n + 1)).obj A).obj (op V)) :
    x ∈ LinearMap.range (((power (n + 1)).map (kernel.ι d)).app (op V)).hom ↔
      ((power (n + 1)).map d).app (op V) x = 0 :=
  ((stalkExact_of_sections fun W _ => exact_kernel_app W d).sections n x).symm

end FurtherNotions.Godement
