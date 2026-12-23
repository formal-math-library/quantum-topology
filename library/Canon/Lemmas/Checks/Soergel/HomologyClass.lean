/-
Homology classes of cycles in complexes of modules.
-/
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homology classes of cycles

For a complex of modules, the class of a cycle in the homology; every class is one, a class vanishes
if and only if the cycle is a boundary, and maps of complexes act on the classes through the cycles.

## Main definitions

* `Checks.Hochschild.homologyClass`.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace Checks.Hochschild

variable {A : Type} [Ring A] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat.{0} A) c} {i j : ι} (hj : c.next i = j)

/-- The differential vanishes on its kernel. -/
theorem subtype_comp_d :
    ModuleCat.ofHom (LinearMap.ker (K.d i j).hom).subtype ≫ K.d i j = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun z => z.2)

/-- The inclusion of the kernel of the differential as a map to the cycles of the homology API. -/
def kernelToCycles : ModuleCat.of A (LinearMap.ker (K.d i j).hom) ⟶ K.cycles i :=
  K.liftCycles _ j hj subtype_comp_d

/-- An element of the kernel of the differential is its own image in the complex. -/
theorem iCycles_kernelToCycles (z : LinearMap.ker (K.d i j).hom) :
    K.iCycles i (kernelToCycles hj z) = z.1 :=
  ConcreteCategory.congr_hom (K.liftCycles_i _ j hj subtype_comp_d) z

/-- The cycles are contained in the term of the complex. -/
theorem iCycles_injective : Function.Injective (K.iCycles i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- Every cycle comes from the kernel of the differential. -/
theorem kernelToCycles_surjective :
    Function.Surjective (kernelToCycles (K := K) hj) := fun w =>
  ⟨⟨K.iCycles i w, ConcreteCategory.congr_hom (K.iCycles_d i j) w⟩,
    iCycles_injective (iCycles_kernelToCycles hj _)⟩

/-- The homology class of a cycle. -/
def homologyClass : LinearMap.ker (K.d i j).hom →ₗ[A] K.homology i :=
  (kernelToCycles hj ≫ K.homologyπ i).hom

/-- Every homology class is the class of a cycle. -/
theorem homologyClass_surjective : Function.Surjective (homologyClass (K := K) hj) :=
  ((ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance).comp
    (kernelToCycles_surjective hj)

/-- The class of a cycle vanishes if and only if the cycle is a boundary. -/
theorem homologyClass_eq_zero_iff {l : ι} (hl : c.prev i = l) (z : LinearMap.ker (K.d i j).hom) :
    homologyClass hj z = 0 ↔ ∃ y, K.d l i y = z.1 := by
  have h := (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ l i)).exact_of_g_is_cokernel
    (K.homologyIsCokernel l i hl)
  rw [ShortComplex.moduleCat_exact_iff] at h
  have hd (y : K.X l) : K.iCycles i (K.toCycles l i y) = K.d l i y :=
    ConcreteCategory.congr_hom (K.toCycles_i l i) y
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := h (kernelToCycles hj z) hz
    exact ⟨y, (hd y).symm.trans ((congrArg (K.iCycles i) hy).trans (iCycles_kernelToCycles hj z))⟩
  · rintro ⟨y, hy⟩
    have hw : kernelToCycles hj z = K.toCycles l i y :=
      iCycles_injective ((iCycles_kernelToCycles hj z).trans (hy.symm.trans (hd y).symm))
    exact (congrArg (K.homologyπ i) hw).trans
      (ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ l i) y)

/-- A map of complexes acts on the classes through the cycles. -/
theorem homologyMap_homologyClass (f : K ⟶ L) (z : LinearMap.ker (K.d i j).hom)
    (w : LinearMap.ker (L.d i j).hom) (h : f.f i z.1 = w.1) :
    homologyMap f i (homologyClass hj z) = homologyClass hj w := by
  have hw : cyclesMap f i (kernelToCycles hj z) = kernelToCycles hj w :=
    iCycles_injective ((ConcreteCategory.congr_hom (cyclesMap_i f i) _).trans
      ((congrArg (f.f i) (iCycles_kernelToCycles hj z)).trans
        (h.trans (iCycles_kernelToCycles hj w).symm)))
  exact (ConcreteCategory.congr_hom (homologyπ_naturality f i) _).trans
    (congrArg (L.homologyπ i) hw)

end Checks.Hochschild
