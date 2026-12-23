import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Quasi-isomorphisms of complexes of modules by elements

A map of cochain complexes of modules is a quasi-isomorphism when every cycle of the target is,
up to a boundary, the image of a cycle and every cycle with image a boundary is a boundary.

## Main results

* `CochainComplex.quasiIso_of_elements`: this criterion.
-/

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}

/-- An element killed by the differential is a cycle. -/
theorem exists_iCycles_eq (i : ℤ) (x : K.X i) (hx : (K.d i (i + 1)).hom x = 0) :
    ∃ z : K.cycles i, (K.iCycles i).hom z = x :=
  (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _ (K.iCycles_d i (i + 1)))
      (K.cyclesIsKernel i (i + 1) (by simp))) x hx

/-- A cycle with zero class is a boundary. -/
theorem exists_toCycles_eq (i : ℤ) (z : K.cycles i) (hz : (K.homologyπ i).hom z = 0) :
    ∃ y : K.X (i - 1), (K.toCycles (i - 1) i).hom y = z :=
  (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ (i - 1) i))
      (K.homologyIsCokernel (i - 1) i (by simp))) z hz

/-- A map of complexes of modules is a quasi-isomorphism when it is surjective and injective on
cycles up to boundaries. -/
theorem quasiIso_of_elements (φ : K ⟶ L)
    (hsurj : ∀ i (x : L.X i), (L.d i (i + 1)).hom x = 0 → ∃ (w : K.X i) (y : L.X (i - 1)),
      (K.d i (i + 1)).hom w = 0 ∧ x = (φ.f i).hom w + (L.d (i - 1) i).hom y)
    (hinj : ∀ i (w : K.X i) (y : L.X (i - 1)), (K.d i (i + 1)).hom w = 0 →
      (φ.f i).hom w = (L.d (i - 1) i).hom y → ∃ v, (K.d (i - 1) i).hom v = w) : QuasiIso φ := by
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have hπ : ∀ z, (HomologicalComplex.homologyMap φ i).hom ((K.homologyπ i).hom z) =
      (L.homologyπ i).hom ((HomologicalComplex.cyclesMap φ i).hom z) := fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyπ_naturality φ i)) z
  have hi : ∀ z, (L.iCycles i).hom ((HomologicalComplex.cyclesMap φ i).hom z) =
      (φ.f i).hom ((K.iCycles i).hom z) := fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i φ i)) z
  have hK : ∀ z, (K.d i (i + 1)).hom ((K.iCycles i).hom z) = 0 := fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d i (i + 1))) z
  have hKt : ∀ v, (K.iCycles i).hom ((K.toCycles (i - 1) i).hom v) = (K.d (i - 1) i).hom v :=
    fun v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i (i - 1) i)) v
  have hLt : ∀ v, (L.iCycles i).hom ((L.toCycles (i - 1) i).hom v) = (L.d (i - 1) i).hom v :=
    fun v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.toCycles_i (i - 1) i)) v
  have hK₀ : ∀ v, (K.homologyπ i).hom ((K.toCycles (i - 1) i).hom v) = 0 := fun v =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_comp_homologyπ (i - 1) i)) v
  have hL₀ : ∀ v, (L.homologyπ i).hom ((L.toCycles (i - 1) i).hom v) = 0 := fun v =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.toCycles_comp_homologyπ (i - 1) i)) v
  constructor
  · refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap φ i).hom).2 fun a ha => ?_
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance a
    obtain ⟨y, hy⟩ := exists_toCycles_eq i _ ((hπ z).symm.trans ha)
    obtain ⟨v, hv⟩ := hinj i _ y (hK z) (by rw [← hi, ← hy, hLt])
    have : (K.toCycles (i - 1) i).hom v = z :=
      (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance (by rw [hKt, hv])
    rw [← this, hK₀]
  · intro a
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ i)).1 inferInstance a
    obtain ⟨w, y, hw, hx⟩ := hsurj i _
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.iCycles_d i (i + 1))) z)
    obtain ⟨z', rfl⟩ := exists_iCycles_eq i w hw
    refine ⟨(K.homologyπ i).hom z', ?_⟩
    have : z = (HomologicalComplex.cyclesMap φ i).hom z' + (L.toCycles (i - 1) i).hom y :=
      (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance (by
        change (L.iCycles i).hom _ = (L.iCycles i).hom _
        rw [map_add, hi, hLt]
        exact hx)
    rw [this, map_add, hL₀, add_zero]
    exact hπ z'

end CochainComplex
