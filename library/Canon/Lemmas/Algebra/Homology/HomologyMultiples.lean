import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Maps on homology up to multiples

Let `φ` be a map of complexes of modules over a ring, not necessarily commutative, and let a
submonoid of scalars be given. If in every degree each element of the target has a
multiple in the image and each element killed by `φ` has a zero multiple, then the same holds in
homology. If `φ` is surjective in every degree, a scalar fixes its kernels and kills the target,
then it is surjective in homology and that scalar fixes its kernel there.

## Main results

* `HomologicalComplex.homologyMap_multiples`
* `HomologicalComplex.homologyMap_idempotent`
-/

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u v

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat.{v} R) c} (φ : K ⟶ L)

/-- Every class is that of a cycle. -/
theorem exists_homologyπ_apply (i : ι) (h : K.homology i) : ∃ z, K.homologyπ i z = h :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance h

/-- An element killed by the differential is a cycle. -/
theorem exists_iCycles_apply (i : ι) (x : K.X i) (hx : K.d i (c.next i) x = 0) :
    ∃ z, K.iCycles i z = x :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((ShortComplex.mk (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d i _)).exact_of_f_is_kernel
      (K.cyclesIsKernel i _ rfl)) x hx

/-- A class vanishes exactly when its cycle is a boundary. -/
theorem homologyπ_apply_eq_zero_iff (i : ι) (z : K.cycles i) :
    K.homologyπ i z = 0 ↔ ∃ w, K.d (c.prev i) i w = K.iCycles i z := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    ((ShortComplex.mk (K.toCycles (c.prev i) i) (K.homologyπ i)
      (K.toCycles_comp_homologyπ _ i)).exact_of_g_is_cokernel (K.homologyIsCokernel _ i rfl))
  refine ⟨fun h => ?_, fun ⟨w, hw⟩ => ?_⟩
  · obtain ⟨w, hw⟩ := hex z h
    exact ⟨w, (congrArg (fun g : K.X _ ⟶ K.X i => g w) (K.toCycles_i (c.prev i) i)).symm.trans
      (congrArg (K.iCycles i) hw)⟩
  · obtain rfl : K.toCycles (c.prev i) i w = z :=
      (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance
        ((congrArg (fun g : K.X _ ⟶ K.X i => g w) (K.toCycles_i (c.prev i) i)).trans hw)
    exact congrArg (fun g : K.X _ ⟶ K.homology i => g w) (K.toCycles_comp_homologyπ (c.prev i) i)

/-- The inclusion of cycles is injective. -/
theorem iCycles_injective (i : ι) : Function.Injective (K.iCycles i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem homologyMap_π_apply (i : ι) (z : K.cycles i) :
    homologyMap φ i (K.homologyπ i z) = L.homologyπ i (cyclesMap φ i z) :=
  congrArg (fun g : K.cycles i ⟶ L.homology i => g z) (homologyπ_naturality φ i)

theorem iCycles_cyclesMap_apply (i : ι) (z : K.cycles i) :
    L.iCycles i (cyclesMap φ i z) = φ.f i (K.iCycles i z) :=
  congrArg (fun g : K.cycles i ⟶ L.X i => g z) (cyclesMap_i φ i)

theorem d_hom_apply (i j : ι) (x : K.X i) : L.d i j (φ.f i x) = φ.f j (K.d i j x) :=
  congrArg (fun g : K.X i ⟶ L.X j => g x) (φ.comm i j)

/-- **Multiples.** Surjectivity and injectivity up to multiples by a submonoid pass to homology. -/
theorem homologyMap_multiples (S : Submonoid R)
    (hsurj : ∀ i (y : L.X i), ∃ s ∈ S, ∃ x, φ.f i x = s • y)
    (hker : ∀ i (x : K.X i), φ.f i x = 0 → ∃ s ∈ S, s • x = 0) (i : ι) :
    (∀ y : L.homology i, ∃ s ∈ S, ∃ x, homologyMap φ i x = s • y) ∧
      ∀ x : K.homology i, homologyMap φ i x = 0 → ∃ s ∈ S, s • x = 0 := by
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨z, rfl⟩ := exists_homologyπ_apply i y
    obtain ⟨s, hs, u, hu⟩ := hsurj i (L.iCycles i z)
    obtain ⟨t, ht, hdu⟩ := hker _ (K.d i (c.next i) u) (by
      rw [← d_hom_apply, hu, map_smul,
        show L.d i (c.next i) (L.iCycles i z) = 0 from
          congrArg (fun g : L.cycles i ⟶ L.X _ => g z) (L.iCycles_d i _), smul_zero])
    obtain ⟨w, hw⟩ := exists_iCycles_apply i (t • u) (by rw [map_smul, hdu])
    refine ⟨t * s, S.mul_mem ht hs, K.homologyπ i w, ?_⟩
    rw [homologyMap_π_apply, ← map_smul]
    refine congrArg _ (iCycles_injective i ?_)
    rw [iCycles_cyclesMap_apply, hw, map_smul, hu, map_smul, mul_smul]
  · obtain ⟨z, rfl⟩ := exists_homologyπ_apply i x
    rw [homologyMap_π_apply, homologyπ_apply_eq_zero_iff] at hx
    obtain ⟨w, hw⟩ := hx
    rw [iCycles_cyclesMap_apply] at hw
    obtain ⟨r, hr, u, hu⟩ := hsurj _ w
    obtain ⟨t, ht, htu⟩ := hker i (r • K.iCycles i z - K.d _ i u) (by
      rw [map_sub, map_smul, ← hw, ← map_smul, ← hu, d_hom_apply, sub_self])
    refine ⟨t * r, S.mul_mem ht hr, ?_⟩
    rw [← map_smul, homologyπ_apply_eq_zero_iff]
    refine ⟨t • u, ?_⟩
    rw [map_smul, map_smul, mul_smul]
    rw [smul_sub, sub_eq_zero] at htu
    exact htu.symm

/-- **Idempotents.** A surjection whose kernels a scalar fixes, while killing the target, is
surjective in homology and the scalar fixes its kernel there. -/
theorem homologyMap_idempotent (e : R) (hker : ∀ i (x : K.X i), φ.f i x = 0 → e • x = x)
    (htgt : ∀ i (y : L.X i), e • y = 0) (hsurj : ∀ i, Function.Surjective (φ.f i)) (i : ι) :
    Function.Surjective (homologyMap φ i) ∧
      ∀ x : K.homology i, homologyMap φ i x = 0 → e • x = x := by
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨z, rfl⟩ := exists_homologyπ_apply i y
    obtain ⟨u, hu⟩ := hsurj i (L.iCycles i z)
    obtain ⟨w, hw⟩ := exists_iCycles_apply i (u - e • u) (by
      rw [map_sub, map_smul, hker _ (K.d i (c.next i) u), sub_self]
      rw [← d_hom_apply, hu]
      exact congrArg (fun g : L.cycles i ⟶ L.X _ => g z) (L.iCycles_d i _))
    refine ⟨K.homologyπ i w, ?_⟩
    rw [homologyMap_π_apply]
    refine congrArg _ (iCycles_injective i ?_)
    rw [iCycles_cyclesMap_apply, hw, map_sub, map_smul, hu, htgt, sub_zero]
  · obtain ⟨z, rfl⟩ := exists_homologyπ_apply i x
    rw [homologyMap_π_apply, homologyπ_apply_eq_zero_iff] at hx
    obtain ⟨w, hw⟩ := hx
    rw [iCycles_cyclesMap_apply] at hw
    obtain ⟨u, rfl⟩ := hsurj _ w
    rw [← sub_eq_zero, ← map_smul, ← map_sub, homologyπ_apply_eq_zero_iff]
    refine ⟨e • u - u, ?_⟩
    rw [map_sub, map_smul, map_sub, map_smul]
    have h := hker i (K.iCycles i z - K.d _ i u) (by rw [map_sub, ← d_hom_apply, hw, sub_self])
    rw [smul_sub] at h
    exact (sub_eq_sub_iff_sub_eq_sub.1 h).symm

end HomologicalComplex
