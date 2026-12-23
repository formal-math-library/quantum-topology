import Canon.Lemmas.Algebra.Homology.AlternatingCech.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Localisation commutes with homology

A map of complexes of modules that is a localisation in every degree is one in homology.  The same
holds for finite products, so an alternating Čech complex of localisations computes the
localisation of the Čech cohomology.

## Main results

* `CategoryTheory.ShortComplex.isLocalizedModule_homologyMap`
* `HomologicalComplex.isLocalizedModule_homologyMap`
* `CategoryTheory.AlternatingCech.isLocalizedModule_homologyMap`: the case of Čech complexes.
-/

universe v u

open CategoryTheory Limits

noncomputable section

variable {R : Type u} [CommRing R] (𝒮 : Submonoid R)

namespace IsLocalizedModule

variable {𝒮} {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- An element of the submonoid kills only zero in a localisation. -/
theorem eq_zero_of_smul_eq_zero (f : M →ₗ[R] N) [IsLocalizedModule 𝒮 f] {s : R} (hs : s ∈ 𝒮)
    {x : N} (h : s • x = 0) : x = 0 :=
  ((Module.End.isUnit_iff _).1 (map_units f ⟨s, hs⟩)).1 <| by
    simpa [Module.algebraMap_end_apply] using h

/-- An element of the submonoid divides everything in a localisation. -/
theorem exists_smul_eq (f : M →ₗ[R] N) [IsLocalizedModule 𝒮 f] {s : R} (hs : s ∈ 𝒮) (x : N) :
    ∃ y, s • y = x := by
  obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).1 (map_units f ⟨s, hs⟩)).2 x
  exact ⟨y, by simpa [Module.algebraMap_end_apply] using hy⟩

end IsLocalizedModule

namespace CategoryTheory.ShortComplex

variable {S S' : ShortComplex (ModuleCat.{v} R)}

/-- A vector killed by the second map is a cycle. -/
theorem exists_iCycles_eq (x : S.X₂) (hx : S.g x = 0) : ∃ z, S.iCycles z = x :=
  ⟨S.moduleCatCyclesIso.inv ⟨x, hx⟩, S.moduleCatCyclesIso_inv_iCycles_apply ⟨x, hx⟩⟩

/-- A cycle gives zero in homology exactly when it is a boundary. -/
theorem homologyπ_eq_zero_iff (z : S.cycles) :
    S.homologyπ z = 0 ↔ ∃ w, S.f w = S.iCycles z := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · have hex : (ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ).Exact :=
      exact_of_g_is_cokernel _ S.homologyIsCokernel
    rw [moduleCat_exact_iff] at hex
    obtain ⟨w, hw⟩ := hex z h
    exact ⟨w, (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.toCycles_i) w).symm.trans
      (congrArg S.iCycles hw)⟩
  · have : S.toCycles w = z :=
      (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
        ((DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.toCycles_i) w).trans hw)
    rw [← this]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.toCycles_comp_homologyπ) w

/-- Every homology class has a cycle. -/
theorem homologyπ_surjective : Function.Surjective S.homologyπ :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- **Localisation commutes with homology.** -/
theorem isLocalizedModule_homologyMap (φ : S ⟶ S') (h₁ : IsLocalizedModule 𝒮 φ.τ₁.hom)
    (h₂ : IsLocalizedModule 𝒮 φ.τ₂.hom) (h₃ : IsLocalizedModule 𝒮 φ.τ₃.hom) :
    IsLocalizedModule 𝒮 (homologyMap φ).hom := by
  have hπ (z : S.cycles) : homologyMap φ (S.homologyπ z) = S'.homologyπ (cyclesMap φ z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (homologyπ_naturality φ)) z
  have hi (z : S.cycles) : S'.iCycles (cyclesMap φ z) = φ.τ₂ (S.iCycles z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i φ)) z
  have hinj : Function.Injective S'.iCycles :=
    (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
  have hcomm₁ (w : S.X₁) : S'.f (φ.τ₁ w) = φ.τ₂ (S.f w) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom φ.comm₁₂) w
  have hcomm₂ (x : S.X₂) : S'.g (φ.τ₂ x) = φ.τ₃ (S.g x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom φ.comm₂₃) x
  have hgi (T : ShortComplex (ModuleCat.{v} R)) (z : T.cycles) : T.g (T.iCycles z) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom T.iCycles_g) z
  refine ⟨fun s ↦ (Module.End.isUnit_iff _).2 ⟨?_, fun y ↦ ?_⟩, fun y ↦ ?_, fun {a b} hab ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    rw [Module.algebraMap_end_apply] at hy
    obtain ⟨z, rfl⟩ := S'.homologyπ_surjective y
    rw [← map_smul] at hy
    obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff _).1 hy
    obtain ⟨w', rfl⟩ := IsLocalizedModule.exists_smul_eq φ.τ₁.hom s.2 w
    refine (homologyπ_eq_zero_iff _).2 ⟨w', sub_eq_zero.1 ?_⟩
    refine IsLocalizedModule.eq_zero_of_smul_eq_zero φ.τ₂.hom s.2 ?_
    rw [smul_sub, ← map_smul, hw, map_smul, sub_self]
  · obtain ⟨z, rfl⟩ := S'.homologyπ_surjective y
    obtain ⟨u, hu⟩ := IsLocalizedModule.exists_smul_eq φ.τ₂.hom s.2 (S'.iCycles z)
    have hgu : S'.g u = 0 := IsLocalizedModule.eq_zero_of_smul_eq_zero φ.τ₃.hom s.2 <| by
      rw [← map_smul, hu, hgi]
    obtain ⟨z', rfl⟩ := exists_iCycles_eq u hgu
    refine ⟨S'.homologyπ z', ?_⟩
    rw [Module.algebraMap_end_apply, ← map_smul]
    exact congrArg _ (hinj (by rw [map_smul, hu]))
  · obtain ⟨z, rfl⟩ := S'.homologyπ_surjective y
    obtain ⟨⟨u, s⟩, hu⟩ := IsLocalizedModule.surj 𝒮 φ.τ₂.hom (S'.iCycles z)
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := 𝒮) (f := φ.τ₃.hom)
      (x₁ := S.g u) (x₂ := 0) (by
        rw [map_zero, ← hcomm₂, ← hu, Submonoid.smul_def, map_smul, hgi, smul_zero])
    rw [smul_zero, Submonoid.smul_def, ← map_smul] at ht
    obtain ⟨z₀, hz₀⟩ := exists_iCycles_eq _ ht
    refine ⟨⟨S.homologyπ z₀, t * s⟩, ?_⟩
    rw [Submonoid.smul_def, ← map_smul, hπ]
    refine congrArg _ (hinj ?_)
    rw [map_smul, hi, hz₀, map_smul, Submonoid.coe_mul, mul_smul]
    exact congrArg _ hu
  · obtain ⟨z, hz⟩ := S.homologyπ_surjective (a - b)
    have h0 : S'.homologyπ (cyclesMap φ z) = 0 := by
      rw [← hπ, hz, map_sub, sub_eq_zero]
      exact hab
    obtain ⟨w', hw'⟩ := (homologyπ_eq_zero_iff _).1 h0
    obtain ⟨⟨w, r⟩, hw⟩ := IsLocalizedModule.surj 𝒮 φ.τ₁.hom w'
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := 𝒮) (f := φ.τ₂.hom)
      (x₁ := (r : R) • S.iCycles z) (x₂ := S.f w) (by
        rw [map_smul, ← hi, ← hw', ← map_smul, ← hcomm₁]
        exact congrArg S'.f hw)
    refine ⟨t * r, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, ← sub_eq_zero, ← smul_sub, ← hz, ← map_smul]
    refine (homologyπ_eq_zero_iff _).2 ⟨(t : R) • w, ?_⟩
    rw [map_smul, map_smul, Submonoid.coe_mul, mul_smul]
    exact ht.symm

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {κ : Type*} {c : ComplexShape κ} {K L : HomologicalComplex (ModuleCat.{v} R) c}

/-- A map of complexes that is a localisation in every degree is one in homology. -/
theorem isLocalizedModule_homologyMap (f : K ⟶ L)
    (h : ∀ i, IsLocalizedModule 𝒮 (f.f i).hom) (i : κ) :
    IsLocalizedModule 𝒮 (homologyMap f i).hom :=
  ShortComplex.isLocalizedModule_homologyMap 𝒮
    ((shortComplexFunctor (ModuleCat.{v} R) c i).map f) (h _) (h _) (h _)

end HomologicalComplex

namespace ModuleCat

/-- A finite product of localisations is a localisation. -/
theorem isLocalizedModule_piMap {J : Type} [Fintype J] {Z Z' : J → ModuleCat.{v} R}
    (f : ∀ j, Z j ⟶ Z' j) (hf : ∀ j, IsLocalizedModule 𝒮 (f j).hom) :
    IsLocalizedModule 𝒮 (Limits.Pi.map f).hom := by
  classical
  have hext (W : J → ModuleCat.{v} R) (x y : ↑(∏ᶜ W))
      (h : ∀ j, Pi.π W j x = Pi.π W j y) : x = y := Concrete.limit_ext _ x y fun ⟨j⟩ ↦ h j
  have hsurj (W : J → ModuleCat.{v} R) (x : ∀ j, W j) :
      ∃ y : ↑(∏ᶜ W), ∀ j, Pi.π W j y = x j :=
    ⟨(ModuleCat.piIsoPi W).inv x, fun j ↦ ModuleCat.piIsoPi_inv_kernel_ι_apply W j x⟩
  have hπ (x : ↑(∏ᶜ Z)) (j : J) : Pi.π Z' j (Limits.Pi.map f x) = f j (Pi.π Z j x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Limits.Pi.map_π f j)) x
  refine ⟨fun s ↦ (Module.End.isUnit_iff _).2 ⟨fun a b hab ↦ hext Z' a b fun j ↦ sub_eq_zero.1 ?_,
    fun y ↦ ?_⟩, fun y ↦ ?_, fun {a b} hab ↦ ?_⟩
  · refine IsLocalizedModule.eq_zero_of_smul_eq_zero (f j).hom s.2 ?_
    rw [smul_sub, ← map_smul, ← map_smul, sub_eq_zero]
    exact congrArg (Pi.π Z' j) hab
  · choose x hx using fun j ↦ IsLocalizedModule.exists_smul_eq (f j).hom s.2 (Pi.π Z' j y)
    obtain ⟨z, hz⟩ := hsurj Z' x
    exact ⟨z, hext Z' _ _ fun j ↦ by rw [Module.algebraMap_end_apply, map_smul, hz, hx]⟩
  · choose x hx using fun j ↦ IsLocalizedModule.surj 𝒮 (f j).hom (Pi.π Z' j y)
    obtain ⟨z, hz⟩ := hsurj Z fun j ↦ (∏ k ∈ Finset.univ.erase j, ((x k).2 : R)) • (x j).1
    refine ⟨⟨z, ∏ j, (x j).2⟩, hext Z' _ _ fun j ↦ ?_⟩
    refine Eq.trans ?_ (hπ z j).symm
    rw [hz]
    show Pi.π Z' j (((∏ j, (x j).2 : 𝒮) : R) • y) =
      f j ((∏ k ∈ Finset.univ.erase j, ((x k).2 : R)) • (x j).1)
    rw [map_smul, map_smul, Submonoid.coe_finsetProd, ← Finset.mul_prod_erase _ _
      (Finset.mem_univ j), mul_comm, mul_smul]
    exact congrArg _ (hx j)
  · choose t ht using fun j ↦ IsLocalizedModule.exists_of_eq (S := 𝒮) (f := (f j).hom)
      (show f j (Pi.π Z j a) = f j (Pi.π Z j b) by rw [← hπ, ← hπ]; exact congrArg _ hab)
    refine ⟨∏ j, t j, hext Z _ _ fun j ↦ ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, map_smul, map_smul, Submonoid.coe_finsetProd,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm, mul_smul, mul_smul]
    exact congrArg _ (ht j)

end ModuleCat

namespace CategoryTheory.AlternatingCech

variable {ι : Type} [LinearOrder ι] {U : Finset (Finset ι)}
  {G G' : Finset ι ⥤ CochainComplex (ModuleCat.{v} R) ℤ}

/-- **Localisation commutes with Čech cohomology.** -/
theorem isLocalizedModule_homologyMap (hU : IsUpperFamily U) (α : G ⟶ G')
    (h : ∀ s ∈ U, ∀ p, IsLocalizedModule 𝒮 ((α.app s).f p).hom) (n : ℤ) :
    IsLocalizedModule 𝒮 (HomologicalComplex.homologyMap ((totalFunctor hU).map α) n).hom :=
  HomologicalComplex.isLocalizedModule_homologyMap 𝒮 _
    (fun _ ↦ ModuleCat.isLocalizedModule_piMap 𝒮 _ fun s ↦ h s.1 s.2 _) n

end CategoryTheory.AlternatingCech
