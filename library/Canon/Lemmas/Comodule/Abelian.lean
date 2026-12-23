/-
The category of finite-dimensional comodules over a coalgebra over a field is abelian.
-/
import Canon.Lemmas.Comodule.Biproduct
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# The abelian category of comodules

* `FDComod.range_kernel_ι`, `FDComod.ker_cokernel_π`: any kernel and any cokernel of a map of
  comodules in the sense of category theory have the kernel and the image of the linear map as
  image and kernel.
* `FDComod.instAbelian`: the category of finite-dimensional comodules over a coalgebra over a
  field is abelian; it has a zero object, binary biproducts and finite products.
-/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The category of finite-dimensional comodules has binary biproducts. -/
instance instHasBinaryBiproducts : Limits.HasBinaryBiproducts (FDComod k A) :=
  ⟨fun M N => Limits.hasBinaryBiproduct_of_total (prodBicone M N)
    (hom_ext (inl_comp_fst_add_inr_comp_snd M N))⟩

/-- The category of finite-dimensional comodules has a zero object. -/
instance instHasZeroObject : Limits.HasZeroObject (FDComod k A) :=
  ⟨⟨zero k A, isZero_zero⟩⟩

/-- The category of finite-dimensional comodules has finite products. -/
instance instHasFiniteProducts : Limits.HasFiniteProducts (FDComod k A) :=
  hasFiniteProducts_of_has_binary_and_terminal

section Images

variable {M N : FDComod k A} (f : M ⟶ N)

/-- The image of the inclusion of any kernel of `f` in the category of comodules is the
kernel of the linear map `f`. -/
theorem range_kernel_ι :
    LinearMap.range (Hom.toLinearMap (Limits.kernel.ι f)) = LinearMap.ker (Hom.toLinearMap f) := by
  refine le_antisymm (range_le_ker_of_comp _ f (Limits.kernel.condition f)) fun v hv => ?_
  have h := Limits.kernel.lift_ι f (kernelι f) (kernelι_comp f)
  exact ⟨Hom.toLinearMap (Limits.kernel.lift f (kernelι f) (kernelι_comp f)) ⟨v, hv⟩,
    LinearMap.congr_fun (congrArg Hom.toLinearMap h) ⟨v, hv⟩⟩

/-- The kernel of the projection onto any cokernel of `f` in the category of comodules is the
image of the linear map `f`. -/
theorem ker_cokernel_π :
    LinearMap.ker (Hom.toLinearMap (Limits.cokernel.π f)) =
      LinearMap.range (Hom.toLinearMap f) := by
  refine le_antisymm (fun v hv => ?_) (range_le_ker_of_comp f _ (Limits.cokernel.condition f))
  have h := Limits.cokernel.π_desc f (cokernelπ f) (comp_cokernelπ f)
  rw [← ker_cokernelπ, LinearMap.mem_ker, ← h]
  change Hom.toLinearMap (Limits.cokernel.desc f (cokernelπ f) (comp_cokernelπ f))
    (Hom.toLinearMap (Limits.cokernel.π f) v) = 0
  rw [LinearMap.mem_ker.1 hv, map_zero]

/-- The comparison map from the coimage to the image of a map of comodules is an
isomorphism. -/
instance instIsIsoCoimageImageComparison : IsIso (Abelian.coimageImageComparison f) := by
  rw [isIso_iff_bijective_toLinearMap]
  have hfac : ∀ m, Hom.toLinearMap (Abelian.image.ι f)
      (Hom.toLinearMap (Abelian.coimageImageComparison f)
        (Hom.toLinearMap (Abelian.coimage.π f) m)) = Hom.toLinearMap f m := fun m =>
    LinearMap.congr_fun (congrArg Hom.toLinearMap (Abelian.coimage_image_factorisation f)) m
  have hπ : Function.Surjective (Hom.toLinearMap (Abelian.coimage.π f)) := surjective_of_epi _
  have hι : Function.Injective (Hom.toLinearMap (Abelian.image.ι f)) := injective_of_mono _
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨m, rfl⟩ := hπ x
    have hm : m ∈ LinearMap.range (Hom.toLinearMap (Limits.kernel.ι f)) := by
      rw [range_kernel_ι, LinearMap.mem_ker, ← hfac, hx, map_zero]
    obtain ⟨y, rfl⟩ := hm
    exact LinearMap.congr_fun (congrArg Hom.toLinearMap
      (Limits.cokernel.condition (Limits.kernel.ι f))) y
  · intro y
    have hy : Hom.toLinearMap (Abelian.image.ι f) y ∈
        LinearMap.ker (Hom.toLinearMap (Limits.cokernel.π f)) :=
      LinearMap.mem_ker.2 (LinearMap.congr_fun (congrArg Hom.toLinearMap
        (Limits.kernel.condition (Limits.cokernel.π f))) y)
    rw [ker_cokernel_π] at hy
    obtain ⟨m, hm⟩ := hy
    exact ⟨Hom.toLinearMap (Abelian.coimage.π f) m, hι ((hfac m).trans hm)⟩

end Images

/-- The category of finite-dimensional comodules over a coalgebra over a field is abelian. -/
noncomputable instance instAbelian : Abelian (FDComod k A) :=
  Abelian.ofCoimageImageComparisonIsIso

section ShortExact

variable {M N P : FDComod k A}

/-- An injective comodule map `f` and a surjective comodule map `g` with
`LinearMap.range f = LinearMap.ker g` form a short exact sequence of comodules. -/
theorem shortExact_of_range_eq_ker (f : M ⟶ N) (g : N ⟶ P) (w : f ≫ g = 0)
    (hf : Function.Injective (Hom.toLinearMap f)) (hg : Function.Surjective (Hom.toLinearMap g))
    (h : LinearMap.range (Hom.toLinearMap f) = LinearMap.ker (Hom.toLinearMap g)) :
    (ShortComplex.mk f g w).ShortExact := by
  have hbij : Function.Bijective (Hom.toLinearMap (kernelLift g f w)) := by
    refine ⟨fun x y hxy => hf ?_, fun y => ?_⟩
    · exact congrArg (Hom.toLinearMap (kernelι g)) hxy
    · obtain ⟨x, hx⟩ : Hom.toLinearMap (kernelι g) y ∈ LinearMap.range (Hom.toLinearMap f) := by
        rw [h, ← range_kernelι]
        exact ⟨y, rfl⟩
      exact ⟨x, kernelι_injective g hx⟩
  have hker : Limits.IsLimit (Limits.KernelFork.ofι f w) :=
    Limits.IsLimit.ofIsoLimit (kernelIsLimit g)
      (Limits.Fork.ext (isoOfBijective (kernelLift g f w) hbij).symm (by
        rw [Iso.symm_hom, Iso.inv_comp_eq]
        exact (kernelLift_ι g f w).symm))
  have hmono := mono_of_injective hf
  have hepi := epi_of_surjective hg
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hker) hmono hepi

/-- The direct sum of two comodules sits in a short exact sequence between its summands. -/
theorem shortExact_prod (M N : FDComod k A) :
    (ShortComplex.mk (prodInl M N) (prodSnd M N) (prodBicone M N).inl_snd).ShortExact :=
  shortExact_of_range_eq_ker _ _ _ LinearMap.inl_injective LinearMap.snd_surjective
    (LinearMap.range_inl k M N)

/-- An injective comodule map and the projection onto its cokernel form a short exact
sequence. -/
theorem shortExact_cokernelπ (f : M ⟶ N) (hf : Function.Injective (Hom.toLinearMap f)) :
    (ShortComplex.mk f (cokernelπ f) (comp_cokernelπ f)).ShortExact :=
  shortExact_of_range_eq_ker _ _ _ hf (cokernelπ_surjective f) (ker_cokernelπ f).symm

/-- The inclusion of the kernel of a surjective comodule map and the map form a short exact
sequence. -/
theorem shortExact_kernelι (f : M ⟶ N) (hf : Function.Surjective (Hom.toLinearMap f)) :
    (ShortComplex.mk (kernelι f) f (kernelι_comp f)).ShortExact :=
  shortExact_of_range_eq_ker _ _ _ (kernelι_injective f) hf (range_kernelι f)

end ShortExact

end FDComod
