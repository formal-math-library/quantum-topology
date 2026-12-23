import Canon.Lemmas.Algebra.SimplicialModules.Graded
import Canon.Lemmas.Algebra.SimplicialModules.Resolution
import Mathlib.RingTheory.Flat.Basic

/-!
# Totally exact simplicial differential modules

Tensoring a levelwise flat and K-flat totally exact module with any module with a
differential gives a totally exact one.

## Main results

* `SimplicialDifferential.exact_totalMap_tensor`: tensor products keep total exactness.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory DirectSum PresheafOfModules Limits

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}

variable {C : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- Total exactness of `C ⊗ M` when `M` has zero differential. -/
theorem exact_totalMap_whiskerRight (d ε : C ⟶ C) (hd : d ≫ d = 0)
    (hK : ∀ n, IsKFlat (R := A.obj n) (C := C.obj n) (d.app n) (ε.app n))
    (hC : Function.Exact (totalMap C d) (totalMap C d))
    (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    Function.Exact (totalMap (C ⊗ M) (d ▷ M)) (totalMap (C ⊗ M) (d ▷ M)) :=
  exact_totalMap_tensor_bottom (X := resolution M) d ε hd hK (resolutionMap M)
    (surjective_resolutionMap_zero M) (exact_resolutionMap M)
    fun _ => exact_totalMap_tensor_free C d hd hC

/-- Tensoring with a levelwise flat module keeps a short exact sequence exact in total. -/
theorem exact_totalMap_of_shortExact {N₁ N₂ N₃ : PresheafOfModules.{u}
      (A ⋙ forget₂ CommRingCat RingCat)} (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃)
    (hf : ∀ n, Function.Injective (f.app n)) (hfg : ∀ n, Function.Exact (f.app n) (g.app n))
    (hg : ∀ n, Function.Surjective (g.app n))
    (hflat : ∀ n, Module.Flat (A.obj n) (C.obj n)) {D₁ : C ⊗ N₁ ⟶ C ⊗ N₁}
    {D₂ : C ⊗ N₂ ⟶ C ⊗ N₂} {D₃ : C ⊗ N₃ ⟶ C ⊗ N₃} (h₁ : D₁ ≫ C ◁ f = C ◁ f ≫ D₂)
    (h₃ : D₂ ≫ C ◁ g = C ◁ g ≫ D₃) (hD : D₂ ≫ D₂ = 0)
    (he₁ : Function.Exact (totalMap _ D₁) (totalMap _ D₁))
    (he₃ : Function.Exact (totalMap _ D₃) (totalMap _ D₃)) :
    Function.Exact (totalMap _ D₂) (totalMap _ D₂) :=
  exact_totalMap_middle (C ◁ f) (C ◁ g)
    (fun n => haveI := hflat n
      Module.Flat.lTensor_preserves_injective_linearMap
        (R := A.obj n) (M := C.obj n) (f.app n).hom (hf _))
    (fun n => lTensor_exact (C.obj n) (hfg n) (hg _))
    (fun n => LinearMap.lTensor_surjective (C.obj n) (hg _)) h₁ h₃ hD he₁ he₃

/-- The cokernel of a morphism is computed on every level. -/
theorem exact_app_cokernel {X Y : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    Function.Exact (f.app n) ((cokernel.π f).app n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((ShortComplex.cokernelSequence_exact f).map (evaluation _ n))

/-- The tensor product differential has square zero. -/
theorem tensorDifferential_sq {N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    {d ε : C ⟶ C} {δ : N ⟶ N} (hd : d ≫ d = 0) (hεd : ε ≫ d = -(d ≫ ε)) (hδ : δ ≫ δ = 0) :
    (d ▷ N + ε ⊗ₘ δ) ≫ (d ▷ N + ε ⊗ₘ δ) = 0 := by
  ext1 n
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  exact tensorDifferential_comp_self (R := A.obj n) (C := C.obj n) (M := N.obj n) _ _ _
    (congrArg (fun φ => φ.app n) hd) (congrArg (fun φ => φ.app n) hεd)
    (fun x => ConcreteCategory.congr_hom (congrArg (fun φ => φ.app n) hδ) x) z

/-- A map killed by `δ` commutes the differential of the tensor product to the one of `C`. -/
theorem whiskerLeft_comp_tensorDifferential
    {N' N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (d ε : C ⟶ C) (δ : N ⟶ N)
    (f : N' ⟶ N) (h : f ≫ δ = 0) :
    d ▷ N' ≫ C ◁ f = C ◁ f ≫ (d ▷ N + ε ⊗ₘ δ) := by
  rw [Preadditive.comp_add, whisker_exchange, ← id_tensorHom C f, tensorHom_comp_tensorHom, h,
    tensorHom_zero, add_zero]

/-- A map killing `δ` commutes the differential of the tensor product to the one of `C`. -/
theorem tensorDifferential_comp_whiskerLeft
    {N N' : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (d ε : C ⟶ C) (δ : N ⟶ N)
    (g : N ⟶ N') (h : δ ≫ g = 0) :
    (d ▷ N + ε ⊗ₘ δ) ≫ C ◁ g = C ◁ g ≫ d ▷ N' := by
  rw [Preadditive.add_comp, whisker_exchange, ← id_tensorHom C g, tensorHom_comp_tensorHom, h,
    tensorHom_zero, add_zero]

/-- **Tensor products keep total exactness.** -/
theorem exact_totalMap_tensor
    (C N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (d ε : C ⟶ C) (δ : N ⟶ N)
    (hd : d ≫ d = 0) (hεd : ε ≫ d = -(d ≫ ε)) (hδ : δ ≫ δ = 0)
    (hflat : ∀ n, Module.Flat (A.obj n) (C.obj n))
    (hK : ∀ n, IsKFlat (R := A.obj n) (C := C.obj n) (d.app n) (ε.app n))
    (hC : Function.Exact (totalMap C d) (totalMap C d)) :
    Function.Exact (totalMap (C ⊗ N) (d ▷ N + ε ⊗ₘ δ)) (totalMap (C ⊗ N) (d ▷ N + ε ⊗ₘ δ)) := by
  have hδπ : δ ≫ cokernel.π (kernel.ι δ) = 0 :=
    calc δ ≫ cokernel.π (kernel.ι δ)
        = (kernel.lift δ δ hδ ≫ kernel.ι δ) ≫ cokernel.π (kernel.ι δ) := by
          rw [kernel.lift_ι δ δ hδ]
      _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
  refine exact_totalMap_of_shortExact (kernel.ι δ) (cokernel.π (kernel.ι δ))
    (PresheafOfModules.injective_of_mono _) (fun n => ?_) (PresheafOfModules.surjective_of_epi _)
    hflat ?_ ?_ ?_ (exact_totalMap_whiskerRight d ε hd hK hC _)
    (exact_totalMap_whiskerRight d ε hd hK hC _)
  · exact exact_app_cokernel (kernel.ι δ) n
  · exact whiskerLeft_comp_tensorDifferential d ε δ _ (kernel.condition δ)
  · exact tensorDifferential_comp_whiskerLeft d ε δ _ hδπ
  · exact tensorDifferential_sq hd hεd hδ

end SimplicialDifferential
