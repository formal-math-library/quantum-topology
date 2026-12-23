import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

/-!
# Complexes with cohomology in a class of objects

For a class `S` of objects of an abelian category closed under kernels, cokernels and extensions,
the objects of the derived category whose cohomology lies in `S` form a triangulated subcategory,
and so do the bounded ones among them. The second fact reduces “an exact functor preserves
bounded complexes with cohomology in `S`” to single objects of `S`.

## Main results

* `DerivedCategory.homologyIn`: the objects with all cohomology in `S`.
* `DerivedCategory.boundedHomologyIn_obj_of_single`: preservation is checked on single objects.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated ZeroObject

universe w w' v v' u u'

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The objects all of whose cohomology objects lie in `S`. -/
def homologyIn (S : ObjectProperty C) : ObjectProperty (DerivedCategory C) :=
  fun X => ∀ i, S ((homologyFunctor C i).obj X)

variable (S : ObjectProperty C)

instance [S.IsClosedUnderIsomorphisms] : (homologyIn S).IsClosedUnderIsomorphisms where
  of_iso e h i := S.prop_of_iso ((homologyFunctor C i).mapIso e) (h i)

instance [S.IsClosedUnderIsomorphisms] [S.ContainsZero] [S.IsClosedUnderKernels]
    [S.IsClosedUnderCokernels] [S.IsClosedUnderExtensions] : (homologyIn S).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun i =>
    S.prop_of_isZero ((homologyFunctor C i).map_isZero (isZero_zero _))⟩
  isStableUnderShiftBy n :=
    { le_shift := fun X h i => S.prop_of_iso
        ((((homologyFunctor C 0).shiftIso n i (n + i) rfl).app X).symm) (h (n + i)) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun i => by
    have e₁ := HomologySequence.exact₁ T hT (i - 1) i (by omega)
    have e₂ := HomologySequence.exact₂ T hT i
    have e₃ := HomologySequence.exact₃ T hT i (i + 1) rfl
    let δ₀ := HomologySequence.δ T (i - 1) i (by omega)
    let δ₁ := HomologySequence.δ T i (i + 1) rfl
    let φ : cokernel δ₀ ⟶ (homologyFunctor C i).obj T.obj₂ :=
      cokernel.desc δ₀ _ (HomologySequence.δ_comp T hT (i - 1) i (by omega))
    let ψ : (homologyFunctor C i).obj T.obj₂ ⟶ kernel δ₁ :=
      kernel.lift δ₁ _ (HomologySequence.comp_δ T hT i (i + 1) rfl)
    have hφ : Mono φ := e₁.mono_cokernelDesc
    have hψ : Epi ψ := e₃.epi_kernelLift
    have hz : φ ≫ ψ = 0 := by
      ext
      simp [φ, ψ, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT]
    have hz' : φ ≫ (homologyFunctor C i).map T.mor₂ = 0 := by
      ext
      simp [φ, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT]
    let S₀ := ShortComplex.mk ((homologyFunctor C i).map T.mor₁)
      ((homologyFunctor C i).map T.mor₂)
      (by simp [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT])
    let S₁ := ShortComplex.mk φ _ hz'
    let S₂ := ShortComplex.mk φ ψ hz
    let a : S₀ ⟶ S₁ :=
      { τ₁ := cokernel.π δ₀, τ₂ := 𝟙 _, τ₃ := 𝟙 _
        comm₁₂ := by simp [S₀, S₁, φ]
        comm₂₃ := by simp [S₀, S₁] }
    let b : S₂ ⟶ S₁ :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι δ₁
        comm₁₂ := by simp [S₁, S₂]
        comm₂₃ := by simp [S₁, S₂, ψ] }
    have : Epi a.τ₁ := inferInstanceAs (Epi (cokernel.π δ₀))
    have : Mono b.τ₃ := inferInstanceAs (Mono (kernel.ι δ₁))
    have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 _))
    have : Epi b.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have hex : S₂.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).2
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).1 e₂)
    exact S.prop_X₂_of_shortExact
      (ShortComplex.ShortExact.mk' hex hφ hψ)
      (S.prop_cokernel δ₀ (h₃ _) (h₁ _))
      (S.prop_kernel δ₁ (h₃ _) (h₁ _))

/-- The bounded objects with cohomology in `S`. -/
abbrev boundedHomologyIn (S : ObjectProperty C) : ObjectProperty (DerivedCategory C) :=
  TStructure.t.bounded ⊓ homologyIn S

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

/-- An exact functor maps bounded objects with cohomology in `S` to bounded objects with
cohomology in `S'` as soon as it does so for the members of `S` in each degree. -/
theorem boundedHomologyIn_obj_of_single (F : DerivedCategory C ⥤ DerivedCategory D)
    [F.CommShift ℤ] [F.IsTriangulated] [S.IsClosedUnderIsomorphisms] (S' : ObjectProperty D)
    [S'.IsClosedUnderIsomorphisms] [S'.ContainsZero] [S'.IsClosedUnderKernels]
    [S'.IsClosedUnderCokernels] [S'.IsClosedUnderExtensions]
    (h : ∀ (n : ℤ) (Y : C), S Y → boundedHomologyIn S' (F.obj ((singleFunctor C n).obj Y)))
    {X : DerivedCategory C} (hX : boundedHomologyIn S X) : boundedHomologyIn S' (F.obj X) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hX
  exact prop_of_homology_mem ((boundedHomologyIn S').inverseImage F) S h X a b fun i _ _ => hH i

end DerivedCategory
