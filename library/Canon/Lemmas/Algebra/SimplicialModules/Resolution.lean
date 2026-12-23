import Canon.Lemmas.Algebra.SimplicialModules.Contraction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Resolutions by free modules on sums of standard simplices

Every module over a simplicial ring is a quotient of the free module on the sum of the simplices
of its elements, so it has a resolution by such modules.

## Main results

* `SimplicialDifferential.exact_resolutionMap` and `surjective_resolutionMap_zero`: the
  resolution is exact on every level.
-/

universe u

open CategoryTheory Opposite Simplicial Limits PresheafOfModules

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}

/-- The free module on the simplices of the elements of `M`. -/
noncomputable abbrev cover (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  freeOn (simplices fun e : Σ k : ℕ, M.obj (op ⦋k⦌) => e.1)

/-- The evaluation of a simplex at its element. -/
noncomputable def coverMap (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    cover M ⟶ M :=
  PresheafOfModules.freeObjDesc
    { app := fun _ => ↾fun x => M.presheaf.map x.2.op x.1.2
      naturality := fun _ _ θ => by
        ext x
        exact ConcreteCategory.congr_hom (M.presheaf.map_comp x.2.op θ) x.1.2 }

/-- Every element is in the image of the free module on its simplices. -/
theorem surjective_coverMap (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
    (n : SimplexCategoryᵒᵖ) : Function.Surjective ((coverMap M).app n) := fun x =>
  ⟨ModuleCat.freeMk (⟨⟨n.unop.len, x⟩, 𝟙 n.unop⟩ :
      (simplices fun e : Σ k : ℕ, M.obj (op ⦋k⦌) => e.1).obj n),
    (ModuleCat.freeDesc_apply _ _).trans (ConcreteCategory.congr_hom (M.presheaf.map_id n) x)⟩

/-- The syzygies of the resolution. -/
noncomputable def syzygy (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    ℕ → PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)
  | 0 => M
  | k + 1 => kernel (coverMap (syzygy M k))

/-- The terms of the resolution, with `M` at the bottom. -/
noncomputable def resolution (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    ℕ → PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)
  | 0 => M
  | k + 1 => cover (syzygy M k)

/-- The maps of the resolution. -/
noncomputable def resolutionMap (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    ∀ k, resolution M (k + 1) ⟶ resolution M k
  | 0 => coverMap M
  | k + 1 => coverMap (syzygy M (k + 1)) ≫ kernel.ι (coverMap (syzygy M k))

/-- The kernel of a morphism is computed on every level. -/
theorem exact_app_kernel {X Y : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    Function.Exact ((kernel.ι f).app n) (f.app n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (((ShortComplex.kernelSequence_exact f)).map (evaluation _ n))

/-- The first map of the resolution is surjective on every level. -/
theorem surjective_resolutionMap_zero
    (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((resolutionMap M 0).app n) :=
  surjective_coverMap M n

/-- The resolution is exact on every level. -/
theorem exact_resolutionMap (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (k : ℕ)
    (n : SimplexCategoryᵒᵖ) :
    Function.Exact ((resolutionMap M (k + 1)).app n) ((resolutionMap M k).app n) := by
  intro x
  have hker := exact_app_kernel (coverMap (syzygy M k)) n x
  constructor
  · intro h
    have h' : (coverMap (syzygy M k)).app n x = 0 := by
      cases k with
      | zero => exact h
      | succ k =>
        exact PresheafOfModules.injective_of_mono (kernel.ι (coverMap (syzygy M k))) n
          (h.trans (map_zero _).symm)
    obtain ⟨u, hu⟩ := hker.1 h'
    obtain ⟨y, hy⟩ := surjective_coverMap (syzygy M (k + 1)) n u
    exact ⟨y, (congrArg ((kernel.ι (coverMap (syzygy M k))).app n) hy).trans hu⟩
  · rintro ⟨y, rfl⟩
    have h' : (coverMap (syzygy M k)).app n ((kernel.ι (coverMap (syzygy M k))).app n
        ((coverMap (syzygy M (k + 1))).app n y)) = 0 :=
      (exact_app_kernel (coverMap (syzygy M k)) n _).2 ⟨_, rfl⟩
    cases k with
    | zero => exact h'
    | succ k =>
      exact (congrArg (fun z => (kernel.ι (coverMap (syzygy M k))).app n z) h').trans
        (map_zero ((kernel.ι (coverMap (syzygy M k))).app n).hom)

end SimplicialDifferential
