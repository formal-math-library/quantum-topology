import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensions of the cohomology of a cone

If a morphism is zero on the cohomology in degrees `n` and `n + 1`, the cohomology in degree `n` of
its cone has the sum of the dimensions of the two ends. So a cone that is smaller than this forces
the morphism to be non-zero. In the comparison of the invariant of Cautis and Kamnitzer with
Khovanov homology this shows that no edge of the cube of resolutions is zero.

## Main results

* `CategoryTheory.Pretriangulated.finrank_obj₃_of_map_eq_zero`
* `CategoryTheory.Pretriangulated.exists_map_ne_zero_of_finrank_obj₃_ne`
-/

universe v u v' u' w w'

namespace CategoryTheory.Pretriangulated

open Category Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type u'} [Category.{v'} A] [Abelian A] {k : Type w} [DivisionRing k]
  (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]
  (G : A ⥤ ModuleCat.{w'} k) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- If the first map of a triangle is zero on the cohomology in two adjacent degrees, the
dimension of the cohomology of the third object is the sum of the two others. -/
theorem finrank_obj₃_of_map_eq_zero (T : Triangle C) (hT : T ∈ distTriang C) (n n' : ℤ)
    (h : n + 1 = n') [Module.Finite k (G.obj ((F.shift n).obj T.obj₃))]
    (h₀ : G.map ((F.shift n).map T.mor₁) = 0) (h₁ : G.map ((F.shift n').map T.mor₁) = 0) :
    Module.finrank k (G.obj ((F.shift n).obj T.obj₃)) =
      Module.finrank k (G.obj ((F.shift n).obj T.obj₂)) +
        Module.finrank k (G.obj ((F.shift n').obj T.obj₁)) := by
  have e₂ : LinearMap.range (G.map ((F.shift n).map T.mor₁)).hom =
      LinearMap.ker (G.map ((F.shift n).map T.mor₂)).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      ((F.homologySequence_exact₂ T hT n).map G)
  have e₃ : LinearMap.range (G.map ((F.shift n).map T.mor₂)).hom =
      LinearMap.ker (G.map (F.homologySequenceδ T n n' h)).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      ((F.homologySequence_exact₃ T hT n n' h).map G)
  have e₁ : LinearMap.range (G.map (F.homologySequenceδ T n n' h)).hom =
      LinearMap.ker (G.map ((F.shift n').map T.mor₁)).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      ((F.homologySequence_exact₁ T hT n n' h).map G)
  rw [h₀, ModuleCat.hom_zero, LinearMap.range_zero] at e₂
  rw [h₁, ModuleCat.hom_zero, LinearMap.ker_zero] at e₁
  have h3 := LinearMap.finrank_range_add_finrank_ker
    (G.map (F.homologySequenceδ T n n' h)).hom
  rw [e₁, ← e₃, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 e₂.symm),
    finrank_top] at h3
  omega

/-- A cone of another dimension forces the morphism to be non-zero on cohomology. -/
theorem exists_map_ne_zero_of_finrank_obj₃_ne (T : Triangle C) (hT : T ∈ distTriang C) (n n' : ℤ)
    (h : n + 1 = n') [Module.Finite k (G.obj ((F.shift n).obj T.obj₃))]
    (hne : Module.finrank k (G.obj ((F.shift n).obj T.obj₃)) ≠
      Module.finrank k (G.obj ((F.shift n).obj T.obj₂)) +
        Module.finrank k (G.obj ((F.shift n').obj T.obj₁))) :
    G.map ((F.shift n).map T.mor₁) ≠ 0 ∨ G.map ((F.shift n').map T.mor₁) ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hne (finrank_obj₃_of_map_eq_zero F G T hT n n' h hc.1 hc.2)

end CategoryTheory.Pretriangulated
