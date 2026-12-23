/-
Morphisms from shifted regular bimodules are invariant under Morita equivalence.
-/
import Canon.Lemmas.Bimod.HalfBraidingShiftTensor
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Morita invariance of the morphisms from shifted regular bimodules

If two algebras `R`, `S` are Morita equivalent through bimodules `M`, `N`, then for all objects
`U`, `V` with half-braidings the bimodule maps `U ⊗ R ⊗ V ⟶ R` and `U ⊗ S ⊗ V ⟶ S` form
isomorphic modules (`Bimod.nonempty_linearEquiv_shift_regular_hom`).  For `U`, `V` simple objects
of a modular category with the half-braidings given by the braiding and its inverse, this is
the Morita invariance of the matrix of dimensions that gives the torus partition function of a
special symmetric Frobenius algebra.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [Preadditive C] [MonoidalPreadditive C]
  (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A linear functor that is bijective on morphisms, followed by a change of source and target
along isomorphisms, gives a linear bijection of morphisms. -/
theorem nonempty_linearEquiv_of_map {R S R' S' : Mon C} (F : Bimod R S ⥤ Bimod R' S')
    [F.Additive] [F.Linear k] {X Y : Bimod R S} {X' Y' : Bimod R' S'}
    (hF : Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)))
    (e : F.obj X ≅ X') (e' : F.obj Y ≅ Y') : Nonempty ((X ⟶ Y) ≃ₗ[k] (X' ⟶ Y')) := by
  refine ⟨LinearEquiv.ofBijective
    { toFun := fun f => e.inv ≫ F.map f ≫ e'.hom
      map_add' := fun f g => by simp
      map_smul' := fun r f => by simp } ?_⟩
  exact (e.homCongr e').bijective.comp hF

/-- **Morita invariance.** If bimodules `M`, `N` exhibit two algebras as Morita equivalent, the
morphisms from the shifted regular bimodules to the regular bimodules correspond linearly. -/
theorem nonempty_linearEquiv_shift_regular_hom {R S : Mon C} (M : Bimod R S) (N : Bimod S R)
    (e : Nonempty (M.tensorBimod N ≅ regular R)) (e' : Nonempty (N.tensorBimod M ≅ regular S))
    (U V : Center C) :
    Nonempty ((shift U V (regular R) ⟶ regular R) ≃ₗ[k] (shift U V (regular S) ⟶ regular S)) := by
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := e'
  obtain ⟨i⟩ := nonempty_shift_regular_tensorBimod_iso M U V
  obtain ⟨j⟩ := nonempty_tensorBimod_shift_regular_iso M U V
  obtain ⟨f⟩ := nonempty_linearEquiv_of_map k (tensorRightFunctor M R)
    (bijective_map_tensorRightFunctor M N e e' R (shift U V (regular R)) (regular R))
    i (leftUnitorBimod M)
  obtain ⟨g⟩ := nonempty_linearEquiv_of_map k (tensorLeftFunctor M S)
    (bijective_map_tensorLeftFunctor M N e e' S (shift U V (regular S)) (regular S))
    j (rightUnitorBimod M)
  exact ⟨f.trans g.symm⟩

/-- The dimensions of the spaces of morphisms from the shifted regular bimodules to the regular
bimodules agree for Morita equivalent algebras. -/
theorem finrank_shift_regular_hom_eq {R S : Mon C} (M : Bimod R S) (N : Bimod S R)
    (e : Nonempty (M.tensorBimod N ≅ regular R)) (e' : Nonempty (N.tensorBimod M ≅ regular S))
    (U V : Center C) :
    Module.finrank k (shift U V (regular R) ⟶ regular R) =
      Module.finrank k (shift U V (regular S) ⟶ regular S) :=
  (nonempty_linearEquiv_shift_regular_hom k M N e e' U V).elim LinearEquiv.finrank_eq

end Bimod
