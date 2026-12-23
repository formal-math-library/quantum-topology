import Canon.Lemmas.Homology.AugmentedResolution
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exactness of augmented resolutions

If a faithful exact functor, for instance forgetting an action, sends the augmentation naturally
to a split epimorphism, the augmented resolution is exact, and so is its image under every exact
functor.  For `B ⊗_k -` on `B`-modules this says that the bar resolution is a resolution and that
tensoring it with a flat module computes the tensor product.

## Main results

* `AugmentedResolution.exactAt_map_cochain_of_split`
* `AugmentedResolution.acyclic_cochain`
* `AugmentedResolution.acyclic_map_cochain`
-/

universe v u v' u' v'' u''

open CategoryTheory Limits

namespace AugmentedResolution

variable {V : Type u} [Category.{v} V] [Abelian V] {G : V ⥤ V} [G.Additive] (I Z : V)
  {W : Type u'} [Category.{v'} W] [Abelian W] (U : V ⥤ W) [U.Additive]
  [U.PreservesHomology] [U.Faithful]

omit [U.PreservesHomology] [U.Faithful] in
/-- A split augmentation after an additive functor makes the image of the resolution exact. -/
theorem exactAt_map_cochain_of_split (hZ : IsZero Z) (ε : G ⟶ 𝟭 V)
    (s : ∀ X, U.obj X ⟶ U.obj (G.obj X))
    (hnat : ∀ {X Y : V} (f : X ⟶ Y), U.map f ≫ s Y = s X ≫ U.map (G.map f))
    (hs : ∀ X, s X ≫ U.map (ε.app X) = 𝟙 (U.obj X)) (n : ℤ) :
    ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cochain I Z ε)).ExactAt n := by
  obtain ⟨h, hh⟩ := isContractibleOn_cochain I Z U hZ ε s hnat hs
  have hid : 𝟙 ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cochain I Z ε)) =
      Homotopy.nullHomotopicMap' fun i j _ => h i j := by
    refine HomologicalComplex.hom_ext _ _ fun i => (hh i (Set.mem_univ i)).symm.trans ?_
    rw [Homotopy.nullHomotopicMap_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp),
      Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp)]
  have hzero : HomologicalComplex.homologyMap
      (𝟙 ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cochain I Z ε))) n = 0 := by
    rw [hid, (Homotopy.nullHomotopy' _).homologyMap_eq, HomologicalComplex.homologyMap_zero]
  rwa [HomologicalComplex.homologyMap_id, ← IsZero.iff_id_eq_zero,
    ← HomologicalComplex.exactAt_iff_isZero_homology] at hzero

/-- A split augmentation after a faithful exact functor makes the resolution exact. -/
theorem acyclic_cochain (hZ : IsZero Z) (ε : G ⟶ 𝟭 V) (s : ∀ X, U.obj X ⟶ U.obj (G.obj X))
    (hnat : ∀ {X Y : V} (f : X ⟶ Y), U.map f ≫ s Y = s X ≫ U.map (G.map f))
    (hs : ∀ X, s X ≫ U.map (ε.app X) = 𝟙 (U.obj X)) : (cochain I Z ε).Acyclic := fun n =>
  (ShortComplex.exact_map_iff_of_faithful _ U).1
    (exactAt_map_cochain_of_split I Z U hZ ε s hnat hs n)

variable {T : Type u''} [Category.{v''} T] [Abelian T] (F : V ⥤ T) [F.Additive]
  [F.PreservesHomology]

/-- An exact functor keeps the resolution exact. -/
theorem acyclic_map_cochain (hZ : IsZero Z) (ε : G ⟶ 𝟭 V) (s : ∀ X, U.obj X ⟶ U.obj (G.obj X))
    (hnat : ∀ {X Y : V} (f : X ⟶ Y), U.map f ≫ s Y = s X ≫ U.map (G.map f))
    (hs : ∀ X, s X ≫ U.map (ε.app X) = 𝟙 (U.obj X)) :
    ((F.mapHomologicalComplex _).obj (cochain I Z ε)).Acyclic := fun n =>
  (acyclic_cochain I Z U hZ ε s hnat hs n).map F

end AugmentedResolution
