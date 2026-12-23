import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Maps out of the top cohomology of a complex

A complex maps to a single object with its top cohomology.  So a map out of the top cohomology comes
from a map of complexes.

## Main results

* `DerivedCategory.exists_isIso_homology_single`: the top cohomology.
* `DerivedCategory.exists_map_singleFunctor_of_isLE`: the map of complexes.
* `DerivedCategory.exists_forall_smul_eq_zero`: the cohomology of its target.
-/

universe w v u

open CategoryTheory Limits Pretriangulated

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **The top cohomology of a complex** is that of a single object to which the complex maps. -/
theorem exists_isIso_homology_single (L : DerivedCategory C) (n : ℤ) [L.IsLE n] :
    ∃ (A : C) (f : L ⟶ (singleFunctor C n).obj A), IsIso ((homologyFunctor C n).map f) := by
  obtain ⟨X, Y, hX, hY, a, g, b, hT⟩ := TStructure.t.exists_triangle L (n - 1) n (by lia)
  let T := Triangle.mk a g b
  have h₀ (i : ℤ) (hi : n ≤ i) : IsZero ((homologyFunctor C i).obj X) :=
    (isLE_iff X (n - 1)).1 ⟨hX⟩ i (by lia)
  have : Y.IsGE n := ⟨hY⟩
  have : Y.IsLE n := (isLE_iff _ _).2 fun i hi =>
    (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
      ((isZero_of_isLE L n i hi).eq_of_src _ _) ((h₀ (i + 1) (by lia)).eq_of_tgt _ _)
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y n
  let H := homologyFunctor C n
  have : Mono (H.map g) := (HomologySequence.mono_homologyMap_mor₂_iff T hT n).2
    ((h₀ n le_rfl).eq_of_src _ _)
  have : Epi (H.map g) := (HomologySequence.epi_homologyMap_mor₂_iff T hT n (n + 1) rfl).2
    ((h₀ (n + 1) (by lia)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (H.map g)
  exact ⟨A, g ≫ e.hom, by rw [Functor.map_comp]; infer_instance⟩

/-- **A map out of the top cohomology of a complex** comes from a map of complexes. -/
theorem exists_map_singleFunctor_of_isLE {L : DerivedCategory C} [L.IsLE 0] {A : C}
    (r : (homologyFunctor C 0).obj L ⟶ A) : ∃ f : L ⟶ (singleFunctor C 0).obj A,
      (homologyFunctor C 0).map f ≫ (singleFunctorCompHomologyFunctorIso C 0).hom.app A = r := by
  obtain ⟨M, f, _⟩ := exists_isIso_homology_single L 0
  let H := homologyFunctor C 0
  let j := singleFunctorCompHomologyFunctorIso C 0
  refine ⟨f ≫ (singleFunctor C 0).map (j.inv.app M ≫ inv (H.map f) ≫ r), ?_⟩
  have h := j.hom.naturality (j.inv.app M ≫ inv (H.map f) ≫ r)
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (H.map f ≫ ·) h).trans ?_
  simp [H, j]

/-- The cohomology of a complex with one module is killed by what kills the module. -/
theorem exists_forall_smul_eq_zero {D : Type u} [Ring D] [HasDerivedCategory.{w} (ModuleCat.{v} D)]
    {L : DerivedCategory (ModuleCat.{v} D)} {Q : ModuleCat.{v} D}
    (j : L ≅ (singleFunctor (ModuleCat.{v} D) 0).obj Q) {S : ℕ → Set D}
    (hS : ∀ q : Q, ∃ r, ∀ a ∈ S r, a • q = 0) (i : ℤ)
    (q : (homologyFunctor (ModuleCat.{v} D) i).obj L) : ∃ r, ∀ a ∈ S r, a • q = 0 := by
  obtain rfl | hi := eq_or_ne i 0
  · let e := (homologyFunctor (ModuleCat.{v} D) 0).mapIso j ≪≫
      (singleFunctorCompHomologyFunctorIso (ModuleCat.{v} D) 0).app Q
    obtain ⟨r, hr⟩ := hS (e.hom.hom q)
    refine ⟨r, fun a ha => (ModuleCat.mono_iff_injective e.hom).1 inferInstance ?_⟩
    exact (map_smul e.hom.hom a q).trans ((hr a ha).trans (map_zero e.hom.hom).symm)
  · have : L.IsGE 0 := TStructure.t.isGE_of_iso j.symm 0
    have : L.IsLE 0 := TStructure.t.isLE_of_iso j.symm 0
    have h : IsZero ((homologyFunctor (ModuleCat.{v} D) i).obj L) := by
      obtain hi | hi := lt_or_gt_of_ne hi
      · exact isZero_of_isGE L 0 i hi
      · exact isZero_of_isLE L 0 i hi
    have := ModuleCat.subsingleton_of_isZero h
    exact ⟨0, fun a _ => Subsingleton.elim _ _⟩

end DerivedCategory
