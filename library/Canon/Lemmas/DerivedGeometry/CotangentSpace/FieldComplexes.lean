import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Complexes of vector spaces are fibrant

Over a field an acyclic complex is contractible and every module is injective, so every complex
is fibrant.

## Main results

* `DerivedGeometry.exists_linearMap_comp_comp_eq`: generalised inverses of linear maps.
* `DerivedGeometry.nonempty_homotopy_id_zero_of_acyclic`.
* `DerivedGeometry.isFibrantComplex_of_isField`.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace DerivedGeometry

variable {K : Type u} [CommRing K] (hK : IsField K)

include hK

/-- A linear map of vector spaces has a generalised inverse. -/
theorem exists_linearMap_comp_comp_eq {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) : ∃ g : W →ₗ[K] V, f ∘ₗ g ∘ₗ f = f := by
  let := hK.toField
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := LinearMap.exists_extend s
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  have hgx : g (f x) = s (f.rangeRestrict x) := LinearMap.congr_fun hg (f.rangeRestrict x)
  have hsx : f.rangeRestrict (s (f.rangeRestrict x)) = f.rangeRestrict x :=
    LinearMap.congr_fun hs _
  simpa [hgx] using congrArg Subtype.val hsx

/-- An acyclic complex of vector spaces is contractible. -/
theorem nonempty_homotopy_id_zero_of_acyclic {C : CochainComplex (ModuleCat.{u} K) ℤ}
    (hC : C.Acyclic) : Nonempty (Homotopy (𝟙 C) 0) := by
  choose g hg using fun i j => exists_linearMap_comp_comp_eq hK (C.d i j).hom
  let G : ∀ i j, C.X j ⟶ C.X i := fun i j => ModuleCat.ofHom (g i j)
  let π : ∀ i, C.X i ⟶ C.X i := fun i => G (i - 1) i ≫ C.d (i - 1) i
  have hπ : ∀ i, C.d i (i + 1) ≫ G i (i + 1) ≫ π i =
      C.d i (i + 1) ≫ G i (i + 1) + π i - 𝟙 (C.X i) := fun i => by
    ext x
    have hx : (C.d i (i + 1)).hom (x - g i (i + 1) ((C.d i (i + 1)).hom x)) = 0 := by
      have := LinearMap.congr_fun (hg i (i + 1)) x
      simp only [LinearMap.comp_apply] at this
      rw [map_sub, this, sub_self]
    have hex := hC i
    rw [C.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hex
    obtain ⟨y, hy⟩ := hex _ hx
    have h' : (π i).hom (x - g i (i + 1) ((C.d i (i + 1)).hom x)) =
        x - g i (i + 1) ((C.d i (i + 1)).hom x) := by
      rw [← hy]
      exact LinearMap.congr_fun (hg (i - 1) i) y
    rw [map_sub] at h'
    change (π i).hom (g i (i + 1) ((C.d i (i + 1)).hom x)) =
      g i (i + 1) ((C.d i (i + 1)).hom x) + (π i).hom x - x
    linear_combination (norm := abel) -h'
  refine ⟨{ hom := fun i j => if j + 1 = i then G j i ≫ (𝟙 _ - π j) else 0
            zero := fun i j h => if_neg h
            comm := fun i => ?_ }⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1),
    if_pos rfl, if_pos (sub_add_cancel i 1), Category.assoc, Preadditive.sub_comp,
    Category.id_comp, Category.assoc (G (i - 1 - 1) (i - 1)), C.d_comp_d, comp_zero, sub_zero,
    Preadditive.comp_sub, Category.comp_id, Preadditive.comp_sub, hπ i,
    HomologicalComplex.id_f, HomologicalComplex.zero_f_apply]
  abel

/-- Over a field every chain complex of modules is fibrant. -/
theorem isFibrantComplex_of_isField (M : ChainComplex (ModuleCat.{u} K) ℤ) :
    InfinityCat.IsFibrantComplex (ModuleCat.{u} K) M := by
  rw [InfinityCat.isFibrantComplex_iff_isKInjective]
  refine ⟨⟨fun {C} f hC => ?_⟩, fun n => ?_⟩
  · obtain ⟨h⟩ := nonempty_homotopy_id_zero_of_acyclic hK hC
    exact ⟨((Homotopy.ofEq (by simp)).trans (h.compRight f)).trans (Homotopy.ofEq (by simp))⟩
  · let := hK.toField
    refine ⟨fun {X Y} g f hf => ?_⟩
    obtain ⟨l, hl⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective f).1 hf))
    exact ⟨ModuleCat.ofHom l ≫ g, ModuleCat.hom_ext (by
      change g.hom ∘ₗ l ∘ₗ f.hom = g.hom
      rw [hl, LinearMap.comp_id])⟩

end DerivedGeometry
