/-
Tensor products of flat resolutions with a module.
-/
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.BaseChange
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Tensor products of flat resolutions with a module

For a flat resolution `F` of a module `M` over a commutative ring, the cohomology of `F ⊗ L` does
not depend on `F`.  It is `M ⊗ L` in degree zero, and vanishes elsewhere if `L` or `M` is flat, or
if `M = M₀ ⧸ e M₀` with this known for `M₀` and with `e` regular on `M₀` and on `M₀ ⊗ L`.  So
derived tensor products of modules cut out by such sequences are the ordinary ones.

## Main definitions and results

* `CochainComplex.quasiIso_map_tensorRight`: quasi-isomorphisms of flat complexes bounded above.
* `CochainComplex.quasiIsoAt_zero_tensorRight`: degree zero.
* `CochainComplex.nonempty_homology_tensorRight_iso`: independence of the resolution.
* `CochainComplex.quasiIso_tensorRight_of_flat_coefficient`,
  `CochainComplex.quasiIso_tensorRight_of_flat`: flat modules.
* `CochainComplex.quasiIso_tensorRight_of_regular`: the quotient by a regular element.
-/

universe u

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace CochainComplex

variable {A : Type u} [CommRing A]

variable {F F' : CochainComplex (ModuleCat.{u} A) ℤ}

/-- Tensoring keeps short exact sequences with flat quotient. -/
theorem shortExact_map_tensorRight (L : ModuleCat.{u} A) {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (h : Module.Flat A S.X₃) : (S.map (tensorRight L)).ShortExact := by
  have hex : Function.Exact S.f S.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  refine ModuleCat.shortComplex_shortExact _
    (rTensor_exact L hex hS.moduleCat_surjective_g) ?_
    (LinearMap.rTensor_surjective L hS.moduleCat_surjective_g)
  exact (LinearMap.lTensor_inj_iff_rTensor_inj L S.f.hom).1
    (LinearMap.lTensor_injective_of_exact_of_flat S.g.hom hS.moduleCat_surjective_g S.f.hom
      hS.moduleCat_injective_f hex L)

/-- A quasi-isomorphism of flat complexes bounded above stays one when tensored with a module. -/
theorem quasiIso_map_tensorRight (b : ℤ) [F.IsStrictlyLE b] [F'.IsStrictlyLE b]
    (hF : ∀ n, Module.Flat A (F.X n)) (hF' : ∀ n, Module.Flat A (F'.X n)) (g : F ⟶ F') [QuasiIso g]
    (L : ModuleCat.{u} A) :
    QuasiIso (((tensorRight L).mapHomologicalComplex _).map g) :=
  quasiIso_map_of_flat _ (fun _ => shortExact_map_tensorRight L) g b hF hF'

/-- The cone of a square of quasi-isomorphisms is mapped by a quasi-isomorphism. -/
theorem quasiIso_mappingConeMap {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{u} A) ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) [QuasiIso a] [QuasiIso b] :
    QuasiIso (mappingCone.map φ₁ φ₂ a b comm) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let Q' := HomotopyCategory.quotient (ModuleCat.{u} A) (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let f := DerivedCategory.Qh.mapTriangle.map
    (mappingCone.trianglehMapOfHomotopy (Homotopy.ofEq comm))
  have hiso {K L : CochainComplex (ModuleCat.{u} A) ℤ} (g : K ⟶ L) :
      IsIso (Q'.map g) ↔ QuasiIso g :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso _) g).trans
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ g)
  have h₁ : IsIso f.hom₁ := (hiso a).2 inferInstance
  have h₂ : IsIso f.hom₂ := (hiso b).2 inferInstance
  rw [mappingCone.map_eq_mapOfHomotopy, ← hiso]
  exact Pretriangulated.isIso₃_of_isIso₁₂ f
    (DerivedCategory.Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished φ₁))
    (DerivedCategory.Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished φ₂))
    h₁ h₂

/-- The terms of a projective resolution are flat. -/
theorem flat_cochainComplex {M : ModuleCat.{u} A} (R : ProjectiveResolution M) (n : ℤ) :
    Module.Flat A (R.cochainComplex.X n) := by
  have h : Projective (R.cochainComplex.X n) := inferInstance
  have : Module.Projective A (R.cochainComplex.X n) :=
    (IsProjective.iff_projective (R.cochainComplex.X n)).2 h
  infer_instance

section Resolution

variable {M : ModuleCat.{u} A}
  (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)

/-- A flat coefficient module. -/
theorem quasiIso_tensorRight_of_flat_coefficient [QuasiIso π] (L : ModuleCat.{u} A)
    [Module.Flat A L] : QuasiIso (((tensorRight L).mapHomologicalComplex _).map π) :=
  have := Functor.preservesHomology_of_map_exact _ (Module.Flat.rTensor_shortComplex_exact L)
  HomologicalComplex.quasiIso_map_of_preservesHomology π _

/-- A resolution of a flat module by flat modules. -/
theorem quasiIso_tensorRight_of_flat [QuasiIso π] [F.IsStrictlyLE 0]
    (hF : ∀ n, Module.Flat A (F.X n)) [Module.Flat A M] (L : ModuleCat.{u} A) :
    QuasiIso (((tensorRight L).mapHomologicalComplex _).map π) := by
  refine quasiIso_map_tensorRight 0 hF (fun n => ?_) π L
  by_cases hn : n = 0
  · subst hn
    exact Module.Flat.of_linearEquiv
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M n hn)
    infer_instance

/-- The last differential of a resolution and the augmentation form an exact sequence. -/
theorem exact_and_surjective_augmentation [F.IsStrictlyLE 0] [QuasiIso π] :
    Function.Exact (F.d (-1) 0) (π.f 0) ∧ Function.Surjective (π.f 0) := by
  have hz : IsZero (F.X 1) := F.isZero_of_isStrictlyLE 0 1 (by omega)
  have hM : IsZero (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M).X (-1)) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  obtain ⟨hs, hi⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff π (-1) 0 1 (by simp)
    (by simp)).1 inferInstance
  have hd1 (x : F.X 0) : F.d 0 1 x = 0 :=
    (ModuleCat.subsingleton_of_isZero hz).elim _ _
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨y, hy⟩ := hi x 0 (hd1 x) (by rw [map_zero]; exact hx)
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    rw [← ConcreteCategory.comp_apply, ← π.comm, ConcreteCategory.comp_apply,
      (ModuleCat.subsingleton_of_isZero hM).elim (π.f (-1) y) 0, map_zero]
  · obtain ⟨x, w, -, hxw⟩ := hs z (by simp)
    exact ⟨x, by rw [hxw, (ModuleCat.subsingleton_of_isZero hM).elim w 0, map_zero, add_zero]⟩

/-- In degree zero the tensor product of a resolution is the tensor product of the module. -/
theorem quasiIsoAt_zero_tensorRight [F.IsStrictlyLE 0] [QuasiIso π] (L : ModuleCat.{u} A) :
    QuasiIsoAt (((tensorRight L).mapHomologicalComplex _).map π) 0 := by
  obtain ⟨hex, hsurj⟩ := exact_and_surjective_augmentation π
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (-1) 0 1 (by simp) (by simp)]
  have hz : IsZero ((tensorRight L).obj (F.X 1)) :=
    (tensorRight L).map_isZero (F.isZero_of_isStrictlyLE 0 1 (by omega))
  have hM : IsZero ((tensorRight L).obj
      (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M).X (-1))) :=
    (tensorRight L).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))
  have hexT := rTensor_exact L hex hsurj
  have hsurjT := LinearMap.rTensor_surjective L hsurj
  refine ⟨fun z _ => ?_, fun x w _ hxw => ?_⟩
  · obtain ⟨x, hx⟩ := hsurjT z
    exact ⟨x, 0, (ModuleCat.subsingleton_of_isZero hz).elim _ _, by
      rw [map_zero, add_zero]
      exact hx.symm⟩
  · obtain ⟨y, hy⟩ := (hexT x).1 (hxw.trans (by
      rw [show w = 0 from (ModuleCat.subsingleton_of_isZero hM).elim _ _]
      exact map_zero _))
    exact ⟨y, hy.symm⟩

/-- A quasi-isomorphism from a projective resolution, compatible in cohomology with the
augmentations. -/
theorem exists_quasiIso_of_resolution [QuasiIso π] (R : ProjectiveResolution M) :
    ∃ g : R.cochainComplex ⟶ F, QuasiIso g ∧ Nonempty (Homotopy (g ≫ π) R.π') := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let q := HomotopyCategory.quotient (ModuleCat.{u} A) (ComplexShape.up ℤ)
  let π₀ : F ⟶ (CochainComplex.singleFunctor _ 0).obj M := π
  have : QuasiIso π₀ := inferInstanceAs (QuasiIso π)
  have : IsIso (DerivedCategory.Qh.map (q.map π₀)) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso _) π₀).2
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ π₀).2 inferInstance)
  let e := asIso (DerivedCategory.Qh.map (q.map π₀))
  obtain ⟨φ, hφ⟩ := (IsKProjective.Qh_map_bijective R.cochainComplex (q.obj F)).2
    (DerivedCategory.Qh.map (q.map R.π') ≫ e.inv)
  obtain ⟨g, rfl⟩ := q.map_surjective φ
  have hg : q.map (g ≫ π₀) = q.map R.π' := by
    refine (IsKProjective.Qh_map_bijective R.cochainComplex _).1 ?_
    rw [Functor.map_comp, Functor.map_comp, hφ, Category.assoc, show e.inv ≫
      DerivedCategory.Qh.map (q.map π₀) = 𝟙 _ from e.inv_hom_id, Category.comp_id]
  let h := HomotopyCategory.homotopyOfEq _ _ hg
  refine ⟨g, ?_, ⟨h⟩⟩
  rw [quasiIso_iff]
  intro i
  have : QuasiIsoAt (g ≫ π) i := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    show IsIso (HomologicalComplex.homologyMap (g ≫ π₀) i)
    rw [h.homologyMap_eq i]
    exact (quasiIsoAt_iff_isIso_homologyMap R.π' i).1 inferInstance
  exact quasiIsoAt_of_comp_right g π i

/-- **Independence of the resolution.** -/
theorem nonempty_homology_tensorRight_iso [QuasiIso π] [F.IsStrictlyLE 0] [F'.IsStrictlyLE 0]
    (hF : ∀ n, Module.Flat A (F.X n)) (hF' : ∀ n, Module.Flat A (F'.X n))
    (π' : F' ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M) [QuasiIso π']
    (L : ModuleCat.{u} A) (n : ℤ) :
    Nonempty ((((tensorRight L).mapHomologicalComplex _).obj F).homology n ≅
      (((tensorRight L).mapHomologicalComplex _).obj F').homology n) := by
  let R := projectiveResolution M
  obtain ⟨g, hg, -⟩ := exists_quasiIso_of_resolution π R
  obtain ⟨g', hg', -⟩ := exists_quasiIso_of_resolution π' R
  have hR (n : ℤ) : Module.Flat A (R.cochainComplex.X n) := flat_cochainComplex R n
  have := (quasiIso_map_tensorRight 0 hR hF g L).quasiIsoAt n
  have := (quasiIso_map_tensorRight 0 hR hF' g' L).quasiIsoAt n
  exact ⟨(isoOfQuasiIsoAt (((tensorRight L).mapHomologicalComplex _).map g) n).symm ≪≫
    isoOfQuasiIsoAt (((tensorRight L).mapHomologicalComplex _).map g') n⟩

/-- The tensor products of two resolutions compute `M ⊗ L` together. -/
theorem quasiIso_tensorRight_of_resolution [QuasiIso π] [F.IsStrictlyLE 0] [F'.IsStrictlyLE 0]
    (hF : ∀ n, Module.Flat A (F.X n)) (hF' : ∀ n, Module.Flat A (F'.X n))
    (π' : F' ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M) [QuasiIso π']
    {L : ModuleCat.{u} A}
    (h : ∀ n, n ≠ 0 → (((tensorRight L).mapHomologicalComplex _).obj F).ExactAt n) :
    QuasiIso (((tensorRight L).mapHomologicalComplex _).map π') := by
  rw [quasiIso_iff]
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · exact quasiIsoAt_zero_tensorRight π' L
  obtain ⟨e⟩ := nonempty_homology_tensorRight_iso π hF hF' π' L n
  have h₁ : (((tensorRight L).mapHomologicalComplex _).obj F').ExactAt n := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h n hn)).of_iso e.symm
  rw [quasiIsoAt_iff_exactAt _ _ h₁]
  exact ShortComplex.exact_of_isZero_X₂ _
    ((tensorRight L).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn))

end Resolution

/-- **The quotient by a regular element.** If `e` is regular on `M₀` and on `M₀ ⊗ L`, and the
tensor product with `L` of a flat resolution of `M₀` is `M₀ ⊗ L`, then so it is for `M₀ ⧸ e M₀`. -/
theorem quasiIso_tensorRight_of_regular {e : A} {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (e₁₂ : S.X₁ ≅ S.X₂) (he : S.f = e • e₁₂.hom) {L : ModuleCat.{u} A}
    (hreg : IsSMulRegular ↑((tensorRight L).obj S.X₁) e)
    [F.IsStrictlyLE 0] (hF : ∀ n, Module.Flat A (F.X n))
    (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj S.X₁) [QuasiIso π]
    [QuasiIso (((tensorRight L).mapHomologicalComplex _).map π)]
    [F'.IsStrictlyLE 0] (hF' : ∀ n, Module.Flat A (F'.X n))
    (π' : F' ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj S.X₃) [QuasiIso π'] :
    QuasiIso (((tensorRight L).mapHomologicalComplex _).map π') := by
  let single := HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0
  let π₂ : F ⟶ single.obj S.X₂ := π ≫ single.map e₁₂.hom
  have hcomm : (e • 𝟙 F) ≫ π₂ = π ≫ single.map S.f := by
    rw [he, show single.map (e • e₁₂.hom) = e • single.map e₁₂.hom from
      HomologicalComplex.hom_ext _ _ fun i => by
        by_cases hi : i = 0
        · subst hi; simp [single, HomologicalComplex.single_map_f_self]
        · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi).eq_of_src _ _]
    simp [π₂]
  let C := mappingCone (e • 𝟙 F)
  have : C.IsStrictlyLE 0 := by
    rw [isStrictlyLE_iff]
    intro i hi
    refine IsZero.of_iso ?_ (HomologicalComplex.homotopyCofiber.XIsoBiprod (e • 𝟙 F) i (i + 1) rfl)
    exact biprod_isZero_iff _ _ |>.2
      ⟨F.isZero_of_isStrictlyLE 0 _ (by omega), F.isZero_of_isStrictlyLE 0 _ hi⟩
  have hC (i : ℤ) : Module.Flat A (C.X i) := by
    have := hF (i + 1)
    have := hF i
    have : Module.Flat A (F.X (i + 1) × F.X i) := Module.Flat.prod_of_flat
    exact Module.Flat.of_linearEquiv
      ((HomologicalComplex.homotopyCofiber.XIsoBiprod (e • 𝟙 F) i (i + 1) rfl) ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv
  let a := mappingCone.map (e • 𝟙 F) (single.map S.f) π π₂ hcomm
  have : QuasiIso a := quasiIso_mappingConeMap _ _ _ _ _
  have hsingle : (S.map single).ShortExact := hS.map_of_exact single
  let d : mappingCone (single.map S.f) ⟶ single.obj S.X₃ :=
    mappingCone.descShortComplex (S.map single)
  have : QuasiIso d := mappingCone.quasiIso_descShortComplex hsingle
  refine quasiIso_tensorRight_of_resolution
    (F := C) (a ≫ d) (hF := hC) (hF' := hF') (π' := π') fun n hn => ?_
  -- the cone over the tensor products is the quotient as well
  let T := tensorRight L
  let Φ := T.mapHomologicalComplex (ComplexShape.up ℤ)
  have : QuasiIso (Φ.map π₂) := by
    have := quasiIso_of_isIso (Φ.map (single.map e₁₂.hom))
    rw [Functor.map_comp]
    exact quasiIso_comp _ _
  have hcommT : Φ.map (e • 𝟙 F) ≫ Φ.map π₂ = Φ.map π ≫ Φ.map (single.map S.f) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
  let aT := mappingCone.map (Φ.map (e • 𝟙 F)) (Φ.map (single.map S.f)) (Φ.map π) (Φ.map π₂) hcommT
  have : QuasiIso aT := quasiIso_mappingConeMap _ _ _ _ _
  have hST : ((S.map single).map Φ).ShortExact := by
    have hinj : Function.Injective (LinearMap.rTensor L S.f.hom) := by
      rw [he, ModuleCat.hom_smul, LinearMap.rTensor_smul]
      intro x y h
      rw [LinearMap.smul_apply, LinearMap.smul_apply, ← map_smul, ← map_smul] at h
      exact hreg ((LinearEquiv.rTensor L e₁₂.toLinearEquiv).injective h)
    have hTS : (S.map T).ShortExact := ModuleCat.shortComplex_shortExact _
      (rTensor_exact L ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
        hS.moduleCat_surjective_g) hinj (LinearMap.rTensor_surjective L hS.moduleCat_surjective_g)
    exact ShortComplex.shortExact_of_iso
      (S.mapNatIso (HomologicalComplex.singleMapHomologicalComplex T (ComplexShape.up ℤ) 0)).symm
      (hTS.map_of_exact single)
  let dT : mappingCone (Φ.map (single.map S.f)) ⟶ Φ.obj (single.obj S.X₃) :=
    mappingCone.descShortComplex ((S.map single).map Φ)
  have : QuasiIso dT := mappingCone.quasiIso_descShortComplex hST
  have hX : ((Φ.obj (single.obj S.X₃))).ExactAt n :=
    ShortComplex.exact_of_isZero_X₂ _
      (T.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn))
  exact ((exactAt_iff_of_quasiIsoAt (aT ≫ dT) n).2 hX).of_iso
      (mappingCone.mapHomologicalComplexIso (e • 𝟙 F) T).symm

end CochainComplex
