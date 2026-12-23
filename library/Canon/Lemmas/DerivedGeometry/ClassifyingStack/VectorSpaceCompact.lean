import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# Finite-dimensional spaces are compact in the derived category of vector spaces

Cohomology is faithful on the derived category of vector spaces, so a map out of a
finite-dimensional space in one degree into a coproduct only meets finitely many summands.

## Main results

* `DerivedCategory.factorsFiniteSums_single_of_finite`: such an object is compact.
* `DerivedCategory.finite_homology_of_factorsFiniteSums`: compact objects have finite-dimensional
  total cohomology.
-/

open CategoryTheory Limits Triangulated.CompactThick

universe w u

noncomputable section

namespace DerivedCategory

variable {k : Type u} [Field k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- Maps in the derived category of vector spaces are determined by cohomology. -/
theorem hom_ext_of_homology {X Y : DerivedCategory (ModuleCat.{u} k)} {f g : X ⟶ Y}
    (h : ∀ n, (homologyFunctor _ n).map f = (homologyFunctor _ n).map g) : f = g := by
  have := ModuleCat.splitMonoCategory.{u, u} k
  have := isEquivalence_gradedHomologyFunctor (ModuleCat.{u} k)
  exact (gradedHomologyFunctor (ModuleCat.{u} k)).map_injective (funext h)

/-- A finite-dimensional space in one degree is compact in the derived category. -/
theorem factorsFiniteSums_single_of_finite (W : ModuleCat.{u} k) [Module.Finite k W] (n : ℤ) :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} k)) ((singleFunctor _ n).obj W) := by
  intro J Y _ f
  classical
  let H := homologyFunctor (ModuleCat.{u} k) n
  let hc : IsColimit (Cofan.mk (H.obj (∐ Y)) fun j => H.map (Sigma.ι Y j)) :=
    isColimitMapCoconeCofanMkEquiv H Y _ (isColimitOfPreserves H (coproductIsCoproduct Y))
  let p : Submodule k (H.obj (∐ Y)) := ⨆ j, LinearMap.range (H.map (Sigma.ι Y j)).hom
  have hp : p = ⊤ := by
    have h₀ : ModuleCat.ofHom p.mkQ = 0 := Cofan.IsColimit.hom_ext hc _ _ fun j => by
      ext v
      exact (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ v))
    refine Submodule.eq_top_iff'.2 fun v => (Submodule.Quotient.mk_eq_zero p).1 ?_
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₀) v
  have : Module.Finite k (H.obj ((singleFunctor _ n).obj W)) :=
    Module.Finite.equiv ((homologyFunctorFactors (ModuleCat.{u} k) n).app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj W) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n W).toLinearEquiv.symm
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := k) (M := H.obj ((singleFunctor _ n).obj W))
  choose s hs using fun v => Submodule.mem_iSup_iff_exists_finset.1
    (show (H.map f).hom v ∈ p from hp ▸ Submodule.mem_top)
  refine ⟨t.biUnion s, hom_ext_of_homology fun m => ?_⟩
  by_cases hm : m = n
  · subst hm
    refine ModuleCat.hom_ext (LinearMap.ext_on ht fun v hv => ?_)
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    suffices ∀ y ∈ ⨆ j ∈ s v, LinearMap.range (H.map (Sigma.ι Y j)).hom,
        (H.map (sigmaRestrict Y (t.biUnion s))).hom y = y from this _ (hs v)
    intro y hy
    have hle : (⨆ j ∈ s v, LinearMap.range (H.map (Sigma.ι Y j)).hom) ≤
        LinearMap.eqLocus (H.map (sigmaRestrict Y (t.biUnion s))).hom LinearMap.id :=
      iSup₂_le fun j hj => by
        rintro _ ⟨z, rfl⟩
        have e : H.map (Sigma.ι Y j) ≫ H.map (sigmaRestrict Y (t.biUnion s)) =
            H.map (Sigma.ι Y j) := by
          rw [← H.map_comp, ι_sigmaRestrict_of_mem Y (Finset.mem_biUnion.2 ⟨v, hv, hj⟩)]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) z
    exact hle hy
  · exact IsZero.eq_of_src (IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology _ n W m hm)
      ((homologyFunctorFactors (ModuleCat.{u} k) m).app
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj W))) _ _

/-- A compact object of the derived category of vector spaces has finite-dimensional total
cohomology. -/
theorem finite_homology_of_factorsFiniteSums (X : DerivedCategory (ModuleCat.{u} k))
    (hX : factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} k)) X) :
    {n : ℤ | ¬ IsZero ((homologyFunctor (ModuleCat.{u} k) n).obj X)}.Finite ∧
      ∀ n, Module.Finite k ((homologyFunctor (ModuleCat.{u} k) n).obj X) := by
  classical
  let B (n : ℤ) := Module.Free.chooseBasis k ((homologyFunctor (ModuleCat.{u} k) n).obj X)
  let J : Type u := Σ n : ℤ, Module.Free.ChooseBasisIndex k ((homologyFunctor (ModuleCat.{u} k) n).obj X)
  let Y (j : J) : DerivedCategory (ModuleCat.{u} k) :=
    (singleFunctor _ j.1).obj (ModuleCat.of k k)
  let e (j : J) : (homologyFunctor (ModuleCat.{u} k) j.1).obj (Y j) ≅ ModuleCat.of k k :=
    (homologyFunctorFactors (ModuleCat.{u} k) j.1).app _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) j.1 _
  let v (j : J) : (homologyFunctor (ModuleCat.{u} k) j.1).obj (Y j) := (e j).inv.hom (1 : k)
  let φ (n : ℤ) : (homologyFunctor (ModuleCat.{u} k) n).obj X ⟶ (homologyFunctor (ModuleCat.{u} k) n).obj (∐ Y) :=
    ModuleCat.ofHom ((B n).constr k fun b =>
      ((homologyFunctor (ModuleCat.{u} k) n).map (Sigma.ι Y ⟨n, b⟩)).hom (v ⟨n, b⟩))
  have := ModuleCat.splitMonoCategory.{u, u} k
  have := isEquivalence_gradedHomologyFunctor (ModuleCat.{u} k)
  obtain ⟨f, hf⟩ : ∃ f : X ⟶ ∐ Y, (gradedHomologyFunctor (ModuleCat.{u} k)).map f = φ :=
    (gradedHomologyFunctor (ModuleCat.{u} k)).map_surjective φ
  obtain ⟨s, hs⟩ := hX Y f
  have hmem : ∀ j : J, j ∈ s := fun j => by
    by_contra hj
    have hφ : (homologyFunctor (ModuleCat.{u} k) j.1).map f = φ j.1 := congrFun hf j.1
    have hfix : ((homologyFunctor (ModuleCat.{u} k) j.1).map (sigmaRestrict Y s)).hom ((φ j.1).hom (B j.1 j.2)) =
        (φ j.1).hom (B j.1 j.2) := by
      rw [← hφ, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, hs]
    have hval : (φ j.1).hom (B j.1 j.2) =
        ((homologyFunctor (ModuleCat.{u} k) j.1).map (Sigma.ι Y j)).hom (v j) :=
      (B j.1).constr_basis k _ j.2
    rw [hval, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
      ι_sigmaRestrict_of_notMem Y hj, Functor.map_zero] at hfix
    have hv : v j = 0 := by
      have : ((homologyFunctor (ModuleCat.{u} k) j.1).map (sigmaProj Y j)).hom
          (((homologyFunctor (ModuleCat.{u} k) j.1).map (Sigma.ι Y j)).hom (v j)) = v j := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
          ι_sigmaProj_self, CategoryTheory.Functor.map_id]
        rfl
      rw [← this, ← hfix]
      simp
    have : (1 : k) = 0 := by
      have h₁ := congrArg (e j).hom.hom hv
      rw [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id] at h₁
      exact h₁
    exact one_ne_zero this
  refine ⟨(s.image Sigma.fst).finite_toSet.subset fun n hn => ?_, fun n => ?_⟩
  · obtain ⟨b⟩ : Nonempty (Module.Free.ChooseBasisIndex k ((homologyFunctor (ModuleCat.{u} k) n).obj X)) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : Subsingleton ((homologyFunctor (ModuleCat.{u} k) n).obj X) := (B n).repr.toEquiv.subsingleton
      exact hn (ModuleCat.isZero_of_subsingleton _)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨n, b⟩, hmem _, rfl⟩)
  · have : Finite (Module.Free.ChooseBasisIndex k ((homologyFunctor (ModuleCat.{u} k) n).obj X)) :=
      Finite.of_injective (fun b => (⟨⟨n, b⟩, hmem _⟩ : s)) fun a b h =>
        eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2
    exact Module.Finite.of_basis (B n)

end DerivedCategory
