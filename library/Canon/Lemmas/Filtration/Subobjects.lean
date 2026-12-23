import Canon.Homology.FiniteFiltration
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Subcomplexes as subobjects

The subobjects of a complex of modules, in the category of complexes, are the families of submodules
that the differentials preserve.  So a finite length filtration of the complex is a finite
decreasing chain of subobjects from the whole complex to zero.

## Main results

* `FilteredComplex.exists_range_arrow_eq`, `FilteredComplex.range_arrow_le_iff`: the subobjects.
* `FilteredComplex.FiniteLengthFiltration.exists_equiv_subobject`: the filtrations.
-/

open CategoryTheory

namespace FilteredComplex

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}
  {K : HomologicalComplex (ModuleCat.{v} R) c}

/-- A subobject lies in another one exactly when its submodules do. -/
theorem range_arrow_le_iff {S T : Subobject K} :
    (∀ i, LinearMap.range (S.arrow.f i).hom ≤ LinearMap.range (T.arrow.f i).hom) ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · have hg (i : ι) : ∃ g : (Subobject.underlying.obj S).X i ⟶ (Subobject.underlying.obj T).X i,
        g ≫ T.arrow.f i = S.arrow.f i := by
      let e := LinearEquiv.ofInjective _
        ((ModuleCat.mono_iff_injective (T.arrow.f i)).1 inferInstance)
      refine ⟨ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ (S.arrow.f i).hom.codRestrict _
        fun x => h i ⟨x, rfl⟩), ?_⟩
      ext x
      exact congrArg Subtype.val (e.apply_symm_apply _)
    choose g hg using hg
    refine Subobject.le_of_comm ⟨g, fun i j _ => ?_⟩ (HomologicalComplex.hom_ext _ _ hg)
    rw [← cancel_mono (T.arrow.f j), Category.assoc, Category.assoc, hg, ← T.arrow.comm,
      ← Category.assoc, hg, S.arrow.comm]
  · rw [← Subobject.ofLE_arrow h, HomologicalComplex.comp_f, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

/-- Every family of submodules that the differentials preserve comes from a subobject. -/
theorem exists_range_arrow_eq (s : ∀ i, Submodule R (K.X i))
    (hs : ∀ i j, (s i).map (K.d i j).hom ≤ s j) :
    ∃ S : Subobject K, ∀ i, LinearMap.range (S.arrow.f i).hom = s i := by
  let L : HomologicalComplex (ModuleCat.{v} R) c :=
    { X i := ModuleCat.of R (s i)
      d i j := ModuleCat.ofHom ((K.d i j).hom.restrict fun x hx => hs i j ⟨x, hx, rfl⟩)
      shape i j h := by
        ext x
        simp [K.shape i j h]
      d_comp_d' i j k _ _ := by
        ext x
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.d_comp_d i j k)) x.1 }
  let f : L ⟶ K := { f i := ModuleCat.ofHom (s i).subtype, comm' i j _ := rfl }
  have : Mono f := HomologicalComplex.mono_of_mono_f f fun i =>
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  refine ⟨Subobject.mk f, fun i => ?_⟩
  have h : (Subobject.mk f).arrow.f i = (Subobject.underlyingIso f).hom.f i ≫ f.f i := by
    rw [← HomologicalComplex.comp_f, Subobject.underlyingIso_hom_comp_eq_mk]
  rw [h, ModuleCat.hom_comp, LinearMap.range_comp, LinearMap.range_eq_top.2
    ((ModuleCat.epi_iff_surjective _).1 inferInstance), Submodule.map_top]
  exact (s i).range_subtype

/-- **Finite length filtrations as chains of subobjects.**  A finite length filtration is a chain of
subobjects of the complex, in the category of complexes, that falls from the whole complex to zero
between two integers. -/
theorem FiniteLengthFiltration.exists_equiv_subobject :
    ∃ e : FiniteLengthFiltration K ≃ {S : (ℤ × ℤ) × (ℤ → Subobject K) //
        S.1.1 ≤ S.1.2 ∧ Antitone S.2 ∧ S.2 S.1.1 = ⊤ ∧ S.2 S.1.2 = ⊥},
      ∀ C, (e C).1.1 = (C.lower, C.upper) ∧
        ∀ k i, LinearMap.range (((e C).1.2 k).arrow.f i).hom = C.term k i := by
  have htop (i : ι) : LinearMap.range ((⊤ : Subobject K).arrow.f i).hom = ⊤ :=
    LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  have hbot (i : ι) : LinearMap.range ((⊥ : Subobject K).arrow.f i).hom = ⊥ := by
    rw [Subobject.bot_arrow]
    exact LinearMap.range_zero
  have heq {S T : Subobject K} (h : ∀ i, LinearMap.range (S.arrow.f i).hom =
      LinearMap.range (T.arrow.f i).hom) : S = T :=
    (range_arrow_le_iff.1 fun i => (h i).le).antisymm (range_arrow_le_iff.1 fun i => (h i).ge)
  choose F hF using fun (C : FiniteLengthFiltration K) (k : ℤ) =>
    exists_range_arrow_eq (C.term k) (C.map_le k)
  refine ⟨{
    toFun C := ⟨((C.lower, C.upper), F C), C.lower_le_upper,
      fun k l h => range_arrow_le_iff.1 fun i => by rw [hF, hF]; exact C.antitone h i,
      heq fun i => by rw [hF, htop, C.term_lower]; rfl,
      heq fun i => by rw [hF, hbot, C.term_upper]; rfl⟩
    invFun S :=
      { lower := S.1.1.1
        upper := S.1.1.2
        lower_le_upper := S.2.1
        term k i := LinearMap.range ((S.1.2 k).arrow.f i).hom
        antitone k l h i := range_arrow_le_iff.2 (S.2.2.1 h) i
        map_le k i j := by
          rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨_, LinearMap.congr_fun
            (congrArg ModuleCat.Hom.hom ((S.1.2 k).arrow.comm i j)).symm x⟩
        term_lower := funext fun i => by rw [S.2.2.2.1]; exact htop i
        term_upper := funext fun i => by rw [S.2.2.2.2]; exact hbot i }
    left_inv C := by
      have h := funext₂ (hF C)
      cases C
      exact (FiniteLengthFiltration.mk.injEq ..).mpr ⟨rfl, rfl, h⟩
    right_inv S := Subtype.ext (Prod.ext rfl (funext fun k => heq fun i => hF _ k i)) },
    fun C => ⟨rfl, hF C⟩⟩

end FilteredComplex
