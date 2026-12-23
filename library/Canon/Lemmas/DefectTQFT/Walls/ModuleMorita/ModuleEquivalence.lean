/-
Equivalences in the bicategory of module categories.
-/
import Canon.DefectTQFT.ModuleCategory.Bicategory
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.TensorCat.ModuleEquivalent
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Equivalences of linear module categories

* `DefectTQFT.Walls.nonempty_equivalence_iff_isModuleEquivalent`: two linear module categories
  are equivalent in their bicategory exactly when a linear module functor between them is an
  equivalence of categories.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.OplaxLeftLinear

namespace DefectTQFT.Walls

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Equivalence in the bicategory of module categories is equivalence of module categories. -/
theorem nonempty_equivalence_iff_isModuleEquivalent (M N : LinearModuleCat.{w, v, u} k C) :
    Nonempty (Bicategory.Equivalence M N) ↔
      TensorCat.IsModuleEquivalent k C M.carrier N.carrier := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.hom.functor, e.hom.leftLinear, e.hom.additive, e.hom.linear, ?_⟩
    exact (CategoryTheory.Equivalence.mk e.hom.functor e.inv.functor
      { hom := e.unit.hom.1
        inv := e.unit.inv.1
        hom_inv_id := congrArg Subtype.val e.unit.hom_inv_id
        inv_hom_id := congrArg Subtype.val e.unit.inv_hom_id }
      { hom := e.counit.hom.1
        inv := e.counit.inv.1
        hom_inv_id := congrArg Subtype.val e.counit.hom_inv_id
        inv_hom_id := congrArg Subtype.val e.counit.inv_hom_id }).isEquivalence_functor
  · rintro ⟨F, hF, hadd, hlin, heq⟩
    let e := F.asEquivalence
    have : e.functor.LeftLinear C := hF
    let : e.inverse.LeftLinear C := TensorCat.inverseLeftLinear (C := C) e
    have : e.functor.Linear k := hlin
    have : e.functor.Additive := hadd
    have : e.inverse.Additive := e.inverse_additive
    have : e.inverse.Linear k := e.inverseLinear k
    let P : LinearModuleCat.Hom M N := { functor := e.functor }
    let Q : LinearModuleCat.Hom N M := { functor := e.inverse }
    have hu : e.unit.IsLeftModuleTransformation C
        (G := (P.comp Q).functor) (F := (LinearModuleCat.Hom.id M).functor) := fun c m => by
      change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ e.unit.app m =
        e.unit.app (c ⊙ₗ m) ≫ e.inverse.map (δₗ e.functor c m) ≫
          δₗ e.inverse c (e.functor.obj m)
      rw [TensorCat.unit_comp_map_δₗ_comp_δₗ_inverse]
      exact Category.id_comp _
    have hc : e.counit.IsLeftModuleTransformation C
        (F := (Q.comp P).functor) (G := (LinearModuleCat.Hom.id N).functor) := fun c m => by
      change (e.functor.map (δₗ e.inverse c m) ≫ δₗ e.functor c (e.inverse.obj m)) ≫
          c ⊴ₗ e.counit.app m = e.counit.app (c ⊙ₗ m) ≫ 𝟙 _
      rw [Category.assoc, TensorCat.map_δₗ_inverse_comp_counit]
      exact (Category.comp_id _).symm
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (a := M) (b := N) (f := P) (g := Q)
      (LinearModuleCat.Hom.isoMk (F := LinearModuleCat.Hom.id M) (G := P.comp Q) e.unitIso hu)
      (LinearModuleCat.Hom.isoMk (F := Q.comp P) (G := LinearModuleCat.Hom.id N) e.counitIso hc)⟩

end DefectTQFT.Walls
