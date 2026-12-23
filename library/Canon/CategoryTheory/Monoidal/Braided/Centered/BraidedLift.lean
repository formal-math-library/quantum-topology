import Canon.CategoryTheory.Monoidal.Braided.Centered.ModuleCategory

/-!
# Central algebras from braided functors

A braided functor `F : A ⥤ C` between braided tensor categories makes `C` an algebra over `A`:
the central structure on `F` is given by the braiding of `C`.
-/

universe w v u

namespace CategoryTheory.Pr

open Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [CommRing k] {A C : Pr.{w, v, u} k} [MonoidalCategory A]
  [BraidedCategory A] [IsTensorCategory k A] [MonoidalCategory C] [BraidedCategory C]
  [IsTensorCategory k C]

/-- The `A`-central structure on a braided tensor category `C` given by a braided tensor functor
`F : A ⥤ C`, with half-braiding the braiding `β_ (F a) c` of `C`.

See more: brochier-jordan-snyder-dualizability p.34-35 -/
@[simps functor]
noncomputable def CentralAlgebraStructure.ofBraided (F : A ⥤ C) [F.Braided] [F.Additive]
    [F.Linear k] [PreservesColimitsOfSize.{v, v} F] : CentralAlgebraStructure A C where
  functor := F ⋙ Center.ofBraided C
  map_braiding a b := by
    ext
    simp only [Functor.comp_map, Center.ofBraided_map_f, Center.comp_f,
      Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, Center.ofBraided_μ_f,
      Center.ofBraided_δ_f, Functor.map_braiding, Category.assoc]
    erw [Category.id_comp, Category.id_comp]
    rfl
  additive := inferInstanceAs F.Additive
  linear := inferInstanceAs (F.Linear k)
  preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{v, v} F)

theorem CentralAlgebraStructure.ofBraided_halfBraiding (F : A ⥤ C) [F.Braided] [F.Additive]
    [F.Linear k] [PreservesColimitsOfSize.{v, v} F] (X : A) (Y : C) :
    (((ofBraided F).functor.obj X).2.β Y).hom = (β_ (F.obj X) Y).hom :=
  rfl

theorem CentralAlgebraStructure.ofBraided_isRightModuleCategory (F : A ⥤ C) [F.Braided]
    [F.Additive] [F.Linear k] [PreservesColimitsOfSize.{v, v} F] :
    IsRightModuleCategory k A (centralModule C (ofBraided F).functor) :=
  (ofBraided F).isRightModuleCategory

theorem CentralAlgebraStructure.ofBraided_isLeftModuleCategory (F : A ⥤ C) [F.Braided]
    [F.Additive] [F.Linear k] [PreservesColimitsOfSize.{v, v} F] :
    IsLeftModuleCategory k A (centralModule C (ofBraided F).functor) :=
  (ofBraided F).isLeftModuleCategory

end CategoryTheory.Pr
