import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalCycles
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses

/-!
# The crystal of one connection as a section

One module with connection gives a coCartesian section over the points of finite type in one
position, whose values are its crystal.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.crystalSection W`: the section;
* `DerivedGeometry.DeRhamLine.value_crystalSection`: its values.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The coCartesian sections over the points of finite type in one position. -/
abbrev lineSections : SSet.{u + 1} :=
  (sectionsAt (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) :
    SSet.{u + 1})

variable (W : ConnectionModule (lineDerivation k))

/-- The section of one module with connection lies in one position. -/
theorem connectionSections_single_mem :
    (connectionSections k).app (op ⦋0⦌)
        (nerveEquiv.symm ((ConnectionModule.single (lineDerivation k)).obj W)) ∈
      (sectionsAt (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)).obj (op ⦋0⦌) := by
  refine (vertex_mem_fibre_iff _ _ _).2 ?_
  refine ((NatTrans.comp_app_apply (connectionSections k) (coCartesianSectionsProj _ _) _ _).symm.trans
    (congrArg (fun f : nerve (ConnectionTuples (lineDerivation k)) ⟶ NFin.{u + 1} =>
      f.app (op ⦋0⦌) _) (connectionSections_proj k))).trans (ComposableArrows.ext₀ rfl)

/-- The crystal of one module with connection, as a coCartesian section. -/
def crystalSection : (lineSections k) _⦋0⦌ :=
  ⟨_, connectionSections_single_mem W⟩

/-- **The values of the section are the crystal.** -/
theorem value_crystalSection :
    sectionsAt.value (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) (crystalSection W) =
      nerveMap ((finitePoints k).ι ⋙ crystalFunctor W) ≫ SemifreeTuples.toFamily k := by
  let s := (ConnectionModule.single (lineDerivation k)).obj W
  let v : (nerve (ConnectionTuples (lineDerivation k))) _⦋0⦌ := nerveEquiv.symm s
  have hι : SSet.const (crystalSection W) ≫
      (sectionsAt (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)).ι =
      (SSet.const v : nerve (finitePoints k).FullSubcategory ⟶ _) ≫ connectionSections k := by
    rw [SSet.const_comp, SSet.const_comp]
    rfl
  have h : lift (𝟙 (nerve (finitePoints k).FullSubcategory)) (SSet.const v) ≫ pointTuplePairs k =
      nerveMap ((finitePoints k).ι ⋙ CategoryTheory.Prod.sectL (LinePoint k) s) := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
    exact Prod.ext rfl rfl
  rw [sectionsAt.value, sectionsAt.family, InfinityCat.sectionFamily, lift_whiskerLeft_assoc, hι,
    ← lift_whiskerLeft_assoc, ← MonoidalClosed.uncurry_natural_left,
    uncurry_connectionSections, ← Category.assoc, h]
  rfl

end DerivedGeometry.DeRhamLine
