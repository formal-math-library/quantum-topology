import Canon.AlgebraicGeometry.Perverse.SpaceDiagram
import Canon.DerivedGeometry.ClassicalStack
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# A sheaf on a diagram of spaces that is not cartesian

For a diagram of spaces indexed by the affine schemes over `ℂ` the nilpotent functions on the
schemes give a sheaf that vanishes over the point, but not over the scheme of the dual numbers.

## Main results

* `ComplementaryLemmas.isZero_nilpotentSheaf`
* `ComplementaryLemmas.not_isZero_nilpotentSheaf`
-/

universe u

open CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

noncomputable section

namespace ComplementaryLemmas

/-- The nilpotent elements of an algebra. -/
def nilpotentElements : CommAlgCat.{0} ℂ ⥤ ModuleCat.{1} (ULift.{1} ℂ) where
  obj A := .of _ (ULift.{1} (nilradical A))
  map f := ModuleCat.ofHom
    { toFun := fun x => ⟨⟨f.hom x.down.1, mem_nilradical.2 (mem_nilradical.1 x.down.2 |>.map f.hom)⟩⟩
      map_add' := fun x y => ULift.ext _ _ (Subtype.ext (map_add f.hom x.down.1 y.down.1))
      map_smul' := fun c x => ULift.ext _ _ (Subtype.ext (map_smul f.hom c.down x.down.1)) }

theorem isZero_nilpotentElements : IsZero (nilpotentElements.obj (.of ℂ ℂ)) :=
  ModuleCat.isZero_of_iff_subsingleton.2 ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ => ULift.ext _ _ (Subtype.ext
    ((mem_nilradical.1 hx).eq_zero.trans (mem_nilradical.1 hy).eq_zero.symm))⟩

/-- The index of the space on which an open subset lies. -/
def DiagramOpen.indexFunctor {D : Type u} [SmallCategory D] (X : D ⥤ TopCat.{u}) :
    DiagramOpen X ⥤ D where
  obj V := V.index
  map f := f.index

/-- The affine scheme of an algebra, as an index. -/
abbrev affineIndex (A : CommAlgCat.{0} ℂ) : (AsSmall.{0} (ClassicalPrestack.base ℂ).obj)ᵒᵖ :=
  op (AsSmall.up.obj A)

variable (X : (AsSmall.{0} (ClassicalPrestack.base ℂ).obj)ᵒᵖ ⥤ TopCat.{1})

/-- The locally constant functions whose values are nilpotent functions on the schemes. -/
def nilpotentSheaf : DiagramSheaf X (ULift.{1} ℂ) :=
  (presheafToSheaf _ _).obj
    ((DiagramOpen.indexFunctor X).op ⋙ unopUnop _ ⋙ AsSmall.down ⋙ nilpotentElements)

/-- It vanishes over the point. -/
theorem isZero_nilpotentSheaf :
    IsZero ((DiagramSheaf.restrict X _ (affineIndex (.of ℂ ℂ))).obj (nilpotentSheaf X)) :=
  (Functor.map_isZero (presheafToSheaf _ _) (Functor.isZero ((DiagramOpen.inclusion X
    (affineIndex (.of ℂ ℂ))).op ⋙ (DiagramOpen.indexFunctor X).op ⋙ unopUnop _ ⋙ AsSmall.down ⋙
      nilpotentElements) fun _ => isZero_nilpotentElements)).of_iso
    (((DiagramOpen.inclusion _ _).pushforwardContinuousSheafificationCompatibility _ _ _).app _).symm

variable {X}

/-- It does not vanish over the scheme of the dual numbers. -/
theorem not_isZero_nilpotentSheaf (y : X.obj (affineIndex (.of ℂ (DualNumber ℂ)))) :
    ¬ IsZero ((DiagramSheaf.restrict X _ (affineIndex (.of ℂ (DualNumber ℂ)))).obj
      (nilpotentSheaf X)) := by
  intro h
  let V : DiagramOpen X := ⟨affineIndex (.of ℂ (DualNumber ℂ)), ⊤⟩
  let x : nilpotentElements.obj (.of ℂ (DualNumber ℂ)) :=
    ⟨DualNumber.eps, mem_nilradical.2 ⟨2, by simp⟩⟩
  have h₁ : Subsingleton ((nilpotentSheaf X).obj.obj (op V)) := ⟨fun s t => by
    have h₀ := congrArg (fun f => f.hom.app (op ⊤)) (h.eq_of_src (𝟙 _) 0)
    exact (ConcreteCategory.congr_hom h₀ s).trans (ConcreteCategory.congr_hom h₀ t).symm⟩
  have h₂ := Presheaf.equalizerSieve_mem (DiagramOpen.grothendieckTopology X)
    (toSheafify (DiagramOpen.grothendieckTopology X) ((DiagramOpen.indexFunctor X).op ⋙ unopUnop _ ⋙
      AsSmall.down ⋙ nilpotentElements)) (X := op V) x 0 (h₁.elim _ _)
  obtain ⟨_, _, -, h₃⟩ := h₂ y trivial
  have h₄ : x = 0 := h₃
  exact one_ne_zero (congrArg (fun y => TrivSqZeroExt.snd (ULift.down y).1) h₄)

/-- It is not cartesian. -/
theorem not_isCartesian_nilpotentSheaf (y : X.obj (affineIndex (.of ℂ (DualNumber ℂ)))) :
    ¬ (nilpotentSheaf X).IsCartesian := fun h => by
  let f : affineIndex (.of ℂ (DualNumber ℂ)) ⟶ affineIndex (.of ℂ ℂ) :=
    ((AsSmall.up.{0, 1, 0} (C := (ClassicalPrestack.base ℂ).obj)).map
      (CommAlgCat.ofHom (Algebra.ofId ℂ (DualNumber ℂ)))).op
  exact not_isZero_nilpotentSheaf y ((Functor.map_isZero (TopCat.Sheaf.pullback _ (X.map f))
    (isZero_nilpotentSheaf X)).of_iso (@asIso _ _ _ _ _ (h f)).symm)

end ComplementaryLemmas
