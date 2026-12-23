import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityCat.LocalizationNerve

/-!
# Categorical equivalences reflect homotopies of edges

A categorical equivalence from a quasicategory is faithful on homotopy categories, so edges with
homotopic images are homotopic.

## Main results

* `ComplementaryLemmas.LittleCubesTower.faithful_hoFunctor_map`: the functor of homotopy categories.
* `ComplementaryLemmas.LittleCubesTower.nonempty_compStruct_of_map`: homotopic edges.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open SimplicialCategory SSet

noncomputable section

namespace ComplementaryLemmas.LittleCubesTower

variable {X Y : SSet.{u}} {f : X ⟶ Y}

/-- A categorical equivalence is faithful on homotopy categories. -/
theorem faithful_hoFunctor_map (hf : SSet.IsCategoricalEquivalence f) :
    (hoFunctor.map f).toFunctor.Faithful := by
  obtain ⟨P, ⟨hP⟩⟩ : ∃ P : SSet.{u}, Nonempty (Limits.IsTerminal P) :=
    ⟨_, ⟨stdSimplex.isTerminalObj₀⟩⟩
  have hE := hf P
  let c : ∀ Z : SSet.{u}, Z ⟶ sHom P Z := fun Z => curry (snd P Z)
  let r : sHom P X ⟶ X := lift (hP.from _) (𝟙 _) ≫ (ihom.ev P).app X
  have hr : c X ≫ r = 𝟙 X := by
    have h : lift (hP.from X) (𝟙 X) ≫ P ◁ c X = c X ≫ lift (hP.from _) (𝟙 _) :=
      CartesianMonoidalCategory.hom_ext _ _ (hP.hom_ext _ _) (by simp)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ihom.ev P).app X) h.symm).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (lift_snd (hP.from X) (𝟙 X)))
    exact congrArg (lift (hP.from X) (𝟙 X) ≫ ·) (uncurry_curry (snd P X))
  have hw : f ≫ c Y = c X ≫ eHomWhiskerLeft SSet P f := by
    refine (curry_natural_left _ _).symm.trans (Eq.trans ?_ (curry_natural_right (snd P X) f))
    rw [whiskerLeft_snd]
  have hc : (hoFunctor.map (c X)).toFunctor.Faithful := by
    have : (hoFunctor.map (c X)).toFunctor ⋙ (hoFunctor.map r).toFunctor = 𝟭 _ := by
      rw [← Cat.Hom.comp_toFunctor, ← Functor.map_comp, hr, CategoryTheory.Functor.map_id]
      rfl
    exact Functor.Faithful.of_comp_eq this
  have h : (hoFunctor.map f).toFunctor ⋙ (hoFunctor.map (c Y)).toFunctor =
      (hoFunctor.map (c X)).toFunctor ⋙ hoEHomMap P f := by
    rw [hoEHomMap, ← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← Functor.map_comp,
      ← Functor.map_comp, hw]
  have : ((hoFunctor.map (c X)).toFunctor ⋙ hoEHomMap P f).Faithful := inferInstance
  exact Functor.Faithful.of_comp_eq h

/-- Edges of a quasicategory are homotopic when their images under a categorical equivalence are
homotopic. -/
theorem nonempty_compStruct_of_map [Quasicategory X] (hf : SSet.IsCategoricalEquivalence f)
    {x y : X _⦋0⦌} {e e' : SSet.Edge x y}
    (s : SSet.Edge.CompStruct (e.map f) (SSet.Edge.id _) (e'.map f)) :
    Nonempty (SSet.Edge.CompStruct e (SSet.Edge.id y) e') := by
  have := faithful_hoFunctor_map hf
  have h : Truncated.HomotopyCategory.homMk (e.map f).toTruncated =
      Truncated.HomotopyCategory.homMk (e'.map f).toTruncated := by
    have h₁ := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
    have h₂ := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Y) (f.app _ y)
    exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h₂.symm)).trans h₁
  have h' : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated :=
    (hoFunctor.map f).toFunctor.map_injective h
  obtain ⟨t⟩ := InfinityCat.homotopicL_of_homMk_eq h'
  exact ⟨SSet.Edge.CompStruct.ofTruncated t⟩

end ComplementaryLemmas.LittleCubesTower

end
