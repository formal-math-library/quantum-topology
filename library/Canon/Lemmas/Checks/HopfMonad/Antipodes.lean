/-
Antipodes of a bimonad are the natural families that give the duals of its modules.
-/
import Canon.Lemmas.CategoryTheory.BimonadAutonomy

/-!
# Antipodes and duals of modules

Bruguières and Virelizier define a left antipode of a bimonad `T` by two equations, and state that
it is what the modules need in order to have left duals: the dual of `(M, r)` is
`(∨M, s_M T(∨r))`, with the evaluation and the coevaluation of `M`. Here a natural family
`s_X : T(∨TX) ⟶ ∨X` is shown to satisfy the two equations exactly when the evaluation and the
coevaluation of every module are linear for that action, and antipodes are shown to exist exactly
when the modules have duals. The source's formulas for `s μ` and `s η` follow.

The source's left dual `∨X` is Mathlib's right dual `Xᘁ`.

## Main statements

* `Checks.HopfMonad.exists_leftAntipode_iff`, `Checks.HopfMonad.exists_rightAntipode_iff`: a
  natural family is an antipode exactly when the evaluation and the coevaluation of every module
  are linear.
* `Checks.HopfMonad.nonempty_leftAntipode_iff`, `Checks.HopfMonad.nonempty_rightAntipode_iff`:
  there is an antipode exactly when the modules have duals.
* `Checks.HopfMonad.leftAntipode_unit`, `Checks.HopfMonad.leftAntipode_mul`,
  `Checks.HopfMonad.rightAntipode_unit`, `Checks.HopfMonad.rightAntipode_mul`: the source's
  formulas for the composites with the unit and the multiplication.
-/

universe v u

namespace Checks.HopfMonad

open CategoryTheory MonoidalCategory Monad

open Functor.OplaxMonoidal (δ δ_natural_left_assoc δ_natural_right_assoc)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : Monad C} [T.toFunctor.OplaxMonoidal]

section Left

variable [RightRigidCategory C]

omit [T.toFunctor.OplaxMonoidal] in
/-- For a natural family `s` the action `s_{TX} T(∨μ_X)` of a free module gives `s_X` back. -/
theorem free_dualAction_unit {s : ∀ X : C, T.obj (T.obj X)ᘁ ⟶ Xᘁ}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), T.map (rightAdjointMate (T.map f)) ≫ s X =
      s Y ≫ rightAdjointMate f) (X : C) :
    T.map (rightAdjointMate (T.μ.app X)) ≫ s (T.obj X) ≫ rightAdjointMate (T.η.app X) = s X := by
  have h : rightAdjointMate (T.μ.app X) ≫ rightAdjointMate (T.map (T.η.app X)) =
      𝟙 ((T.obj X)ᘁ : C) := by
    rw [← comp_rightAdjointMate, T.right_unit]
    exact rightAdjointMate_id
  refine ((T.map _) ≫= (hs (T.η.app X)).symm).trans ?_
  erw [← T.map_comp_assoc, h, T.map_id, Category.id_comp]
  rfl

/-- A natural family `s_X : T(∨TX) ⟶ ∨X` is a left antipode exactly when the evaluation and the
coevaluation of every module `(M, r)` are linear for the action `s_M T(∨r)` on `∨M`. -/
theorem exists_leftAntipode_iff {s : ∀ X : C, T.obj (T.obj X)ᘁ ⟶ Xᘁ}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), T.map (rightAdjointMate (T.map f)) ≫ s X =
      s Y ≫ rightAdjointMate f) :
    (∃ t : T.LeftAntipode, t.app = s) ↔ ∀ M : T.Algebra,
      δ T.toFunctor (M.Aᘁ : C) M.A ≫ ((T.map (rightAdjointMate M.a) ≫ s M.A) ⊗ₘ M.a) ≫
          ε_ M.A (M.Aᘁ : C) =
        T.map (ε_ M.A (M.Aᘁ : C)) ≫ Functor.OplaxMonoidal.η T.toFunctor ∧
      T.map (η_ M.A (M.Aᘁ : C)) ≫ δ T.toFunctor M.A (M.Aᘁ : C) ≫
          (M.a ⊗ₘ (T.map (rightAdjointMate M.a) ≫ s M.A)) =
        Functor.OplaxMonoidal.η T.toFunctor ≫ η_ M.A (M.Aᘁ : C) := by
  constructor
  · rintro ⟨t, rfl⟩ M
    exact ⟨t.dualAction_evaluation M, t.dualAction_coevaluation M⟩
  · intro h
    refine ⟨⟨s, fun X => ?_, fun X => ?_, hs⟩, rfl⟩
    · have h₁ : δ T.toFunctor ((T.obj X)ᘁ : C) (T.obj X) ≫
            ((T.map (rightAdjointMate (T.μ.app X)) ≫ s (T.obj X)) ⊗ₘ T.μ.app X) ≫
              ε_ (T.obj X) ((T.obj X)ᘁ : C) =
          T.map (ε_ (T.obj X) ((T.obj X)ᘁ : C)) ≫ Functor.OplaxMonoidal.η T.toFunctor :=
        (h (T.free.obj X)).1
      have e : rightAdjointMate (T.η.app X) ▷ X ≫ ε_ X (Xᘁ : C) =
          ((T.obj X)ᘁ : C) ◁ T.η.app X ≫ ε_ (T.obj X) ((T.obj X)ᘁ : C) :=
        rightAdjointMate_comp_evaluation (T.η.app X)
      erw [e]
      rw [T.map_comp, Category.assoc, ← h₁, ← δ_natural_right_assoc,
        whiskerLeft_comp_tensorHom_assoc, T.right_unit]
      exact (δ _ _ _) ≫= (eq_whisker (tensorHom_id _ _) _)
    · have h₂ : T.map (η_ (T.obj X) ((T.obj X)ᘁ : C)) ≫ δ T.toFunctor (T.obj X) ((T.obj X)ᘁ : C) ≫
            (T.μ.app X ⊗ₘ (T.map (rightAdjointMate (T.μ.app X)) ≫ s (T.obj X))) =
          Functor.OplaxMonoidal.η T.toFunctor ≫ η_ (T.obj X) ((T.obj X)ᘁ : C) :=
        (h (T.free.obj X)).2
      have e : η_ X (Xᘁ : C) ≫ T.η.app X ▷ (Xᘁ : C) = η_ (T.obj X) ((T.obj X)ᘁ : C) ≫
          T.obj X ◁ (rightAdjointMate (T.η.app X) : ((T.obj X)ᘁ : C) ⟶ (Xᘁ : C)) :=
        (coevaluation_comp_rightAdjointMate (T.η.app X)).symm
      refine (whisker_eq (Functor.OplaxMonoidal.η T.toFunctor) e).trans ?_
      rw [← reassoc_of% h₂, tensorHom_comp_whiskerLeft, Category.assoc, free_dualAction_unit hs]

variable [T.IsBimonad]

/-- The source's formula `s^l_X η_{∨TX} = ∨η_X`. -/
theorem leftAntipode_unit (t : T.LeftAntipode) (X : C) :
    T.η.app ((T.obj X)ᘁ : C) ≫ t.app X = rightAdjointMate (T.η.app X) := by
  have h : T.η.app ((T.obj X)ᘁ : C) ≫ T.map (rightAdjointMate (T.μ.app X)) ≫ t.app (T.obj X) =
      𝟙 ((T.obj X)ᘁ : C) := t.dualAction_unit (T.free.obj X)
  rw [← free_dualAction_unit t.naturality X]
  refine Eq.trans ?_ ((eq_whisker h (rightAdjointMate (T.η.app X))).trans (Category.id_comp _))
  simp only [Category.assoc]

/-- The source's formula `s^l_X μ_{∨TX} = s^l_X T(s^l_{TX}) T²(∨μ_X)`. -/
theorem leftAntipode_mul (t : T.LeftAntipode) (X : C) :
    T.μ.app ((T.obj X)ᘁ : C) ≫ t.app X =
      T.map (T.map (rightAdjointMate (T.μ.app X))) ≫ T.map (t.app (T.obj X)) ≫ t.app X := by
  have h : T.μ.app ((T.obj X)ᘁ : C) ≫ T.map (rightAdjointMate (T.μ.app X)) ≫ t.app (T.obj X) =
      T.map (T.map (rightAdjointMate (T.μ.app X)) ≫ t.app (T.obj X)) ≫
        T.map (rightAdjointMate (T.μ.app X)) ≫ t.app (T.obj X) :=
    t.dualAction_assoc (T.free.obj X)
  have h' := eq_whisker h (rightAdjointMate (T.η.app X))
  simp only [Category.assoc, T.map_comp] at h'
  erw [free_dualAction_unit t.naturality X] at h'
  exact h'

/-- A bimonad on a category with left duals has a left antipode exactly when its modules have left
duals. -/
theorem nonempty_leftAntipode_iff :
    Nonempty T.LeftAntipode ↔
      Nonempty (@RightRigidCategory T.Algebra _ Algebra.monoidalCategory) :=
  ⟨fun ⟨t⟩ => t.nonempty_rightRigidCategory, fun h =>
    T.nonempty_leftAntipode fun X Y => T.isIso_leftFusion_of_rightRigid h X Y⟩

end Left

section Right

variable [LeftRigidCategory C]

omit [T.toFunctor.OplaxMonoidal] in
/-- For a natural family `s` the action `s_{TX} T(μ_X∨)` of a free module gives `s_X` back. -/
theorem free_dualAction_unit' {s : ∀ X : C, T.obj (ᘁ(T.obj X)) ⟶ (ᘁX)}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), T.map (leftAdjointMate (T.map f)) ≫ s X =
      s Y ≫ leftAdjointMate f) (X : C) :
    T.map (leftAdjointMate (T.μ.app X)) ≫ s (T.obj X) ≫ leftAdjointMate (T.η.app X) = s X := by
  have h : leftAdjointMate (T.μ.app X) ≫ leftAdjointMate (T.map (T.η.app X)) =
      𝟙 (ᘁ(T.obj X) : C) := by
    rw [← comp_leftAdjointMate, T.right_unit]
    exact leftAdjointMate_id
  refine ((T.map _) ≫= (hs (T.η.app X)).symm).trans ?_
  erw [← T.map_comp_assoc, h, T.map_id, Category.id_comp]
  rfl

/-- The opposite of a module. -/
abbrev mopModule (M : T.Algebra) : T.mop.Algebra where
  A := MonoidalOpposite.mop M.A
  a := M.a.mop
  unit := Quiver.Hom.unmop_inj M.unit
  assoc := Quiver.Hom.unmop_inj M.assoc

/-- A natural family `s_X : T(TX∨) ⟶ X∨` is a right antipode exactly when the evaluation and the
coevaluation of every module `(M, r)` are linear for the action `s_M T(r∨)` on `M∨`. -/
theorem exists_rightAntipode_iff {s : ∀ X : C, T.obj (ᘁ(T.obj X)) ⟶ (ᘁX)}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), T.map (leftAdjointMate (T.map f)) ≫ s X =
      s Y ≫ leftAdjointMate f) :
    (∃ t : T.RightAntipode, t.app = s) ↔ ∀ M : T.Algebra,
      δ T.toFunctor M.A (ᘁM.A : C) ≫ (M.a ⊗ₘ (T.map (leftAdjointMate M.a) ≫ s M.A)) ≫
          ε_ (ᘁM.A : C) M.A =
        T.map (ε_ (ᘁM.A : C) M.A) ≫ Functor.OplaxMonoidal.η T.toFunctor ∧
      T.map (η_ (ᘁM.A : C) M.A) ≫ δ T.toFunctor (ᘁM.A : C) M.A ≫
          ((T.map (leftAdjointMate M.a) ≫ s M.A) ⊗ₘ M.a) =
        Functor.OplaxMonoidal.η T.toFunctor ≫ η_ (ᘁM.A : C) M.A := by
  constructor
  · rintro ⟨t, rfl⟩ M
    let := MonoidalOpposite.rightRigidCategory C
    have h₁ := congrArg Quiver.Hom.unmop (t.toMop.dualAction_evaluation (mopModule M))
    have h₂ := congrArg Quiver.Hom.unmop (t.toMop.dualAction_coevaluation (mopModule M))
    dsimp only [LeftAntipode.dualAction] at h₁ h₂
    erw [rightAdjointMate_mop M.a] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · intro h
    refine ⟨⟨s, fun X => ?_, fun X => ?_, hs⟩, rfl⟩
    · have h₁ : δ T.toFunctor (T.obj X) (ᘁ(T.obj X) : C) ≫
            (T.μ.app X ⊗ₘ (T.map (leftAdjointMate (T.μ.app X)) ≫ s (T.obj X))) ≫
              ε_ (ᘁ(T.obj X) : C) (T.obj X) =
          T.map (ε_ (ᘁ(T.obj X) : C) (T.obj X)) ≫ Functor.OplaxMonoidal.η T.toFunctor :=
        (h (T.free.obj X)).1
      have e : X ◁ leftAdjointMate (T.η.app X) ≫ ε_ (ᘁX : C) X =
          T.η.app X ▷ (ᘁ(T.obj X) : C) ≫ ε_ (ᘁ(T.obj X) : C) (T.obj X) :=
        leftAdjointMate_comp_evaluation (T.η.app X)
      erw [e]
      rw [T.map_comp, Category.assoc, ← h₁, ← δ_natural_left_assoc,
        whiskerRight_comp_tensorHom_assoc, T.right_unit]
      exact (δ _ _ _) ≫= (eq_whisker (id_tensorHom _ _) _)
    · have h₂ : T.map (η_ (ᘁ(T.obj X) : C) (T.obj X)) ≫ δ T.toFunctor (ᘁ(T.obj X) : C) (T.obj X) ≫
            ((T.map (leftAdjointMate (T.μ.app X)) ≫ s (T.obj X)) ⊗ₘ T.μ.app X) =
          Functor.OplaxMonoidal.η T.toFunctor ≫ η_ (ᘁ(T.obj X) : C) (T.obj X) :=
        (h (T.free.obj X)).2
      have e : η_ (ᘁX : C) X ≫ (ᘁX : C) ◁ T.η.app X = η_ (ᘁ(T.obj X) : C) (T.obj X) ≫
          (leftAdjointMate (T.η.app X) : (ᘁ(T.obj X) : C) ⟶ (ᘁX : C)) ▷ T.obj X :=
        (coevaluation_comp_leftAdjointMate (T.η.app X)).symm
      refine (whisker_eq (Functor.OplaxMonoidal.η T.toFunctor) e).trans ?_
      rw [← reassoc_of% h₂, tensorHom_comp_whiskerRight, Category.assoc, free_dualAction_unit' hs]

variable [T.IsBimonad]

omit [LeftRigidCategory C] in
/-- The opposite of a bimonad is a bimonad. -/
theorem isBimonad_mop : T.mop.IsBimonad where
  unit_δ X Y := Quiver.Hom.unmop_inj (IsBimonad.unit_δ Y.unmop X.unmop)
  unit_counit := Quiver.Hom.unmop_inj IsBimonad.unit_counit
  mul_δ X Y := Quiver.Hom.unmop_inj (IsBimonad.mul_δ Y.unmop X.unmop)
  mul_counit := Quiver.Hom.unmop_inj IsBimonad.mul_counit

/-- The source's formula `s^r_X η_{TX∨} = η_X∨`. -/
theorem rightAntipode_unit (t : T.RightAntipode) (X : C) :
    T.η.app (ᘁ(T.obj X) : C) ≫ t.app X = leftAdjointMate (T.η.app X) := by
  let := MonoidalOpposite.rightRigidCategory C
  have := isBimonad_mop (T := T)
  have h := congrArg Quiver.Hom.unmop (leftAntipode_unit t.toMop (MonoidalOpposite.mop X))
  erw [rightAdjointMate_mop (T.η.app X)] at h
  exact h

/-- The source's formula `s^r_X μ_{TX∨} = s^r_X T(s^r_{TX}) T²(μ_X∨)`. -/
theorem rightAntipode_mul (t : T.RightAntipode) (X : C) :
    T.μ.app (ᘁ(T.obj X) : C) ≫ t.app X =
      T.map (T.map (leftAdjointMate (T.μ.app X))) ≫ T.map (t.app (T.obj X)) ≫ t.app X := by
  let := MonoidalOpposite.rightRigidCategory C
  have := isBimonad_mop (T := T)
  have h := congrArg Quiver.Hom.unmop (leftAntipode_mul t.toMop (MonoidalOpposite.mop X))
  erw [rightAdjointMate_mop (T.μ.app X)] at h
  exact h

/-- A bimonad on a category with right duals has a right antipode exactly when its modules have
right duals. -/
theorem nonempty_rightAntipode_iff :
    Nonempty T.RightAntipode ↔
      Nonempty (@LeftRigidCategory T.Algebra _ Algebra.monoidalCategory) :=
  ⟨fun ⟨t⟩ => t.nonempty_leftRigidCategory, fun h =>
    T.nonempty_rightAntipode fun X Y => T.isIso_rightFusion_of_leftRigid h X Y⟩

end Right

end Checks.HopfMonad
