/-
A bimonad on an autonomous category is a Hopf monad exactly when its modules are autonomous.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Lemmas.CategoryTheory.AdjunctionHopfMonad.Fusion
import Canon.Lemmas.CategoryTheory.BimonadDuals
import Canon.Lemmas.CategoryTheory.HopfMonadAntipodes
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Duals of modules and fusion operators

The adjunction between free modules and modules of a bimonad is monoidal, so a module with a
dual makes the fusion operator at it invertible (Bruguières–Lack–Virelizier, *Hopf monads on
monoidal categories*, §3.4).

## Main statements

* `CategoryTheory.Monad.isIso_leftFusion_of_rightRigid`,
  `CategoryTheory.Monad.isIso_rightFusion_of_leftRigid`
* `CategoryTheory.Monad.RightAntipode.nonempty_leftRigidCategory`
* `CategoryTheory.Monad.isHopfMonad_iff_rigid_modules`
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory
open Functor.OplaxMonoidal (δ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : Monad C) [T.toFunctor.OplaxMonoidal] [T.IsBimonad]

/-- The free-module functor of a bimonad is opmonoidal. -/
@[instance_reducible]
def freeOplaxMonoidal :
    let _ := Algebra.monoidalCategory (T := T)
    T.free.OplaxMonoidal :=
  let _ := Algebra.monoidalCategory (T := T)
  { η :=
      { f := Functor.OplaxMonoidal.η T.toFunctor
        h := IsBimonad.mul_counit.symm }
    δ := fun X Y =>
      { f := δ T.toFunctor X Y
        h := (IsBimonad.mul_δ X Y).symm }
    δ_natural_left := fun f X' => Algebra.Hom.ext (by
      change δ T.toFunctor _ _ ≫ (T.map f ⊗ₘ 𝟙 (T.obj X')) = T.map (f ▷ X') ≫ δ T.toFunctor _ _
      rw [tensorHom_id]
      exact Functor.OplaxMonoidal.δ_natural_left T.toFunctor f X')
    δ_natural_right := fun X' f => Algebra.Hom.ext (by
      change δ T.toFunctor _ _ ≫ (𝟙 (T.obj X') ⊗ₘ T.map f) = T.map (X' ◁ f) ≫ δ T.toFunctor _ _
      rw [id_tensorHom]
      exact Functor.OplaxMonoidal.δ_natural_right T.toFunctor X' f)
    oplax_associativity := fun X Y Z => Algebra.Hom.ext (by
      change δ T.toFunctor _ _ ≫ (δ T.toFunctor X Y ⊗ₘ 𝟙 (T.obj Z)) ≫ (α_ _ _ _).hom =
        T.map (α_ X Y Z).hom ≫ δ T.toFunctor _ _ ≫ (𝟙 (T.obj X) ⊗ₘ δ T.toFunctor Y Z)
      rw [tensorHom_id, id_tensorHom]
      exact Functor.OplaxMonoidal.associativity T.toFunctor X Y Z)
    oplax_left_unitality := fun X => Algebra.Hom.ext (by
      change (λ_ (T.obj X)).inv = T.map (λ_ X).inv ≫ δ T.toFunctor _ _ ≫
        (Functor.OplaxMonoidal.η T.toFunctor ⊗ₘ 𝟙 (T.obj X))
      rw [tensorHom_id]
      exact Functor.OplaxMonoidal.left_unitality T.toFunctor X)
    oplax_right_unitality := fun X => Algebra.Hom.ext (by
      change (ρ_ (T.obj X)).inv = T.map (ρ_ X).inv ≫ δ T.toFunctor _ _ ≫
        (𝟙 (T.obj X) ⊗ₘ Functor.OplaxMonoidal.η T.toFunctor)
      rw [id_tensorHom]
      exact Functor.OplaxMonoidal.right_unitality T.toFunctor X) }

/-- The forgetful functor of the modules of a bimonad is strict monoidal. -/
@[instance_reducible]
def forgetMonoidal :
    let _ := Algebra.monoidalCategory (T := T)
    T.forget.Monoidal :=
  let _ := Algebra.monoidalCategory (T := T)
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {M N} f P => by
        change (f.f ▷ P.A) ≫ 𝟙 _ = 𝟙 _ ≫ (f.f ⊗ₘ 𝟙 P.A)
        simp
      μIso_hom_natural_right := fun {M N} P f => by
        change (P.A ◁ f.f) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 P.A ⊗ₘ f.f)
        simp
      associativity := fun M N P => by
        change 𝟙 _ ▷ P.A ≫ 𝟙 _ ≫ (α_ M.A N.A P.A).hom = (α_ M.A N.A P.A).hom ≫ M.A ◁ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun M => by
        change (λ_ M.A).hom = 𝟙 _ ▷ M.A ≫ 𝟙 _ ≫ (λ_ M.A).hom
        simp
      right_unitality := fun M => by
        change (ρ_ M.A).hom = M.A ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ M.A).hom
        simp }

/-- The adjunction between free modules and modules of a bimonad is monoidal. -/
theorem adj_isMonoidal :
    let _ := Algebra.monoidalCategory (T := T)
    let _ := T.freeOplaxMonoidal
    let _ := T.forgetMonoidal
    T.adj.IsMonoidal := by
  let _ := Algebra.monoidalCategory (T := T)
  let _ := T.freeOplaxMonoidal
  let _ := T.forgetMonoidal
  refine ⟨?_, fun M N => ?_⟩
  · rw [adj_unit]
    change 𝟙 (𝟙_ C) = T.η.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η T.toFunctor
    exact IsBimonad.unit_counit.symm
  · rw [adj_unit, adj_counit]
    change 𝟙 (M.A ⊗ N.A) = T.η.app (M.A ⊗ N.A) ≫ δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a)
    rw [IsBimonad.unit_δ_assoc, tensorHom_comp_tensorHom, M.unit, N.unit, id_tensorHom_id]

/-- Modules with duals on the one side make the left fusion operators invertible. -/
theorem isIso_leftFusion_of_rightRigid
    (h : Nonempty (@RightRigidCategory T.Algebra _ (Algebra.monoidalCategory (T := T))))
    (X Y : C) : IsIso (T.leftFusion X Y) := by
  let _ := Algebra.monoidalCategory (T := T)
  let _ := T.freeOplaxMonoidal
  let _ := T.forgetMonoidal
  have := T.adj_isMonoidal
  obtain ⟨_⟩ := h
  have hf := T.adj.isIso_fusionLeft X (T.free.obj Y) ((T.free.obj Y)ᘁ : T.Algebra)
  have e : T.leftFusion X Y = T.forget.map (δ T.free X (T.obj Y) ≫
      T.free.obj X ◁ T.adj.counit.app (T.free.obj Y)) := by
    rw [adj_counit]
    change δ T.toFunctor X (T.obj Y) ≫ T.obj X ◁ T.μ.app Y =
      δ T.toFunctor X (T.obj Y) ≫ (𝟙 (T.obj X) ⊗ₘ T.μ.app Y)
    rw [id_tensorHom]
  rw [e]
  exact @Functor.map_isIso _ _ _ _ _ _ T.forget _ hf

/-- Modules with duals on the other side make the right fusion operators invertible. -/
theorem isIso_rightFusion_of_leftRigid
    (h : Nonempty (@LeftRigidCategory T.Algebra _ (Algebra.monoidalCategory (T := T))))
    (X Y : C) : IsIso (T.rightFusion X Y) := by
  let _ := Algebra.monoidalCategory (T := T)
  let _ := T.freeOplaxMonoidal
  let _ := T.forgetMonoidal
  have := T.adj_isMonoidal
  obtain ⟨_⟩ := h
  have hf := T.adj.isIso_fusionRight (T.free.obj X) (ᘁ(T.free.obj X) : T.Algebra) Y
  have e : T.rightFusion X Y = T.forget.map (δ T.free (T.obj X) Y ≫
      T.adj.counit.app (T.free.obj X) ▷ T.free.obj Y) := by
    rw [adj_counit]
    change δ T.toFunctor (T.obj X) Y ≫ T.μ.app X ▷ T.obj Y =
      δ T.toFunctor (T.obj X) Y ≫ (T.μ.app X ⊗ₘ 𝟙 (T.obj Y))
    rw [tensorHom_id]
  rw [e]
  exact @Functor.map_isIso _ _ _ _ _ _ T.forget _ hf

variable {T}

/-- The modules of a bimonad with a right antipode have duals on that side. -/
theorem RightAntipode.nonempty_leftRigidCategory [LeftRigidCategory C] (s : T.RightAntipode) :
    Nonempty (@LeftRigidCategory T.Algebra _ (Algebra.monoidalCategory (T := T))) := by
  let _ := MonoidalOpposite.rightRigidCategory C
  have : T.mop.IsBimonad :=
    { unit_δ := fun X Y => Quiver.Hom.unmop_inj (IsBimonad.unit_δ Y.unmop X.unmop)
      unit_counit := Quiver.Hom.unmop_inj IsBimonad.unit_counit
      mul_δ := fun X Y => Quiver.Hom.unmop_inj (IsBimonad.mul_δ Y.unmop X.unmop)
      mul_counit := Quiver.Hom.unmop_inj IsBimonad.mul_counit }
  let _ := Algebra.monoidalCategory (T := T)
  let M' : T.Algebra → T.mop.Algebra := fun M =>
    { A := MonoidalOpposite.mop M.A
      a := M.a.mop
      unit := Quiver.Hom.unmop_inj M.unit
      assoc := Quiver.Hom.unmop_inj M.assoc }
  let D : T.Algebra → T.Algebra := fun M =>
    { A := (s.toMop.dual (M' M)).A.unmop
      a := (s.toMop.dual (M' M)).a.unmop
      unit := congrArg Quiver.Hom.unmop (s.toMop.dual (M' M)).unit
      assoc := congrArg Quiver.Hom.unmop (s.toMop.dual (M' M)).assoc }
  refine ⟨{ leftDual := fun M => @HasLeftDual.mk _ _ _ M (D M) ?_ }⟩
  let M₀ : Cᴹᵒᵖ := MonoidalOpposite.mop M.A
  exact
    { coevaluation' :=
        { f := η_ (ᘁM.A : C) M.A
          h := congrArg Quiver.Hom.unmop (s.toMop.dualAction_coevaluation (M' M)) }
      evaluation' :=
        { f := ε_ (ᘁM.A : C) M.A
          h := congrArg Quiver.Hom.unmop ((Category.assoc _ _ _).trans
            (s.toMop.dualAction_evaluation (M' M))).symm }
      coevaluation_evaluation' := by
        refine Algebra.Hom.ext ?_
        change (𝟙 M.A ⊗ₘ η_ (ᘁM.A : C) M.A) ≫ (α_ _ _ _).inv ≫
          (ε_ (ᘁM.A : C) M.A ⊗ₘ 𝟙 M.A) = (ρ_ M.A).hom ≫ (λ_ _).inv
        rw [id_tensorHom, tensorHom_id]
        exact ExactPairing.coevaluation_evaluation (ᘁM.A : C) M.A
      evaluation_coevaluation' := by
        refine Algebra.Hom.ext ?_
        change (η_ (ᘁM.A : C) M.A ⊗ₘ 𝟙 (ᘁM.A : C)) ≫ (α_ _ _ _).hom ≫
          (𝟙 (ᘁM.A : C) ⊗ₘ ε_ (ᘁM.A : C) M.A) = (λ_ (ᘁM.A : C)).hom ≫ (ρ_ _).inv
        rw [id_tensorHom, tensorHom_id]
        exact ExactPairing.evaluation_coevaluation (ᘁM.A : C) M.A }

variable (T) in
/-- On an autonomous category a bimonad is a Hopf monad exactly when its monoidal category of
modules is autonomous. -/
theorem isHopfMonad_iff_rigid_modules [RightRigidCategory C] [LeftRigidCategory C] :
    let _ := Algebra.monoidalCategory (T := T)
    T.IsHopfMonad ↔
      Nonempty (RightRigidCategory T.Algebra) ∧ Nonempty (LeftRigidCategory T.Algebra) := by
  refine ⟨fun h => ?_, fun ⟨hr, hl⟩ => ?_⟩
  · obtain ⟨⟨s⟩, ⟨t⟩⟩ := (T.isHopfMonad_iff_antipodes).1 h
    exact ⟨s.nonempty_rightRigidCategory, t.nonempty_leftRigidCategory⟩
  · exact
      { isIso_leftFusion := T.isIso_leftFusion_of_rightRigid hr
        isIso_rightFusion := T.isIso_rightFusion_of_leftRigid hl }

end CategoryTheory.Monad
