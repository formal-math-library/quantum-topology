/-
The braiding given by an R-matrix of a Hopf monad, and the invertibility it needs.
-/
import Canon.Lemmas.CategoryTheory.HopfMonadAntipodes
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of an R-matrix

Let `R` be an R-matrix of a Hopf monad `T`. For modules `(M, r)`, `(N, s)` the morphism
`τ_{M,N} = (s ⊗ r) R_{M,N}` is linear, natural, invertible and satisfies the hexagons, so the
modules form a braided category (Bruguières–Virelizier, *Hopf monads*, §8). The invertibility
follows from the equations on a category with left duals `Xᘁ`: the inverse is `τ_{∨M,N}` between
an evaluation and a coevaluation, with the action on the dual given by the left antipode.

## Main results

* `isIso_rMatrixAction_of_rightRigid`: with left duals, `τ_{M,N}` is invertible.
* `IsRMatrix.exists_braidedCategory`: `τ` is a braiding of the monoidal category of modules.
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory

open Functor.OplaxMonoidal (δ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : Monad C} [T.toFunctor.OplaxMonoidal]
  {R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X}

section Action

variable (natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    (f ⊗ₘ g) ≫ R X' Y' = R X Y ≫ (T.map g ⊗ₘ T.map f))
  (tensor_left : ∀ X Y Z : C, R (X ⊗ Y) Z ≫ T.obj Z ◁ δ T.toFunctor X Y =
    (α_ X Y Z).hom ≫ X ◁ R Y Z ≫ (α_ X (T.obj Z) (T.obj Y)).inv ≫
      R X (T.obj Z) ▷ T.obj Y ≫ (T.μ.app Z ▷ T.obj X) ▷ T.obj Y ≫
        (α_ (T.obj Z) (T.obj X) (T.obj Y)).hom)
  (unit_left : ∀ X : C, R (𝟙_ C) X ≫ T.obj X ◁ Functor.OplaxMonoidal.η T.toFunctor ≫
    (ρ_ (T.obj X)).hom = (λ_ X).hom ≫ T.η.app X)

variable {X Y Z X' Y' : C}

include natural

omit [T.toFunctor.OplaxMonoidal] in
/-- The braiding morphism is natural for maps that commute with the actions. -/
theorem rMatrixAction_natural {x : T.obj X ⟶ X} {y : T.obj Y ⟶ Y} {x' : T.obj X' ⟶ X'}
    {y' : T.obj Y' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : T.map f ≫ x' = x ≫ f)
    (hg : T.map g ≫ y' = y ≫ g) :
    (f ⊗ₘ g) ≫ R X' Y' ≫ (y' ⊗ₘ x') = (R X Y ≫ (y ⊗ₘ x)) ≫ (g ⊗ₘ f) := by
  rw [reassoc_of% (natural f g), tensorHom_comp_tensorHom, hf, hg, Category.assoc,
    tensorHom_comp_tensorHom]

include tensor_left

/-- The value at a tensor product in the first argument: the first hexagon. -/
theorem rMatrixAction_tensor_left (x : T.obj X ⟶ X) (y : T.obj Y ⟶ Y) {z : T.obj Z ⟶ Z}
    (hz : T.map z ≫ z = T.μ.app Z ≫ z) :
    R (X ⊗ Y) Z ≫ (z ⊗ₘ (δ T.toFunctor X Y ≫ (x ⊗ₘ y))) =
      (α_ X Y Z).hom ≫ X ◁ (R Y Z ≫ (z ⊗ₘ y)) ≫ (α_ X Z Y).inv ≫
        (R X Z ≫ (z ⊗ₘ x)) ▷ Y ≫ (α_ Z X Y).hom := by
  have h : (z ⊗ₘ (δ T.toFunctor X Y ≫ (x ⊗ₘ y))) =
      T.obj Z ◁ δ T.toFunctor X Y ≫ (z ⊗ₘ (x ⊗ₘ y)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hn : X ◁ z ≫ R X Z ≫ (z ⊗ₘ x) = R X (T.obj Z) ≫ ((T.μ.app Z ≫ z) ⊗ₘ x) := by
    rw [← id_tensorHom, reassoc_of% (natural (𝟙 X) z), T.map_id, tensorHom_comp_tensorHom,
      hz, Category.id_comp]
  rw [h, reassoc_of% (tensor_left X Y Z)]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ R Y Z ⊗≫
        ((R X (T.obj Z) ≫ ((T.μ.app Z ≫ z) ⊗ₘ x)) ▷ T.obj Y ≫ (Z ⊗ X) ◁ y) ⊗≫ 𝟙 _ := by
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ R Y Z ⊗≫ X ◁ z ▷ T.obj Y ⊗≫
        ((X ⊗ Z) ◁ y ≫ (R X Z ≫ (z ⊗ₘ x)) ▷ Y) ⊗≫ 𝟙 _ := by
      rw [← hn, whisker_exchange]
      monoidal
    _ = _ := by
      simp only [MonoidalCategory.tensorHom_def]
      monoidal

omit natural tensor_left in
include unit_left in
/-- The value at the unit in the first argument. -/
theorem rMatrixAction_unit_left {x : T.obj X ⟶ X} (hx : T.η.app X ≫ x = 𝟙 X) :
    R (𝟙_ C) X ≫ (x ⊗ₘ Functor.OplaxMonoidal.η T.toFunctor) = (λ_ X).hom ≫ (ρ_ X).inv := by
  have h := unit_left X
  calc
    _ = (R (𝟙_ C) X ≫ T.obj X ◁ Functor.OplaxMonoidal.η T.toFunctor ≫ (ρ_ (T.obj X)).hom) ≫
        x ≫ (ρ_ X).inv := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc,
        ← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [h, Category.assoc, reassoc_of% hx]

include unit_left

/-- On a category with left duals the braiding morphism of two modules is invertible: between
the coevaluation and the evaluation of `∨M`, acted on through the left antipode, its inverse is
the braiding morphism of `∨M` and `N`. -/
theorem isIso_rMatrixAction_of_rightRigid [RightRigidCategory C] [T.IsHopfMonad]
    (M N : T.Algebra) : IsIso (R M.A N.A ≫ (N.a ⊗ₘ M.a)) := by
  obtain ⟨s⟩ := T.nonempty_leftAntipode (fun W Y => IsHopfMonad.isIso_leftFusion W Y)
  obtain ⟨X, x, ux, ax⟩ := M
  obtain ⟨Y, y, uy, ay⟩ := N
  let D : C := (Xᘁ : C)
  let d : T.obj D ⟶ D := T.map (rightAdjointMate x) ≫ s.app X
  have hev : T.map (ε_ X D) ≫ Functor.OplaxMonoidal.η T.toFunctor =
      (δ T.toFunctor D X ≫ (d ⊗ₘ x)) ≫ ε_ X D := by
    symm
    calc
      _ = δ T.toFunctor D X ≫ (d ≫ rightAdjointMate x) ▷ T.obj X ≫
          ε_ (T.obj X) ((T.obj X)ᘁ : C) := by
        simp only [D, MonoidalCategory.tensorHom_def, Category.assoc, comp_whiskerRight,
          rightAdjointMate_comp_evaluation]
      _ = δ T.toFunctor D X ≫ T.map (rightAdjointMate x) ▷ T.obj X ≫
          (T.map (rightAdjointMate (T.μ.app X)) ≫ s.app (T.obj X)) ▷ T.obj X ≫
          ε_ (T.obj X) ((T.obj X)ᘁ : C) := by
        have hd : d ≫ rightAdjointMate x = T.map (rightAdjointMate x) ≫
            T.map (rightAdjointMate (T.μ.app X)) ≫ s.app (T.obj X) := by
          simp only [d, Category.assoc]
          rw [← s.naturality, ← T.map_comp_assoc, ← T.map_comp_assoc, ← comp_rightAdjointMate,
            ← comp_rightAdjointMate, ax]
        rw [hd, comp_whiskerRight_assoc]
      _ = T.map (rightAdjointMate x ▷ X ≫ rightAdjointMate (T.η.app X) ▷ X ≫ ε_ X D) ≫
          Functor.OplaxMonoidal.η T.toFunctor := by
        rw [Functor.OplaxMonoidal.δ_natural_left_assoc, ← s.evaluation, ← T.map_comp_assoc]
      _ = _ := by
        congr 2
        rw [← comp_whiskerRight_assoc, ← comp_rightAdjointMate, ux]
        simp [D]
  have hcoev : T.map (η_ X D) ≫ δ T.toFunctor X D ≫ (x ⊗ₘ d) =
      Functor.OplaxMonoidal.η T.toFunctor ≫ η_ X D := by
    calc
      _ = T.map (η_ X D ≫ X ◁ rightAdjointMate x) ≫ δ T.toFunctor X (T.obj X)ᘁ ≫
          (x ⊗ₘ s.app X) := by
        rw [T.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
          ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      _ = T.map (η_ (T.obj X) (T.obj X)ᘁ) ≫ δ T.toFunctor (T.obj X) (T.obj X)ᘁ ≫
          ((T.μ.app X ≫ x) ⊗ₘ s.app X) := by
        rw [coevaluation_comp_rightAdjointMate, T.map_comp, Category.assoc,
          ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
          Category.id_comp, ax]
      _ = _ := by
        rw [← Category.comp_id (s.app X), ← tensorHom_comp_tensorHom, tensorHom_id,
          ← reassoc_of% s.coevaluation, ← comp_whiskerRight, ux, id_whiskerRight,
          Category.comp_id]
  refine ⟨(ρ_ (Y ⊗ X)).inv ≫ 𝟙 _ ⊗≫ η_ X D ▷ (Y ⊗ X) ⊗≫
    X ◁ (R D Y ≫ (y ⊗ₘ d)) ▷ X ⊗≫ (X ⊗ Y) ◁ ε_ X D ≫ (ρ_ (X ⊗ Y)).hom, ?_, ?_⟩
  · have hnat := rMatrixAction_natural natural (f := ε_ X D) (g := 𝟙 Y)
      (x := δ T.toFunctor D X ≫ (d ⊗ₘ x)) (x' := Functor.OplaxMonoidal.η T.toFunctor)
      (y := y) (y' := y) hev (by simp)
    rw [rMatrixAction_unit_left unit_left uy, rMatrixAction_tensor_left natural tensor_left d x ay.symm] at hnat
    simp only [tensorHom_id, id_tensorHom] at hnat
    calc
      _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ (R X Y ≫ (y ⊗ₘ x)) ≫ η_ X D ▷ (Y ⊗ X)) ⊗≫
          X ◁ (R D Y ≫ (y ⊗ₘ d)) ▷ X ⊗≫ (X ⊗ Y) ◁ ε_ X D ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ η_ X D ▷ (X ⊗ Y) ⊗≫
          X ◁ (((α_ D X Y).hom ≫ D ◁ (R X Y ≫ (y ⊗ₘ x)) ≫ (α_ D Y X).inv ≫
            (R D Y ≫ (y ⊗ₘ d)) ▷ X ≫ (α_ Y D X).hom) ≫ Y ◁ ε_ X D) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ (η_ X D ▷ X ⊗≫ X ◁ ε_ X D) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← hnat]
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal
  · have hnat := rMatrixAction_natural natural (f := η_ X D) (g := 𝟙 Y)
      (x := Functor.OplaxMonoidal.η T.toFunctor) (x' := δ T.toFunctor X D ≫ (x ⊗ₘ d))
      (y := y) (y' := y) hcoev (by simp)
    rw [rMatrixAction_unit_left unit_left uy, rMatrixAction_tensor_left natural tensor_left x d ay.symm] at hnat
    simp only [tensorHom_id, id_tensorHom] at hnat
    calc
      _ = 𝟙 _ ⊗≫ η_ X D ▷ Y ▷ X ⊗≫ X ◁ (R D Y ≫ (y ⊗ₘ d)) ▷ X ⊗≫
          ((X ⊗ Y) ◁ ε_ X D ≫ (R X Y ≫ (y ⊗ₘ x)) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ X D ▷ Y ≫ (α_ X D Y).hom ≫ X ◁ (R D Y ≫ (y ⊗ₘ d)) ≫ (α_ X Y D).inv ≫
            (R X Y ≫ (y ⊗ₘ x)) ▷ D ≫ (α_ Y X D).hom) ▷ X ⊗≫ (Y ⊗ X) ◁ ε_ X D ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (η_ X D ▷ X ⊗≫ X ◁ ε_ X D) ⊗≫ 𝟙 _ := by
        rw [hnat]
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

end Action

namespace IsRMatrix

variable [RightRigidCategory C] [T.IsHopfMonad] (hR : T.IsRMatrix R) {X Y Z : C}
include hR

/-- The braiding morphism of two associative actions is linear. -/
theorem action_linear {x : T.obj X ⟶ X} {y : T.obj Y ⟶ Y}
    (hx : T.map x ≫ x = T.μ.app X ≫ x) (hy : T.map y ≫ y = T.μ.app Y ≫ y) :
    T.map (R X Y ≫ (y ⊗ₘ x)) ≫ δ T.toFunctor Y X ≫ (y ⊗ₘ x) =
      (δ T.toFunctor X Y ≫ (x ⊗ₘ y)) ≫ R X Y ≫ (y ⊗ₘ x) := by
  rw [T.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc,
    tensorHom_comp_tensorHom, hx, hy, ← tensorHom_comp_tensorHom, ← Category.assoc (δ _ _ _),
    ← Category.assoc (T.map _), hR.comm_δ]
  simp only [Category.assoc]
  rw [reassoc_of% (hR.natural x y), tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hx, hy]

/-- The value at a tensor product in the second argument: the second hexagon. -/
theorem action_tensor_right {x : T.obj X ⟶ X} (y : T.obj Y ⟶ Y) (z : T.obj Z ⟶ Z)
    (hx : T.map x ≫ x = T.μ.app X ≫ x) :
    R X (Y ⊗ Z) ≫ ((δ T.toFunctor Y Z ≫ (y ⊗ₘ z)) ⊗ₘ x) =
      (α_ X Y Z).inv ≫ (R X Y ≫ (y ⊗ₘ x)) ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (R X Z ≫ (z ⊗ₘ x)) ≫ (α_ Y Z X).inv := by
  have h : ((δ T.toFunctor Y Z ≫ (y ⊗ₘ z)) ⊗ₘ x) =
      δ T.toFunctor Y Z ▷ T.obj X ≫ ((y ⊗ₘ z) ⊗ₘ x) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hn : x ▷ Z ≫ R X Z ≫ (z ⊗ₘ x) = R (T.obj X) Z ≫ (z ⊗ₘ (T.μ.app X ≫ x)) := by
    rw [← tensorHom_id, reassoc_of% (hR.natural x (𝟙 Z)), T.map_id, tensorHom_comp_tensorHom,
      hx, Category.id_comp]
  rw [h, reassoc_of% (hR.tensor_right X Y Z)]
  calc
    _ = 𝟙 _ ⊗≫ R X Y ▷ Z ⊗≫
        (T.obj Y ◁ (R (T.obj X) Z ≫ (z ⊗ₘ (T.μ.app X ≫ x))) ≫ y ▷ (Z ⊗ X)) ⊗≫ 𝟙 _ := by
      simp only [MonoidalCategory.tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ R X Y ▷ Z ⊗≫ T.obj Y ◁ x ▷ Z ⊗≫
        (y ▷ (X ⊗ Z) ≫ Y ◁ (R X Z ≫ (z ⊗ₘ x))) ⊗≫ 𝟙 _ := by
      rw [← hn, ← whisker_exchange]
      monoidal
    _ = _ := by
      simp only [MonoidalCategory.tensorHom_def']
      monoidal

/-- An R-matrix of a Hopf monad braids the modules. -/
theorem exists_braidedCategory :
    letI := Algebra.monoidalCategory (T := T)
    ∃ b : BraidedCategory T.Algebra, ∀ M N : T.Algebra,
      (b.braiding M N).hom.f = R M.A N.A ≫ (N.a ⊗ₘ M.a) := by
  let := Algebra.monoidalCategory (T := T)
  refine ⟨{
    braiding := fun M N =>
      haveI := isIso_rMatrixAction_of_rightRigid hR.natural hR.tensor_left hR.unit_left M N
      Algebra.isoMk (asIso (R M.A N.A ≫ (N.a ⊗ₘ M.a)))
        (hR.action_linear M.assoc.symm N.assoc.symm)
    braiding_naturality_right := fun M {N N'} g => by
      ext
      change (𝟙 M.A ⊗ₘ g.f) ≫ R M.A N'.A ≫ (N'.a ⊗ₘ M.a) =
        (R M.A N.A ≫ (N.a ⊗ₘ M.a)) ≫ (g.f ⊗ₘ 𝟙 M.A)
      exact rMatrixAction_natural hR.natural (by simp) g.h
    braiding_naturality_left := fun {M M'} f N => by
      ext
      change (f.f ⊗ₘ 𝟙 N.A) ≫ R M'.A N.A ≫ (N.a ⊗ₘ M'.a) =
        (R M.A N.A ≫ (N.a ⊗ₘ M.a)) ≫ (𝟙 N.A ⊗ₘ f.f)
      exact rMatrixAction_natural hR.natural f.h (by simp)
    hexagon_forward := fun M N P => by
      ext
      change (α_ M.A N.A P.A).hom ≫
          (R M.A (N.A ⊗ P.A) ≫ ((δ T.toFunctor N.A P.A ≫ (N.a ⊗ₘ P.a)) ⊗ₘ M.a)) ≫
          (α_ N.A P.A M.A).hom =
        ((R M.A N.A ≫ (N.a ⊗ₘ M.a)) ⊗ₘ 𝟙 P.A) ≫ (α_ N.A M.A P.A).hom ≫
          (𝟙 N.A ⊗ₘ (R M.A P.A ≫ (P.a ⊗ₘ M.a)))
      rw [hR.action_tensor_right N.a P.a M.assoc.symm]
      simp
    hexagon_reverse := fun M N P => by
      ext
      change (α_ M.A N.A P.A).inv ≫
          (R (M.A ⊗ N.A) P.A ≫ (P.a ⊗ₘ (δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a)))) ≫
          (α_ P.A M.A N.A).inv =
        (𝟙 M.A ⊗ₘ (R N.A P.A ≫ (P.a ⊗ₘ N.a))) ≫ (α_ M.A P.A N.A).inv ≫
          ((R M.A P.A ≫ (P.a ⊗ₘ M.a)) ⊗ₘ 𝟙 N.A)
      rw [rMatrixAction_tensor_left hR.natural hR.tensor_left M.a N.a P.assoc.symm]
      simp }, fun M N => rfl⟩

end IsRMatrix

end CategoryTheory.Monad
