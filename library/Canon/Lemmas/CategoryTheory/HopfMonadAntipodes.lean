/-
Antipodes of a bimonad and the invertibility of its fusion operators.
-/
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Lemmas.Pivotal.RigidDuals
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Antipodes and fusion operators

Let `T` be a monad with an opmonoidal functor on a category with left duals `Xᘁ`. A left
antipode makes every left fusion operator invertible, invertible left fusion operators give a
left antipode, and there is at most one left antipode (Bruguières–Lack–Virelizier, *Hopf monads
on monoidal categories*, §3.4; Bruguières–Virelizier, *Hopf monads*, Theorem 3.7). The same for
right antipodes and right fusion operators.

## Main results

* `LeftAntipode.isIso_leftFusion`, `RightAntipode.isIso_rightFusion`
* `nonempty_leftAntipode`, `nonempty_rightAntipode`
* `LeftAntipode.app_unique`, `RightAntipode.app_unique`
* `isHopfMonad_iff_antipodes`
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory

open Functor.OplaxMonoidal (δ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : Monad C} [T.toFunctor.OplaxMonoidal]

section Left

variable [RightRigidCategory C]

/-- A morphism into a chosen dual that is the transpose of `k` composes with the evaluation to
`k`. -/
theorem transpose_comp_evaluation {W X Z : C} (u : X ⟶ Z) (k : W ⊗ Z ⟶ 𝟙_ C) :
    ((ρ_ W).inv ≫ W ◁ (η_ X (Xᘁ : C) ≫ u ▷ Xᘁ) ≫ (α_ W Z (Xᘁ : C)).inv ≫ k ▷ Xᘁ ≫
      (λ_ (Xᘁ : C)).hom) ▷ X ≫ ε_ X (Xᘁ : C) = W ◁ u ≫ k := by
  calc
    _ = 𝟙 _ ⊗≫ W ◁ η_ X (Xᘁ : C) ▷ X ⊗≫ ((W ◁ u) ▷ (Xᘁ ⊗ X : C) ≫ k ▷ (Xᘁ ⊗ X : C)) ⊗≫
        𝟙_ C ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η_ X (Xᘁ : C) ▷ X ⊗≫ ((W ◁ u ≫ k) ▷ (Xᘁ ⊗ X : C) ≫
        𝟙_ C ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ (W ◁ u ≫ k) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The coevaluation of `Y`, pushed along `f` and followed by a transpose `gᘁ`, is that of the
source of `g` pushed along the composite. -/
theorem coevaluation_whiskerRight_comp_mate {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Y) :
    η_ Y (Yᘁ : C) ≫ f ▷ (Yᘁ : C) ≫ Z ◁ gᘁ = η_ X (Xᘁ : C) ≫ (g ≫ f) ▷ (Xᘁ : C) := by
  rw [← whisker_exchange, ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
    comp_whiskerRight]

/-- A left antipode makes the left fusion operators invertible. -/
theorem LeftAntipode.isIso_leftFusion (s : T.LeftAntipode) (X Y : C) :
    IsIso (T.leftFusion X Y) := by
  -- `A = TY`, `D = (TA)ᘁ`, `g : 𝟙 ⟶ A ⊗ D`, `e : X ⟶ (X ⊗ A) ⊗ D`
  let A : C := T.obj Y
  let D : C := ((T.obj (T.obj Y))ᘁ : C)
  let g : 𝟙_ C ⟶ A ⊗ D := η_ (T.obj A) D ≫ T.μ.app Y ▷ D
  let e : X ⟶ (X ⊗ A) ⊗ D := (ρ_ X).inv ≫ X ◁ g ≫ (α_ X A D).inv
  let E : T.obj X ⟶ T.obj (X ⊗ A) ⊗ (Aᘁ : C) :=
    T.map e ≫ δ T.toFunctor (X ⊗ A) D ≫ T.obj (X ⊗ A) ◁ s.app A
  refine ⟨E ▷ A ≫ (α_ _ _ _).hom ≫ T.obj (X ⊗ A) ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom, ?_, ?_⟩
  · -- fusion, then the candidate
    let D' : C := ((T.obj (T.obj A))ᘁ : C)
    let G : T.obj (D' ⊗ A) ⟶ 𝟙_ C :=
      δ T.toFunctor D' A ≫ s.app (T.obj A) ▷ T.obj A ≫ ε_ (T.obj A) ((T.obj A)ᘁ : C)
    have hG : T.map ((rightAdjointMate (T.μ.app A) : D ⟶ D') ▷ A) ≫ G =
        T.map ((rightAdjointMate (T.η.app A) : D ⟶ (Aᘁ : C)) ▷ A ≫ ε_ A (Aᘁ : C)) ≫
          Functor.OplaxMonoidal.η T.toFunctor := by
      have := s.evaluation A
      simp only [comp_whiskerRight, Category.assoc] at this
      rw [this]
      simp only [G]
      rw [Functor.OplaxMonoidal.δ_natural_left_assoc]
      rfl
    have hb : δ T.toFunctor D A ≫ s.app A ▷ T.obj A ≫ (Aᘁ : C) ◁ T.μ.app Y ≫
        ε_ A (Aᘁ : C) = T.map ((rightAdjointMate (T.map (T.μ.app Y)) : D ⟶ D') ▷ A) ≫ G := by
      rw [← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc, ← s.naturality,
        comp_whiskerRight_assoc, Functor.OplaxMonoidal.δ_natural_left_assoc]
    have hg : e ≫ (X ⊗ A) ◁ (rightAdjointMate (T.map (T.μ.app Y)) : D ⟶ D') =
        e ≫ (X ⊗ A) ◁ (rightAdjointMate (T.μ.app A) : D ⟶ D') := by
      have hc : ∀ f : T.obj (T.obj A) ⟶ T.obj A, e ≫ (X ⊗ A) ◁ (fᘁ : D ⟶ D') =
          (ρ_ X).inv ≫ X ◁ (η_ (T.obj (T.obj A)) D' ≫ (f ≫ T.μ.app Y) ▷ D') ≫
            (α_ X A D').inv := by
        intro f
        rw [← coevaluation_whiskerRight_comp_mate]
        simp only [e, g]
        monoidal
      rw [hc, hc, T.assoc Y]
    have hh : e ≫ (X ⊗ A) ◁ (rightAdjointMate (T.η.app A) : D ⟶ (Aᘁ : C)) =
        (ρ_ X).inv ≫ X ◁ η_ A (Aᘁ : C) ≫ (α_ X A (Aᘁ : C)).inv := by
      have : g ≫ A ◁ (rightAdjointMate (T.η.app A) : D ⟶ (Aᘁ : C)) = η_ A (Aᘁ : C) := by
        simp only [g, Category.assoc]
        rw [coevaluation_whiskerRight_comp_mate, T.left_unit Y]
        simp [A]
      rw [← this]
      simp only [e]
      monoidal
    calc
      _ = δ T.toFunctor X A ≫ (T.obj X ◁ T.μ.app Y ≫ E ▷ A) ≫ (α_ _ _ _).hom ≫
          T.obj (X ⊗ A) ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom := by
        simp [leftFusion, A]
      _ = δ T.toFunctor X A ≫ T.map e ▷ T.obj A ≫
          δ T.toFunctor (X ⊗ A) D ▷ T.obj A ≫ (α_ _ _ _).hom ≫
          T.obj (X ⊗ A) ◁ (s.app A ▷ T.obj A ≫ (Aᘁ : C) ◁ T.μ.app Y ≫ ε_ A (Aᘁ : C)) ≫
          (ρ_ _).hom := by
        rw [whisker_exchange]; simp only [E, A]; monoidal
      _ = T.map (e ▷ A ≫ (α_ _ _ _).hom) ≫ δ T.toFunctor (X ⊗ A) (D ⊗ A) ≫
          T.obj (X ⊗ A) ◁ (T.map ((rightAdjointMate (T.map (T.μ.app Y)) : D ⟶ D') ▷ A) ≫ G) ≫
          (ρ_ _).hom := by
        rw [Functor.OplaxMonoidal.δ_natural_left_assoc,
          Functor.OplaxMonoidal.associativity_assoc, ← hb, T.map_comp]
        simp
      _ = T.map (e ▷ A ≫ (α_ _ _ _).hom ≫
            (X ⊗ A) ◁ ((rightAdjointMate (T.map (T.μ.app Y)) : D ⟶ D') ▷ A)) ≫
          δ T.toFunctor (X ⊗ A) (D' ⊗ A) ≫ T.obj (X ⊗ A) ◁ G ≫ (ρ_ _).hom := by
        rw [whiskerLeft_comp_assoc _ (T.map _) G, Functor.OplaxMonoidal.δ_natural_right_assoc]
        simp [D']
      _ = T.map (e ▷ A ≫ (α_ _ _ _).hom) ≫ δ T.toFunctor (X ⊗ A) (D ⊗ A) ≫
          T.obj (X ⊗ A) ◁ (T.map ((rightAdjointMate (T.μ.app A) : D ⟶ D') ▷ A) ≫ G) ≫
          (ρ_ _).hom := by
        rw [whiskerLeft_comp_assoc _ (T.map _) G, Functor.OplaxMonoidal.δ_natural_right_assoc,
          ← Functor.map_comp_assoc, Category.assoc, ← associator_naturality_middle,
          ← associator_naturality_middle, ← comp_whiskerRight_assoc, hg,
          comp_whiskerRight_assoc]
      _ = T.map (e ▷ A ≫ (α_ _ _ _).hom ≫ (X ⊗ A) ◁
            ((rightAdjointMate (T.η.app A) : D ⟶ (Aᘁ : C)) ▷ A ≫ ε_ A (Aᘁ : C)) ≫
            (ρ_ _).hom) := by
        rw [hG, whiskerLeft_comp_assoc _ (T.map _) (Functor.OplaxMonoidal.η T.toFunctor),
          Functor.OplaxMonoidal.δ_natural_right_assoc]
        simp only [T.map_comp, Category.assoc]
        rw [Functor.OplaxMonoidal.right_unitality_hom]
      _ = T.map ((e ≫ (X ⊗ A) ◁ (rightAdjointMate (T.η.app A) : D ⟶ (Aᘁ : C))) ▷ A ≫
            (α_ _ _ _).hom ≫ (X ⊗ A) ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom) := by
        congr 1; monoidal
      _ = T.map (𝟙 (X ⊗ A)) := by
        congr 1
        rw [hh]
        calc
          _ = 𝟙 _ ⊗≫ X ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = _ := T.map_id _
  · -- the candidate, then fusion
    have hb : T.map g ≫ δ T.toFunctor A D ≫ (T.μ.app Y ⊗ₘ s.app A) =
        Functor.OplaxMonoidal.η T.toFunctor ≫ η_ A (Aᘁ : C) := by
      have hμ : T.map (T.μ.app Y) ≫ T.μ.app Y = T.μ.app A ≫ T.μ.app Y := T.assoc Y
      simp only [g, T.map_comp, Category.assoc]
      rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
        hμ, Category.id_comp, ← Category.comp_id (s.app A), ← tensorHom_comp_tensorHom,
        ← Category.assoc (δ T.toFunctor _ _), ← Category.assoc (T.map _)]
      refine (congrArg (fun k => k ≫ (T.μ.app Y ⊗ₘ 𝟙 (Aᘁ : C))) (s.coevaluation A).symm).trans ?_
      simp only [Category.assoc, tensorHom_id, ← comp_whiskerRight]
      simp [A]
    calc
      _ = (E ≫ T.leftFusion X Y ▷ (Aᘁ : C)) ▷ A ≫ (α_ _ _ _).hom ≫
          (T.obj X ⊗ A) ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom := by
        simp only [A, Category.assoc, comp_whiskerRight]
        rw [← rightUnitor_naturality, whisker_exchange_assoc]
        simp
      _ = ((ρ_ (T.obj X)).inv ≫ T.obj X ◁ η_ A (Aᘁ : C) ≫ (α_ _ _ _).inv) ▷ A ≫
          (α_ _ _ _).hom ≫ (T.obj X ⊗ A) ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom := by
        congr 2
        calc
          _ = T.map e ≫ δ T.toFunctor (X ⊗ A) D ≫
              (T.obj (X ⊗ A) ◁ s.app A ≫ T.leftFusion X Y ▷ (Aᘁ : C)) := by simp [E]
          _ = T.map e ≫ δ T.toFunctor (X ⊗ A) D ≫ δ T.toFunctor X A ▷ T.obj D ≫
              (α_ _ _ _).hom ≫ T.obj X ◁ (T.μ.app Y ⊗ₘ s.app A) ≫ (α_ _ _ _).inv := by
            rw [whisker_exchange, leftFusion, MonoidalCategory.tensorHom_def]
            simp only [A]
            monoidal
          _ = T.map ((ρ_ X).inv ≫ X ◁ g) ≫ δ T.toFunctor X (A ⊗ D) ≫
              T.obj X ◁ (δ T.toFunctor A D ≫ (T.μ.app Y ⊗ₘ s.app A)) ≫ (α_ _ _ _).inv := by
            rw [Functor.OplaxMonoidal.associativity_assoc, ← Functor.map_comp_assoc]
            simp [e]
          _ = T.map (ρ_ X).inv ≫ δ T.toFunctor X (𝟙_ C) ≫
              T.obj X ◁ (T.map g ≫ δ T.toFunctor A D ≫ (T.μ.app Y ⊗ₘ s.app A)) ≫
                (α_ _ _ _).inv := by
            rw [whiskerLeft_comp_assoc _ (T.map g),
              Functor.OplaxMonoidal.δ_natural_right_assoc]
            simp
          _ = _ := by
            rw [hb, whiskerLeft_comp_assoc,
              Functor.OplaxMonoidal.right_unitality_assoc T.toFunctor]
      _ = 𝟙 _ ⊗≫ T.obj X ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; simp only [A]; monoidal

omit [RightRigidCategory C] in
/-- Fusion is natural in its first argument. -/
theorem map_whiskerRight_comp_leftFusion {W W' : C} (f : W ⟶ W') (Y : C) :
    T.map (f ▷ T.obj Y) ≫ T.leftFusion W' Y = T.leftFusion W Y ≫ T.map f ▷ T.obj Y := by
  rw [leftFusion, leftFusion, Category.assoc, whisker_exchange,
    Functor.OplaxMonoidal.δ_natural_left_assoc]

omit [RightRigidCategory C] in
/-- Fusion is natural in its second argument. -/
theorem map_whiskerLeft_comp_leftFusion (W : C) {Y Y' : C} (f : Y ⟶ Y') :
    T.map (W ◁ T.map f) ≫ T.leftFusion W Y' = T.leftFusion W Y ≫ T.obj W ◁ T.map f := by
  rw [leftFusion, leftFusion, Category.assoc, ← whiskerLeft_comp,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, ← whiskerLeft_comp]
  exact congrArg (fun k => δ T.toFunctor W (T.obj Y) ≫ T.obj W ◁ k) (T.μ.naturality f)

omit [RightRigidCategory C] in
/-- Fusion commutes with the multiplication in its second argument. -/
theorem map_whiskerLeft_mu_comp_leftFusion (W Y : C) :
    T.map (W ◁ T.μ.app Y) ≫ T.leftFusion W Y =
      T.leftFusion W (T.obj Y) ≫ T.obj W ◁ T.μ.app Y := by
  rw [leftFusion, leftFusion, Category.assoc, ← whiskerLeft_comp,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, ← whiskerLeft_comp]
  exact congrArg (fun k => δ T.toFunctor W (T.obj (T.obj Y)) ≫ T.obj W ◁ k) (T.assoc Y)

variable (T) in
/-- The candidate for the left antipode, transposed: undo fusion, evaluate, take the counit. -/
noncomputable def antipodePairing [∀ W Y : C, IsIso (T.leftFusion W Y)] (X : C) :
    T.obj ((T.obj X)ᘁ : C) ⊗ T.obj X ⟶ 𝟙_ C :=
  inv (T.leftFusion ((T.obj X)ᘁ : C) X) ≫ T.map (ε_ (T.obj X) ((T.obj X)ᘁ : C)) ≫
    Functor.OplaxMonoidal.η T.toFunctor

variable (T) in
/-- The candidate for the component at `X` of the left antipode. -/
noncomputable def antipodeOfFusion [∀ W Y : C, IsIso (T.leftFusion W Y)] (X : C) :
    T.obj ((T.obj X)ᘁ : C) ⟶ (Xᘁ : C) :=
  (ρ_ _).inv ≫ T.obj ((T.obj X)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ T.η.app X ▷ Xᘁ) ≫ (α_ _ _ _).inv ≫
    T.antipodePairing X ▷ Xᘁ ≫ (λ_ (Xᘁ : C)).hom

/-- The transpose of the candidate. -/
theorem antipodeOfFusion_transpose [∀ W Y : C, IsIso (T.leftFusion W Y)] (X : C) :
    T.antipodeOfFusion X ▷ X ≫ ε_ X (Xᘁ : C) =
      T.obj ((T.obj X)ᘁ : C) ◁ T.η.app X ≫ T.antipodePairing X :=
  transpose_comp_evaluation _ _

variable (T) in
/-- Invertible left fusion operators give a left antipode. -/
theorem nonempty_leftAntipode (h : ∀ W Y : C, IsIso (T.leftFusion W Y)) :
    Nonempty T.LeftAntipode := by
  have hnat : ∀ {W W' : C} (f : W ⟶ W') (Y : C), T.map f ▷ T.obj Y ≫ inv (T.leftFusion W' Y) =
      inv (T.leftFusion W Y) ≫ T.map (f ▷ T.obj Y) := by
    intro W W' f Y
    rw [IsIso.comp_inv_eq, Category.assoc, map_whiskerRight_comp_leftFusion,
      IsIso.inv_hom_id_assoc]
  refine ⟨⟨T.antipodeOfFusion, ?_, ?_, ?_⟩⟩
  · intro X
    let D : C := ((T.obj X)ᘁ : C)
    let D' : C := ((T.obj (T.obj X))ᘁ : C)
    let m : D ⟶ D' := rightAdjointMate (T.μ.app X)
    have hK : inv (T.leftFusion D (T.obj X)) ≫ T.map (D ◁ T.μ.app X) =
        T.obj D ◁ T.μ.app X ≫ inv (T.leftFusion D X) := by
      rw [IsIso.inv_comp_eq, ← reassoc_of% (map_whiskerLeft_mu_comp_leftFusion (T := T) D X),
        IsIso.hom_inv_id, Category.comp_id]
    symm
    calc
      _ = δ T.toFunctor D X ≫ T.map m ▷ T.obj X ≫
          T.antipodeOfFusion (T.obj X) ▷ T.obj X ≫ ε_ (T.obj X) ((T.obj X)ᘁ : C) := by
        simp [D, D', m]
      _ = δ T.toFunctor D X ≫ T.map m ▷ T.obj X ≫ T.obj D' ◁ T.η.app (T.obj X) ≫
          T.antipodePairing (T.obj X) := by rw [antipodeOfFusion_transpose]
      _ = δ T.toFunctor D X ≫ T.obj D ◁ T.η.app (T.obj X) ≫ T.map m ▷ T.obj (T.obj X) ≫
          T.antipodePairing (T.obj X) := by
        simp only [D']
        rw [← whisker_exchange_assoc]
      _ = δ T.toFunctor D X ≫ T.obj D ◁ T.η.app (T.obj X) ≫ inv (T.leftFusion D (T.obj X)) ≫
          T.map (m ▷ T.obj (T.obj X) ≫ ε_ (T.obj (T.obj X)) D') ≫
            Functor.OplaxMonoidal.η T.toFunctor := by
        simp only [antipodePairing, T.map_comp, Category.assoc]
        rw [reassoc_of% (hnat m (T.obj X))]
      _ = δ T.toFunctor D X ≫ T.obj D ◁ T.η.app (T.obj X) ≫ T.obj D ◁ T.μ.app X ≫
          inv (T.leftFusion D X) ≫ T.map (ε_ (T.obj X) D) ≫
            Functor.OplaxMonoidal.η T.toFunctor := by
        rw [← reassoc_of% hK, rightAdjointMate_comp_evaluation, T.map_comp, Category.assoc]
      _ = δ T.toFunctor D X ≫ inv (T.leftFusion D X) ≫ T.map (ε_ (T.obj X) D) ≫
          Functor.OplaxMonoidal.η T.toFunctor := by
        rw [← whiskerLeft_comp_assoc, T.left_unit X]
        simp
      _ = T.map (D ◁ T.η.app X) ≫ T.map (ε_ (T.obj X) D) ≫ Functor.OplaxMonoidal.η T.toFunctor := by
        rw [← Category.assoc (δ T.toFunctor D X)]
        congr 1
        rw [IsIso.comp_inv_eq, leftFusion, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
          ← whiskerLeft_comp, T.right_unit X]
        simp
      _ = _ := by
        rw [← Category.assoc (T.map _), ← T.map_comp]
        exact congrArg (fun k => T.map k ≫ Functor.OplaxMonoidal.η T.toFunctor)
          (rightAdjointMate_comp_evaluation _).symm
  · intro X
    let W : C := T.obj X
    let D : C := ((T.obj X)ᘁ : C)
    let p : T.obj (𝟙_ C) ⟶ W ⊗ T.obj D :=
      T.map (η_ (T.obj X) D) ≫ δ T.toFunctor W D ≫ T.μ.app X ▷ T.obj D
    have hH : T.leftFusion (W ⊗ D) X ≫ δ T.toFunctor W D ▷ T.obj X ≫ (α_ _ _ _).hom =
        T.map (α_ W D (T.obj X)).hom ≫ δ T.toFunctor W (D ⊗ T.obj X) ≫
          T.obj W ◁ T.leftFusion D X := by
      rw [leftFusion, leftFusion, Category.assoc, whisker_exchange_assoc,
        associator_naturality_right, Functor.OplaxMonoidal.associativity_assoc,
        whiskerLeft_comp]
    have hδ : δ T.toFunctor W D ▷ T.obj X ≫ (α_ _ _ _).hom ≫
        T.obj W ◁ inv (T.leftFusion D X) = inv (T.leftFusion (W ⊗ D) X) ≫
          T.map (α_ W D (T.obj X)).hom ≫ δ T.toFunctor W (D ⊗ T.obj X) := by
      rw [IsIso.eq_inv_comp, reassoc_of% hH, ← whiskerLeft_comp, IsIso.hom_inv_id,
        whiskerLeft_id, Category.comp_id]
    have hu : inv (T.leftFusion (𝟙_ C) X) ≫ T.map (λ_ (T.obj X)).hom ≫ T.μ.app X =
        Functor.OplaxMonoidal.η T.toFunctor ▷ T.obj X ≫ (λ_ (T.obj X)).hom := by
      rw [IsIso.inv_comp_eq, leftFusion, Category.assoc, whisker_exchange_assoc,
        leftUnitor_naturality, Functor.OplaxMonoidal.left_unitality_hom_assoc]
    have hQ : p ▷ T.obj X ≫ (α_ _ _ _).hom ≫ W ◁ T.antipodePairing X ≫ (ρ_ W).hom =
        Functor.OplaxMonoidal.η T.toFunctor ▷ T.obj X ≫ (λ_ (T.obj X)).hom := by
      calc
        _ = T.map (η_ (T.obj X) D) ▷ T.obj X ≫ (δ T.toFunctor W D ▷ T.obj X ≫ (α_ _ _ _).hom ≫
            T.obj W ◁ inv (T.leftFusion D X)) ≫
            T.obj W ◁ (T.map (ε_ (T.obj X) D) ≫ Functor.OplaxMonoidal.η T.toFunctor) ≫
              (ρ_ _).hom ≫ T.μ.app X := by
          simp only [antipodePairing, comp_whiskerRight, Category.assoc, p, W, D]
          rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
            rightUnitor_naturality]
          simp
        _ = inv (T.leftFusion (𝟙_ C) X) ≫ T.map (η_ (T.obj X) D ▷ T.obj X) ≫
            T.map (α_ W D (T.obj X)).hom ≫ T.map (W ◁ ε_ (T.obj X) D) ≫
            δ T.toFunctor W (𝟙_ C) ≫ T.obj W ◁ Functor.OplaxMonoidal.η T.toFunctor ≫
              (ρ_ _).hom ≫ T.μ.app X := by
          rw [hδ, Category.assoc, Category.assoc, reassoc_of% (hnat _ X), whiskerLeft_comp_assoc,
            Functor.OplaxMonoidal.δ_natural_right_assoc]
        _ = inv (T.leftFusion (𝟙_ C) X) ≫ T.map ((η_ (T.obj X) D ▷ T.obj X) ≫
            (α_ W D (T.obj X)).hom ≫ W ◁ ε_ (T.obj X) D ≫ (ρ_ _).hom) ≫ T.μ.app X := by
          simp only [T.map_comp, Category.assoc]
          rw [Functor.OplaxMonoidal.right_unitality_hom_assoc]
        _ = inv (T.leftFusion (𝟙_ C) X) ≫ T.map (λ_ (T.obj X)).hom ≫ T.μ.app X := by
          congr 3
          rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc (η_ _ _ ▷ _)]
          simp only [W, D, Category.assoc]
          rw [ExactPairing.evaluation_coevaluation_assoc]
          simp
        _ = _ := hu
    symm
    calc
      _ = p ≫ W ◁ T.antipodeOfFusion X := by
        simp [p, W, D, MonoidalCategory.tensorHom_def]
      _ = 𝟙 _ ⊗≫ (p ▷ (𝟙_ C) ≫ (W ⊗ T.obj D) ◁ (η_ X (Xᘁ : C) ≫ T.η.app X ▷ Xᘁ)) ⊗≫
          (W ◁ T.antipodePairing X) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
        simp only [antipodeOfFusion, W, D]; monoidal
      _ = 𝟙 _ ⊗≫ T.obj (𝟙_ C) ◁ (η_ X (Xᘁ : C) ≫ T.η.app X ▷ Xᘁ) ⊗≫
          (p ▷ T.obj X ≫ (α_ _ _ _).hom ≫ W ◁ T.antipodePairing X ≫ (ρ_ W).hom) ▷ (Xᘁ : C) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (T.obj (𝟙_ C) ◁ (η_ X (Xᘁ : C) ≫ T.η.app X ▷ Xᘁ) ≫
          Functor.OplaxMonoidal.η T.toFunctor ▷ (T.obj X ⊗ Xᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [hQ]; monoidal
      _ = _ := by
        rw [whisker_exchange]; monoidal
  · intro X Y f
    refine Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X) ?_
    have hK : inv (T.leftFusion ((T.obj Y)ᘁ : C) X) ≫
        T.map (((T.obj Y)ᘁ : C) ◁ T.map f) =
        T.obj ((T.obj Y)ᘁ : C) ◁ T.map f ≫ inv (T.leftFusion ((T.obj Y)ᘁ : C) Y) := by
      rw [IsIso.inv_comp_eq, ← reassoc_of% (map_whiskerLeft_comp_leftFusion (T := T) _ f),
        IsIso.hom_inv_id, Category.comp_id]
    simp only [comp_whiskerRight, Category.assoc, antipodeOfFusion_transpose,
      rightAdjointMate_comp_evaluation]
    rw [← whisker_exchange_assoc (T.antipodeOfFusion Y) f, antipodeOfFusion_transpose]
    erw [← whisker_exchange_assoc (T.map (rightAdjointMate (T.map f))) (T.η.app X)]
    rw [← whiskerLeft_comp_assoc _ f,
      show f ≫ T.η.app Y = T.η.app X ≫ T.map f from T.η.naturality f,
      whiskerLeft_comp_assoc]
    simp only [antipodePairing]
    rw [reassoc_of% (hnat (rightAdjointMate (T.map f)) X), ← Functor.map_comp_assoc,
      rightAdjointMate_comp_evaluation, Functor.map_comp_assoc, reassoc_of% hK]

/-- There is at most one left antipode. -/
theorem LeftAntipode.app_unique (s t : T.LeftAntipode) (X : C) : s.app X = t.app X := by
  have := s.isIso_leftFusion
  -- every antipode has the transpose of the candidate
  have key : ∀ r : T.LeftAntipode, r.app X = T.antipodeOfFusion X := by
    intro r
    let D : C := ((T.obj X)ᘁ : C)
    let q : T.obj D ⟶ D := T.map (rightAdjointMate (T.μ.app X)) ≫ r.app (T.obj X)
    have hq : q ▷ T.obj X ≫ ε_ (T.obj X) D = T.antipodePairing X := by
      rw [antipodePairing, IsIso.eq_inv_comp, leftFusion, Category.assoc,
        whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc]
      have hqm : q ≫ rightAdjointMate (T.μ.app X) = T.map (rightAdjointMate (T.μ.app X)) ≫
          (T.map (rightAdjointMate (T.μ.app (T.obj X))) ≫ r.app (T.obj (T.obj X))) := by
        simp only [q, Category.assoc]
        rw [← r.naturality, ← T.map_comp_assoc, ← comp_rightAdjointMate, T.assoc X,
          comp_rightAdjointMate, T.map_comp_assoc]
        rfl
      rw [hqm, comp_whiskerRight_assoc, Functor.OplaxMonoidal.δ_natural_left_assoc]
      dsimp only [Functor.comp_obj]
      rw [← r.evaluation (T.obj X), ← Functor.map_comp_assoc, ← comp_whiskerRight_assoc,
        ← comp_rightAdjointMate, T.left_unit X, rightAdjointMate_id]
      erw [id_whiskerRight, Category.id_comp]
    have hr : r.app X = q ≫ rightAdjointMate (T.η.app X) := by
      simp only [q, Category.assoc]
      rw [← r.naturality, ← T.map_comp_assoc, ← comp_rightAdjointMate, T.right_unit X]
      erw [rightAdjointMate_id, T.map_id, Category.id_comp]
      rfl
    refine Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X) ?_
    rw [antipodeOfFusion_transpose, hr, comp_whiskerRight_assoc]
    erw [rightAdjointMate_comp_evaluation]
    rw [← whisker_exchange_assoc, hq]
  rw [key s, key t]

end Left

section Right

open MonoidalOpposite

variable [LeftRigidCategory C]

/-- The transpose of a map of the monoidal opposite is the transpose on the other side. -/
theorem rightAdjointMate_mop {X Y : C} (f : X ⟶ Y) :
    letI := MonoidalOpposite.rightRigidCategory C
    rightAdjointMate f.mop = (leftAdjointMate f).mop := by
  apply Quiver.Hom.unmop_inj
  simp [rightAdjointMate, leftAdjointMate]
  rfl

/-- A right antipode is a left antipode of the opposite bimonad. -/
def RightAntipode.toMop (s : T.RightAntipode) :
    letI := MonoidalOpposite.rightRigidCategory C
    T.mop.LeftAntipode :=
  letI := MonoidalOpposite.rightRigidCategory C
  { app := fun X => (s.app X.unmop).mop
    evaluation := fun X => Quiver.Hom.unmop_inj (by
      have h₁ := rightAdjointMate_mop (T.η.app X.unmop)
      have h₂ := rightAdjointMate_mop (T.μ.app X.unmop)
      erw [h₁, h₂]
      exact s.evaluation X.unmop)
    coevaluation := fun X => Quiver.Hom.unmop_inj (s.coevaluation X.unmop)
    naturality := fun {X Y} f => Quiver.Hom.unmop_inj (by
      have h₁ := rightAdjointMate_mop (T.map f.unmop)
      have h₂ := rightAdjointMate_mop f.unmop
      erw [h₁, h₂]
      exact s.naturality f.unmop) }

/-- A left antipode of the opposite bimonad is a right antipode. -/
theorem nonempty_rightAntipode_of_mop
    (h : letI := MonoidalOpposite.rightRigidCategory C; Nonempty T.mop.LeftAntipode) :
    Nonempty T.RightAntipode := by
  obtain ⟨s⟩ := h
  let := MonoidalOpposite.rightRigidCategory C
  refine ⟨⟨fun X => (s.app (MonoidalOpposite.mop X)).unmop, fun X => ?_, fun X => ?_,
    fun {X Y} f => ?_⟩⟩
  · have := congrArg Quiver.Hom.unmop (s.evaluation (MonoidalOpposite.mop X))
    erw [rightAdjointMate_mop (T.η.app X), rightAdjointMate_mop (T.μ.app X)] at this
    exact this
  · exact congrArg Quiver.Hom.unmop (s.coevaluation (MonoidalOpposite.mop X))
  · have := congrArg Quiver.Hom.unmop (s.naturality f.mop)
    erw [rightAdjointMate_mop (T.map f), rightAdjointMate_mop f] at this
    exact this

/-- A right antipode makes the right fusion operators invertible. -/
theorem RightAntipode.isIso_rightFusion (s : T.RightAntipode) (X Y : C) :
    IsIso (T.rightFusion X Y) := by
  let := MonoidalOpposite.rightRigidCategory C
  have := s.toMop.isIso_leftFusion (MonoidalOpposite.mop Y) (MonoidalOpposite.mop X)
  exact inferInstanceAs (IsIso ((unmopFunctor C).map
    (T.mop.leftFusion (MonoidalOpposite.mop Y) (MonoidalOpposite.mop X))))

variable (T) in
/-- Invertible right fusion operators give a right antipode. -/
theorem nonempty_rightAntipode (h : ∀ W Y : C, IsIso (T.rightFusion W Y)) :
    Nonempty T.RightAntipode := by
  let := MonoidalOpposite.rightRigidCategory C
  refine nonempty_rightAntipode_of_mop (T.mop.nonempty_leftAntipode fun W Y => ?_)
  have := h Y.unmop W.unmop
  exact inferInstanceAs (IsIso ((mopFunctor C).map (T.rightFusion Y.unmop W.unmop)))

/-- There is at most one right antipode. -/
theorem RightAntipode.app_unique (s t : T.RightAntipode) (X : C) : s.app X = t.app X := by
  let := MonoidalOpposite.rightRigidCategory C
  exact congrArg Quiver.Hom.unmop (s.toMop.app_unique t.toMop (MonoidalOpposite.mop X))

end Right

variable (T) in
/-- On a category with duals on both sides a bimonad is a Hopf monad exactly when it has a left
and a right antipode. -/
theorem isHopfMonad_iff_antipodes [RightRigidCategory C] [LeftRigidCategory C] [T.IsBimonad] :
    T.IsHopfMonad ↔ Nonempty T.LeftAntipode ∧ Nonempty T.RightAntipode :=
  ⟨fun h => ⟨T.nonempty_leftAntipode h.isIso_leftFusion,
      T.nonempty_rightAntipode h.isIso_rightFusion⟩,
    fun ⟨⟨s⟩, ⟨t⟩⟩ =>
      { isIso_leftFusion := s.isIso_leftFusion
        isIso_rightFusion := t.isIso_rightFusion }⟩

end CategoryTheory.Monad
