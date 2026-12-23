/-
R-matrices of a Hopf monad are the braidings of its modules.
-/
import Canon.Lemmas.CategoryTheory.RMatrixBraiding

/-!
# R-matrices and braidings

By a theorem of Bruguières and Virelizier the assignment `R ↦ (s ⊗ r) R_{M,N}`, for modules
`(M, r)` and `(N, s)`, is a bijection between the R-matrices of a Hopf monad and the braidings of
its monoidal category of modules. Here every braiding is shown to come from exactly one R-matrix,
`R_{X,Y} = τ_{FX,FY}(η_X ⊗ η_Y)` for the free modules `FX` and `FY`.

## Main statements

* `Checks.HopfMonad.rMatrix_bijective`: R-matrices correspond to braidings.
-/

universe v u

namespace Checks.HopfMonad

open CategoryTheory MonoidalCategory Monad

open Functor.OplaxMonoidal (δ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : Monad C} [T.toFunctor.OplaxMonoidal]

section

variable [T.IsBimonad] (b : @BraidedCategory T.Algebra _ (Algebra.monoidalCategory (T := T)))

/-- The underlying morphism of the braiding of two modules. -/
def braid (M N : T.Algebra) : M.A ⊗ N.A ⟶ N.A ⊗ M.A :=
  (@BraidedCategory.braiding T.Algebra _ (Algebra.monoidalCategory (T := T)) b M N).hom.f

/-- The braiding of two free modules. -/
def freeBraid (X Y : C) : T.obj X ⊗ T.obj Y ⟶ T.obj Y ⊗ T.obj X :=
  braid b (T.free.obj X) (T.free.obj Y)

/-- The source's family `R_{X,Y} = τ_{FX,FY}(η_X ⊗ η_Y)` of a braiding `τ` of the modules. -/
def rMatrixOfBraiding (X Y : C) : X ⊗ Y ⟶ T.obj Y ⊗ T.obj X :=
  (T.η.app X ⊗ₘ T.η.app Y) ≫ freeBraid b X Y

/-- The braiding is natural for linear morphisms. -/
theorem braid_natural {M M' N N' : T.Algebra} (f : M ⟶ M') (g : N ⟶ N') :
    (f.f ⊗ₘ g.f) ≫ braid b M' N' = braid b M N ≫ (g.f ⊗ₘ f.f) :=
  letI := Algebra.monoidalCategory (T := T)
  letI := b
  congrArg Algebra.Hom.f (BraidedCategory.braiding_naturality f g)

/-- The braiding is linear. -/
theorem braid_linear (M N : T.Algebra) :
    T.map (braid b M N) ≫ δ T.toFunctor N.A M.A ≫ (N.a ⊗ₘ M.a) =
      (δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a)) ≫ braid b M N :=
  (@BraidedCategory.braiding T.Algebra _ (Algebra.monoidalCategory (T := T)) b M N).hom.h

/-- The tensor product of two modules. -/
abbrev tensorModule (M N : T.Algebra) : T.Algebra :=
  (Algebra.monoidalCategory (T := T)).tensorObj M N

/-- The unit module. -/
abbrev unitModule : T.Algebra :=
  (Algebra.monoidalCategory (T := T)).tensorUnit

/-- The comultiplication `T₂(X, Y)` is linear for the free modules. -/
def comulHom (X Y : C) :
    T.free.obj (X ⊗ Y) ⟶ tensorModule (T.free.obj X) (T.free.obj Y) where
  f := δ T.toFunctor X Y
  h := (IsBimonad.mul_δ X Y).symm

/-- The counit `T₀` is linear. -/
def counitHom : T.free.obj (𝟙_ C) ⟶ unitModule (T := T) where
  f := Functor.OplaxMonoidal.η T.toFunctor
  h := IsBimonad.mul_counit.symm

/-- The action of a module is linear on the free module. -/
def actionHom (M : T.Algebra) : T.free.obj M.A ⟶ M where
  f := M.a
  h := M.assoc.symm

/-- The hexagon for a tensor product in the second argument. -/
theorem braid_tensor_right (M N P : T.Algebra) :
    braid b M (tensorModule N P) = (α_ M.A N.A P.A).inv ≫ braid b M N ▷ P.A ≫
      (α_ N.A M.A P.A).hom ≫ N.A ◁ braid b M P ≫ (α_ N.A P.A M.A).inv := by
  have h : (α_ M.A N.A P.A).hom ≫ braid b M (tensorModule N P) ≫ (α_ N.A P.A M.A).hom =
      (braid b M N ⊗ₘ 𝟙 P.A) ≫ (α_ N.A M.A P.A).hom ≫ (𝟙 N.A ⊗ₘ braid b M P) :=
    letI := Algebra.monoidalCategory (T := T)
    letI := b
    congrArg Algebra.Hom.f (BraidedCategory.hexagon_forward M N P)
  rw [tensorHom_id, id_tensorHom] at h
  rw [← cancel_mono (α_ N.A P.A M.A).hom, ← cancel_epi (α_ M.A N.A P.A).hom, h]
  simp

/-- The hexagon for a tensor product in the first argument. -/
theorem braid_tensor_left (M N P : T.Algebra) :
    braid b (tensorModule M N) P = (α_ M.A N.A P.A).hom ≫ M.A ◁ braid b N P ≫
      (α_ M.A P.A N.A).inv ≫ braid b M P ▷ N.A ≫ (α_ P.A M.A N.A).hom := by
  have h : (α_ M.A N.A P.A).inv ≫ braid b (tensorModule M N) P ≫ (α_ P.A M.A N.A).inv =
      (𝟙 M.A ⊗ₘ braid b N P) ≫ (α_ M.A P.A N.A).inv ≫ (braid b M P ⊗ₘ 𝟙 N.A) :=
    letI := Algebra.monoidalCategory (T := T)
    letI := b
    congrArg Algebra.Hom.f (BraidedCategory.hexagon_reverse M N P)
  rw [tensorHom_id, id_tensorHom] at h
  rw [← cancel_mono (α_ P.A M.A N.A).inv, ← cancel_epi (α_ M.A N.A P.A).inv, h]
  simp

/-- The braiding with the unit module in the first argument. -/
theorem braid_unit_left (M : T.Algebra) :
    braid b unitModule M = (λ_ M.A).hom ≫ (ρ_ M.A).inv :=
  letI := Algebra.monoidalCategory (T := T)
  letI := b
  congrArg Algebra.Hom.f (braiding_tensorUnit_left M)

/-- The braiding with the unit module in the second argument. -/
theorem braid_unit_right (M : T.Algebra) :
    braid b M unitModule = (ρ_ M.A).hom ≫ (λ_ M.A).inv :=
  letI := Algebra.monoidalCategory (T := T)
  letI := b
  congrArg Algebra.Hom.f (braiding_tensorUnit_right M)

/-- The actions carry the braiding of the free modules to that of the modules. -/
theorem freeBraid_action (M N : T.Algebra) :
    freeBraid b M.A N.A ≫ (N.a ⊗ₘ M.a) = (M.a ⊗ₘ N.a) ≫ braid b M N :=
  (braid_natural b (actionHom M) (actionHom N)).symm

/-- The braiding of free modules is natural. -/
theorem freeBraid_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (T.map f ⊗ₘ T.map g) ≫ freeBraid b X' Y' = freeBraid b X Y ≫ (T.map g ⊗ₘ T.map f) :=
  braid_natural b (T.free.map f) (T.free.map g)

/-- The braiding of free modules is linear. -/
theorem freeBraid_linear (X Y : C) :
    T.map (freeBraid b X Y) ≫ δ T.toFunctor (T.obj Y) (T.obj X) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) =
      (δ T.toFunctor (T.obj X) (T.obj Y) ≫ (T.μ.app X ⊗ₘ T.μ.app Y)) ≫ freeBraid b X Y :=
  braid_linear b (T.free.obj X) (T.free.obj Y)

/-- The multiplications carry the braiding of free modules on free modules to that of the free
modules. -/
theorem freeBraid_mul (X Y : C) :
    freeBraid b (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) =
      (T.μ.app X ⊗ₘ T.μ.app Y) ≫ freeBraid b X Y :=
  freeBraid_action b (T.free.obj X) (T.free.obj Y)

/-- The braiding of two modules is given by the family `R`: it is `(s ⊗ r) R_{M,N}`. -/
theorem braid_eq (M N : T.Algebra) :
    braid b M N = rMatrixOfBraiding b M.A N.A ≫ (N.a ⊗ₘ M.a) := by
  rw [rMatrixOfBraiding, Category.assoc, freeBraid_action, tensorHom_comp_tensorHom_assoc, M.unit,
    N.unit, id_tensorHom_id, Category.id_comp]

/-- The first hexagon, for free modules. -/
theorem freeBraid_tensor_left (X Y Z : C) :
    freeBraid b (X ⊗ Y) Z ≫ T.obj Z ◁ δ T.toFunctor X Y =
      δ T.toFunctor X Y ▷ T.obj Z ≫ (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫
        T.obj X ◁ freeBraid b Y Z ≫ (α_ (T.obj X) (T.obj Z) (T.obj Y)).inv ≫
          freeBraid b X Z ▷ T.obj Y ≫ (α_ (T.obj Z) (T.obj X) (T.obj Y)).hom := by
  have h : (δ T.toFunctor X Y ⊗ₘ 𝟙 (T.obj Z)) ≫
        braid b (tensorModule (T.free.obj X) (T.free.obj Y)) (T.free.obj Z) =
      freeBraid b (X ⊗ Y) Z ≫ (𝟙 (T.obj Z) ⊗ₘ δ T.toFunctor X Y) :=
    braid_natural b (comulHom X Y) (𝟙 (T.free.obj Z))
  rw [tensorHom_id, id_tensorHom] at h
  exact h.symm.trans (whisker_eq _ (braid_tensor_left b _ _ _))

/-- The second hexagon, for free modules. -/
theorem freeBraid_tensor_right (X Y Z : C) :
    freeBraid b X (Y ⊗ Z) ≫ δ T.toFunctor Y Z ▷ T.obj X =
      T.obj X ◁ δ T.toFunctor Y Z ≫ (α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫
        freeBraid b X Y ▷ T.obj Z ≫ (α_ (T.obj Y) (T.obj X) (T.obj Z)).hom ≫
          T.obj Y ◁ freeBraid b X Z ≫ (α_ (T.obj Y) (T.obj Z) (T.obj X)).inv := by
  have h : (𝟙 (T.obj X) ⊗ₘ δ T.toFunctor Y Z) ≫
        braid b (T.free.obj X) (tensorModule (T.free.obj Y) (T.free.obj Z)) =
      freeBraid b X (Y ⊗ Z) ≫ (δ T.toFunctor Y Z ⊗ₘ 𝟙 (T.obj X)) :=
    braid_natural b (𝟙 (T.free.obj X)) (comulHom Y Z)
  rw [tensorHom_id, id_tensorHom] at h
  exact h.symm.trans (whisker_eq _ (braid_tensor_right b _ _ _))

/-- The family at a free module in the second argument. -/
theorem rMatrixOfBraiding_mul_left (X Z : C) :
    rMatrixOfBraiding b X (T.obj Z) ≫ T.μ.app Z ▷ T.obj X =
      T.η.app X ▷ T.obj Z ≫ freeBraid b X Z := by
  have h : (𝟙 (T.obj X) ⊗ₘ T.μ.app Z) ≫ freeBraid b X Z =
      freeBraid b X (T.obj Z) ≫ (T.μ.app Z ⊗ₘ 𝟙 (T.obj X)) :=
    braid_natural b (𝟙 (T.free.obj X)) (actionHom (T.free.obj Z))
  rw [rMatrixOfBraiding, Category.assoc, ← tensorHom_id, ← h, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, T.left_unit, ← tensorHom_id]
  rfl

/-- The family at a free module in the first argument. -/
theorem rMatrixOfBraiding_mul_right (X Z : C) :
    rMatrixOfBraiding b (T.obj X) Z ≫ T.obj Z ◁ T.μ.app X =
      T.obj X ◁ T.η.app Z ≫ freeBraid b X Z := by
  have h : (T.μ.app X ⊗ₘ 𝟙 (T.obj Z)) ≫ freeBraid b X Z =
      freeBraid b (T.obj X) Z ≫ (𝟙 (T.obj Z) ⊗ₘ T.μ.app X) :=
    braid_natural b (actionHom (T.free.obj X)) (𝟙 (T.free.obj Z))
  rw [rMatrixOfBraiding, Category.assoc, ← id_tensorHom, ← h, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, T.left_unit, ← id_tensorHom]
  rfl

end

section

variable [RightRigidCategory C] [T.IsHopfMonad]
  (b : @BraidedCategory T.Algebra _ (Algebra.monoidalCategory (T := T)))

/-- The family of a braiding of the modules is an R-matrix. -/
theorem isRMatrix_rMatrixOfBraiding : T.IsRMatrix (rMatrixOfBraiding b) where
  natural f g := by
    rw [rMatrixOfBraiding, rMatrixOfBraiding, tensorHom_comp_tensorHom_assoc, Category.assoc,
      ← freeBraid_natural, tensorHom_comp_tensorHom_assoc]
    exact eq_whisker (congrArg₂ (· ⊗ₘ ·) (T.η.naturality f) (T.η.naturality g)) _
  comm_δ X Y := by
    have h₁ : (T.map (T.η.app X) ⊗ₘ T.map (T.η.app Y)) ≫ (T.μ.app X ⊗ₘ T.μ.app Y) =
        𝟙 (T.obj X ⊗ T.obj Y) := by
      rw [tensorHom_comp_tensorHom, T.right_unit, T.right_unit]
      exact id_tensorHom_id _ _
    have h₂ : (T.η.app (T.obj X) ⊗ₘ T.η.app (T.obj Y)) ≫ (T.μ.app X ⊗ₘ T.μ.app Y) =
        𝟙 (T.obj X ⊗ T.obj Y) := by
      rw [tensorHom_comp_tensorHom, T.left_unit, T.left_unit]
      exact id_tensorHom_id _ _
    rw [rMatrixOfBraiding, rMatrixOfBraiding, T.map_comp, Category.assoc, Category.assoc,
      freeBraid_linear, freeBraid_mul, reassoc_of% h₂, Category.assoc,
      ← Functor.OplaxMonoidal.δ_natural_assoc, reassoc_of% h₁]
  tensor_left X Y Z := by
    have h : T.η.app (X ⊗ Y) ≫ δ T.toFunctor X Y = T.η.app X ⊗ₘ T.η.app Y :=
      IsBimonad.unit_δ X Y
    calc
      _ = (T.η.app (X ⊗ Y) ⊗ₘ T.η.app Z) ≫ freeBraid b (X ⊗ Y) Z ≫
            T.obj Z ◁ δ T.toFunctor X Y := by rw [rMatrixOfBraiding, Category.assoc]
      _ = ((T.η.app (X ⊗ Y) ≫ δ T.toFunctor X Y) ⊗ₘ T.η.app Z) ≫
            (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫ T.obj X ◁ freeBraid b Y Z ≫
              (α_ (T.obj X) (T.obj Z) (T.obj Y)).inv ≫ freeBraid b X Z ▷ T.obj Y ≫
                (α_ (T.obj Z) (T.obj X) (T.obj Y)).hom := by
        rw [freeBraid_tensor_left, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
      _ = (α_ X Y Z).hom ≫ X ◁ rMatrixOfBraiding b Y Z ≫ (α_ X (T.obj Z) (T.obj Y)).inv ≫
            (T.η.app X ▷ T.obj Z ≫ freeBraid b X Z) ▷ T.obj Y ≫
              (α_ (T.obj Z) (T.obj X) (T.obj Y)).hom := by
        rw [h, associator_naturality_assoc, MonoidalCategory.tensorHom_def', Category.assoc,
          ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, rMatrixOfBraiding]
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        rfl
      _ = _ := by
        rw [← rMatrixOfBraiding_mul_left]
        simp
  tensor_right X Y Z := by
    have h : T.η.app (Y ⊗ Z) ≫ δ T.toFunctor Y Z = T.η.app Y ⊗ₘ T.η.app Z :=
      IsBimonad.unit_δ Y Z
    calc
      _ = (T.η.app X ⊗ₘ T.η.app (Y ⊗ Z)) ≫ freeBraid b X (Y ⊗ Z) ≫
            δ T.toFunctor Y Z ▷ T.obj X := by rw [rMatrixOfBraiding, Category.assoc]
      _ = (T.η.app X ⊗ₘ (T.η.app (Y ⊗ Z) ≫ δ T.toFunctor Y Z)) ≫
            (α_ (T.obj X) (T.obj Y) (T.obj Z)).inv ≫ freeBraid b X Y ▷ T.obj Z ≫
              (α_ (T.obj Y) (T.obj X) (T.obj Z)).hom ≫ T.obj Y ◁ freeBraid b X Z ≫
                (α_ (T.obj Y) (T.obj Z) (T.obj X)).inv := by
        rw [freeBraid_tensor_right, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
      _ = (α_ X Y Z).inv ≫ rMatrixOfBraiding b X Y ▷ Z ≫ (α_ (T.obj Y) (T.obj X) Z).hom ≫
            T.obj Y ◁ (T.obj X ◁ T.η.app Z ≫ freeBraid b X Z) ≫
              (α_ (T.obj Y) (T.obj Z) (T.obj X)).inv := by
        rw [h, associator_inv_naturality_assoc, MonoidalCategory.tensorHom_def, Category.assoc,
          whisker_exchange_assoc, associator_naturality_right_assoc, rMatrixOfBraiding]
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        rfl
      _ = _ := by
        rw [← rMatrixOfBraiding_mul_right]
        simp
  unit_left X := by
    have h : freeBraid b (𝟙_ C) X ≫ T.obj X ◁ Functor.OplaxMonoidal.η T.toFunctor =
        Functor.OplaxMonoidal.η T.toFunctor ▷ T.obj X ≫
          (λ_ (T.obj X)).hom ≫ (ρ_ (T.obj X)).inv := by
      rw [← id_tensorHom, ← tensorHom_id]
      exact (braid_natural b counitHom (𝟙 (T.free.obj X))).symm.trans
        (whisker_eq _ (braid_unit_left b (T.free.obj X)))
    have h' : T.η.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η T.toFunctor = 𝟙 (𝟙_ C) :=
      IsBimonad.unit_counit
    rw [rMatrixOfBraiding, Category.assoc, reassoc_of% h, Iso.inv_hom_id, Category.comp_id,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h', Category.comp_id]
    exact (eq_whisker (id_tensorHom _ _) _).trans (leftUnitor_naturality _)
  unit_right X := by
    have h : freeBraid b X (𝟙_ C) ≫ Functor.OplaxMonoidal.η T.toFunctor ▷ T.obj X =
        T.obj X ◁ Functor.OplaxMonoidal.η T.toFunctor ≫
          (ρ_ (T.obj X)).hom ≫ (λ_ (T.obj X)).inv := by
      rw [← id_tensorHom, ← tensorHom_id]
      exact (braid_natural b (𝟙 (T.free.obj X)) counitHom).symm.trans
        (whisker_eq _ (braid_unit_right b (T.free.obj X)))
    have h' : T.η.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η T.toFunctor = 𝟙 (𝟙_ C) :=
      IsBimonad.unit_counit
    rw [rMatrixOfBraiding, Category.assoc, reassoc_of% h, Iso.inv_hom_id, Category.comp_id,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, h', Category.comp_id]
    exact (eq_whisker (tensorHom_id _ _) _).trans (rightUnitor_naturality _)

/-- The assignment `R ↦ (s ⊗ r) R_{M,N}` is a bijection between the R-matrices of a Hopf monad and
the braidings of its modules: every R-matrix gives exactly one braiding, and every braiding comes
from exactly one R-matrix. -/
theorem rMatrix_bijective :
    (∀ R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X, T.IsRMatrix R →
      ∃! b : @BraidedCategory T.Algebra _ Algebra.monoidalCategory,
        ∀ M N : T.Algebra, braid b M N = R M.A N.A ≫ (N.a ⊗ₘ M.a)) ∧
    ∀ b : @BraidedCategory T.Algebra _ Algebra.monoidalCategory,
      ∃! R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X, T.IsRMatrix R ∧
        ∀ M N : T.Algebra, braid b M N = R M.A N.A ≫ (N.a ⊗ₘ M.a) := by
  constructor
  · intro R hR
    obtain ⟨b, hb⟩ := hR.exists_braidedCategory
    refine ⟨b, hb, fun b' hb' => ?_⟩
    let := Algebra.monoidalCategory (T := T)
    have h : b'.braiding = b.braiding :=
      funext fun M => funext fun N => Iso.ext (Algebra.Hom.ext ((hb' M N).trans (hb M N).symm))
    cases b
    cases b'
    cases h
    rfl
  · intro b
    refine ⟨rMatrixOfBraiding b, ⟨isRMatrix_rMatrixOfBraiding b, braid_eq b⟩, ?_⟩
    rintro R ⟨hR, h⟩
    funext X Y
    have h₁ : (T.map (T.η.app Y) ⊗ₘ T.map (T.η.app X)) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) =
        𝟙 (T.obj Y ⊗ T.obj X) := by
      rw [tensorHom_comp_tensorHom, T.right_unit, T.right_unit]
      exact id_tensorHom_id _ _
    have h₂ : freeBraid b X Y = R (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) :=
      h (T.free.obj X) (T.free.obj Y)
    rw [rMatrixOfBraiding, h₂, reassoc_of% (hR.natural (T.η.app X) (T.η.app Y)), h₁]
    exact (Category.comp_id _).symm

end

end Checks.HopfMonad
