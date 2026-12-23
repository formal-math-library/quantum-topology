import Canon.Lemmas.AGS.GenusAction
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The loops generate the loop algebra

With a faithful action in which the operators of the loops form a handle family, the product of
the factor inclusions is invertible.  Hence a map of algebras out of the loop algebra is
determined by the monodromies of the loops.

## Main definitions

* `DefectTQFT.factorProduct`: the product of the inclusions of the first factors.

## Main results

* `DefectTQFT.algebraHom_ext`: maps of algebras that agree on the monodromies of the loops.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj _root_.AGS

namespace DefectTQFT

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The product of the images of the factors in an algebra. -/
def factorProduct {A F : C} [MonObj A] :
    (m : ℕ) → (Fin m → (F ⟶ A)) → (GluingPattern.tensorPow F m ⟶ A)
  | 0, _ => η[A]
  | m + 1, a => (factorProduct m (a ∘ Fin.castSucc) ⊗ₘ a (Fin.last m)) ≫ μ[A]

/-- The product of the images under a map of algebras. -/
theorem factorProduct_comp {A B F : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f] :
    ∀ m (a : Fin m → (F ⟶ A)), factorProduct m a ≫ f = factorProduct m fun i => a i ≫ f
  | 0, _ => IsMonHom.one_hom f
  | m + 1, a => by
    show ((factorProduct m (a ∘ Fin.castSucc) ⊗ₘ a (Fin.last m)) ≫ μ) ≫ f =
      (factorProduct m (fun i => a i.castSucc ≫ f) ⊗ₘ (a (Fin.last m) ≫ f)) ≫ μ
    rw [← factorProduct_comp f m fun i => a i.castSucc]
    exact (Category.assoc _ _ _).trans ((congrArg _ (IsMonHom.mul_hom f)).trans
      (MonoidalCategory.tensorHom_comp_tensorHom_assoc _ _ _ _ _))

/-- The product acts by the iterated action. -/
theorem factorProduct_whiskerRight_comp {A F W : C} [MonObj A] {act : A ⊗ W ⟶ W}
    (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act)
    (hone : η[A] ▷ W ≫ act = (λ_ W).hom) (b : ℕ → (F ⊗ W ⟶ W)) :
    ∀ m (a : Fin m → (F ⟶ A)), (∀ i : Fin m, a i ▷ W ≫ act = b i) →
      factorProduct m a ▷ W ≫ act = iterAction b m
  | 0, _, _ => hone
  | m + 1, a, h => by
    have ih := factorProduct_whiskerRight_comp hmul hone b m (a ∘ Fin.castSucc)
      fun i => h i.castSucc
    show (((factorProduct m (a ∘ Fin.castSucc) ⊗ₘ a (Fin.last m)) ≫ μ) ▷ W) ≫ act =
      (α_ (GluingPattern.tensorPow F m) F W).hom ≫ GluingPattern.tensorPow F m ◁ b m ≫
        iterAction b m
    rw [← ih, show b m = a (Fin.last m) ▷ W ≫ act from (h (Fin.last m)).symm]
    generalize factorProduct m (a ∘ Fin.castSucc) = p
    simp only [comp_whiskerRight, Category.assoc, hmul, MonoidalCategory.tensorHom_def',
      MonoidalCategory.whiskerLeft_comp]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_naturality_middle_assoc, whisker_exchange_assoc]

variable [BraidedCategory C] [RightRigidCategory C] {F : CoendAlgebra C}
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {W : C} {g : ℕ}
  {t : ∀ V : C, V ⟶ V} {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsHandleFamily F t g φ)
  {act : (graphAlgebra F g).X ⊗ W ⟶ W}
  (hmul : μ[(graphAlgebra F g).X] ▷ W ≫ act = (α_ _ _ W).hom ≫ _ ◁ act ≫ act)
  (hone : η[(graphAlgebra F g).X] ▷ W ≫ act = (λ_ W).hom) (hfaith : IsFaithfulAction act)
  (hgen : ∀ (i : Fin (2 * g)) (V : C),
    matrixOperator act (generator (GluingPattern.puncturedTorus.rep g) F i V) = φ i V)

include hφ hmul hone hfaith hgen

/-- **A map of algebras is determined by the monodromies of the loops.** -/
theorem algebraHom_ext {B : C} [MonObj B] {f f' : (graphAlgebra F g).X ⟶ B} [IsMonHom f]
    [IsMonHom f'] (h : ∀ i V, generator (GluingPattern.puncturedTorus.rep g) F i V ≫ f =
      generator (GluingPattern.puncturedTorus.rep g) F i V ≫ f') : f = f' := by
  let incl : Fin (2 * g) → (F.X ⟶ (graphAlgebra F g).X) := fun i => factorIncl F.one (2 * g) i
  obtain ⟨a₀, -⟩ := exists_action_of_natural F (fun V : C => 𝟙 (V ⊗ W)) (by simp)
  let b : ℕ → (F.X ⊗ W ⟶ W) := fun i => if hi : i < 2 * g then incl ⟨i, hi⟩ ▷ W ≫ act else a₀
  have hb : ∀ i : Fin (2 * g), incl i ▷ W ≫ act = b i := fun i => by simp [b, i.isLt]
  have hι : ∀ (i : Fin (2 * g)) (V : C) [HasRightDual V],
      F.ι V ▷ W ≫ incl i ▷ W ≫ act = (α_ (Vᘁ : C) V W).hom ≫ dualEval V (φ i V) := by
    intro i V d
    rw [← comp_whiskerRight_assoc, whiskerRight_comp_eq act (F.ι V ≫ incl i)]
    congr 2
    refine Eq.trans ?_ (hgen i V)
    have hn := @natural_matrixOperator C _ _ _ F W W (incl i ▷ W ≫ act) V V d
      (RightRigidCategory.rightDual V) (𝟙 V)
    simp only [id_whiskerRight, Category.id_comp, Category.comp_id] at hn
    have hm : ∀ (V : C) [HasRightDual V], matrixOperator act (F.ι V ≫ incl i) =
        matrixOperator (incl i ▷ W ≫ act) (F.ι V) := fun V _ =>
      matrixOperator_eq _ _ (by rw [comp_whiskerRight_assoc, ← whiskerRight_comp_eq])
    rw [hm V, ← hn, ← hm]
    rfl
  have hfb := hφ.faithful b fun i hi V d => by
    rw [← hb ⟨i, hi⟩]
    exact @hι ⟨i, hi⟩ V d
  let j := factorProduct (2 * g) incl
  have hj : ∀ Z : C, Function.Bijective fun x : Z ⟶ (graphAlgebra F g).X => x ≫ j := fun Z => by
    have e : (fun x : Z ⟶ (graphAlgebra F g).X => x ▷ W ≫ iterAction b (2 * g)) =
        (fun y : Z ⟶ (graphAlgebra F g).X => y ▷ W ≫ act) ∘ fun x => x ≫ j := funext fun x => by
      rw [← factorProduct_whiskerRight_comp hmul hone b (2 * g) incl hb]
      exact (comp_whiskerRight_assoc x j W act).symm
    have hbb := hfb.bijective Z
    exact (Function.Bijective.of_comp_iff' (hfaith.bijective Z) _).1 (e ▸ hbb)
  obtain ⟨j', hj'⟩ : ∃ j', j' ≫ j = 𝟙 _ := (hj _).2 (𝟙 _)
  have hincl : ∀ i, incl i ≫ f = incl i ≫ f' := fun i => F.hom_ext fun V d => by
    have hd := @CoendAlgebra.dinatural C _ _ _ F V V (RightRigidCategory.rightDual V) d (𝟙 V)
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hd
    rw [← hd, Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact ((Category.assoc _ _ _).symm.trans (h i V)).trans (Category.assoc _ _ _)
  have key : j ≫ f = j ≫ f' := by
    rw [factorProduct_comp, factorProduct_comp]
    exact congrArg (factorProduct (2 * g)) (funext hincl)
  calc f = (j' ≫ j) ≫ f := by rw [hj', Category.id_comp]
    _ = (j' ≫ j) ≫ f' := by rw [Category.assoc, key, Category.assoc]
    _ = f' := by rw [hj', Category.id_comp]

end DefectTQFT
