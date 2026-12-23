import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.TensorCat.FiniteTensorCategory
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The coend from one projective generator

Let `Y` be a projective object through finitely many copies of which the identity of every
projective object factors.  A morphism out of `Yᘁ ⊗ Y` that does not see whether an endomorphism of
`Y` acts on the right or, transposed, on the left is one leg of exactly one morphism out of the
coend of `Xᘁ ⊗ X`.

## Main definitions

* `FieldTheoryResults.DGGPR.IsGenerator`: a projective object that generates the projective objects.

## Main results

* `FieldTheoryResults.DGGPR.existsUnique_leg_comp_eq`: morphisms out of the coend are read on one leg.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace FieldTheoryResults.DGGPR

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A projective object through finitely many copies of which the identity of every projective
object factors. -/
def IsGenerator (Y : C) : Prop :=
  Projective Y ∧ ∀ P : C, Projective P → ∃ (n : ℕ) (a : Fin n → (P ⟶ Y)) (b : Fin n → (Y ⟶ P)),
    ∑ j, a j ≫ b j = 𝟙 P

/-- An object of which a generator is a retract, if projective, is a generator. -/
theorem IsGenerator.of_retract {Y Y' : C} (hY : IsGenerator Y) (hY' : Projective Y')
    (s : Y ⟶ Y') (r : Y' ⟶ Y) (h : s ≫ r = 𝟙 Y) : IsGenerator Y' := by
  refine ⟨hY', fun P hP => ?_⟩
  obtain ⟨n, a, b, hab⟩ := hY.2 P hP
  exact ⟨n, fun j => a j ≫ s, fun j => r ≫ b j, by simp [Category.assoc, reassoc_of% h, hab]⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]

/-- **Morphisms out of the coend read on the leg at a generator.** -/
theorem existsUnique_leg_comp_eq {k : Type w} [Field k] [Linear k C]
    (hC : TensorCat.IsFiniteTensorCategory k C) {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}
    (hj : TensorCat.IsRightDualCoend F j) {Y : C} (hY : IsGenerator Y) {Z : C}
    (g : (Yᘁ : C) ⊗ Y ⟶ Z) (hg : ∀ a : Y ⟶ Y, (aᘁ) ▷ Y ≫ g = (Yᘁ : C) ◁ a ≫ g) :
    ∃! h : F ⟶ Z, j Y ≫ h = g := by
  obtain ⟨A, hA⟩ := hC.2.abelian
  subst hA
  have := hC.2
  have := TensorCat.IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  have := hY.1
  -- morphisms out of a product with `X` are read after the morphisms from the generator
  have hext : ∀ (W : C) {X : C} (u v : W ⊗ X ⟶ Z),
      (∀ c : Y ⟶ X, W ◁ c ≫ u = W ◁ c ≫ v) → u = v := by
    intro W X u v h
    obtain ⟨n, a, b, hab⟩ := hY.2 (Projective.over X) inferInstance
    have := (tensorLeftAdjunction (ᘁW : C) W).isLeftAdjoint
    have : Epi (W ◁ Projective.π X) := (tensorLeft W).map_epi _
    rw [← cancel_epi (W ◁ Projective.π X), ← Category.id_comp (Projective.π X), ← hab,
      Preadditive.sum_comp, whiskerLeft_sum, Preadditive.sum_comp,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, h]
  have hdesc : ∀ X : C, ∃ gX : (Xᘁ : C) ⊗ X ⟶ Z,
      ∀ c : Y ⟶ X, (Xᘁ : C) ◁ c ≫ gX = (cᘁ) ▷ Y ≫ g := by
    intro X
    obtain ⟨n, a, b, hab⟩ := hY.2 (Projective.over X) inferInstance
    let q := Projective.π X
    let φ : (Xᘁ : C) ⊗ Projective.over X ⟶ Z := ∑ l, (((b l ≫ q)ᘁ) ⊗ₘ a l) ≫ g
    have hφ : ∀ c : Y ⟶ Projective.over X, (Xᘁ : C) ◁ c ≫ φ = ((c ≫ q)ᘁ) ▷ Y ≫ g := by
      intro c
      have hc : c ≫ q = ∑ l, (c ≫ a l) ≫ b l ≫ q := by
        conv_lhs => rw [← Category.comp_id c, ← hab]
        simp [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      rw [hc, ← show (∑ l, ((c ≫ a l) ≫ b l ≫ q)ᘁ) = ((∑ l, (c ≫ a l) ≫ b l ≫ q)ᘁ) from
        (map_sum (AddMonoidHom.mk' (fun f : Y ⟶ X => (fᘁ)) rightAdjointMate_add) _ _).symm,
        sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [comp_rightAdjointMate (f := c ≫ a l) (g := b l ≫ q), comp_whiskerRight, Category.assoc,
        hg,
        MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
    let ker : KernelFork q := KernelFork.ofι (kernel.ι q) (kernel.condition q)
    let colim := Abelian.epiIsCokernelOfKernel ker (kernelIsKernel q)
    have hz : (Xᘁ : C) ◁ kernel.ι q ≫ φ = 0 := hext _ _ _ fun c => by
      have hcq : (c ≫ kernel.ι q) ≫ q = 0 := by simp
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hφ, hcq,
        show ((0 : Y ⟶ X)ᘁ) = 0 from
          (AddMonoidHom.mk' (fun f : Y ⟶ X => (fᘁ)) rightAdjointMate_add).map_zero,
        MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
    have := (tensorLeftAdjunction X (Xᘁ : C)).isLeftAdjoint
    have : (tensorLeft (Xᘁ : C)).Additive := {}
    let colim' := CokernelCofork.mapIsColimit _ colim (tensorLeft (Xᘁ : C))
    obtain ⟨gX, hgX⟩ : ∃ gX : (Xᘁ : C) ⊗ X ⟶ Z, (Xᘁ : C) ◁ q ≫ gX = φ :=
      ⟨_, (CokernelCofork.IsColimit.desc' colim' φ hz).2⟩
    refine ⟨gX, fun c => ?_⟩
    rw [← Projective.factorThru_comp c q, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) hgX).trans (hφ _)
  choose G hG using hdesc
  have hdin : ∀ ⦃A B : C⦄ (f : A ⟶ B), (fᘁ) ▷ A ≫ G A = (Bᘁ : C) ◁ f ≫ G B := fun A B f =>
    hext _ _ _ fun c => by
      rw [whisker_exchange_assoc, hG, ← MonoidalCategory.whiskerLeft_comp_assoc, hG,
        comp_rightAdjointMate, comp_whiskerRight, Category.assoc]
  have hGY : G Y = g := by simpa using hG Y (𝟙 Y)
  obtain ⟨h, hh, huniq⟩ := hj.2 G hdin
  refine ⟨h, (hh Y).trans hGY, fun h' h'Y => huniq h' fun X => hext _ _ _ fun c => ?_⟩
  rw [hG, ← Category.assoc, ← hj.1 c, Category.assoc, h'Y]

end FieldTheoryResults.DGGPR
