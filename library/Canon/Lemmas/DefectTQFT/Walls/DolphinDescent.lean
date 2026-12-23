/-
The product of dolphins is universal among balanced morphisms.
-/
import Canon.Lemmas.DefectTQFT.Walls.DolphinProduct
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Descent along the product of two dolphins

* `DefectTQFT.Walls.exists_dolMul_desc`: a morphism out of `(N ⊗ K) ⊗ (N' ⊗ K')` that is balanced
  over `(A, B)` factors through `(N ⊗_A N') ⊗ (K ⊗_B K')`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B] [IsCommMonObj A] [IsCommMonObj B] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [BraidedCategory E] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
/-- A coequalizer whiskered on the right still factors every morphism that coequalizes. -/
theorem exists_desc_whiskerRight {X Y : E} (f g : X ⟶ Y) [HasCoequalizer f g] (W : E) {Z : E}
    (h : Y ⊗ W ⟶ Z) (w : f ▷ W ≫ h = g ▷ W ≫ h) :
    ∃ h' : coequalizer f g ⊗ W ⟶ Z, coequalizer.π f g ▷ W ≫ h' = h :=
  let l := isColimitCoforkMapOfIsColimit (tensorRight W) _ (coequalizerIsCoequalizer f g)
  ⟨(Cofork.IsColimit.desc' l h w).1, (Cofork.IsColimit.desc' l h w).2⟩

omit [BraidedCategory E] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A coequalizer whiskered on the left still factors every morphism that coequalizes. -/
theorem exists_desc_whiskerLeft {X Y : E} (f g : X ⟶ Y) [HasCoequalizer f g] (W : E) {Z : E}
    (h : W ⊗ Y ⟶ Z) (w : W ◁ f ≫ h = W ◁ g ≫ h) :
    ∃ h' : W ⊗ coequalizer f g ⟶ Z, W ◁ coequalizer.π f g ≫ h' = h :=
  let l := isColimitCoforkMapOfIsColimit (tensorLeft W) _ (coequalizerIsCoequalizer f g)
  ⟨(Cofork.IsColimit.desc' l h w).1, (Cofork.IsColimit.desc' l h w).2⟩

variable (N N' : LocalMod A) (K K' : LocalMod B)

/-- The middle exchange of two dolphins, on underlying objects. -/
abbrev dolSwap : (N.X ⊗ K.X) ⊗ (N'.X ⊗ K'.X) ⟶ (N.X ⊗ N'.X) ⊗ (K.X ⊗ K'.X) :=
  (tensorμ ((Center.ofBraided E).obj N.X) (revLift K.X) ((Center.ofBraided E).obj N'.X)
    (revLift K'.X)).f

omit [IsCommMonObj A] [IsCommMonObj B] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The middle exchange of two dolphins is invertible. -/
instance isIso_dolSwap : IsIso (dolSwap N N' K K') :=
  ⟨(tensorδ ((Center.ofBraided E).obj N.X) (revLift K.X) ((Center.ofBraided E).obj N'.X)
      (revLift K'.X)).f,
    congrArg Center.Hom.f (tensorμ_tensorδ ((Center.ofBraided E).obj N.X) (revLift K.X)
      ((Center.ofBraided E).obj N'.X) (revLift K'.X)),
    congrArg Center.Hom.f (tensorδ_tensorμ ((Center.ofBraided E).obj N.X) (revLift K.X)
      ((Center.ofBraided E).obj N'.X) (revLift K'.X))⟩

/-- The product of dolphins is the middle exchange followed by the two projections. -/
theorem dolMul_f :
    (dolMul N N' K K').f =
      dolSwap N N' K K' ≫ (LocalMod.tensorπ N N' ⊗ₘ LocalMod.tensorπ K K') := by
  rw [← projPos_f, ← projNeg_f]
  rfl

/-- The product of dolphins is an epimorphism. -/
instance epi_dolMul : Epi (dolMul N N' K K').f := by
  have : Epi (LocalMod.tensorπ N N' ▷ (K.X ⊗ K'.X)) :=
    inferInstanceAs (Epi ((tensorRight (K.X ⊗ K'.X)).map (coequalizer.π _ _)))
  have h₂ : Epi ((N ⊗ N').X ◁ LocalMod.tensorπ K K') :=
    inferInstanceAs (Epi ((tensorLeft (N ⊗ N').X).map (coequalizer.π _ _)))
  have : Epi (dolSwap N N' K K') := IsIso.epi_of_iso _
  rw [dolMul_f, MonoidalCategory.tensorHom_def]
  exact @epi_comp _ _ _ _ _ (dolSwap N N' K K') inferInstance _
    (@epi_comp _ _ _ _ _ (LocalMod.tensorπ N N' ▷ (K.X ⊗ K'.X)) inferInstance _ h₂)

omit [HasCoequalizers E] [IsCommMonObj A] [IsCommMonObj B]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A morphism out of two dolphins balanced over `A` coequalizes, after the middle exchange, the
two actions of `A` on the first pair. -/
theorem whiskerRight_coequalizes {Z : E} (h : (N.X ⊗ N'.X) ⊗ (K.X ⊗ K'.X) ⟶ Z)
    (hA : dolL N K ▷ (N'.X ⊗ K'.X) ≫ dolSwap N N' K K' ≫ h =
      (β_ A (N.X ⊗ K.X)).hom ▷ (N'.X ⊗ K'.X) ≫ (α_ _ _ _).hom ≫
        (N.X ⊗ K.X) ◁ dolL N' K' ≫ dolSwap N N' K K' ≫ h) :
    (N.act ▷ N'.X) ▷ (K.X ⊗ K'.X) ≫ h =
      ((α_ N.X A N'.X).hom ≫ N.X ◁ ((β_ A N'.X).hom ≫ N'.act)) ▷ (K.X ⊗ K'.X) ≫ h := by
  have hc : (β_ ((Center.ofBraided E).obj A) (revLift K.X)).hom ≫
      (β_ (revLift K.X) ((Center.ofBraided E).obj A)).hom = 𝟙 _ :=
    Center.ext _ _ (β_ A K.X).hom_inv_id
  let e := (α_ ((Center.ofBraided E).obj A) ((Center.ofBraided E).obj N.X) (revLift K.X)).inv ▷
      ((Center.ofBraided E).obj N'.X ⊗ revLift K'.X) ≫
    tensorμ ((Center.ofBraided E).obj A ⊗ (Center.ofBraided E).obj N.X) (revLift K.X)
      ((Center.ofBraided E).obj N'.X) (revLift K'.X)
  have : IsIso (tensorμ ((Center.ofBraided E).obj A ⊗ (Center.ofBraided E).obj N.X) (revLift K.X)
      ((Center.ofBraided E).obj N'.X) (revLift K'.X)) :=
    ⟨tensorδ .., tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
  have hei : IsIso e := inferInstance
  have : IsIso e.f :=
    ⟨(inv e).f, congrArg Center.Hom.f (IsIso.hom_inv_id e),
      congrArg Center.Hom.f (IsIso.inv_hom_id e)⟩
  have l₁ : dolL N K ▷ (N'.X ⊗ K'.X) ≫ dolSwap N N' K K' =
      e.f ≫ (((β_ A N.X).hom ≫ N.act) ▷ N'.X) ▷ (K.X ⊗ K'.X) := by
    rw [← dolLC_f, ← lactPos_f]
    exact congrArg Center.Hom.f (left_factor (K := revLift K.X)
      (N' := (Center.ofBraided E).obj N'.X) (K' := revLift K'.X) (lactPos N))
  have l₂ : (β_ A (N.X ⊗ K.X)).hom ▷ (N'.X ⊗ K'.X) ≫ (α_ _ _ _).hom ≫
      (N.X ⊗ K.X) ◁ dolL N' K' ≫ dolSwap N N' K K' =
      e.f ≫ ((β_ A N.X).hom ▷ N'.X ≫ (α_ _ _ _).hom ≫
        N.X ◁ ((β_ A N'.X).hom ≫ N'.act)) ▷ (K.X ⊗ K'.X) := by
    rw [← dolLC_f, ← lactPos_f]
    exact congrArg Center.Hom.f (left_factor' (N := (Center.ofBraided E).obj N.X)
      (K' := revLift K'.X) (lactPos N') hc)
  rw [← cancel_epi ((β_ A N.X).hom ▷ N'.X ▷ (K.X ⊗ K'.X))]
  have e₁ : e.f ≫ (((β_ A N.X).hom ≫ N.act) ▷ N'.X) ▷ (K.X ⊗ K'.X) ≫ h =
      dolL N K ▷ (N'.X ⊗ K'.X) ≫ dolSwap N N' K K' ≫ h :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) l₁.symm)).trans (Category.assoc _ _ _)
  have e₂ : (β_ A (N.X ⊗ K.X)).hom ▷ (N'.X ⊗ K'.X) ≫ (α_ _ _ _).hom ≫
      (N.X ⊗ K.X) ◁ dolL N' K' ≫ dolSwap N N' K K' ≫ h =
      e.f ≫ ((β_ A N.X).hom ▷ N'.X ≫ (α_ _ _ _).hom ≫
        N.X ◁ ((β_ A N'.X).hom ≫ N'.act)) ▷ (K.X ⊗ K'.X) ≫ h := by
    have e2 := congrArg (· ≫ h) l₂
    simp only [Category.assoc] at e2
    exact e2.trans (Category.assoc _ _ _)
  have e₃ : (((β_ A N.X).hom ≫ N.act) ▷ N'.X) ▷ (K.X ⊗ K'.X) ≫ h =
      ((β_ A N.X).hom ▷ N'.X ≫ (α_ _ _ _).hom ≫
        N.X ◁ ((β_ A N'.X).hom ≫ N'.act)) ▷ (K.X ⊗ K'.X) ≫ h :=
    (cancel_epi e.f).1 (e₁.trans (hA.trans e₂))
  simpa only [comp_whiskerRight, Category.assoc] using e₃

omit [HasCoequalizers E] [IsCommMonObj A] [IsCommMonObj B]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A morphism out of two dolphins balanced over `B` coequalizes, after the middle exchange, the
two actions of `B` on the second pair. -/
theorem whiskerLeft_coequalizes {Z : E} (h : (N.X ⊗ N'.X) ⊗ (K.X ⊗ K'.X) ⟶ Z)
    (hB : dolR N K ▷ (N'.X ⊗ K'.X) ≫ dolSwap N N' K K' ≫ h =
      (α_ _ _ _).hom ≫ (N.X ⊗ K.X) ◁ ((β_ (N'.X ⊗ K'.X) B).inv ≫ dolR N' K') ≫
        dolSwap N N' K K' ≫ h) :
    (N.X ⊗ N'.X) ◁ (K.act ▷ K'.X) ≫ h =
      (N.X ⊗ N'.X) ◁ ((α_ K.X B K'.X).hom ≫ K.X ◁ ((β_ B K'.X).hom ≫ K'.act)) ≫ h := by
  rw [LocalMod.lact_eq_inv]
  let e := (α_ ((Center.ofBraided E).obj N.X) (revLift K.X) (revLift B)).hom ▷
      ((Center.ofBraided E).obj N'.X ⊗ revLift K'.X) ≫
    tensorμ ((Center.ofBraided E).obj N.X) (revLift K.X ⊗ revLift B)
      ((Center.ofBraided E).obj N'.X) (revLift K'.X)
  have : IsIso (tensorμ ((Center.ofBraided E).obj N.X) (revLift K.X ⊗ revLift B)
      ((Center.ofBraided E).obj N'.X) (revLift K'.X)) :=
    ⟨tensorδ .., tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
  have hei : IsIso e := inferInstance
  have : IsIso e.f :=
    ⟨(inv e).f, congrArg Center.Hom.f (IsIso.hom_inv_id e),
      congrArg Center.Hom.f (IsIso.inv_hom_id e)⟩
  have l₁ : dolR N K ▷ (N'.X ⊗ K'.X) ≫ dolSwap N N' K K' =
      e.f ≫ (N.X ⊗ N'.X) ◁ (K.act ▷ K'.X) := by
    rw [← dolRC_f, ← actNeg_f]
    exact congrArg Center.Hom.f (right_factor (N := (Center.ofBraided E).obj N.X)
      (N' := (Center.ofBraided E).obj N'.X) (K' := revLift K'.X) (actNeg K))
  have l₂ : (α_ _ _ _).hom ≫ (N.X ⊗ K.X) ◁ ((β_ (N'.X ⊗ K'.X) B).inv ≫ dolR N' K') ≫
        dolSwap N N' K K' =
      e.f ≫ (N.X ⊗ N'.X) ◁ ((α_ _ _ _).hom ≫ K.X ◁ ((β_ K'.X B).inv ≫ K'.act)) := by
    rw [← dolRC_f, ← actNeg_f]
    exact congrArg Center.Hom.f (right_factor' (N := (Center.ofBraided E).obj N.X)
      (K := revLift K.X) (N' := (Center.ofBraided E).obj N'.X) (actNeg K'))
  refine (cancel_epi e.f).1 ?_
  calc
    _ = dolR N K ▷ (N'.X ⊗ K'.X) ≫ dolSwap N N' K K' ≫ h :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) l₁.symm)).trans (Category.assoc _ _ _)
    _ = _ := by
      rw [hB]
      have e2 := congrArg (· ≫ h) l₂
      simp only [Category.assoc] at e2
      exact e2.trans (Category.assoc _ _ _)

/-- **The product of dolphins is universal**: a balanced morphism factors through it. -/
theorem exists_dolMul_desc {Z : E} (g : (N.X ⊗ K.X) ⊗ (N'.X ⊗ K'.X) ⟶ Z)
    (hA : dolL N K ▷ (N'.X ⊗ K'.X) ≫ g =
      (β_ A (N.X ⊗ K.X)).hom ▷ (N'.X ⊗ K'.X) ≫ (α_ _ _ _).hom ≫
        (N.X ⊗ K.X) ◁ dolL N' K' ≫ g)
    (hB : dolR N K ▷ (N'.X ⊗ K'.X) ≫ g =
      (α_ _ _ _).hom ≫ (N.X ⊗ K.X) ◁ ((β_ (N'.X ⊗ K'.X) B).inv ≫ dolR N' K') ≫ g) :
    ∃ g' : (N ⊗ N').X ⊗ (K ⊗ K').X ⟶ Z, (dolMul N N' K K').f ≫ g' = g := by
  have hg : dolSwap N N' K K' ≫ inv (dolSwap N N' K K') ≫ g = g := IsIso.hom_inv_id_assoc _ _
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : (N ⊗ N').X ⊗ (K.X ⊗ K'.X) ⟶ Z,
      LocalMod.tensorπ N N' ▷ _ ≫ g₁ = inv (dolSwap N N' K K') ≫ g := by
    refine exists_desc_whiskerRight _ _ _ _ ?_
    refine whiskerRight_coequalizes N N' K K' _ ?_
    rw [hg]
    exact hA
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : (N ⊗ N').X ⊗ (K ⊗ K').X ⟶ Z,
      (N ⊗ N').X ◁ LocalMod.tensorπ K K' ≫ g₂ = g₁ := by
    refine exists_desc_whiskerLeft _ _ _ _ ?_
    have : Epi (LocalMod.tensorπ N N' ▷ ((K.X ⊗ B) ⊗ K'.X)) :=
      inferInstanceAs (Epi ((tensorRight ((K.X ⊗ B) ⊗ K'.X)).map (coequalizer.π _ _)))
    rw [← cancel_epi (LocalMod.tensorπ N N' ▷ ((K.X ⊗ B) ⊗ K'.X))]
    refine (whisker_exchange_assoc ..).symm.trans (Eq.trans ?_ (whisker_exchange_assoc ..))
    rw [hg₁, LocalMod.toBimod_actLeft]
    refine whiskerLeft_coequalizes N N' K K' _ ?_
    rw [hg]
    exact hB
  refine ⟨g₂, ?_⟩
  rw [dolMul_f, MonoidalCategory.tensorHom_def]
  exact ((Category.assoc _ _ _).trans (congrArg (dolSwap N N' K K' ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg _ hg₂).trans hg₁)))).trans hg

end DefectTQFT.Walls
