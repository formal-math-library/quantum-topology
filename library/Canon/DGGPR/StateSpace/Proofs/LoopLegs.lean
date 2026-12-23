/-
Lyubashenko's operators read on the ends of the loops of a handlebody.
-/
import Canon.BraidRep.AtFactor
import Canon.BraidRep.AtPair
import Canon.DGGPR.Proofs.StateSpace.ClosingCoupon
import Canon.DGGPR.Proofs.StateSpace.Pairing
import Canon.Lyubashenko.HandleOperators
import Canon.Lyubashenko.Proofs.Bichrome.Generator

/-!
# Operators of the coend on the legs of loops

A coupon on the core loops of a handlebody gives a morphism into the power of the coend through
the legs of the loops.  An operator of the coend in one factor, or in two adjacent ones, is then an
endomorphism of the ends of one loop, or of two adjacent ones: the twist `T` is the kink on either
strand of a loop and `J` is the twist of the inner strands of two loops.  With a projective
generator on every loop, every morphism from a projective object to the power comes from a coupon.

## Main definitions

* `FieldTheoryResults.DGGPR.atLoop`, `FieldTheoryResults.DGGPR.atLoopPair`: endomorphisms of the ends of one loop, of
  two adjacent loops, in a row.

## Main results

* `FieldTheoryResults.DGGPR.toRightCoendLeg_comp_twist`, `FieldTheoryResults.DGGPR.toRightCoendLeg_pair_comp_join`.
* `FieldTheoryResults.DGGPR.loopLegs_comp_atFactor`, `FieldTheoryResults.DGGPR.loopLegs_comp_atPair`.
* `FieldTheoryResults.DGGPR.exists_linear_section_loopLegs`.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR.StateSpace

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- An endomorphism of the ends of the loop `j`, in the row of the ends of all loops. -/
def atLoop : (n : ℕ) → (X : Fin n → C) → (j : Fin n) →
    (((X j)ᘁ : C) ⊗ X j ⟶ ((X j)ᘁ : C) ⊗ X j) →
    (RibbonDiagramB.obj (loopRow n X) ⟶ RibbonDiagramB.obj (loopRow n X))
  | 0, _, j, _ => j.elim0
  | n + 1, X, j, a =>
    Fin.cases (motive := fun j => (((X j)ᘁ : C) ⊗ X j ⟶ ((X j)ᘁ : C) ⊗ X j) →
        (RibbonDiagramB.obj (loopRow (n + 1) X) ⟶ RibbonDiagramB.obj (loopRow (n + 1) X)))
      (fun a => a ▷ RibbonDiagramB.obj (loopRow n fun l => X l.succ))
      (fun l a => (((X 0)ᘁ : C) ⊗ X 0) ◁ atLoop n (fun l => X l.succ) l a) j a

/-- An endomorphism of the ends of the loops `j`, `j + 1`, in the row of the ends of all loops. -/
def atLoopPair : (n : ℕ) → (X : Fin (n + 1) → C) → (j : Fin n) →
    ((((X j.castSucc)ᘁ : C) ⊗ X j.castSucc) ⊗ (((X j.succ)ᘁ : C) ⊗ X j.succ) ⟶
      (((X j.castSucc)ᘁ : C) ⊗ X j.castSucc) ⊗ (((X j.succ)ᘁ : C) ⊗ X j.succ)) →
    (RibbonDiagramB.obj (loopRow (n + 1) X) ⟶ RibbonDiagramB.obj (loopRow (n + 1) X))
  | 0, _, j, _ => j.elim0
  | n + 1, X, j, a =>
    Fin.cases (motive := fun j =>
        ((((X j.castSucc)ᘁ : C) ⊗ X j.castSucc) ⊗ (((X j.succ)ᘁ : C) ⊗ X j.succ) ⟶
          (((X j.castSucc)ᘁ : C) ⊗ X j.castSucc) ⊗ (((X j.succ)ᘁ : C) ⊗ X j.succ)) →
        (RibbonDiagramB.obj (loopRow (n + 2) X) ⟶ RibbonDiagramB.obj (loopRow (n + 2) X)))
      (fun a => (α_ (((X 0)ᘁ : C) ⊗ X 0) (((X (Fin.succ 0))ᘁ : C) ⊗ X (Fin.succ 0))
          (RibbonDiagramB.obj (loopRow n fun l => X l.succ.succ))).inv ≫
        a ▷ RibbonDiagramB.obj (loopRow n fun l => X l.succ.succ) ≫ (α_ _ _ _).hom)
      (fun l a => (((X 0)ᘁ : C) ⊗ X 0) ◁ atLoopPair n (fun l => X l.succ) l a) j a

omit [RigidCategory C] in
/-- An endomorphism of the first factors passes a pair of maps. -/
theorem tensorHom_comp_whiskerRight_of_comm {A B A' B' : C} {p : A ⟶ A'} {q : B ⟶ B'}
    {f : A' ⟶ A'} {a : A ⟶ A} (h : p ≫ f = a ≫ p) :
    (p ⊗ₘ q) ≫ f ▷ B' = a ▷ B ≫ (p ⊗ₘ q) := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.comp_id, Category.id_comp]

omit [RigidCategory C] in
/-- An endomorphism of the second factors passes a pair of maps. -/
theorem tensorHom_comp_whiskerLeft_of_comm {A B A' B' : C} {p : A ⟶ A'} {q : B ⟶ B'}
    {f : B' ⟶ B'} {a : B ⟶ B} (h : q ≫ f = a ≫ q) :
    (p ⊗ₘ q) ≫ A' ◁ f = A ◁ a ≫ (p ⊗ₘ q) := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.comp_id, Category.id_comp]

omit [RigidCategory C] in
/-- An endomorphism of the first two of three factors passes three maps. -/
theorem tensorHom_comp_associator_of_comm {A B D A' B' D' : C} {p : A ⟶ A'} {q : B ⟶ B'}
    {r : D ⟶ D'} {f : A' ⊗ B' ⟶ A' ⊗ B'} {a : A ⊗ B ⟶ A ⊗ B}
    (h : (p ⊗ₘ q) ≫ f = a ≫ (p ⊗ₘ q)) :
    (p ⊗ₘ (q ⊗ₘ r)) ≫ (α_ A' B' D').inv ≫ f ▷ D' ≫ (α_ A' B' D').hom =
      ((α_ A B D).inv ≫ a ▷ D ≫ (α_ A B D).hom) ≫ (p ⊗ₘ (q ⊗ₘ r)) := by
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc, ← associator_naturality,
    reassoc_of% tensorHom_comp_whiskerRight_of_comm (q := r) h]

/-- An operator in one factor is read on the ends of one loop. -/
theorem loopLegs_comp_atFactor (A : F ≅ F) : ∀ (n : ℕ) (X : Fin n → C) (j : Fin n)
    (a : ((X j)ᘁ : C) ⊗ X j ⟶ ((X j)ᘁ : C) ⊗ X j),
    toRightCoendLeg i (X j) ≫ A.hom = a ≫ toRightCoendLeg i (X j) →
    loopLegs i n X ≫ (BraidRep.atFactor A n j).hom = atLoop n X j a ≫ loopLegs i n X
  | 0, _, j, _, _ => j.elim0
  | n + 1, X, j, a, h => by
    induction j using Fin.cases with
    | zero => exact tensorHom_comp_whiskerRight_of_comm h
    | succ l =>
      exact tensorHom_comp_whiskerLeft_of_comm
        (loopLegs_comp_atFactor A n (fun l => X l.succ) l a h)

/-- An operator in two adjacent factors is read on the ends of two adjacent loops. -/
theorem loopLegs_comp_atPair (J : F ⊗ F ≅ F ⊗ F) : ∀ (n : ℕ) (X : Fin (n + 1) → C) (j : Fin n)
    (a : (((X j.castSucc)ᘁ : C) ⊗ X j.castSucc) ⊗ (((X j.succ)ᘁ : C) ⊗ X j.succ) ⟶
      (((X j.castSucc)ᘁ : C) ⊗ X j.castSucc) ⊗ (((X j.succ)ᘁ : C) ⊗ X j.succ)),
    (toRightCoendLeg i (X j.castSucc) ⊗ₘ toRightCoendLeg i (X j.succ)) ≫ J.hom =
      a ≫ (toRightCoendLeg i (X j.castSucc) ⊗ₘ toRightCoendLeg i (X j.succ)) →
    loopLegs i (n + 1) X ≫ (BraidRep.atPair J n j).hom =
      atLoopPair n X j a ≫ loopLegs i (n + 1) X
  | 0, _, j, _, _ => j.elim0
  | n + 1, X, j, a, h => by
    induction j using Fin.cases with
    | zero => exact tensorHom_comp_associator_of_comm h
    | succ l =>
      exact tensorHom_comp_whiskerLeft_of_comm
        (loopLegs_comp_atPair J n (fun l => X l.succ) l a h)

/-- An endomorphism of the coend given on the first strands of the legs, read on the other legs. -/
theorem toRightCoendLeg_comp_of_first {A : F ⟶ F} {u : ∀ Y : C, Y ⟶ Y}
    (h : ∀ Y : C, i Y ≫ A = u Y ▷ (ᘁY : C) ≫ i Y) (X : C) :
    toRightCoendLeg i X ≫ A = u (Xᘁ : C) ▷ X ≫ toRightCoendLeg i X := by
  simp only [toRightCoendLeg, Category.assoc]
  rw [h, whisker_exchange_assoc]

/-- The twist of the coend is the kink on the positive strand of a loop. -/
theorem toRightCoendLeg_comp_twist [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (hi : IsDinaturalDual (𝟭 C) i) {TL : F ⟶ F}
    (hTL : ∀ Y : C, i Y ≫ TL = ((θ.hom.app Y : Y ⟶ Y) ▷ (ᘁY : C)) ≫ i Y) (X : C) :
    toRightCoendLeg i X ≫ TL = (Xᘁ : C) ◁ (θ.hom.app X : X ⟶ X) ≫ toRightCoendLeg i X := by
  rw [toRightCoendLeg_comp_of_first (u := fun Y => θ.hom.app Y) hTL]
  exact (congrArg (fun q => q ▷ X ≫ toRightCoendLeg i X) (hθ.2 X).symm).trans
    (dinatural_toRightCoendLeg hi (θ.hom.app X : X ⟶ X))

/-- The twist of the inner strands of two legs is that of the inner strands of two loops. -/
theorem toRightCoendLeg_pair_comp_join (θ : 𝟭 C ≅ 𝟭 C) {J : F ⊗ F ⟶ F ⊗ F}
    (hJ : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ J = (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫
      (X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫
        (α_ (ᘁX : C) Y (ᘁY : C)).hom)) ≫
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y)) (X Y : C) :
    (toRightCoendLeg i X ⊗ₘ toRightCoendLeg i Y) ≫ J =
      (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).hom ≫ (Xᘁ : C) ◁ ((α_ X (Yᘁ : C) Y).inv ≫
        ((θ.hom.app (X ⊗ (Yᘁ : C)) : X ⊗ (Yᘁ : C) ⟶ X ⊗ (Yᘁ : C)) ▷ Y) ≫
        (α_ X (Yᘁ : C) Y).hom) ≫
      (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).inv ≫
        (toRightCoendLeg i X ⊗ₘ toRightCoendLeg i Y) := by
  let a : X ⟶ (ᘁ(Xᘁ : C) : C) := (leftDualOfRightDualIso X).inv
  let b : Y ⟶ (ᘁ(Yᘁ : C) : C) := (leftDualOfRightDualIso Y).inv
  have e : (toRightCoendLeg i X ⊗ₘ toRightCoendLeg i Y) =
      ((Xᘁ : C) ◁ a ⊗ₘ (Yᘁ : C) ◁ b) ≫ (i (Xᘁ : C) ⊗ₘ i (Yᘁ : C)) := by
    rw [tensorHom_comp_tensorHom]
    rfl
  have hn : a ▷ (Yᘁ : C) ≫ (θ.hom.app ((ᘁ(Xᘁ : C) : C) ⊗ (Yᘁ : C)) : _ ⟶ _) =
      (θ.hom.app (X ⊗ (Yᘁ : C)) : _ ⟶ _) ≫ a ▷ (Yᘁ : C) := θ.hom.naturality (a ▷ (Yᘁ : C))
  have hm : ((Xᘁ : C) ◁ a ⊗ₘ (Yᘁ : C) ◁ b) ≫
      (α_ (Xᘁ : C) _ ((Yᘁ : C) ⊗ (ᘁ(Yᘁ : C) : C))).hom ≫
      ((Xᘁ : C) ◁ ((α_ _ (Yᘁ : C) _).inv ≫
        ((θ.hom.app ((ᘁ(Xᘁ : C) : C) ⊗ (Yᘁ : C)) : _ ⟶ _) ▷ (ᘁ(Yᘁ : C) : C)) ≫
        (α_ _ (Yᘁ : C) _).hom)) ≫ (α_ (Xᘁ : C) _ ((Yᘁ : C) ⊗ (ᘁ(Yᘁ : C) : C))).inv =
      (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).hom ≫ (Xᘁ : C) ◁ ((α_ X (Yᘁ : C) Y).inv ≫
        ((θ.hom.app (X ⊗ (Yᘁ : C)) : X ⊗ (Yᘁ : C) ⟶ X ⊗ (Yᘁ : C)) ▷ Y) ≫
        (α_ X (Yᘁ : C) Y).hom) ≫
      (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).inv ≫ ((Xᘁ : C) ◁ a ⊗ₘ (Yᘁ : C) ◁ b) := by
    calc _ = (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).hom ≫
          (Xᘁ : C) ◁ ((α_ X (Yᘁ : C) Y).inv ≫ (X ⊗ (Yᘁ : C)) ◁ b ≫
            (a ▷ (Yᘁ : C) ≫ (θ.hom.app ((ᘁ(Xᘁ : C) : C) ⊗ (Yᘁ : C)) : _ ⟶ _)) ▷ _ ≫
              (α_ _ (Yᘁ : C) _).hom) ≫ (α_ (Xᘁ : C) _ _).inv := by
          rw [MonoidalCategory.tensorHom_def']
          monoidal
      _ = _ := by
          rw [hn, comp_whiskerRight_assoc, whisker_exchange_assoc,
            MonoidalCategory.tensorHom_def']
          monoidal
  rw [e, Category.assoc, hJ]
  simp only [← Category.assoc]
  congr 1
  simpa only [Category.assoc] using hm

variable [BraidedCategory C]

/-- The legs of a row of loops are epimorphisms when the leg at each colour is. -/
theorem epi_loopLegs : ∀ (n : ℕ) (X : Fin n → C), (∀ j, Epi (toRightCoendLeg i (X j))) →
    Epi (loopLegs i n X)
  | 0, _, _ => (inferInstance : Epi (𝟙 (𝟙_ C)))
  | n + 1, X, h => by
    have := h 0
    have := epi_loopLegs n (fun l => X l.succ) fun l => h l.succ
    exact DGGPR.epi_tensorHom_of_rigid (toRightCoendLeg i (X 0)) (loopLegs i n fun l => X l.succ)

/-- **Coupons for all morphisms into a power.** For a projective object and colours with
epimorphic legs the morphisms into the power of the coend lift linearly to coupons on the loops. -/
theorem exists_linear_section_loopLegs {k : Type w} [Field k] [Preadditive C] [Linear k C]
    (n : ℕ) (X : Fin n → C) (hX : ∀ j, Epi (toRightCoendLeg i (X j))) (P : C) [Projective P] :
    ∃ s : (P ⟶ BraidRep.tensorPow F n) →ₗ[k] (P ⟶ RibbonDiagramB.obj (loopRow n X)),
      ∀ f, s f ≫ loopLegs i n X = f := by
  have := epi_loopLegs n X hX
  obtain ⟨s, hs⟩ := (Linear.rightComp k P (loopLegs i n X)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun f => Projective.factors f (loopLegs i n X))
  exact ⟨s, fun f => LinearMap.congr_fun hs f⟩

end FieldTheoryResults.DGGPR

end
