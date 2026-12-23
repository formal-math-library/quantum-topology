/-
The adjoint action on the free category on a BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.Lemmas.HandleCalculus.BPHopf.Linear

/-!
# The adjoint action of the generator

The generator acts on its tensor powers by the adjoint action, and all morphisms of the free
category on a BP Hopf algebra are linear for these actions.

## Main definitions

* `CategoryTheory.FreeBPHopfCat.powerAct`: the actions.

## Main results

* `CategoryTheory.FreeBPHopfCat.hom_linear`: the linearity.
-/

open CategoryTheory MonoidalCategory PROB PROB.Presented
open HandleCalculus HandleCalculus.FreeBP
open scoped MonObj ComonObj HopfObj

/-- The adjoint action multiplies by the parts of the coproduct on both sides, through the antipode
on the right. -/
theorem HandleCalculus.FreeBP.adjointAct_eq {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) [HopfObj X] :
    adjointAct X = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
      (μ[X] ⊗ₘ 𝒮[X]) ≫ μ[X] := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  rw [adjointAct, compAct, rightAct, tensorHom_def']
  simp only [whiskerLeft_comp, Category.assoc, m]
  simp

namespace CategoryTheory.FreeBPHopfCat

attribute [local instance] hopfObj

/-- The adjoint action of the generator on its tensor powers. -/
def powerAct : (n : ℕ) → (gen ⊗ (⟨n⟩ : FreeBPHopfCat) ⟶ ⟨n⟩)
  | 0 => trivialAct gen (𝟙_ FreeBPHopfCat)
  | 1 => adjointAct gen
  | n + 2 => tensorAct (Y := ⟨n + 1⟩) (Z := gen) (powerAct (n + 1)) (adjointAct gen)

/-- The action on one more factor. -/
theorem powerAct_succ (n : ℕ) :
    powerAct (n + 1) = tensorAct (Y := ⟨n⟩) (Z := gen) (powerAct n) (adjointAct gen) := by
  cases n with
  | zero =>
    have h := leftUnitor_linear (a := adjointAct gen)
    have e : (λ_ gen).hom = 𝟙 gen := rfl
    rw [IsLinear, e] at h
    exact ((congrArg (· ≫ _) (whiskerLeft_id gen gen)).trans (Category.id_comp _)).symm.trans
      (h.trans (Category.comp_id _))
  | succ n => rfl

/-- The action on a tensor product of tensor powers. -/
theorem powerAct_add (a b : ℕ) :
    powerAct (a + b) =
      tensorAct (Y := Presented.mk a) (Z := Presented.mk b) (powerAct a) (powerAct b) := by
  induction b with
  | zero =>
    have h := rightUnitor_linear (a := powerAct a)
    have e : (ρ_ (⟨a⟩ : FreeBPHopfCat)).hom = 𝟙 _ := rfl
    rw [IsLinear, e] at h
    exact ((congrArg (· ≫ _) (whiskerLeft_id gen ⟨a⟩)).trans (Category.id_comp _)).symm.trans
      (h.trans (Category.comp_id _))
  | succ b ih =>
    have h := associator_linear (a := powerAct a) (b := powerAct b) (c := adjointAct gen)
    have e : (α_ (⟨a⟩ : FreeBPHopfCat) ⟨b⟩ gen).hom = 𝟙 _ := rfl
    rw [IsLinear, e, ← powerAct_succ, ← ih] at h
    exact (powerAct_succ (a + b)).trans
      ((Category.comp_id _).symm.trans (h.symm.trans
        ((congrArg (· ≫ _) (whiskerLeft_id gen _)).trans (Category.id_comp _))))

/-- The structure morphisms are linear for the adjoint action. -/
theorem op_linear {a b : ℕ} (g : Op a b) :
    IsLinear (Y := Presented.mk a) (Z := Presented.mk b) (powerAct a) (powerAct b)
      (homMk (Word.op g)) := by
  cases g with
  | mul => exact mul_linear_adjoint_adjoint (X := gen)
  | unit => exact one_linear (X := gen)
  | comul => exact BP.comul_linear bpHopfObj
  | counit => exact counit_linear (X := gen)
  | antipode => exact IsLinear.antipode (X := gen) (BP.comul_linear bpHopfObj)
  | antipodeInv =>
    exact (IsLinear.antipode (X := gen) (BP.comul_linear bpHopfObj)).inverse
      bpHopfObj.antipode_antipodeInv bpHopfObj.antipodeInv_antipode
  | integral => exact BP.integral_linear bpHopfObj
  | cointegral => exact BP.cointegral_linear bpHopfObj
  | ribbon => exact BP.ribbon_linear bpHopfObj
  | ribbonInv => exact BP.ribbonInv_linear bpHopfObj
  | copairing => exact BP.copairing_linear bpHopfObj

/-- The tensor powers are modules. -/
theorem isModule_powerAct (n : ℕ) : IsModule (Y := Presented.mk n) (powerAct n) := by
  induction n with
  | zero => exact IsModule.trivial (X := gen)
  | succ n ih =>
    rw [powerAct_succ]
    exact ih.tensor (IsModule.adjoint (X := gen))

/-- The crossings of tensor powers are linear. -/
theorem braiding_linear (a b : ℕ) :
    IsLinear (X := gen)
      (tensorAct (Y := Presented.mk a) (Z := Presented.mk b) (powerAct a) (powerAct b))
      (tensorAct (Y := Presented.mk b) (Z := Presented.mk a) (powerAct b) (powerAct a))
      (β_ (⟨a⟩ : FreeBPHopfCat) ⟨b⟩).hom := by
  induction a with
  | zero =>
    have e : (β_ (𝟙_ FreeBPHopfCat) ⟨b⟩).hom = (λ_ _).hom ≫ (ρ_ _).inv :=
      braiding_tensorUnit_left _
    exact e ▸ leftUnitor_linear.comp
      (rightUnitor_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _))
  | succ a ih =>
    rw [powerAct_succ]
    have e := BraidedCategory.braiding_tensor_left_hom (⟨a⟩ : FreeBPHopfCat) gen ⟨b⟩
    rw [← id_tensorHom, ← tensorHom_id] at e
    exact e ▸ associator_linear.comp (((IsLinear.id _).tensor
      (BP.braiding_linear bpHopfObj (powerAct b) (isModule_powerAct b))).comp
        ((associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
          ((ih.tensor (IsLinear.id _)).comp associator_linear)))

/-- Words are linear for the adjoint action. -/
theorem word_linear {a b : ℕ} (w : Word Op a b) :
    IsLinear (Y := Presented.mk a) (Z := Presented.mk b) (powerAct a) (powerAct b) (homMk w) := by
  induction w with
  | op g => exact op_linear g
  | id a => exact IsLinear.id _
  | comp f g hf hg => exact hf.comp hg
  | tensor f g hf hg =>
    rw [powerAct_add, powerAct_add]
    exact hf.tensor hg
  | braid a b =>
    rw [powerAct_add, powerAct_add]
    exact braiding_linear a b
  | braidInv a b =>
    rw [powerAct_add, powerAct_add]
    exact (braiding_linear a b).inverse (β_ (⟨a⟩ : FreeBPHopfCat) ⟨b⟩).hom_inv_id
      (β_ (⟨a⟩ : FreeBPHopfCat) ⟨b⟩).inv_hom_id

/-- Every morphism is linear for the adjoint action. -/
theorem hom_linear {X Y : FreeBPHopfCat} (f : X ⟶ Y) :
    gen ◁ f ≫ powerAct Y.rank = powerAct X.rank ≫ f := by
  obtain ⟨w, rfl⟩ := homMk_surjective f
  exact word_linear w

end CategoryTheory.FreeBPHopfCat
