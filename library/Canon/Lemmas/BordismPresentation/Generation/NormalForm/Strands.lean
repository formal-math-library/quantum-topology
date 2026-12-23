/-
Operations on the first strands of a tensor power of a commutative Frobenius object.
-/
import Canon.BraidRep.Basic
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.BraidRep.Basic

/-!
# Operations on the first strands

For a commutative and cocommutative Frobenius object `A` of a symmetric monoidal category, each
structure map acts on the first strands of the tensor powers `A^{⊗ n}`.  This file proves the
rules by which these operations pass each other, pass the exchanges of strands and cancel.

## Main definitions

* `NormalForm.mulFront`, `comulFront`, `unitFront`, `counitFront`, `handleFront`: the structure
  maps on the first strands.
* `NormalForm.toFront i`: the exchanges that bring the strand in position `i` to the front.
* `NormalForm.IsStrandPerm`: the morphisms made of exchanges of adjacent strands.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

namespace BordismPresentation.NormalForm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A : C)

open BraidRep (tensorPow)

attribute [-simp] BraidRep.tensorPow_succ BraidRep.tensorPow_zero

/-- The exchange of the first two strands. -/
def swapFront (n : ℕ) : tensorPow A (n + 2) ⟶ tensorPow A (n + 2) :=
  (BraidRep.braidFirst A (tensorPow A n)).hom

/-- A morphism between tensor powers, on all strands but the first. -/
def up {n m : ℕ} (g : tensorPow A n ⟶ tensorPow A m) : tensorPow A (n + 1) ⟶ tensorPow A (m + 1) :=
  A ◁ g

omit [SymmetricCategory C] in
/-- An identity on all strands but the first is an identity. -/
@[simp]
theorem up_id (n : ℕ) : up A (𝟙 (tensorPow A n)) = 𝟙 _ :=
  MonoidalCategory.whiskerLeft_id _ _

omit [SymmetricCategory C] in
/-- Adding a first strand respects composition. -/
@[reassoc]
theorem up_comp {n m l : ℕ} (g : tensorPow A n ⟶ tensorPow A m)
    (h : tensorPow A m ⟶ tensorPow A l) :
    up A (g ≫ h) = up A g ≫ up A h :=
  MonoidalCategory.whiskerLeft_comp _ _ _

/-- The morphisms between tensor powers made of exchanges of adjacent strands. -/
inductive IsStrandPerm : ∀ {n m : ℕ}, (tensorPow A n ⟶ tensorPow A m) → Prop
  | id (n : ℕ) : IsStrandPerm (𝟙 (tensorPow A n))
  | swap (n : ℕ) : IsStrandPerm (swapFront A n)
  | lift {n m : ℕ} {g : tensorPow A n ⟶ tensorPow A m} : IsStrandPerm g →
      IsStrandPerm (up A g)
  | comp {n m l : ℕ} {g : tensorPow A n ⟶ tensorPow A m} {h : tensorPow A m ⟶ tensorPow A l} :
      IsStrandPerm g → IsStrandPerm h → IsStrandPerm (g ≫ h)

/-- The exchanges that bring the strand in position `i` to the front, keeping the order of the
others. -/
def toFront : {n : ℕ} → Fin (n + 1) → (tensorPow A (n + 1) ⟶ tensorPow A (n + 1))
  | 0, _ => 𝟙 _
  | n + 1, i => Fin.cases (𝟙 _) (fun j => up A (toFront j) ≫ swapFront A n) i

/-- The first strand is already at the front. -/
@[simp]
theorem toFront_zero : ∀ n : ℕ, toFront A (0 : Fin (n + 1)) = 𝟙 _
  | 0 => rfl
  | _ + 1 => rfl

/-- A later strand comes to the second place and is exchanged with the first. -/
theorem toFront_succ {n : ℕ} (j : Fin (n + 1)) :
    toFront A j.succ = up A (toFront A j) ≫ swapFront A n :=
  rfl

/-- The second strand comes to the front by one exchange. -/
theorem toFront_one (n : ℕ) : toFront A (1 : Fin (n + 2)) = swapFront A n := by
  have h : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
  rw [h, toFront_succ, toFront_zero, up_id, Category.id_comp]

/-- The exchange of the first two strands passes a morphism of the other strands. -/
@[reassoc]
theorem swapFront_natural {n m : ℕ} (g : tensorPow A n ⟶ tensorPow A m) :
    swapFront A n ≫ up A (up A g) = up A (up A g) ≫ swapFront A m := by
  change ((α_ A A (tensorPow A n)).inv ≫ (β_ A A).hom ▷ tensorPow A n ≫
      (α_ A A (tensorPow A n)).hom) ≫ A ◁ A ◁ g =
    A ◁ A ◁ g ≫ ((α_ A A (tensorPow A m)).inv ≫ (β_ A A).hom ▷ tensorPow A m ≫
        (α_ A A (tensorPow A m)).hom)
  simp only [Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- The exchange of the first two strands is an involution. -/
@[reassoc (attr := simp)]
theorem swapFront_swapFront (n : ℕ) : swapFront A n ≫ swapFront A n = 𝟙 _ :=
  BraidRep.braidFirst_hom_comp_self A (tensorPow A n)

/-- The exchanges at the first three strands satisfy the Yang-Baxter equation. -/
@[reassoc]
theorem swapFront_yangBaxter (n : ℕ) :
    swapFront A (n + 1) ≫ up A (swapFront A n) ≫ swapFront A (n + 1) =
      up A (swapFront A n) ≫ swapFront A (n + 1) ≫ up A (swapFront A n) :=
  BraidRep.braidFirst_yang_baxter A (tensorPow A n)

/-- Bringing a strand to the front is made of exchanges of adjacent strands. -/
theorem isStrandPerm_toFront : ∀ {n : ℕ} (i : Fin (n + 1)), IsStrandPerm A (toFront A i)
  | 0, _ => .id _
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact .id _
    | succ j => exact (IsStrandPerm.lift (isStrandPerm_toFront j)).comp (.swap n)

/-- A morphism made of exchanges has equally many strands at both ends, and is the identity if
there are none. -/
theorem IsStrandPerm.eq_count {n m : ℕ} {g : tensorPow A n ⟶ tensorPow A m} (hg :
    IsStrandPerm A g) :
    n = m ∧ ∀ h : n = m, n = 0 → g = eqToHom (congrArg (BraidRep.tensorPow A) h) := by
  induction hg with
  | id n => exact ⟨rfl, fun _ _ => rfl⟩
  | swap n => exact ⟨rfl, fun _ h => absurd h (Nat.succ_ne_zero _)⟩
  | lift _ ih => exact ⟨congrArg (· + 1) ih.1, fun _ h => absurd h (Nat.succ_ne_zero _)⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨rfl, e₁⟩ := ih₁
    obtain ⟨rfl, e₂⟩ := ih₂
    exact ⟨rfl, fun h h0 => by rw [e₁ rfl h0, e₂ rfl h0]; simp⟩

/-- The only exchange of no strands is the identity. -/
theorem IsStrandPerm.eq_id_zero {g : tensorPow A 0 ⟶ tensorPow A 0} (hg : IsStrandPerm A g) : g =
    𝟙 _ :=
  (hg.eq_count A).2 rfl rfl

/-- Exchanges followed by bringing a strand to the front bring a strand to the front and then
exchange the others. -/
theorem IsStrandPerm.exists_comp_toFront {N M : ℕ} {g : tensorPow A N ⟶ tensorPow A M} (hg :
    IsStrandPerm A g) :
    ∀ {n m : ℕ} (hN : N = n + 1) (hM : M = m + 1) (i : Fin (m + 1)),
      ∃ (j : Fin (n + 1)) (g' : tensorPow A n ⟶ tensorPow A m), IsStrandPerm A g' ∧
        eqToHom (congrArg (BraidRep.tensorPow A) hN.symm) ≫ g ≫
            eqToHom (congrArg (BraidRep.tensorPow A) hM) ≫ toFront A i =
          toFront A j ≫ up A g' := by
  induction hg with
  | id N =>
    intro n m hN hM i
    subst hN
    obtain rfl : n = m := Nat.succ_injective hM
    refine ⟨i, 𝟙 _, .id _, ?_⟩
    simp
  | swap N =>
    intro n m hN hM i
    obtain rfl : N + 1 = n := Nat.succ_injective hN
    obtain rfl : N + 1 = m := Nat.succ_injective hM
    simp only [eqToHom_refl, Category.id_comp]
    induction i using Fin.cases with
    | zero =>
      refine ⟨1, 𝟙 _, .id _, ?_⟩
      rw [toFront_one, toFront_zero]
      simp
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        refine ⟨0, 𝟙 _, .id _, ?_⟩
        rw [toFront_succ, toFront_zero]
        simp
      | succ i =>
        cases N with
        | zero => exact i.elim0
        | succ N =>
          refine ⟨i.succ.succ, swapFront A N, .swap N, ?_⟩
          rw [toFront_succ, toFront_succ]
          simp only [up_comp, Category.assoc]
          rw [swapFront_natural_assoc, swapFront_yangBaxter]
  | @lift N M g hg ih =>
    intro n m hN hM i
    obtain rfl : N = n := Nat.succ_injective hN
    obtain rfl : M = m := Nat.succ_injective hM
    simp only [eqToHom_refl, Category.id_comp]
    induction i using Fin.cases with
    | zero =>
      refine ⟨0, g, hg, ?_⟩
      rw [toFront_zero, toFront_zero]
      simp
    | succ i =>
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := by
        cases M with
        | zero => exact i.elim0
        | succ M' => exact ⟨M', rfl⟩
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨M', (hg.eq_count A).1⟩
      obtain ⟨j, g', hg', e⟩ := ih rfl rfl i
      simp only [eqToHom_refl, Category.id_comp] at e
      refine ⟨j.succ, _, hg'.lift, ?_⟩
      rw [toFront_succ, toFront_succ, ← up_comp_assoc, e, up_comp, Category.assoc,
        ← swapFront_natural, Category.assoc]
  | @comp N K M g h hg hh ih₁ ih₂ =>
    intro n m hN hM i
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨n, ((hg.eq_count A).1.symm.trans hN)⟩
    obtain ⟨j, h', hh', e₂⟩ := ih₂ rfl hM i
    obtain ⟨l, g', hg', e₁⟩ := ih₁ hN rfl j
    refine ⟨l, g' ≫ h', hg'.comp hh', ?_⟩
    simp only [eqToHom_refl, Category.id_comp] at e₁ e₂
    simp only [Category.assoc]
    rw [e₂, reassoc_of% e₁]
    rw [up_comp]

/-- Exchanges followed by bringing a strand to the front, for equally indexed tensor powers. -/
theorem IsStrandPerm.exists_toFront {n m : ℕ} {g : tensorPow A (n + 1) ⟶ tensorPow A (m + 1)}
    (hg : IsStrandPerm A g) (i : Fin (m + 1)) :
    ∃ (j : Fin (n + 1)) (g' : tensorPow A n ⟶ tensorPow A m), IsStrandPerm A g' ∧
      g ≫ toFront A i = toFront A j ≫ up A g' := by
  obtain ⟨j, g', hg', e⟩ := hg.exists_comp_toFront A rfl rfl i
  simp only [eqToHom_refl, Category.id_comp] at e
  exact ⟨j, g', hg', e⟩


variable [MonObj A] [ComonObj A]

/-- The multiplication on the first two strands. -/
def mulFront (n : ℕ) : tensorPow A (n + 2) ⟶ tensorPow A (n + 1) :=
  (α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n

/-- The comultiplication on the first strand. -/
def comulFront (n : ℕ) : tensorPow A (n + 1) ⟶ tensorPow A (n + 2) :=
  Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom

/-- The unit as a new first strand. -/
def unitFront (n : ℕ) : tensorPow A n ⟶ tensorPow A (n + 1) :=
  (λ_ (tensorPow A n)).inv ≫ η[A] ▷ tensorPow A n

/-- The counit on the first strand. -/
def counitFront (n : ℕ) : tensorPow A (n + 1) ⟶ tensorPow A n :=
  ε[A] ▷ tensorPow A n ≫ (λ_ (tensorPow A n)).hom

/-- The handle on the first strand. -/
def handleFront (n : ℕ) : tensorPow A (n + 1) ⟶ tensorPow A (n + 1) :=
  comulFront A n ≫ mulFront A n

/-! ### Passing a morphism of the other strands -/

omit [SymmetricCategory C] [ComonObj A] in
/-- The multiplication at the front passes a morphism of the other strands. -/
@[reassoc]
theorem mulFront_natural {n m : ℕ} (g : tensorPow A n ⟶ tensorPow A m) :
    mulFront A n ≫ up A g = up A (up A g) ≫ mulFront A m := by
  change ((α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n) ≫ A ◁ g =
    A ◁ A ◁ g ≫ (α_ A A (tensorPow A m)).inv ≫ μ[A] ▷ tensorPow A m
  rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]

omit [SymmetricCategory C] [MonObj A] in
/-- The comultiplication at the front passes a morphism of the other strands. -/
@[reassoc]
theorem comulFront_natural {n m : ℕ} (g : tensorPow A n ⟶ tensorPow A m) :
    comulFront A n ≫ up A (up A g) = up A g ≫ comulFront A m := by
  change (Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom) ≫ A ◁ A ◁ g =
    A ◁ g ≫ Δ[A] ▷ tensorPow A m ≫ (α_ A A (tensorPow A m)).hom
  rw [Category.assoc, ← associator_naturality_right, whisker_exchange_assoc]

omit [SymmetricCategory C] [ComonObj A] in
/-- The unit at the front passes a morphism of the other strands. -/
@[reassoc]
theorem unitFront_natural {n m : ℕ} (g : tensorPow A n ⟶ tensorPow A m) :
    unitFront A n ≫ up A g = g ≫ unitFront A m := by
  change ((λ_ (tensorPow A n)).inv ≫ η[A] ▷ tensorPow A n) ≫ A ◁ g = g ≫
      (λ_ (tensorPow A m)).inv ≫ η[A] ▷ tensorPow A m
  rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

omit [SymmetricCategory C] [MonObj A] in
/-- The counit at the front passes a morphism of the other strands. -/
@[reassoc]
theorem counitFront_natural {n m : ℕ} (g : tensorPow A n ⟶ tensorPow A m) :
    counitFront A n ≫ g = up A g ≫ counitFront A m := by
  change (ε[A] ▷ tensorPow A n ≫ (λ_ (tensorPow A n)).hom) ≫ g = A ◁ g ≫ ε[A] ▷ tensorPow A m ≫
      (λ_ (tensorPow A m)).hom
  rw [Category.assoc, ← leftUnitor_naturality, whisker_exchange_assoc]

omit [SymmetricCategory C] in
/-- A handle at the front passes a morphism of the other strands. -/
@[reassoc]
theorem handleFront_natural {n m : ℕ} (g : tensorPow A n ⟶ tensorPow A m) :
    handleFront A n ≫ up A g = up A g ≫ handleFront A m := by
  simp only [handleFront, Category.assoc, mulFront_natural, comulFront_natural_assoc]

end BordismPresentation.NormalForm
