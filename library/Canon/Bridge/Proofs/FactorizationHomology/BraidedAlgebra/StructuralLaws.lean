/-
The laws of renumbering and of operations in two discs at families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Products

/-!
# Structural laws at families of planes

Renumberings compose and commute with the generators, and generators in two discs commute: both
sides have the same coordinates.

## Main results

* `PlaneMultiplication.fuseTo_sel`, `dropTo_sel`: renumberings commute with the generators.
* `PlaneMultiplication.fuseTo_fuseTo`, `dropTo_dropTo`, `fuseTo_dropTo`: generators in two discs
  commute.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A}

theorem injective_two {n : ℕ} {a b : Fin n} (h : a ≠ b) : Function.Injective ![a, b] := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e h | exact absurd e.symm h

theorem swapFirst_symm_zero (r : ℕ) : (swapFirst r).symm 0 = Fin.succ 0 := rfl

theorem swapFirst_symm_one (r : ℕ) : (swapFirst r).symm (Fin.succ 0) = 0 := rfl

theorem swapFirst_symm_succ (r : ℕ) (i : Fin r) :
    (swapFirst r).symm i.succ.succ = i.succ.succ := rfl

theorem swapOuter_symm_two (r : ℕ) :
    (swapOuter r).symm (Fin.succ (Fin.succ 0)) = 0 := rfl

theorem swapOuter_symm_succ (r : ℕ) (i : Fin r) :
    (swapOuter r).symm i.succ.succ.succ = i.succ.succ.succ := rfl

theorem reverseFour_symm_succ (r : ℕ) (i : Fin r) :
    (reverseFour r).symm i.succ.succ.succ.succ = i.succ.succ.succ.succ := rfl

theorem fixFirst_symm_zero {r : ℕ} (τ : Equiv.Perm (Fin r)) : (fixFirst τ).symm 0 = 0 := rfl

theorem fixFirst_symm_succ {r : ℕ} (τ : Equiv.Perm (Fin r)) (i : Fin r) :
    (fixFirst τ).symm i.succ = (τ.symm i).succ := rfl

namespace PlaneMultiplication

variable [MonoidalCategory A] (O : PlaneMultiplication K) {n r : ℕ}

/-- Two discs in the first one, towards equal objects. -/
def fuseTo (X : Fin (r + 2) → A) (Y : Fin (r + 1) → A) (h : (DiscTuple.merge A r).obj X = Y) :
    K.pt (r + 2) X ⟶ K.pt (r + 1) Y :=
  O.fuseHom X ≫ Elements.lift ((K.mult (r + 1)).map (eqToHom h))

/-- Forgetting the first disc, towards equal objects. -/
def dropTo (X : Fin r → A) (Y : Fin (r + 1) → A) (h : (DiscTuple.addUnit A r).obj X = Y) :
    K.pt r X ⟶ K.pt (r + 1) Y :=
  O.dropHom X ≫ Elements.lift ((K.mult (r + 1)).map (eqToHom h))

section Fuse

variable (X : Fin (r + 2) → A) (Y : Fin (r + 1) → A) (h : (DiscTuple.merge A r).obj X = Y)

theorem fuseTo_rfl : O.fuseTo X _ rfl = O.fuseHom X := by
  rw [fuseTo, eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]

@[reassoc]
theorem fuseTo_πTo_zero {a : A} (h' : Y 0 = a) :
    O.fuseTo X Y h ≫ K.πTo Y 0 h' =
      O.mulAt X (firstTwo r) (firstTwo_injective r) (by subst h; exact h') := by
  subst h
  rw [fuseTo_rfl, fuseHom_πTo_zero]

@[reassoc]
theorem fuseTo_πTo_succ (j : Fin r) {a : A} (h' : Y j.succ = a) :
    O.fuseTo X Y h ≫ K.πTo Y j.succ h' =
      K.πTo X j.succ.succ (by subst h; exact h') := by
  subst h
  rw [fuseTo_rfl, fuseHom_πTo_succ]

@[reassoc]
theorem fuseTo_mulAt_succ (ρ : Fin 2 → Fin r) (hρ : Function.Injective ρ) {a : A}
    (h' : Y (ρ 0).succ ⊗ Y (ρ 1).succ = a) :
    O.fuseTo X Y h ≫ O.mulAt Y (Fin.succ ∘ ρ) ((Fin.succ_injective _).comp hρ) h' =
      O.mulAt X (Fin.succ ∘ Fin.succ ∘ ρ)
        ((Fin.succ_injective _).comp ((Fin.succ_injective _).comp hρ))
        (by subst h; exact h') := by
  subst h
  rw [mulAt, ← Category.assoc]
  refine congrArg (· ≫ _) (K.hom_ext fun i => ?_)
  rw [Category.assoc, K.sel_π]
  exact (O.fuseTo_πTo_succ X _ rfl (ρ i) rfl).trans (K.sel_π (σ := Fin.succ ∘ Fin.succ ∘ ρ)
    ((Fin.succ_injective _).comp ((Fin.succ_injective _).comp hρ)) X
    (fun x => X ((Fin.succ ∘ Fin.succ ∘ ρ) x)) (fun _ => rfl) i).symm

@[reassoc]
theorem fuseTo_unitAt {a : A} (h' : 𝟙_ A = a) :
    O.fuseTo X Y h ≫ O.unitAt Y h' = O.unitAt X h' := by
  rw [unitAt, ← Category.assoc]
  exact congrArg (· ≫ _) (K.hom_ext fun i => i.elim0)

end Fuse

section Drop

variable (Z : Fin r → A) (Y : Fin (r + 1) → A) (hZ : (DiscTuple.addUnit A r).obj Z = Y)

theorem dropTo_rfl : O.dropTo Z _ rfl = O.dropHom Z := by
  rw [dropTo, eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]

@[reassoc]
theorem dropTo_πTo_zero {a : A} (h' : Y 0 = a) :
    O.dropTo Z Y hZ ≫ K.πTo Y 0 h' = O.unitAt Z (by subst hZ; exact h') := by
  subst hZ
  rw [dropTo_rfl, dropHom_πTo_zero]

@[reassoc]
theorem dropTo_πTo_succ (j : Fin r) {a : A} (h' : Y j.succ = a) :
    O.dropTo Z Y hZ ≫ K.πTo Y j.succ h' = K.πTo Z j (by subst hZ; exact h') := by
  subst hZ
  rw [dropTo_rfl, dropHom_πTo_succ]

@[reassoc]
theorem dropTo_mulAt_succ (ρ : Fin 2 → Fin r) (hρ : Function.Injective ρ) {a : A}
    (h' : Y (ρ 0).succ ⊗ Y (ρ 1).succ = a) :
    O.dropTo Z Y hZ ≫ O.mulAt Y (Fin.succ ∘ ρ) ((Fin.succ_injective _).comp hρ) h' =
      O.mulAt Z ρ hρ (by subst hZ; exact h') := by
  subst hZ
  rw [mulAt, ← Category.assoc]
  refine congrArg (· ≫ _) (K.hom_ext fun i => ?_)
  rw [Category.assoc, K.sel_π]
  exact (O.dropTo_πTo_succ Z _ rfl (ρ i) rfl).trans
    (K.sel_π hρ Z (fun x => Z (ρ x)) (fun _ => rfl) i).symm

@[reassoc]
theorem dropTo_unitAt {a : A} (h' : 𝟙_ A = a) :
    O.dropTo Z Y hZ ≫ O.unitAt Y h' = O.unitAt Z h' := by
  rw [unitAt, ← Category.assoc]
  exact congrArg (· ≫ _) (K.hom_ext fun i => i.elim0)

end Drop

end PlaneMultiplication

namespace PlaneMultiplication

variable [MonoidalCategory A] (O : PlaneMultiplication K) {r : ℕ}

/-! ### The laws -/

theorem fuseTo_sel (τ : Equiv.Perm (Fin r)) {X X' : Fin (r + 2) → A} {Y Y' : Fin (r + 1) → A}
    (e : ∀ i, X' ((fixFirst (fixFirst τ)).symm i) = X i) (h : (DiscTuple.merge A r).obj X = Y)
    (h' : (DiscTuple.merge A r).obj X' = Y') (e' : ∀ i, Y' ((fixFirst τ).symm i) = Y i) :
    K.sel _ (fixFirst (fixFirst τ)).symm.injective X' X e ≫ O.fuseTo X Y h =
      O.fuseTo X' Y' h' ≫ K.sel _ (fixFirst τ).symm.injective Y' Y e' := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => ?_)
  · simp only [Category.assoc, fuseTo_πTo_zero, sel_mulAt, K.sel_πTo, fixFirst_symm_zero]
    exact O.mulAt_congr _ (funext fun a => by fin_cases a <;> rfl) _ _ _ _
  · simp only [Category.assoc, fuseTo_πTo_succ, K.sel_πTo, fixFirst_symm_succ]

theorem dropTo_sel (τ : Equiv.Perm (Fin r)) {X X' : Fin r → A} {Y Y' : Fin (r + 1) → A}
    (e : ∀ i, X' (τ.symm i) = X i) (h : (DiscTuple.addUnit A r).obj X = Y)
    (h' : (DiscTuple.addUnit A r).obj X' = Y') (e' : ∀ i, Y' ((fixFirst τ).symm i) = Y i) :
    K.sel _ τ.symm.injective X' X e ≫ O.dropTo X Y h =
      O.dropTo X' Y' h' ≫ K.sel _ (fixFirst τ).symm.injective Y' Y e' := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => ?_)
  · simp only [Category.assoc, dropTo_πTo_zero, sel_unitAt, K.sel_πTo, fixFirst_symm_zero]
  · simp only [Category.assoc, dropTo_πTo_succ, K.sel_πTo, fixFirst_symm_succ]

theorem fuseTo_fuseTo {X₀ Z₀ : Fin (r + 4) → A} {X₁ X₂ Z₁ Z₂ : Fin (r + 3) → A}
    {W Z₃ : Fin (r + 2) → A} (h₁ : (DiscTuple.merge A (r + 2)).obj X₀ = X₁)
    (e₁ : ∀ i, X₁ ((swapOuter r).symm i) = X₂ i) (h₂ : (DiscTuple.merge A (r + 1)).obj X₂ = W)
    (e₀ : ∀ i, X₀ ((reverseFour r).symm i) = Z₀ i)
    (k₁ : (DiscTuple.merge A (r + 2)).obj Z₀ = Z₁) (e₂ : ∀ i, Z₁ ((swapOuter r).symm i) = Z₂ i)
    (k₂ : (DiscTuple.merge A (r + 1)).obj Z₂ = Z₃) (e₃ : ∀ i, Z₃ ((swapFirst r).symm i) = W i) :
    O.fuseTo X₀ X₁ h₁ ≫ K.sel _ (swapOuter r).symm.injective X₁ X₂ e₁ ≫ O.fuseTo X₂ W h₂ =
      K.sel _ (reverseFour r).symm.injective X₀ Z₀ e₀ ≫ O.fuseTo Z₀ Z₁ k₁ ≫
        K.sel _ (swapOuter r).symm.injective Z₁ Z₂ e₂ ≫ O.fuseTo Z₂ Z₃ k₂ ≫
          K.sel _ (swapFirst r).symm.injective Z₃ W e₃ := by
  refine K.hom_ext_πTo (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))
  · simp only [Category.assoc, fuseTo_πTo_zero, fuseTo_πTo_succ, sel_mulAt, K.sel_πTo,
      swapFirst_symm_zero, swapOuter_symm_two]
    rw [O.mulAt_eq X₁ (σ' := Fin.succ ∘ ![Fin.succ 0, 0])
      (funext fun a => by fin_cases a <;> rfl),
      O.fuseTo_mulAt_succ _ _ _ _ (injective_two (Fin.succ_ne_zero 0))]
    exact O.mulAt_congr _ (funext fun a => by fin_cases a <;> rfl) _ _ _ _
  · simp only [Category.assoc, fuseTo_πTo_zero, fuseTo_πTo_succ, sel_mulAt, K.sel_πTo,
      swapFirst_symm_one, swapOuter_symm_two]
    rw [O.mulAt_eq Z₁ (σ' := Fin.succ ∘ ![Fin.succ 0, 0])
      (funext fun a => by fin_cases a <;> rfl),
      O.fuseTo_mulAt_succ _ _ _ _ (injective_two (Fin.succ_ne_zero 0)), sel_mulAt]
    exact O.mulAt_congr _ (funext fun a => by fin_cases a <;> rfl) _ _ _ _
  · simp only [Category.assoc, fuseTo_πTo_succ, K.sel_πTo, swapFirst_symm_succ,
      swapOuter_symm_succ, reverseFour_symm_succ]

theorem dropTo_dropTo {X₀ : Fin r → A} {X₁ Z₁ : Fin (r + 1) → A} {W Z₂ : Fin (r + 2) → A}
    (h₁ : (DiscTuple.addUnit A r).obj X₀ = X₁) (h₂ : (DiscTuple.addUnit A (r + 1)).obj X₁ = W)
    (k₁ : (DiscTuple.addUnit A r).obj X₀ = Z₁) (k₂ : (DiscTuple.addUnit A (r + 1)).obj Z₁ = Z₂)
    (e : ∀ i, Z₂ ((swapFirst r).symm i) = W i) :
    O.dropTo X₀ X₁ h₁ ≫ O.dropTo X₁ W h₂ =
      O.dropTo X₀ Z₁ k₁ ≫ O.dropTo Z₁ Z₂ k₂ ≫ K.sel _ (swapFirst r).symm.injective Z₂ W e := by
  refine K.hom_ext_πTo (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))
  · simp only [Category.assoc, dropTo_πTo_zero, dropTo_πTo_succ, dropTo_unitAt, K.sel_πTo,
      swapFirst_symm_zero]
  · simp only [Category.assoc, dropTo_πTo_zero, dropTo_πTo_succ, dropTo_unitAt, K.sel_πTo,
      swapFirst_symm_one]
  · simp only [Category.assoc, dropTo_πTo_succ, K.sel_πTo, swapFirst_symm_succ]

theorem fuseTo_dropTo {X₀ Z₀ : Fin (r + 2) → A} {X₁ : Fin (r + 1) → A} {Z₁ Z₂ : Fin (r + 3) → A}
    {W X₂ : Fin (r + 2) → A} (h₁ : (DiscTuple.merge A r).obj X₀ = X₁)
    (h₂ : (DiscTuple.addUnit A (r + 1)).obj X₁ = X₂) (e₁ : ∀ i, X₂ ((swapFirst r).symm i) = W i)
    (e₀ : ∀ i, X₀ ((swapFirst r).symm i) = Z₀ i)
    (k₁ : (DiscTuple.addUnit A (r + 2)).obj Z₀ = Z₁)
    (e₂ : ∀ i, Z₁ ((swapOuter r).symm i) = Z₂ i)
    (k₂ : (DiscTuple.merge A (r + 1)).obj Z₂ = W) :
    O.fuseTo X₀ X₁ h₁ ≫ O.dropTo X₁ X₂ h₂ ≫ K.sel _ (swapFirst r).symm.injective X₂ W e₁ =
      K.sel _ (swapFirst r).symm.injective X₀ Z₀ e₀ ≫ O.dropTo Z₀ Z₁ k₁ ≫
        K.sel _ (swapOuter r).symm.injective Z₁ Z₂ e₂ ≫ O.fuseTo Z₂ W k₂ := by
  refine K.hom_ext_πTo (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))
  · simp only [Category.assoc, fuseTo_πTo_zero, dropTo_πTo_succ, sel_mulAt, K.sel_πTo,
      swapFirst_symm_zero]
    rw [O.mulAt_eq Z₁ (σ' := Fin.succ ∘ ![Fin.succ 0, 0])
      (funext fun a => by fin_cases a <;> rfl),
      O.dropTo_mulAt_succ _ _ _ _ (injective_two (Fin.succ_ne_zero 0)), sel_mulAt]
    exact O.mulAt_congr _ (funext fun a => by fin_cases a <;> rfl) _ _ _ _
  · simp only [Category.assoc, fuseTo_πTo_succ, dropTo_πTo_zero, fuseTo_unitAt, sel_unitAt,
      K.sel_πTo, swapFirst_symm_one, swapOuter_symm_two]
  · simp only [Category.assoc, fuseTo_πTo_succ, dropTo_πTo_succ, K.sel_πTo, swapFirst_symm_succ,
      swapOuter_symm_succ]

end PlaneMultiplication

end FactorizationHomology.Bridge

end
