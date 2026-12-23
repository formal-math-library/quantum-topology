import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeRelativeTensor
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ActionPair
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeFactsProof
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal.Defs
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits

namespace CategoryTheory.CentralCommAlgebra

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (𝔸 : CentralCommAlgebra D)

/-- The action of the first factor only: `(m₁ ⊗ m₂) a = m₁ a ⊗ m₂`, `a` moved past `m₂` by the
inverse half-braiding. -/
def actFirst (M₁ M₂ : Mod D 𝔸.obj.1) : (M₁.X ⊗ M₂.X) ⊗ 𝔸.obj.1 ⟶ M₁.X ⊗ M₂.X :=
  (α_ _ _ _).hom ≫ M₁.X ◁ (𝔸.obj.2.β M₂.X).inv ≫ (α_ _ _ _).inv ≫ 𝔸.rightAct M₁ ▷ M₂.X

variable {𝔸}

/-- The inverse half-braiding is natural: `f ▷ A ≫ β_{U'}⁻¹ = β_U⁻¹ ≫ A ◁ f`. -/
theorem β_inv_naturality {U U' : D} (f : U ⟶ U') :
    f ▷ 𝔸.obj.1 ≫ (𝔸.obj.2.β U').inv = (𝔸.obj.2.β U).inv ≫ 𝔸.obj.1 ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, 𝔸.obj.2.naturality, Iso.inv_hom_id_assoc]

/-- The unit crosses: `m ⊗ 1 ↦ 1 ⊗ m` under the inverse half-braiding. -/
theorem whiskerLeft_one_β_inv (M : D) :
    M ◁ η[𝔸.obj.1] ≫ (𝔸.obj.2.β M).inv = (ρ_ M).hom ≫ (λ_ M).inv ≫ η[𝔸.obj.1] ▷ M := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, 𝔸.one_central, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc]

/-- The right action is unital, in `rightAct` form: `m · 1 = m`. -/
theorem rightAct_one (M : Mod D 𝔸.obj.1) :
    M.X ◁ η[𝔸.obj.1] ≫ 𝔸.rightAct M = (ρ_ M.X).hom :=
  𝔸.rightAction_one M

/-- The right action is associative, in `rightAct` form: `(m a) b = m (a b)`. -/
theorem rightAct_assoc (M : Mod D 𝔸.obj.1) :
    𝔸.rightAct M ▷ 𝔸.obj.1 ≫ 𝔸.rightAct M =
      (α_ _ _ _).hom ≫ M.X ◁ μ[𝔸.obj.1] ≫ 𝔸.rightAct M := by
  have h : M.X ◁ μ[𝔸.obj.1] ≫ 𝔸.rightAct M =
      (α_ _ _ _).inv ≫ 𝔸.rightAct M ▷ 𝔸.obj.1 ≫ 𝔸.rightAct M := 𝔸.rightAction_assoc M
  rw [h, Iso.hom_inv_id_assoc]

/-- The action of `A` on a module, through the right action: `a m = (β (a ⊗ m)) ·`. -/
theorem smul_eq_β_rightAct (M : Mod D 𝔸.obj.1) :
    ModObj.smul (M := 𝔸.obj.1) (X := M.X) = (𝔸.obj.2.β M.X).hom ≫ 𝔸.rightAct M := by
  rw [rightAct, Iso.hom_inv_id_assoc]

/-- `(a 1) 1 = a` in `A`, as an endomorphism of `A`. -/
theorem mul_one_one :
    (ρ_ 𝔸.obj.1).inv ≫ 𝔸.obj.1 ◁ η[𝔸.obj.1] ≫ (ρ_ (𝔸.obj.1 ⊗ 𝔸.obj.1)).inv ≫
      (𝔸.obj.1 ⊗ 𝔸.obj.1) ◁ η[𝔸.obj.1] ≫ μ[𝔸.obj.1] ▷ 𝔸.obj.1 ≫ μ[𝔸.obj.1] = 𝟙 _ := by
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, MonObj.mul_one_assoc,
    Iso.inv_hom_id_assoc, MonObj.mul_one, Iso.inv_hom_id]

/-- `(1 b) 1 = b` in `A`. -/
theorem one_mul_one :
    (λ_ 𝔸.obj.1).inv ≫ η[𝔸.obj.1] ▷ 𝔸.obj.1 ≫ (ρ_ (𝔸.obj.1 ⊗ 𝔸.obj.1)).inv ≫
      (𝔸.obj.1 ⊗ 𝔸.obj.1) ◁ η[𝔸.obj.1] ≫ μ[𝔸.obj.1] ▷ 𝔸.obj.1 ≫ μ[𝔸.obj.1] = 𝟙 _ := by
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, MonObj.one_mul_assoc,
    Iso.inv_hom_id_assoc, MonObj.mul_one, Iso.inv_hom_id]

variable {M₁ M₂ : Mod D 𝔸.obj.1}

/-- The printed action agrees, up to associators, with first acting by `actFirst` and then
applying `rightAct` on the right factor. -/
theorem printedAction_eq : 𝔸.printedAction M₁ M₂ =
    (α_ _ _ _).inv ≫ 𝔸.actFirst M₁ M₂ ▷ 𝔸.obj.1 ≫ (α_ _ _ _).hom ≫ M₁.X ◁ 𝔸.rightAct M₂ := by
  dsimp only [printedAction, actFirst]
  rw [MonoidalCategory.tensorHom_def]
  monoidal

/-- `actFirst` is unital: `(m₁ ⊗ m₂) 1 = m₁ ⊗ m₂`. -/
theorem actFirst_one :
    (M₁.X ⊗ M₂.X) ◁ η[𝔸.obj.1] ≫ 𝔸.actFirst M₁ M₂ = (ρ_ _).hom := by
  rw [actFirst, MonoidalCategory.associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_one_β_inv,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc, ← comp_whiskerRight, rightAct_one]
  monoidal

/-- The printed action at `a ⊗ 1` is `actFirst`. -/
theorem printedAction_one_right :
    (M₁.X ⊗ M₂.X) ◁ (ρ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (𝔸.obj.1 ◁ η[𝔸.obj.1]) ≫
      𝔸.printedAction M₁ M₂ = 𝔸.actFirst M₁ M₂ := by
  rw [printedAction_eq, MonoidalCategory.associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, MonoidalCategory.associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, rightAct_one]
  monoidal

/-- The printed action at `1 ⊗ b` is the right action on `M₂`. -/
theorem printedAction_one_left :
    (M₁.X ⊗ M₂.X) ◁ (λ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (η[𝔸.obj.1] ▷ 𝔸.obj.1) ≫
      𝔸.printedAction M₁ M₂ = (α_ _ _ _).hom ≫ M₁.X ◁ 𝔸.rightAct M₂ := by
  rw [printedAction_eq, MonoidalCategory.associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, actFirst_one]
  monoidal

/-- The right action of `A` on `M₁` through `actFirst`, the crossing undone. -/
theorem rightAct_whiskerRight_eq : 𝔸.rightAct M₁ ▷ M₂.X =
    (α_ _ _ _).hom ≫ M₁.X ◁ (𝔸.obj.2.β M₂.X).hom ≫ (α_ _ _ _).inv ≫ 𝔸.actFirst M₁ M₂ := by
  rw [actFirst]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc,
    Iso.hom_inv_id_assoc]

/-- The second printed map at `a ⊗ 1` (then `⊗ 1`) is the identity: `x ⊗ (a · 1 · 1) = x ⊗ a`. -/
theorem printedPairR_one_right :
    ((M₁.X ⊗ M₂.X) ◁ (ρ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (𝔸.obj.1 ◁ η[𝔸.obj.1])) ≫
      (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ 𝔸.printedPairR M₁ M₂ = 𝟙 _ := by
  have e : ((M₁.X ⊗ M₂.X) ◁ (ρ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (𝔸.obj.1 ◁ η[𝔸.obj.1])) ≫
      (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ 𝔸.printedPairR M₁ M₂ =
      (M₁.X ⊗ M₂.X) ◁ ((ρ_ 𝔸.obj.1).inv ≫ 𝔸.obj.1 ◁ η[𝔸.obj.1] ≫
        (ρ_ (𝔸.obj.1 ⊗ 𝔸.obj.1)).inv ≫ (𝔸.obj.1 ⊗ 𝔸.obj.1) ◁ η[𝔸.obj.1] ≫
          μ[𝔸.obj.1] ▷ 𝔸.obj.1 ≫ μ[𝔸.obj.1]) := by
    dsimp only [printedPairR]
    monoidal
  rw [e, mul_one_one, MonoidalCategory.whiskerLeft_id]

/-- The second printed map at `1 ⊗ b` (then `⊗ 1`) is the identity: `x ⊗ (1 · b · 1) = x ⊗ b`. -/
theorem printedPairR_one_left :
    ((M₁.X ⊗ M₂.X) ◁ (λ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (η[𝔸.obj.1] ▷ 𝔸.obj.1)) ≫
      (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ 𝔸.printedPairR M₁ M₂ = 𝟙 _ := by
  have e : ((M₁.X ⊗ M₂.X) ◁ (λ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (η[𝔸.obj.1] ▷ 𝔸.obj.1)) ≫
      (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ 𝔸.printedPairR M₁ M₂ =
      (M₁.X ⊗ M₂.X) ◁ ((λ_ 𝔸.obj.1).inv ≫ η[𝔸.obj.1] ▷ 𝔸.obj.1 ≫
        (ρ_ (𝔸.obj.1 ⊗ 𝔸.obj.1)).inv ≫ (𝔸.obj.1 ⊗ 𝔸.obj.1) ◁ η[𝔸.obj.1] ≫
          μ[𝔸.obj.1] ▷ 𝔸.obj.1 ≫ μ[𝔸.obj.1]) := by
    dsimp only [printedPairR]
    monoidal
  rw [e, one_mul_one, MonoidalCategory.whiskerLeft_id]

/-- A map `f` coequalizing the printed pair, restricted along `x ↦ x ⊗ 1`, undoes `actFirst`:
`f(m₁ a ⊗ m₂ ⊗ 1) = f(m₁ ⊗ m₂ ⊗ a)`. -/
theorem actFirst_descends {W : D} (f : (M₁.X ⊗ M₂.X) ⊗ 𝔸.obj.1 ⟶ W)
    (hf : 𝔸.printedPairL M₁ M₂ ≫ f = 𝔸.printedPairR M₁ M₂ ≫ f) :
    𝔸.actFirst M₁ M₂ ≫ (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f = f := by
  have e1 : 𝔸.actFirst M₁ M₂ ≫ (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] =
      ((M₁.X ⊗ M₂.X) ◁ (ρ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (𝔸.obj.1 ◁ η[𝔸.obj.1])) ≫
        (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ 𝔸.printedPairL M₁ M₂ := by
    rw [← printedAction_one_right, printedPairL, whisker_exchange]
    monoidal
  calc _ = (𝔸.actFirst M₁ M₂ ≫ (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1]) ≫ f := by
        simp only [Category.assoc]
    _ = (((M₁.X ⊗ M₂.X) ◁ (ρ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (𝔸.obj.1 ◁ η[𝔸.obj.1])) ≫
          (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1]) ≫ 𝔸.printedPairL M₁ M₂ ≫ f := by
        rw [e1]
        simp only [Category.assoc]
    _ = (((M₁.X ⊗ M₂.X) ◁ (ρ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (𝔸.obj.1 ◁ η[𝔸.obj.1])) ≫
          (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1]) ≫ 𝔸.printedPairR M₁ M₂ ≫ f := by
        rw [hf]
    _ = 𝟙 _ ≫ f := by
        rw [← printedPairR_one_right (M₁ := M₁) (M₂ := M₂)]
        simp only [Category.assoc]
    _ = f := Category.id_comp f

/-- A map `f` coequalizing the printed pair, restricted along `x ↦ x ⊗ 1`, undoes the right
action on `M₂`: `f(m₁ ⊗ m₂ b ⊗ 1) = f(m₁ ⊗ m₂ ⊗ b)`. -/
theorem rightAct₂_descends {W : D} (f : (M₁.X ⊗ M₂.X) ⊗ 𝔸.obj.1 ⟶ W)
    (hf : 𝔸.printedPairL M₁ M₂ ≫ f = 𝔸.printedPairR M₁ M₂ ≫ f) :
    (α_ _ _ _).hom ≫ M₁.X ◁ 𝔸.rightAct M₂ ≫ (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f = f := by
  have e1 : (α_ _ _ _).hom ≫ M₁.X ◁ 𝔸.rightAct M₂ ≫ (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] =
      ((M₁.X ⊗ M₂.X) ◁ (λ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (η[𝔸.obj.1] ▷ 𝔸.obj.1)) ≫
        (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ 𝔸.printedPairL M₁ M₂ := by
    have h := printedAction_one_left (𝔸 := 𝔸) (M₁ := M₁) (M₂ := M₂)
    rw [printedPairL, whisker_exchange, ← reassoc_of% h]
    monoidal
  calc _ = ((α_ _ _ _).hom ≫ M₁.X ◁ 𝔸.rightAct M₂ ≫ (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1]) ≫ f := by
        simp only [Category.assoc]
    _ = (((M₁.X ⊗ M₂.X) ◁ (λ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (η[𝔸.obj.1] ▷ 𝔸.obj.1)) ≫
          (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1]) ≫ 𝔸.printedPairL M₁ M₂ ≫ f := by
        rw [e1]
        simp only [Category.assoc]
    _ = (((M₁.X ⊗ M₂.X) ◁ (λ_ 𝔸.obj.1).inv ≫ (M₁.X ⊗ M₂.X) ◁ (η[𝔸.obj.1] ▷ 𝔸.obj.1)) ≫
          (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1]) ≫ 𝔸.printedPairR M₁ M₂ ≫ f := by
        rw [hf]
    _ = 𝟙 _ ≫ f := by
        rw [← printedPairR_one_left (M₁ := M₁) (M₂ := M₂)]
        simp only [Category.assoc]
    _ = f := Category.id_comp f

/-- DESCENT: a map coequalizing the printed pair, restricted along `x ↦ x ⊗ 1`, coequalizes the
code's pair `(M₁ ⊗ A) ⊗ M₂ ⇉ M₁ ⊗ M₂`. -/
theorem printed_descends {W : D} (f : (M₁.X ⊗ M₂.X) ⊗ 𝔸.obj.1 ⟶ W)
    (hf : 𝔸.printedPairL M₁ M₂ ≫ f = 𝔸.printedPairR M₁ M₂ ≫ f) :
    𝔸.pairL M₁ M₂ ≫ ((ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f) =
      𝔸.pairR M₁ M₂ ≫ ((ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f) := by
  have h2 : M₁.X ◁ 𝔸.rightAct M₂ ≫ (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f = (α_ _ _ _).inv ≫ f :=
    (Iso.eq_inv_comp _).mpr (rightAct₂_descends f hf)
  calc 𝔸.pairL M₁ M₂ ≫ ((ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f) =
        ((α_ _ _ _).hom ≫ M₁.X ◁ (𝔸.obj.2.β M₂.X).hom ≫ (α_ _ _ _).inv) ≫
          𝔸.actFirst M₁ M₂ ≫ (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f := by
        rw [pairL, rightAct_whiskerRight_eq]
        simp only [Category.assoc]
    _ = ((α_ _ _ _).hom ≫ M₁.X ◁ (𝔸.obj.2.β M₂.X).hom ≫ (α_ _ _ _).inv) ≫ f := by
        rw [actFirst_descends f hf]
    _ = ((α_ _ _ _).hom ≫ M₁.X ◁ (𝔸.obj.2.β M₂.X).hom) ≫
          M₁.X ◁ 𝔸.rightAct M₂ ≫ (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f := by
        rw [h2]
        simp only [Category.assoc]
    _ = 𝔸.pairR M₁ M₂ ≫ ((ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f) := by
        rw [pairR, smul_eq_β_rightAct M₂, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]

variable {P : Mod D 𝔸.obj.1} (p : M₁.X ⊗ M₂.X ⟶ P.X)

/-- `p(x) a = p(actFirst(x ⊗ a))`, given that `A` acts on `P` through the first factor (the
crossing convention: `printedAction`'s `β⁻¹` agrees with `rightAct` on `P`). -/
theorem printedπ_eq
    (hsmul : 𝔸.obj.1 ◁ p ≫ ModObj.smul (M := 𝔸.obj.1) (X := P.X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M₁.X) ▷ M₂.X ≫ p) :
    𝔸.printedπ p = 𝔸.actFirst M₁ M₂ ≫ p := by
  dsimp only [printedπ, actFirst, rightAct]
  rw [reassoc_of% β_inv_naturality, hsmul, β_inv_tensor, comp_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- `p(m₁ ⊗ m₂ b) = p(m₁ ⊗ m₂) b` (from the code's pair and `printedπ_eq`). -/
theorem whiskerLeft_rightAct_p
    (hsmul : 𝔸.obj.1 ◁ p ≫ ModObj.smul (M := 𝔸.obj.1) (X := P.X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M₁.X) ▷ M₂.X ≫ p)
    (hcond : 𝔸.pairL M₁ M₂ ≫ p = 𝔸.pairR M₁ M₂ ≫ p) :
    M₁.X ◁ 𝔸.rightAct M₂ ≫ p = (α_ _ _ _).inv ≫ 𝔸.printedπ p := by
  have hc : 𝔸.rightAct M₁ ▷ M₂.X ≫ p =
      (α_ _ _ _).hom ≫ M₁.X ◁ ModObj.smul (M := 𝔸.obj.1) (X := M₂.X) ≫ p := by
    rw [← Category.assoc]
    exact hcond
  rw [printedπ_eq p hsmul, actFirst, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, hc, Iso.inv_hom_id_assoc, rightAct,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- `(p(x) a) b = p(x) (a b)`. -/
theorem printedπ_assoc :
    𝔸.printedπ p ▷ 𝔸.obj.1 ≫ 𝔸.rightAct P =
      (α_ _ _ _).hom ≫ (M₁.X ⊗ M₂.X) ◁ μ[𝔸.obj.1] ≫ 𝔸.printedπ p := by
  rw [printedπ, comp_whiskerRight, Category.assoc, rightAct_assoc,
    MonoidalCategory.associator_naturality_left_assoc, ← whisker_exchange_assoc]

/-- `p(m₁ a ⊗ m₂ b) = p(x) (a b)`: the printed action goes through `p` as `μ_A`. -/
theorem printedAction_p
    (hsmul : 𝔸.obj.1 ◁ p ≫ ModObj.smul (M := 𝔸.obj.1) (X := P.X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M₁.X) ▷ M₂.X ≫ p)
    (hcond : 𝔸.pairL M₁ M₂ ≫ p = 𝔸.pairR M₁ M₂ ≫ p) :
    𝔸.printedAction M₁ M₂ ≫ p = (M₁.X ⊗ M₂.X) ◁ μ[𝔸.obj.1] ≫ 𝔸.printedπ p := by
  have h1 : 𝔸.printedAction M₁ M₂ ≫ p =
      (α_ _ _ _).inv ≫ 𝔸.printedπ p ▷ 𝔸.obj.1 ≫ 𝔸.rightAct P := by
    rw [printedπ_eq p hsmul, printedAction_eq, Category.assoc, Category.assoc, Category.assoc,
      whiskerLeft_rightAct_p p hsmul hcond, Iso.hom_inv_id_assoc, printedπ,
      comp_whiskerRight_assoc]
  rw [h1, printedπ_assoc, Iso.inv_hom_id_assoc]

/-- THE CONDITION: `x ⊗ a ↦ p(x) a` coequalizes the printed pair. -/
theorem printed_condition
    (hsmul : 𝔸.obj.1 ◁ p ≫ ModObj.smul (M := 𝔸.obj.1) (X := P.X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M₁.X) ▷ M₂.X ≫ p)
    (hcond : 𝔸.pairL M₁ M₂ ≫ p = 𝔸.pairR M₁ M₂ ≫ p) :
    𝔸.printedPairL M₁ M₂ ≫ 𝔸.printedπ p = 𝔸.printedPairR M₁ M₂ ≫ 𝔸.printedπ p := by
  have e : 𝔸.printedPairL M₁ M₂ ≫ 𝔸.printedπ p =
      (𝔸.printedAction M₁ M₂ ≫ p) ▷ 𝔸.obj.1 ≫ 𝔸.rightAct P := by
    rw [printedPairL, printedπ, comp_whiskerRight, Category.assoc]
  rw [e, printedAction_p p hsmul hcond, comp_whiskerRight, Category.assoc, printedπ_assoc,
    printedPairR, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    MonoidalCategory.associator_naturality_middle_assoc]

/-- THE SECTION: `p = (x ↦ x ⊗ 1) ≫ printedπ p` (so the printed projection is epi). -/
theorem printed_section : (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ 𝔸.printedπ p = p := by
  rw [printedπ, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, rightAct_one,
    Iso.inv_hom_id, Category.comp_id]

variable (𝔸) in
/-- The map out of `P` induced by a map `f` coequalizing the printed pair: the descent of
`x ↦ f(x ⊗ 1)` along the coequalizer `p` (data; `Cofork.IsColimit.desc`, no choice). -/
def printedDesc {hcond : 𝔸.pairL M₁ M₂ ≫ p = 𝔸.pairR M₁ M₂ ≫ p}
    (hc : IsColimit (Cofork.ofπ p hcond)) {W : D} (f : (M₁.X ⊗ M₂.X) ⊗ 𝔸.obj.1 ⟶ W)
    (hf : 𝔸.printedPairL M₁ M₂ ≫ f = 𝔸.printedPairR M₁ M₂ ≫ f) : P.X ⟶ W :=
  Cofork.IsColimit.desc hc ((ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f) (printed_descends f hf)

/-- `p ≫ printedDesc f = (x ↦ f(x ⊗ 1))`. -/
theorem p_printedDesc {hcond : 𝔸.pairL M₁ M₂ ≫ p = 𝔸.pairR M₁ M₂ ≫ p}
    (hc : IsColimit (Cofork.ofπ p hcond)) {W : D} (f : (M₁.X ⊗ M₂.X) ⊗ 𝔸.obj.1 ⟶ W)
    (hf : 𝔸.printedPairL M₁ M₂ ≫ f = 𝔸.printedPairR M₁ M₂ ≫ f) :
    p ≫ 𝔸.printedDesc p hc f hf = (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ f :=
  Cofork.IsColimit.π_desc' hc _ _

variable (𝔸) in
/-- THE PRINTED FORM (generic): if `p : M₁ ⊗ M₂ ⟶ P` is a coequalizer of the code's pair and `A`
acts on `P` through `M₁`, then `x ⊗ a ↦ p(x) a` is a coequalizer of the printed pair of
`(M₁ ⊗ M₂) ⊗_{A⊗A} A`. Built directly by `Cofork.IsColimit.mk`.
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
def printedIsColimit
    (hsmul : 𝔸.obj.1 ◁ p ≫ ModObj.smul (M := 𝔸.obj.1) (X := P.X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M₁.X) ▷ M₂.X ≫ p)
    (hcond : 𝔸.pairL M₁ M₂ ≫ p = 𝔸.pairR M₁ M₂ ≫ p) (hc : IsColimit (Cofork.ofπ p hcond)) :
    IsColimit (Cofork.ofπ (𝔸.printedπ p) (printed_condition p hsmul hcond)) :=
  Cofork.IsColimit.mk _ (fun s => 𝔸.printedDesc p hc s.π s.condition)
    (fun s => by
      change 𝔸.printedπ p ≫ 𝔸.printedDesc p hc s.π s.condition = s.π
      rw [printedπ_eq p hsmul, Category.assoc, p_printedDesc, actFirst_descends s.π s.condition])
    (fun s m hm => Cofork.IsColimit.hom_ext hc (by
      have hm' : 𝔸.printedπ p ≫ m = s.π := hm
      change p ≫ m = p ≫ 𝔸.printedDesc p hc s.π s.condition
      rw [p_printedDesc]
      calc p ≫ m = ((ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ 𝔸.printedπ p) ≫ m := by
            rw [printed_section p]
        _ = (ρ_ _).inv ≫ _ ◁ η[𝔸.obj.1] ≫ s.π := by
            rw [← hm']
            simp only [Category.assoc]))

end CategoryTheory.CentralCommAlgebra

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
