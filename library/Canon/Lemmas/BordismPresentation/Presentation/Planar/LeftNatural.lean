/-
A segment twist commutes with a multiplication on the left.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.PositionPaste

/-!
# Frobeniusators as maps of modules

Let `a : n₂ ≫ m ≅ n₁ ≫ m` say that `m` is a map of modules, `n₂` being the action, and let it
satisfy the associativity equation with the actions `M'` and `M`.  Then the Frobeniusator made
of `a` and of the adjoints of `m` is a map of modules too, and so is every segment twist it
carries.  The associativity equation is the pentagon read through inverses of the equivalences.

## Main results

* `Planar.twist_coherent`: the segment twist is a map of modules.
* `Planar.pentagon_module`: the pentagon, read through inverse equivalences.
* `Planar.mapped_close`, `Planar.mapped_invAssoc`: the same data carried by a pseudofunctor.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Planar

open MappingClass.Position

section Module

variable {B : Type u} [Bicategory.{w, v} B] {x y z t : B} {m : y ⟶ x} {d : x ⟶ y}
  {d₁ : y ⟶ z} {n₁ n₂ : z ⟶ y} {D₁ : z ⟶ t} {N₁ M M' : t ⟶ z}
  (η : 𝟙 y ⟶ m ≫ d) (η₁ : 𝟙 z ⟶ n₁ ≫ d₁) (c₁ : d₁ ≫ n₁ ⟶ 𝟙 y) (C₁ : D₁ ≫ N₁ ⟶ 𝟙 z)
  (a : n₂ ≫ m ≅ n₁ ≫ m) (σ : M' ≫ n₁ ⟶ N₁ ≫ n₂) (ω : M' ≫ n₂ ≅ M ≫ n₂)

/-- The comparison of the actions before and after `d`, bent from the one before and after `m`. -/
def actBend : D₁ ≫ M' ⟶ n₂ ≫ d₁ :=
  𝟙 _ ⊗≫ (D₁ ≫ M') ◁ η₁ ⊗≫ D₁ ◁ σ ▷ d₁ ⊗≫ C₁ ▷ (n₂ ≫ d₁) ⊗≫ 𝟙 _

/-- **A Frobeniusator is a map of modules** when the associator is one. -/
theorem close_coherent (h₁ : leftZigzag η₁ c₁ = (λ_ n₁).hom ≫ (ρ_ n₁).inv)
    (La : M ≫ n₁ ⟶ N₁ ≫ n₁) (LF : D₁ ≫ M ⟶ n₁ ≫ d₁)
    (hL : 𝟙 (D₁ ≫ M ≫ n₁) ⊗≫ LF ▷ n₁ ⊗≫ n₁ ◁ c₁ ⊗≫ 𝟙 n₁ =
      𝟙 _ ⊗≫ D₁ ◁ La ⊗≫ C₁ ▷ n₁ ⊗≫ 𝟙 n₁)
    (hP : 𝟙 (M' ≫ n₂ ≫ m) ⊗≫ M' ◁ a.hom ⊗≫ σ ▷ m ⊗≫ N₁ ◁ a.hom ⊗≫ 𝟙 (N₁ ≫ n₁ ≫ m) =
      𝟙 _ ⊗≫ ω.hom ▷ m ⊗≫ M ◁ a.hom ⊗≫ La ▷ m ⊗≫ 𝟙 _) :
    𝟙 (D₁ ≫ M' ≫ n₂) ⊗≫ actBend η₁ C₁ σ ▷ n₂ ⊗≫ n₂ ◁ closePaste η c₁ a.hom ⊗≫
        a.hom ▷ d ⊗≫ 𝟙 (n₁ ≫ m ≫ d) =
      𝟙 _ ⊗≫ D₁ ◁ ω.hom ⊗≫ LF ▷ n₂ ⊗≫ n₁ ◁ closePaste η c₁ a.hom ⊗≫ 𝟙 _ := by
  have hξ : 𝟙 (D₁ ≫ M' ≫ n₁) ⊗≫ actBend η₁ C₁ σ ▷ n₁ ⊗≫ n₂ ◁ c₁ ⊗≫ 𝟙 n₂ =
      𝟙 _ ⊗≫ D₁ ◁ σ ⊗≫ C₁ ▷ n₂ ⊗≫ 𝟙 n₂ := by
    simp only [actBend]
    calc _ = 𝟙 _ ⊗≫ (D₁ ≫ M') ◁ η₁ ▷ n₁ ⊗≫ D₁ ◁ σ ▷ (d₁ ≫ n₁) ⊗≫
          (C₁ ▷ (n₂ ≫ d₁ ≫ n₁) ≫ 𝟙 z ◁ (n₂ ◁ c₁)) ⊗≫ 𝟙 n₂ := by bicategory
      _ = 𝟙 _ ⊗≫ (D₁ ≫ M') ◁ η₁ ▷ n₁ ⊗≫ D₁ ◁ (σ ▷ (d₁ ≫ n₁) ≫ (N₁ ≫ n₂) ◁ c₁) ⊗≫
          C₁ ▷ n₂ ⊗≫ 𝟙 n₂ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (D₁ ≫ M') ◁ leftZigzag η₁ c₁ ⊗≫ D₁ ◁ σ ⊗≫ C₁ ▷ n₂ ⊗≫ 𝟙 n₂ := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [h₁]; bicategory
  generalize actBend η₁ C₁ σ = X at hξ ⊢
  simp only [closePaste]
  calc _ = 𝟙 _ ⊗≫ (X ▷ (n₂ ≫ 𝟙 y) ≫ (n₂ ≫ d₁) ◁ (n₂ ◁ η ⊗≫ a.hom ▷ d)) ⊗≫
        n₂ ◁ c₁ ▷ (m ≫ d) ⊗≫ a.hom ▷ d ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (D₁ ≫ M') ◁ (n₂ ◁ η ⊗≫ a.hom ▷ d) ⊗≫
        (𝟙 (D₁ ≫ M' ≫ n₁) ⊗≫ X ▷ n₁ ⊗≫ n₂ ◁ c₁ ⊗≫ 𝟙 n₂) ▷ (m ≫ d) ⊗≫
          a.hom ▷ d ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (D₁ ≫ M') ◁ (n₂ ◁ η ⊗≫ a.hom ▷ d) ⊗≫ D₁ ◁ σ ▷ (m ≫ d) ⊗≫
        (C₁ ▷ ((n₂ ≫ m) ≫ d) ≫ 𝟙 z ◁ (a.hom ▷ d)) ⊗≫ 𝟙 _ := by rw [hξ]; bicategory
    _ = 𝟙 _ ⊗≫ (D₁ ≫ M' ≫ n₂) ◁ η ⊗≫
        D₁ ◁ (𝟙 (M' ≫ n₂ ≫ m) ⊗≫ M' ◁ a.hom ⊗≫ σ ▷ m ⊗≫ N₁ ◁ a.hom ⊗≫
          𝟙 (N₁ ≫ n₁ ≫ m)) ▷ d ⊗≫ C₁ ▷ (n₁ ≫ m ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ D₁ ◁ ((M' ≫ n₂) ◁ η ≫ ω.hom ▷ (m ≫ d)) ⊗≫ (D₁ ≫ M) ◁ a.hom ▷ d ⊗≫
        (𝟙 (D₁ ≫ M ≫ n₁) ⊗≫ D₁ ◁ La ⊗≫ C₁ ▷ n₁ ⊗≫ 𝟙 n₁) ▷ (m ≫ d) ⊗≫ 𝟙 _ := by
        rw [hP]; bicategory
    _ = 𝟙 _ ⊗≫ D₁ ◁ ω.hom ⊗≫
        ((D₁ ≫ M) ◁ (n₂ ◁ η ⊗≫ a.hom ▷ d) ≫ LF ▷ ((n₁ ≫ m) ≫ d)) ⊗≫
          n₁ ◁ c₁ ▷ (m ≫ d) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← hL]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- **A segment twist is a map of modules.** -/
theorem twist_coherent (h₁ : leftZigzag η₁ c₁ = (λ_ n₁).hom ≫ (ρ_ n₁).inv)
    (La : M ≫ n₁ ⟶ N₁ ≫ n₁) (LF : D₁ ≫ M ≅ n₁ ≫ d₁) (F : d₁ ≫ n₂ ≅ m ≫ d)
    (hF : F.hom = closePaste η c₁ a.hom)
    (hL : 𝟙 (D₁ ≫ M ≫ n₁) ⊗≫ LF.hom ▷ n₁ ⊗≫ n₁ ◁ c₁ ⊗≫ 𝟙 n₁ =
      𝟙 _ ⊗≫ D₁ ◁ La ⊗≫ C₁ ▷ n₁ ⊗≫ 𝟙 n₁)
    (hP : 𝟙 (M' ≫ n₂ ≫ m) ⊗≫ M' ◁ a.hom ⊗≫ σ ▷ m ⊗≫ N₁ ◁ a.hom ⊗≫ 𝟙 (N₁ ≫ n₁ ≫ m) =
      𝟙 _ ⊗≫ ω.hom ▷ m ⊗≫ M ◁ a.hom ⊗≫ La ▷ m ⊗≫ 𝟙 _)
    {ℓ : 𝟙 z ⟶ 𝟙 z} {ℓ' : 𝟙 t ⟶ 𝟙 t} (hℓ : outLoop M' ℓ = inLoop ℓ' M') :
    𝟙 (n₂ ≫ m ≫ d) ⊗≫ n₂ ◁ (F.inv ≫ d₁ ◁ inLoop ℓ n₂ ≫ F.hom) ⊗≫ a.hom ▷ d ⊗≫
        𝟙 (n₁ ≫ m ≫ d) =
      𝟙 _ ⊗≫ a.hom ▷ d ⊗≫ n₁ ◁ F.inv ⊗≫ (LF.inv ≫ D₁ ◁ inLoop ℓ' M ≫ LF.hom) ▷ n₂ ⊗≫
        n₁ ◁ F.hom ⊗≫ 𝟙 _ := by
  set X := actBend η₁ C₁ σ ▷ n₂
  let G : (n₂ ≫ d₁) ≫ n₂ ≅ n₁ ≫ m ≫ d :=
    α_ _ _ _ ≪≫ whiskerLeftIso n₂ F ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso a d ≪≫ α_ _ _ _
  let R : (D₁ ≫ M') ≫ n₂ ≅ n₁ ≫ m ≫ d :=
    α_ _ _ _ ≪≫ whiskerLeftIso D₁ ω ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso LF n₂ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso n₁ F
  have hX : X = R.hom ≫ G.inv := by
    rw [← cancel_mono G.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h := close_coherent η η₁ c₁ C₁ a σ ω h₁ La LF.hom hL hP
    simp only [G, R, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hF]
    calc _ = (α_ D₁ M' n₂).hom ≫ (𝟙 (D₁ ≫ M' ≫ n₂) ⊗≫ X ⊗≫ n₂ ◁ closePaste η c₁ a.hom ⊗≫
          a.hom ▷ d ⊗≫ 𝟙 (n₁ ≫ m ≫ d)) := by bicategory
      _ = _ := by simp only [X]; rw [h]; bicategory
  have hnat : (D₁ ◁ inLoop ℓ' M') ▷ n₂ ≫ X = X ≫ (n₂ ≫ d₁) ◁ inLoop ℓ n₂ := by
    rw [← hℓ, ← outLoop_comp₂, ← outLoop_whiskerRight (n₂ ≫ d₁) ℓ n₂, ← comp_whiskerRight,
      ← comp_whiskerRight, outLoop_natural]
  have key : R.inv ≫ (D₁ ◁ inLoop ℓ' M') ▷ n₂ ≫ R.hom =
      G.inv ≫ (n₂ ≫ d₁) ◁ inLoop ℓ n₂ ≫ G.hom := by
    rw [hX] at hnat
    rw [Iso.inv_comp_eq, ← cancel_mono G.inv, Category.assoc, hnat]
    simp
  calc _ = 𝟙 (n₂ ≫ m ≫ d) ⊗≫ a.hom ▷ d ⊗≫
        (G.inv ≫ (n₂ ≫ d₁) ◁ inLoop ℓ n₂ ≫ G.hom) ⊗≫ 𝟙 _ := by
        simp only [G, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
          whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerRightIso_hom,
          Category.assoc]
        calc _ = 𝟙 _ ⊗≫ (a.hom ≫ a.inv) ▷ d ⊗≫
              n₂ ◁ (F.inv ≫ d₁ ◁ inLoop ℓ n₂ ≫ F.hom) ⊗≫ a.hom ▷ d ⊗≫ 𝟙 _ := by
              rw [Iso.hom_inv_id]; bicategory
          _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ a.hom ▷ d ⊗≫ n₁ ◁ F.inv ⊗≫
        (LF.inv ≫ D₁ ◁ inLoop ℓ' M ≫ LF.hom) ▷ n₂ ⊗≫ n₁ ◁ F.hom ⊗≫ 𝟙 _ := by
        rw [← key]
        simp only [R, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
          whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerRightIso_hom,
          Category.assoc]
        calc _ = 𝟙 _ ⊗≫ a.hom ▷ d ⊗≫ n₁ ◁ F.inv ⊗≫ LF.inv ▷ n₂ ⊗≫
              D₁ ◁ (ω.inv ≫ inLoop ℓ' (M' ≫ n₂) ≫ ω.hom) ⊗≫
              LF.hom ▷ n₂ ⊗≫ n₁ ◁ F.hom ⊗≫ 𝟙 _ := by rw [inLoop_comp₁]; bicategory
          _ = _ := by
            rw [inLoop_natural ℓ' ω.hom, Iso.inv_hom_id_assoc, inLoop_comp₁]; bicategory
    _ = _ := rfl

omit η η₁ in
/-- The Frobeniusator of the acted modules closes the acted hole. -/
abbrev ClosesHole (LF : D₁ ≫ M ⟶ n₁ ≫ d₁) (La : M ≫ n₁ ⟶ N₁ ≫ n₁) : Prop :=
  𝟙 (D₁ ≫ M ≫ n₁) ⊗≫ LF ▷ n₁ ⊗≫ n₁ ◁ c₁ ⊗≫ 𝟙 n₁ =
    𝟙 _ ⊗≫ D₁ ◁ La ⊗≫ C₁ ▷ n₁ ⊗≫ 𝟙 n₁

omit η η₁ c₁ C₁ in
/-- The associativity equation of an action `a` with the actions `M'` and `M`. -/
abbrev IsAssociative (La : M ≫ n₁ ⟶ N₁ ≫ n₁) : Prop :=
  𝟙 (M' ≫ n₂ ≫ m) ⊗≫ M' ◁ a.hom ⊗≫ σ ▷ m ⊗≫ N₁ ◁ a.hom ⊗≫ 𝟙 (N₁ ≫ n₁ ≫ m) =
    𝟙 _ ⊗≫ ω.hom ▷ m ⊗≫ M ◁ a.hom ⊗≫ La ▷ m ⊗≫ 𝟙 _

omit η η₁ c₁ C₁ σ in
/-- An associative action read on an isomorphic 1-cell. -/
theorem action_congr {M₀ : t ⟶ z} {X : t ⟶ y} (ω₀ : X ≅ M₀ ≫ n₂) (J : M₀ ≅ M)
    {La : M ≫ n₁ ⟶ N₁ ≫ n₁} {La₀ : M₀ ≫ n₁ ⟶ N₁ ≫ n₁} (hJ : J.hom ▷ n₁ ≫ La = La₀) :
    𝟙 (X ≫ m) ⊗≫ ω₀.hom ▷ m ⊗≫ M₀ ◁ a.hom ⊗≫ La₀ ▷ m ⊗≫ 𝟙 (N₁ ≫ n₁ ≫ m) =
      𝟙 _ ⊗≫ (ω₀ ≪≫ whiskerRightIso J n₂).hom ▷ m ⊗≫ M ◁ a.hom ⊗≫ La ▷ m ⊗≫ 𝟙 _ := by
  rw [← hJ]
  symm
  calc _ = 𝟙 _ ⊗≫ ω₀.hom ▷ m ⊗≫ (J.hom ▷ (n₂ ≫ m) ≫ M ◁ a.hom) ⊗≫ La ▷ m ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, whiskerRightIso_hom]
        bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Module

section Pentagon

variable {B : Type u} [Bicategory.{w, v} B] {x y z z' z₂ t T T' V : B} {m : y ⟶ x} {n : z' ⟶ y}
  {n₁ : z ⟶ y} {a₁ : z' ⟶ z} {b₁ : z ⟶ z'} {p : T ⟶ z₂} {p' : z₂ ⟶ T} {q : z₂ ⟶ t}
  {q' : t ⟶ z₂} {P₁ : T ⟶ z'} {P₂ : z₂ ⟶ z} {P₃ : z₂ ⟶ z'} {N₁ : t ⟶ z} {E : T ⟶ T'}
  {P₄ : T' ⟶ z'} {a' : T' ⟶ V} {P₅ : V ⟶ z} {F' : V ⟶ t} {F'' : t ⟶ V}
  (ι₁ : 𝟙 z' ≅ a₁ ≫ b₁) (κ₁ : b₁ ≫ a₁ ≅ 𝟙 z) (α : n ≫ m ≅ a₁ ≫ n₁ ≫ m)
  (κp : p' ≫ p ≅ 𝟙 z₂) (κq : q' ≫ q ≅ 𝟙 t) (ιF : 𝟙 V ≅ F' ≫ F'') (κF : F'' ≫ F' ≅ 𝟙 t)
  (nat₁ : P₁ ≫ a₁ ≅ p ≫ P₂) (swap : P₂ ≫ n₁ ≅ P₃ ≫ n) (nat₃ : P₃ ≫ a₁ ≅ q ≫ N₁)
  (αR : P₁ ≫ n ≅ E ≫ P₄ ≫ n) (nat₄ : P₄ ≫ a₁ ≅ a' ≫ P₅) (αL : P₅ ≫ n₁ ≅ F' ≫ N₁ ≫ n₁)
  (π : E ≫ a' ≫ F' ≅ p ≫ q)

/-- An associator read through the inverse of an equivalence. -/
def invAssoc : (b₁ ≫ n) ≫ m ≅ n₁ ≫ m :=
  α_ _ _ _ ≪≫ whiskerLeftIso b₁ α ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso κ₁ _ ≪≫ λ_ _

/-- The action carried past the associativity equivalence. -/
def actAssoc : P₂ ≫ b₁ ≅ p' ≫ P₁ :=
  (λ_ _).symm ≪≫ whiskerRightIso κp.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso p' ((α_ _ _ _).symm ≪≫ whiskerRightIso nat₁.symm b₁ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso P₁ ι₁.symm ≪≫ ρ_ _)

/-- The action commutes with a 1-cell on the last two inputs. -/
def actSwap {y₁ y₂ : B} {p₁ : z₂ ⟶ y₁} {g : y₁ ⟶ y₂} {p₂ : z' ⟶ y₂} (ι₁ : 𝟙 z' ≅ a₁ ≫ b₁)
    (κq : q' ≫ q ≅ 𝟙 t) (swap : p₁ ≫ g ≅ P₃ ≫ p₂) (nat₃ : P₃ ≫ a₁ ≅ q ≫ N₁) :
    (q' ≫ p₁) ≫ g ≅ N₁ ≫ b₁ ≫ p₂ :=
  α_ _ _ _ ≪≫ whiskerLeftIso q' (swap ≪≫ whiskerLeftIso P₃ ((λ_ p₂).symm ≪≫
    whiskerRightIso ι₁ p₂ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso nat₃ _ ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso κq _ ≪≫ λ_ _

/-- The comparison of the two equivalences `q' ≫ p'` and `F''`. -/
def pentagonShift : (q' ≫ p') ≫ E ≫ a' ≅ F'' :=
  whiskerLeftIso (q' ≫ p') ((ρ_ _).symm ≪≫ whiskerLeftIso (E ≫ a') ιF ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ π) F'' ≪≫ α_ _ _ _) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso q' ((α_ _ _ _).symm ≪≫ whiskerRightIso κp _ ≪≫ λ_ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso κq _ ≪≫ λ_ _

/-- The action on the tensor product is associative. -/
def actTwice : (q' ≫ P₂) ≫ b₁ ≫ n ≅ (F'' ≫ P₅) ≫ b₁ ≫ n :=
  α_ _ _ _ ≪≫ whiskerLeftIso q' ((α_ _ _ _).symm ≪≫
    whiskerRightIso (actAssoc ι₁ κp nat₁) n ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerLeftIso (q' ≫ p') (αR ≪≫ whiskerLeftIso E (whiskerLeftIso P₄ ((λ_ n).symm ≪≫
      whiskerRightIso ι₁ n ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso nat₄ _ ≪≫
        α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (pentagonShift κp κq ιF π) _ ≪≫ (α_ _ _ _).symm

/-- **The pentagon says that the associator is a map of modules.** -/
theorem pentagon_module (h₁ : leftZigzag ι₁.hom κ₁.hom = (λ_ a₁).hom ≫ (ρ_ a₁).inv)
    (hF : leftZigzag ιF.hom κF.hom = (λ_ F').hom ≫ (ρ_ F').inv)
    (hπ : 𝟙 (P₁ ≫ n ≫ m) ⊗≫ αR.hom ▷ m ⊗≫ (E ≫ P₄) ◁ α.hom ⊗≫
        E ◁ nat₄.hom ▷ (n₁ ≫ m) ⊗≫ (E ≫ a') ◁ αL.hom ▷ m ⊗≫
        π.hom ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 (p ≫ q ≫ N₁ ≫ n₁ ≫ m) =
      𝟙 _ ⊗≫ P₁ ◁ α.hom ⊗≫ nat₁.hom ▷ (n₁ ≫ m) ⊗≫ p ◁ swap.hom ▷ m ⊗≫
        (p ≫ P₃) ◁ α.hom ⊗≫ p ◁ nat₃.hom ▷ (n₁ ≫ m) ⊗≫ 𝟙 _) :
    𝟙 ((q' ≫ P₂) ≫ (b₁ ≫ n) ≫ m) ⊗≫ (q' ≫ P₂) ◁ (invAssoc κ₁ α).hom ⊗≫
        (actSwap ι₁ κq swap nat₃).hom ▷ m ⊗≫ N₁ ◁ (invAssoc κ₁ α).hom ⊗≫
          𝟙 (N₁ ≫ n₁ ≫ m) =
      𝟙 _ ⊗≫ (actTwice ι₁ κp κq ιF nat₁ αR nat₄ π).hom ▷ m ⊗≫
        (F'' ≫ P₅) ◁ (invAssoc κ₁ α).hom ⊗≫
          ((α_ F'' P₅ n₁).hom ≫ F'' ◁ αL.hom ⊗≫ κF.hom ▷ (N₁ ≫ n₁) ⊗≫ 𝟙 (N₁ ≫ n₁)) ▷ m ⊗≫
            𝟙 _ := by
  have hκ : 𝟙 (p' ≫ P₁ ≫ a₁) ⊗≫ p' ◁ nat₁.hom ⊗≫ κp.hom ▷ P₂ ⊗≫ 𝟙 P₂ =
      𝟙 _ ⊗≫ (actAssoc ι₁ κp nat₁).inv ▷ a₁ ⊗≫ P₂ ◁ κ₁.hom ⊗≫ 𝟙 _ := by
    symm
    simp only [actAssoc, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc]
    calc _ = 𝟙 _ ⊗≫ (p' ≫ P₁) ◁ ι₁.hom ▷ a₁ ⊗≫ p' ◁ nat₁.hom ▷ (b₁ ≫ a₁) ⊗≫
          (κp.hom ▷ (P₂ ≫ b₁ ≫ a₁) ≫ 𝟙 z₂ ◁ (P₂ ◁ κ₁.hom)) ⊗≫ 𝟙 P₂ := by bicategory
      _ = 𝟙 _ ⊗≫ (p' ≫ P₁) ◁ ι₁.hom ▷ a₁ ⊗≫
          p' ◁ (nat₁.hom ▷ (b₁ ≫ a₁) ≫ (p ≫ P₂) ◁ κ₁.hom) ⊗≫ κp.hom ▷ P₂ ⊗≫ 𝟙 P₂ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (p' ≫ P₁) ◁ leftZigzag ι₁.hom κ₁.hom ⊗≫ p' ◁ nat₁.hom ⊗≫
          κp.hom ▷ P₂ ⊗≫ 𝟙 P₂ := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [h₁]; bicategory
  have hK : 𝟙 ((q' ≫ p') ≫ E ≫ a' ≫ F') ⊗≫ (pentagonShift κp κq ιF π).hom ▷ F' ⊗≫
      κF.hom ⊗≫ 𝟙 (𝟙 t) =
        𝟙 _ ⊗≫ (q' ≫ p') ◁ π.hom ⊗≫ q' ◁ κp.hom ▷ q ⊗≫ κq.hom ⊗≫ 𝟙 _ := by
    simp only [pentagonShift, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    calc _ = 𝟙 _ ⊗≫ ((q' ≫ p') ≫ E ≫ a') ◁ ιF.hom ▷ F' ⊗≫
          (((q' ≫ p') ◁ π.hom ⊗≫ q' ◁ κp.hom ▷ q ⊗≫ κq.hom) ▷ (F'' ≫ F') ≫
            𝟙 t ◁ κF.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((q' ≫ p') ≫ E ≫ a') ◁ leftZigzag ιF.hom κF.hom ⊗≫
          ((q' ≫ p') ◁ π.hom ⊗≫ q' ◁ κp.hom ▷ q ⊗≫ κq.hom) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [hF]; bicategory
  have hι : 𝟙 (n ≫ m) ⊗≫ ι₁.hom ▷ (n ≫ m) ⊗≫ a₁ ◁ (invAssoc κ₁ α).hom ⊗≫
      𝟙 (a₁ ≫ n₁ ≫ m) = 𝟙 _ ⊗≫ α.hom ⊗≫ 𝟙 _ := by
    simp only [invAssoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = 𝟙 _ ⊗≫ (ι₁.hom ▷ (n ≫ m) ≫ (a₁ ≫ b₁) ◁ α.hom) ⊗≫
          a₁ ◁ κ₁.hom ▷ (n₁ ≫ m) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ α.hom ⊗≫ leftZigzag ι₁.hom κ₁.hom ▷ (n₁ ≫ m) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [h₁]; bicategory
  have left : 𝟙 ((q' ≫ P₂) ≫ (b₁ ≫ n) ≫ m) ⊗≫ (q' ≫ P₂) ◁ (invAssoc κ₁ α).hom ⊗≫
      (actSwap ι₁ κq swap nat₃).hom ▷ m ⊗≫ N₁ ◁ (invAssoc κ₁ α).hom ⊗≫ 𝟙 (N₁ ≫ n₁ ≫ m) =
      𝟙 _ ⊗≫ q' ◁ (actAssoc ι₁ κp nat₁).hom ▷ (n ≫ m) ⊗≫
        (q' ≫ p') ◁ (𝟙 (P₁ ≫ n ≫ m) ⊗≫ P₁ ◁ α.hom ⊗≫ nat₁.hom ▷ (n₁ ≫ m) ⊗≫
          p ◁ swap.hom ▷ m ⊗≫ (p ≫ P₃) ◁ α.hom ⊗≫ p ◁ nat₃.hom ▷ (n₁ ≫ m) ⊗≫
            𝟙 (p ≫ q ≫ N₁ ≫ n₁ ≫ m)) ⊗≫
          (q' ◁ κp.hom ▷ q ⊗≫ κq.hom) ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by
    simp only [actSwap, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = 𝟙 _ ⊗≫ (q' ≫ P₂) ◁ (invAssoc κ₁ α).hom ⊗≫ q' ◁ swap.hom ▷ m ⊗≫
          (q' ≫ P₃) ◁ ι₁.hom ▷ (n ≫ m) ⊗≫ q' ◁ nat₃.hom ▷ ((b₁ ≫ n) ≫ m) ⊗≫
          (κq.hom ▷ (N₁ ≫ (b₁ ≫ n) ≫ m) ≫ 𝟙 t ◁ (N₁ ◁ (invAssoc κ₁ α).hom)) ⊗≫
            𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (q' ≫ P₂) ◁ (invAssoc κ₁ α).hom ⊗≫ q' ◁ swap.hom ▷ m ⊗≫
          (q' ≫ P₃) ◁ ι₁.hom ▷ (n ≫ m) ⊗≫
          q' ◁ (nat₃.hom ▷ ((b₁ ≫ n) ≫ m) ≫ (q ≫ N₁) ◁ (invAssoc κ₁ α).hom) ⊗≫
          κq.hom ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (q' ≫ P₂) ◁ (invAssoc κ₁ α).hom ⊗≫ q' ◁ swap.hom ▷ m ⊗≫
          (q' ≫ P₃) ◁ (𝟙 (n ≫ m) ⊗≫ ι₁.hom ▷ (n ≫ m) ⊗≫ a₁ ◁ (invAssoc κ₁ α).hom ⊗≫
            𝟙 (a₁ ≫ n₁ ≫ m)) ⊗≫
          q' ◁ nat₃.hom ▷ (n₁ ≫ m) ⊗≫ κq.hom ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ q' ◁ ((actAssoc ι₁ κp nat₁).hom ≫ (actAssoc ι₁ κp nat₁).inv) ▷ (n ≫ m) ⊗≫
          (q' ≫ P₂) ◁ (invAssoc κ₁ α).hom ⊗≫ q' ◁ swap.hom ▷ m ⊗≫ (q' ≫ P₃) ◁ α.hom ⊗≫
          q' ◁ nat₃.hom ▷ (n₁ ≫ m) ⊗≫ κq.hom ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by
          rw [hι, Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ q' ◁ (actAssoc ι₁ κp nat₁).hom ▷ (n ≫ m) ⊗≫
          q' ◁ ((actAssoc ι₁ κp nat₁).inv ▷ (n ≫ m) ≫ (P₂ ≫ b₁) ◁ α.hom) ⊗≫
          (q' ≫ P₂) ◁ κ₁.hom ▷ (n₁ ≫ m) ⊗≫ q' ◁ swap.hom ▷ m ⊗≫ (q' ≫ P₃) ◁ α.hom ⊗≫
          q' ◁ nat₃.hom ▷ (n₁ ≫ m) ⊗≫ κq.hom ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by
          simp only [invAssoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ q' ◁ (actAssoc ι₁ κp nat₁).hom ▷ (n ≫ m) ⊗≫
          (q' ≫ p' ≫ P₁) ◁ α.hom ⊗≫
          q' ◁ (𝟙 (p' ≫ P₁ ≫ a₁) ⊗≫ p' ◁ nat₁.hom ⊗≫ κp.hom ▷ P₂ ⊗≫ 𝟙 P₂) ▷ (n₁ ≫ m) ⊗≫
          q' ◁ swap.hom ▷ m ⊗≫ (q' ≫ P₃) ◁ α.hom ⊗≫
          q' ◁ nat₃.hom ▷ (n₁ ≫ m) ⊗≫ κq.hom ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, hκ]; bicategory
      _ = 𝟙 _ ⊗≫ q' ◁ (actAssoc ι₁ κp nat₁).hom ▷ (n ≫ m) ⊗≫
          (q' ≫ p') ◁ (P₁ ◁ α.hom ⊗≫ nat₁.hom ▷ (n₁ ≫ m)) ⊗≫
          q' ◁ (κp.hom ▷ ((P₂ ≫ n₁) ≫ m) ≫
            𝟙 z₂ ◁ (swap.hom ▷ m ⊗≫ P₃ ◁ α.hom ⊗≫ nat₃.hom ▷ (n₁ ≫ m))) ⊗≫
              κq.hom ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  have right : 𝟙 ((q' ≫ P₂) ≫ (b₁ ≫ n) ≫ m) ⊗≫
      (actTwice ι₁ κp κq ιF nat₁ αR nat₄ π).hom ▷ m ⊗≫
        (F'' ≫ P₅) ◁ (invAssoc κ₁ α).hom ⊗≫
          ((α_ F'' P₅ n₁).hom ≫ F'' ◁ αL.hom ⊗≫ κF.hom ▷ (N₁ ≫ n₁) ⊗≫ 𝟙 (N₁ ≫ n₁)) ▷ m ⊗≫
            𝟙 (N₁ ≫ n₁ ≫ m) =
      𝟙 _ ⊗≫ q' ◁ (actAssoc ι₁ κp nat₁).hom ▷ (n ≫ m) ⊗≫
        (q' ≫ p') ◁ (𝟙 (P₁ ≫ n ≫ m) ⊗≫ αR.hom ▷ m ⊗≫ (E ≫ P₄) ◁ α.hom ⊗≫
          E ◁ nat₄.hom ▷ (n₁ ≫ m) ⊗≫ (E ≫ a') ◁ αL.hom ▷ m ⊗≫
            π.hom ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 (p ≫ q ≫ N₁ ≫ n₁ ≫ m)) ⊗≫
          (q' ◁ κp.hom ▷ q ⊗≫ κq.hom) ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by
    simp only [actTwice, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    generalize (actAssoc ι₁ κp nat₁).hom = S
    calc _ = 𝟙 _ ⊗≫ q' ◁ S ▷ (n ≫ m) ⊗≫ (q' ≫ p') ◁ αR.hom ▷ m ⊗≫
          ((q' ≫ p') ≫ E ≫ P₄) ◁ ι₁.hom ▷ (n ≫ m) ⊗≫
          ((q' ≫ p') ≫ E) ◁ nat₄.hom ▷ ((b₁ ≫ n) ≫ m) ⊗≫
          ((pentagonShift κp κq ιF π).hom ▷ (P₅ ≫ (b₁ ≫ n) ≫ m) ≫
            F'' ◁ (P₅ ◁ (invAssoc κ₁ α).hom ⊗≫ αL.hom ▷ m)) ⊗≫
          κF.hom ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ q' ◁ S ▷ (n ≫ m) ⊗≫ (q' ≫ p') ◁ αR.hom ▷ m ⊗≫
          ((q' ≫ p') ≫ E ≫ P₄) ◁ ι₁.hom ▷ (n ≫ m) ⊗≫
          ((q' ≫ p') ≫ E) ◁ (nat₄.hom ▷ ((b₁ ≫ n) ≫ m) ≫
            (a' ≫ P₅) ◁ (invAssoc κ₁ α).hom) ⊗≫
          ((q' ≫ p') ≫ E ≫ a') ◁ αL.hom ▷ m ⊗≫
          (𝟙 ((q' ≫ p') ≫ E ≫ a' ≫ F') ⊗≫ (pentagonShift κp κq ιF π).hom ▷ F' ⊗≫
            κF.hom ⊗≫ 𝟙 (𝟙 t)) ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ q' ◁ S ▷ (n ≫ m) ⊗≫ (q' ≫ p') ◁ αR.hom ▷ m ⊗≫
          ((q' ≫ p') ≫ E ≫ P₄) ◁ (𝟙 (n ≫ m) ⊗≫ ι₁.hom ▷ (n ≫ m) ⊗≫
            a₁ ◁ (invAssoc κ₁ α).hom ⊗≫ 𝟙 (a₁ ≫ n₁ ≫ m)) ⊗≫
          ((q' ≫ p') ≫ E) ◁ nat₄.hom ▷ (n₁ ≫ m) ⊗≫
          ((q' ≫ p') ≫ E ≫ a') ◁ αL.hom ▷ m ⊗≫
          (𝟙 ((q' ≫ p') ≫ E ≫ a' ≫ F') ⊗≫ (q' ≫ p') ◁ π.hom ⊗≫ q' ◁ κp.hom ▷ q ⊗≫
            κq.hom ⊗≫ 𝟙 (𝟙 t)) ▷ (N₁ ≫ n₁ ≫ m) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, hK]; bicategory
      _ = _ := by rw [hι]; bicategory
  rw [left, right, hπ]

end Pentagon

section Mapped

variable {B : Type u} [Bicategory.{w, v} B] {C : Type*} [Bicategory C] (P : B ⥤ᵖ C)
  {x y y' z : B}

/-- A counit carried by a pseudofunctor. -/
def mapCounit {f : x ⟶ y} {g : y ⟶ x} (c : f ≫ g ⟶ 𝟙 x) : P.map f ≫ P.map g ⟶ 𝟙 (P.obj x) :=
  (P.mapComp f g).inv ≫ P.map₂ c ≫ (P.mapId x).hom

/-- A comparison of composites carried by a pseudofunctor. -/
def mapSquare {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ y'} {g' : y' ⟶ z} (a : f ≫ g ⟶ f' ≫ g') :
    P.map f ≫ P.map g ⟶ P.map f' ≫ P.map g' :=
  (P.mapComp f g).inv ≫ P.map₂ a ≫ (P.mapComp f' g').hom

/-- A loop carried by a pseudofunctor. -/
def mapLoop (l : 𝟙 x ⟶ 𝟙 x) : 𝟙 (P.obj x) ⟶ 𝟙 (P.obj x) :=
  (P.mapId x).inv ≫ P.map₂ l ≫ (P.mapId x).hom

theorem map₂_inLoop (l : 𝟙 x ⟶ 𝟙 x) (f : x ⟶ y) :
    P.map₂ (inLoop l f) = inLoop (mapLoop P l) (P.map f) := by
  have e : P.map₂ (λ_ f).inv =
      (λ_ (P.map f)).inv ≫ (P.mapId x).inv ▷ P.map f ≫ (P.mapComp (𝟙 x) f).inv := by
    rw [← cancel_mono (P.map₂ (λ_ f).hom), ← P.map₂_comp, Iso.inv_hom_id, P.map₂_id]
    simp
  simp only [inLoop, mapLoop, P.map₂_comp, e]
  simp

/-- A pseudofunctor carries the closing of a hole next to a Frobeniusator. -/
theorem mapped_close {m : y ⟶ x} {d : x ⟶ y} {d₁ : y ⟶ z} {n n' : z ⟶ y}
    (F : d₁ ≫ n' ≅ m ≫ d) (ε : d ≫ m ⟶ 𝟙 x) (c : d₁ ≫ n ⟶ 𝟙 y) (a : n' ≫ m ⟶ n ≫ m)
    (h : 𝟙 ((d₁ ≫ n') ≫ m) ⊗≫ F.hom ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m =
      𝟙 _ ⊗≫ d₁ ◁ a ⊗≫ c ▷ m ⊗≫ 𝟙 m) :
    𝟙 (P.map d₁ ≫ P.map n' ≫ P.map m) ⊗≫
      ((P.mapComp d₁ n').inv ≫ P.map₂ F.hom ≫ (P.mapComp m d).hom) ▷ P.map m ⊗≫
        P.map m ◁ mapCounit P ε ⊗≫ 𝟙 (P.map m) =
      𝟙 _ ⊗≫ P.map d₁ ◁ mapSquare P a ⊗≫ mapCounit P c ▷ P.map m ⊗≫ 𝟙 _ := by
  have h' : F.hom ▷ m ≫ (α_ m d m).hom ≫ m ◁ ε ≫ (ρ_ m).hom =
      (α_ d₁ n' m).hom ≫ d₁ ◁ a ≫ (α_ d₁ n m).inv ≫ c ▷ m ≫ (λ_ m).hom := by
    calc _ = 𝟙 ((d₁ ≫ n') ≫ m) ⊗≫ F.hom ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m := by bicategory
      _ = _ := by rw [h]; bicategory
  have := congrArg P.map₂ h'
  simp [P.map₂_iso_inv] at this
  simp [mapCounit, mapSquare, bicategoricalComp]
  rw [this]
  simp

/-- A pseudofunctor carries an associator read through an inverse equivalence. -/
theorem mapped_invAssoc {z' : B} {m : y ⟶ x} {n : z' ⟶ y} {n₁ : z ⟶ y} {a₁ : z' ⟶ z} {b₁ : z ⟶ z'}
    (κ₁ : b₁ ≫ a₁ ≅ 𝟙 z) (α : n ≫ m ≅ a₁ ≫ n₁ ≫ m) :
    (P.mapComp b₁ n).inv ▷ P.map m ≫ mapSquare P (invAssoc κ₁ α).hom =
      (α_ _ _ _).hom ≫ P.map b₁ ◁ (((P.mapComp n m).inv ≫ P.map₂ α.hom ≫
        (P.mapComp a₁ (n₁ ≫ m)).hom ≫ P.map a₁ ◁ (P.mapComp n₁ m).hom)) ⊗≫
        mapCounit P κ₁.hom ▷ (P.map n₁ ≫ P.map m) ⊗≫ 𝟙 _ := by
  simp only [mapCounit, mapSquare, invAssoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  generalize κ₁.hom = k
  generalize α.hom = a
  simp [P.map₂_iso_inv]
  calc _ = 𝟙 _ ⊗≫ P.map b₁ ◁ ((P.mapComp n m).inv ≫ P.map₂ a ≫
        (P.mapComp a₁ (n₁ ≫ m)).hom) ⊗≫ (P.mapComp b₁ a₁).inv ▷ P.map (n₁ ≫ m) ⊗≫
        (P.map (b₁ ≫ a₁) ◁ (P.mapComp n₁ m).hom ≫ P.map₂ k ▷ (P.map n₁ ≫ P.map m)) ⊗≫
          P.map (𝟙 z) ◁ (P.mapComp n₁ m).inv ⊗≫ (P.mapId z).hom ▷ P.map (n₁ ≫ m) ⊗≫
            (P.mapComp n₁ m).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P.map b₁ ◁ ((P.mapComp n m).inv ≫ P.map₂ a ≫
        (P.mapComp a₁ (n₁ ≫ m)).hom) ⊗≫ ((P.mapComp b₁ a₁).inv ≫ P.map₂ k) ▷ P.map (n₁ ≫ m) ⊗≫
          P.map (𝟙 z) ◁ ((P.mapComp n₁ m).hom ≫ (P.mapComp n₁ m).inv) ⊗≫
            (P.mapId z).hom ▷ P.map (n₁ ≫ m) ⊗≫ (P.mapComp n₁ m).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ P.map b₁ ◁ ((P.mapComp n m).inv ≫ P.map₂ a ≫
        (P.mapComp a₁ (n₁ ≫ m)).hom) ⊗≫
        (((P.mapComp b₁ a₁).inv ≫ P.map₂ k ≫ (P.mapId z).hom) ▷ P.map (n₁ ≫ m) ≫
          𝟙 (P.obj z) ◁ (P.mapComp n₁ m).hom) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Mapped

end BordismPresentation.Planar
