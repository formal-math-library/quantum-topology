/-
Bimodules over separable monads as condensation bimodules.
-/
import Canon.CategoryTheory.Bicategory.IdempotentCompletion
import Canon.Models.KarCondensates

/-!
# Separable monads and condensation monads

A section of the multiplication makes a separable monad a condensation monad, and gives every
module over the monad a coaction, with which it is a condensation module.  The relative composites
of bimodules over separable monads and of condensation bimodules split the same idempotent, so
the idempotent completion of a bicategory by separable monads maps to its Karoubi completion, by
condensation monads, fully faithfully on 1-morphisms.

## Main results

* `Checks.KaroubiComplete.toKar`: the homomorphism from the completion by separable monads to the
  completion by condensation monads.
* `Checks.KaroubiComplete.exists_toBimod_iso`: every condensation bimodule over separable monads is
  a bimodule.
-/

universe w v u

open CategoryTheory Bicategory KarCondensation

namespace Checks.KaroubiComplete

section Chase

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- The map between two splittings of an idempotent respects the actions at the domain. -/
theorem dom_chase {p : a ⟶ a} {m : a ⟶ b} {n : b ⟶ c} {k k' : a ⟶ c} {θ : m ≫ n ⟶ m ≫ n}
    {π : m ≫ n ⟶ k} {ι : k ⟶ m ≫ n} {π' : m ≫ n ⟶ k'} {ι' : k' ⟶ m ≫ n} {s : p ≫ m ⟶ m}
    {A : p ≫ k ⟶ k} (hA : A = p ◁ ι ≫ (α_ p m n).inv ≫ s ▷ n ≫ π) (h : π ≫ ι = θ)
    (h' : π' ≫ ι' = θ) (hι : ι ≫ θ = ι) (hπ : θ ≫ π' = π') :
    A ≫ ι ≫ π' = p ◁ (ι ≫ π') ≫ p ◁ ι' ≫ (α_ p m n).inv ≫ s ▷ n ≫ π' := by
  rw [hA, ← Bicategory.whiskerLeft_comp_assoc, Category.assoc ι, h', hι]
  simp only [Category.assoc]
  rw [reassoc_of% h, hπ]

/-- The map between two splittings of an idempotent respects the actions at the codomain. -/
theorem cod_chase {r : c ⟶ c} {m : a ⟶ b} {n : b ⟶ c} {k k' : a ⟶ c} {θ : m ≫ n ⟶ m ≫ n}
    {π : m ≫ n ⟶ k} {ι : k ⟶ m ≫ n} {π' : m ≫ n ⟶ k'} {ι' : k' ⟶ m ≫ n} {s : n ≫ r ⟶ n}
    {A : k ≫ r ⟶ k} (hA : A = ι ▷ r ≫ (α_ m n r).hom ≫ m ◁ s ≫ π) (h : π ≫ ι = θ)
    (h' : π' ≫ ι' = θ) (hι : ι ≫ θ = ι) (hπ : θ ≫ π' = π') :
    A ≫ ι ≫ π' = (ι ≫ π') ▷ r ≫ ι' ▷ r ≫ (α_ m n r).hom ≫ m ◁ s ≫ π' := by
  rw [hA, ← comp_whiskerRight_assoc, Category.assoc ι, h', hι]
  simp only [Category.assoc]
  rw [reassoc_of% h, hπ]

/-- The maps between two splittings of an idempotent are inverse to each other. -/
theorem split_chase {C : Type*} [Category C] {k k' x : C} {θ : x ⟶ x} {π : x ⟶ k} {ι : k ⟶ x}
    {π' : x ⟶ k'} {ι' : k' ⟶ x} (h' : π' ≫ ι' = θ) (hι : ι ≫ θ = ι) (hs : ι ≫ π = 𝟙 k) :
    (ι ≫ π') ≫ ι' ≫ π = 𝟙 k := by
  rw [Category.assoc, reassoc_of% h', reassoc_of% hι, hs]

/-- Maps induced on two splittings correspond under the maps between these. -/
theorem whisker_chase {C : Type*} [Category C] {k k₁ k' k₁' x x₁ : C} {ι : k ⟶ x} {π : x ⟶ k}
    {π₁ : x₁ ⟶ k₁} {π' : x ⟶ k'} {π₁' : x₁ ⟶ k₁'} {ι₁' : k₁' ⟶ x₁} {θ₁ : x₁ ⟶ x₁} {t : x ⟶ x₁}
    {w : k ⟶ k₁} {w' : k' ⟶ k₁'} (hs : ι ≫ π = 𝟙 k) (h : π ≫ w = t ≫ π₁) (h' : π' ≫ w' = t ≫ π₁')
    (hθ : π₁' ≫ ι₁' = θ₁) (hπ : θ₁ ≫ π₁ = π₁) : w = (ι ≫ π') ≫ w' ≫ ι₁' ≫ π₁ := by
  simp only [Category.assoc]
  rw [reassoc_of% h', reassoc_of% hθ, hπ, ← h, reassoc_of% hs]

/-- The associators of the two relative composites correspond, on representatives. -/
theorem comp_assoc_chase {m : a ⟶ b} {n : b ⟶ c} {o : c ⟶ d} {k₀ k₀' : a ⟶ c} {k₄ k₄' : b ⟶ d}
    {k₁ k₁' k₂ k₂' k₃' k₅' : a ⟶ d} {κ : m ≫ n ⟶ k₀} {ι₀ : k₀ ⟶ m ≫ n} {θ₀ : m ≫ n ⟶ m ≫ n}
    {κ' : m ≫ n ⟶ k₀'} {π₁ : k₀ ≫ o ⟶ k₁} {ι₁ : k₁ ⟶ k₀ ≫ o} {θ₁ : k₀ ≫ o ⟶ k₀ ≫ o}
    {π₁' : k₀ ≫ o ⟶ k₁'} {π₃' : k₀' ≫ o ⟶ k₃'} {W : k₁' ⟶ k₃'} {A : k₃' ⟶ k₅'}
    {π₄ : n ≫ o ⟶ k₄} {π₄' : n ≫ o ⟶ k₄'} {ι₄' : k₄' ⟶ n ≫ o} {θ₄ : n ≫ o ⟶ n ≫ o}
    {π₅' : m ≫ k₄' ⟶ k₅'} {W' : k₅' ⟶ k₂'} {π₂' : m ≫ k₄ ⟶ k₂'} {ι₂' : k₂' ⟶ m ≫ k₄}
    {θ₂ : m ≫ k₄ ⟶ m ≫ k₄} {π₂ : m ≫ k₄ ⟶ k₂} (h₀ : κ ≫ ι₀ = θ₀) (h₀' : θ₀ ≫ κ' = κ')
    (h₁ : π₁ ≫ ι₁ = θ₁) (h₁' : θ₁ ≫ π₁' = π₁') (hW : π₁' ≫ W = (ι₀ ≫ κ') ▷ o ≫ π₃')
    (hA : κ' ▷ o ≫ π₃' ≫ A = (α_ m n o).hom ≫ m ◁ π₄' ≫ π₅')
    (hW' : π₅' ≫ W' = m ◁ (ι₄' ≫ π₄) ≫ π₂') (h₄ : π₄' ≫ ι₄' = θ₄) (h₄' : θ₄ ≫ π₄ = π₄)
    (h₂ : π₂' ≫ ι₂' = θ₂) (h₂' : θ₂ ≫ π₂ = π₂) :
    (α_ m n o).hom ≫ m ◁ π₄ ≫ π₂ =
      κ ▷ o ≫ π₁ ≫ (ι₁ ≫ π₁') ≫ W ≫ A ≫ W' ≫ ι₂' ≫ π₂ := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₁', reassoc_of% hW, ← comp_whiskerRight_assoc,
    reassoc_of% h₀, h₀', reassoc_of% hA, reassoc_of% hW', reassoc_of% h₂, h₂',
    ← Bicategory.whiskerLeft_comp_assoc, reassoc_of% h₄, h₄']

/-- The left unitors of the two relative composites correspond, on representatives. -/
theorem left_unitor_chase {p : a ⟶ a} {m : a ⟶ b} {k k' k'' : a ⟶ b} {π : p ≫ m ⟶ k}
    {ι : k ⟶ p ≫ m} {θ : p ≫ m ⟶ p ≫ m} {π' : p ≫ m ⟶ k'} {W : k' ⟶ k''} {π'' : p ≫ m ⟶ k''}
    {l : k'' ⟶ m} {s : p ≫ m ⟶ m} (h : π ≫ ι = θ) (h' : θ ≫ π' = π') (hW : π' ≫ W = 𝟙 p ▷ m ≫ π'')
    (hl : π'' ≫ l = s) : s = π ≫ (ι ≫ π') ≫ W ≫ l := by
  simp only [Category.assoc]
  rw [reassoc_of% h, reassoc_of% h', reassoc_of% hW, hl, id_whiskerRight, Category.id_comp]

/-- The right unitors of the two relative composites correspond, on representatives. -/
theorem right_unitor_chase {q : b ⟶ b} {m : a ⟶ b} {k k' k'' : a ⟶ b} {π : m ≫ q ⟶ k}
    {ι : k ⟶ m ≫ q} {θ : m ≫ q ⟶ m ≫ q} {π' : m ≫ q ⟶ k'} {W : k' ⟶ k''} {π'' : m ≫ q ⟶ k''}
    {l : k'' ⟶ m} {s : m ≫ q ⟶ m} (h : π ≫ ι = θ) (h' : θ ≫ π' = π') (hW : π' ≫ W = m ◁ 𝟙 q ≫ π'')
    (hl : π'' ≫ l = s) : s = π ≫ (ι ≫ π') ≫ W ≫ l := by
  simp only [Category.assoc]
  rw [reassoc_of% h, reassoc_of% h', reassoc_of% hW, hl, Bicategory.whiskerLeft_id,
    Category.id_comp]

end Chase

variable {B : Type u} [Bicategory.{w, v} B]

section Modules

variable {a b : B} {p : a ⟶ a} [MonObj p] (Δ : SeparabilitySection p)

/-- The coaction that a section of the multiplication gives on a module at the domain. -/
def coactDom {X : a ⟶ b} (s : p ≫ X ⟶ X) : X ⟶ p ≫ X :=
  (λ_ X).inv ≫ (monadUnit p ≫ Δ.sec) ▷ X ≫ (α_ p p X).hom ≫ p ◁ s

/-- The coaction that a section of the multiplication gives on a module at the codomain. -/
def coactCod {X : b ⟶ a} (s : X ≫ p ⟶ X) : X ⟶ X ≫ p :=
  (ρ_ X).inv ≫ X ◁ (monadUnit p ≫ Δ.sec) ≫ (α_ X p p).inv ≫ s ▷ p

/-- The action followed by the coaction, at the domain. -/
theorem act_coactDom (M : MonadRMod p b) : M.actDom ≫ coactDom Δ M.actDom =
    Δ.sec ▷ M.X ≫ (α_ p p M.X).hom ≫ p ◁ M.actDom := by
  have h : monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom := MonObj.one_mul p
  calc _ = 𝟙 _ ⊗≫ (𝟙 a ◁ M.actDom ≫ (monadUnit p ≫ Δ.sec) ▷ M.X) ⊗≫ p ◁ M.actDom := by
        rw [coactDom]; bicategory
    _ = 𝟙 _ ⊗≫ (monadUnit p ≫ Δ.sec) ▷ (p ≫ M.X) ⊗≫
          p ◁ ((α_ p p M.X).hom ≫ p ◁ M.actDom ≫ M.actDom) := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p) ▷ M.X ⊗≫
          p ◁ M.actDom := by
        rw [← M.mul_actDom]; bicategory
    _ = _ := by rw [← Δ.mul_sec_cod, reassoc_of% h]; bicategory

/-- The action followed by the coaction, at the codomain. -/
theorem act_coactCod (M : MonadLMod b p) : M.actCod ≫ coactCod Δ M.actCod =
    M.X ◁ Δ.sec ≫ (α_ M.X p p).inv ≫ M.actCod ▷ p := by
  have h : p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom := MonObj.mul_one p
  calc _ = 𝟙 _ ⊗≫ (M.actCod ▷ 𝟙 a ≫ M.X ◁ (monadUnit p ≫ Δ.sec)) ⊗≫ M.actCod ▷ p := by
        rw [coactCod]; bicategory
    _ = 𝟙 _ ⊗≫ (M.X ≫ p) ◁ (monadUnit p ≫ Δ.sec) ⊗≫
          ((α_ M.X p p).inv ≫ M.actCod ▷ p ≫ M.actCod) ▷ p := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ M.X ◁ (p ◁ monadUnit p ≫ p ◁ Δ.sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p) ⊗≫
          M.actCod ▷ p := by
        rw [← M.actCod_assoc]; bicategory
    _ = _ := by rw [← Δ.mul_sec_dom, reassoc_of% h]; bicategory

/-- The coaction at the domain is a section of the action. -/
theorem coactDom_act (M : MonadRMod p b) : coactDom Δ M.actDom ≫ M.actDom = 𝟙 M.X := by
  calc _ = (λ_ M.X).inv ≫ (monadUnit p ≫ Δ.sec) ▷ M.X ≫
          ((α_ p p M.X).hom ≫ p ◁ M.actDom ≫ M.actDom) := by simp only [coactDom, Category.assoc]
    _ = (λ_ M.X).inv ≫ (monadUnit p ≫ Δ.sec ≫ monadMul p) ▷ M.X ≫ M.actDom := by
        rw [← M.mul_actDom]; simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by rw [Δ.sec_mul, Category.comp_id, M.one_actDom]

/-- The coaction at the codomain is a section of the action. -/
theorem coactCod_act (M : MonadLMod b p) : coactCod Δ M.actCod ≫ M.actCod = 𝟙 M.X := by
  calc _ = (ρ_ M.X).inv ≫ M.X ◁ (monadUnit p ≫ Δ.sec) ≫
          ((α_ M.X p p).inv ≫ M.actCod ▷ p ≫ M.actCod) := by simp only [coactCod, Category.assoc]
    _ = (ρ_ M.X).inv ≫ M.X ◁ (monadUnit p ≫ Δ.sec ≫ monadMul p) ≫ M.actCod := by
        rw [← M.actCod_assoc]; simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [Δ.sec_mul, Category.comp_id, M.actCod_one]

/-- The condensation monad of a separable monad and a section of its multiplication. -/
def sectionMonad : CondensationMonad p where
  mul := monadMul p
  comul := Δ.sec
  mul_assoc := (Iso.inv_comp_eq _).2 (MonObj.mul_assoc p)
  frobenius_right := Δ.mul_sec_cod.symm
  frobenius_left := Δ.mul_sec_dom.symm
  comul_mul := Δ.sec_mul

/-- The coaction at the domain is coassociative. -/
theorem coactDom_comul (M : MonadRMod p b) :
    coactDom Δ M.actDom ≫ p ◁ coactDom Δ M.actDom =
      coactDom Δ M.actDom ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom := by
  have hc : Δ.sec ≫ p ◁ Δ.sec = Δ.sec ≫ Δ.sec ▷ p ≫ (α_ p p p).hom :=
    comul_coassoc (sectionMonad Δ)
  have h : M.actDom ≫ coactDom Δ M.actDom ≫ p ◁ coactDom Δ M.actDom =
      M.actDom ≫ coactDom Δ M.actDom ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom := by
    calc _ = Δ.sec ▷ M.X ≫ (α_ p p M.X).hom ≫ p ◁ (M.actDom ≫ coactDom Δ M.actDom) := by
          rw [reassoc_of% act_coactDom Δ M, Bicategory.whiskerLeft_comp]
      _ = (Δ.sec ≫ p ◁ Δ.sec) ▷ M.X ⊗≫ p ◁ p ◁ M.actDom := by
          rw [act_coactDom]; bicategory
      _ = Δ.sec ▷ M.X ⊗≫ (Δ.sec ▷ (p ≫ M.X) ≫ (p ≫ p) ◁ M.actDom) ⊗≫ 𝟙 _ := by
          rw [hc]; bicategory
      _ = _ := by rw [← whisker_exchange, reassoc_of% act_coactDom Δ M]; bicategory
  simpa only [reassoc_of% coactDom_act Δ M] using congrArg (coactDom Δ M.actDom ≫ ·) h

/-- The coaction at the codomain is coassociative. -/
theorem coactCod_comul (M : MonadLMod b p) :
    coactCod Δ M.actCod ≫ coactCod Δ M.actCod ▷ p =
      coactCod Δ M.actCod ≫ M.X ◁ Δ.sec ≫ (α_ M.X p p).inv := by
  have hc : Δ.sec ≫ p ◁ Δ.sec = Δ.sec ≫ Δ.sec ▷ p ≫ (α_ p p p).hom :=
    comul_coassoc (sectionMonad Δ)
  have h : M.actCod ≫ coactCod Δ M.actCod ≫ coactCod Δ M.actCod ▷ p =
      M.actCod ≫ coactCod Δ M.actCod ≫ M.X ◁ Δ.sec ≫ (α_ M.X p p).inv := by
    calc _ = M.X ◁ Δ.sec ≫ (α_ M.X p p).inv ≫ (M.actCod ≫ coactCod Δ M.actCod) ▷ p := by
          rw [reassoc_of% act_coactCod Δ M, comp_whiskerRight]
      _ = M.X ◁ (Δ.sec ≫ Δ.sec ▷ p ≫ (α_ p p p).hom) ⊗≫ M.actCod ▷ p ▷ p := by
          rw [act_coactCod]; bicategory
      _ = M.X ◁ Δ.sec ⊗≫ ((M.X ≫ p) ◁ Δ.sec ≫ M.actCod ▷ (p ≫ p)) ⊗≫ 𝟙 _ := by
          rw [← hc]; bicategory
      _ = _ := by rw [whisker_exchange, reassoc_of% act_coactCod Δ M]; bicategory
  simpa only [reassoc_of% coactCod_act Δ M] using congrArg (coactCod Δ M.actCod ≫ ·) h

/-- The Frobenius law of a module at the domain. -/
theorem act_coactDom' (M : MonadRMod p b) : M.actDom ≫ coactDom Δ M.actDom =
    p ◁ coactDom Δ M.actDom ≫ (α_ p p M.X).inv ≫ monadMul p ▷ M.X := by
  have h : p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom := MonObj.mul_one p
  symm
  calc _ = 𝟙 _ ⊗≫ p ◁ (monadUnit p ≫ Δ.sec) ▷ M.X ⊗≫
          ((p ≫ p) ◁ M.actDom ≫ monadMul p ▷ M.X) := by rw [coactDom]; bicategory
    _ = 𝟙 _ ⊗≫ (p ◁ monadUnit p ≫ p ◁ Δ.sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p) ▷ M.X ⊗≫
          p ◁ M.actDom := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [← Δ.mul_sec_dom, reassoc_of% h, act_coactDom]; bicategory

/-- The Frobenius law of a module at the codomain. -/
theorem act_coactCod' (M : MonadLMod b p) : M.actCod ≫ coactCod Δ M.actCod =
    coactCod Δ M.actCod ▷ p ≫ (α_ M.X p p).hom ≫ M.X ◁ monadMul p := by
  have h : monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom := MonObj.one_mul p
  symm
  calc _ = 𝟙 _ ⊗≫ M.X ◁ (monadUnit p ≫ Δ.sec) ▷ p ⊗≫
          (M.actCod ▷ (p ≫ p) ≫ M.X ◁ monadMul p) := by rw [coactCod]; bicategory
    _ = 𝟙 _ ⊗≫ M.X ◁ (monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p) ⊗≫
          M.actCod ▷ p := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← Δ.mul_sec_cod, reassoc_of% h, act_coactCod]; bicategory

/-- An associative action of a monad that has a section is unital. -/
theorem one_actDom_of_section {X : a ⟶ b} {s : p ≫ X ⟶ X} {t : X ⟶ p ≫ X}
    (hm : monadMul p ▷ X ≫ s = (α_ p p X).hom ≫ p ◁ s ≫ s) (hs : t ≫ s = 𝟙 X) :
    (λ_ X).inv ≫ monadUnit p ▷ X ≫ s = 𝟙 X := by
  have h : monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom := MonObj.one_mul p
  have h' : s ≫ (λ_ X).inv ≫ monadUnit p ▷ X ≫ s = s := by
    calc _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ s ≫ monadUnit p ▷ X) ≫ s := by bicategory
      _ = 𝟙 _ ⊗≫ monadUnit p ▷ (p ≫ X) ⊗≫ ((α_ p p X).hom ≫ p ◁ s ≫ s) := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (monadUnit p ▷ p ≫ monadMul p) ▷ X ≫ s := by rw [← hm]; bicategory
      _ = _ := by rw [h]; bicategory
  simpa only [reassoc_of% hs, hs] using congrArg (t ≫ ·) h'

/-- An associative action of a monad that has a section is unital. -/
theorem actCod_one_of_section {X : b ⟶ a} {s : X ≫ p ⟶ X} {t : X ⟶ X ≫ p}
    (hm : X ◁ monadMul p ≫ s = (α_ X p p).inv ≫ s ▷ p ≫ s) (hs : t ≫ s = 𝟙 X) :
    (ρ_ X).inv ≫ X ◁ monadUnit p ≫ s = 𝟙 X := by
  have h : p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom := MonObj.mul_one p
  have h' : s ≫ (ρ_ X).inv ≫ X ◁ monadUnit p ≫ s = s := by
    calc _ = 𝟙 _ ⊗≫ (s ▷ 𝟙 _ ≫ X ◁ monadUnit p) ≫ s := by bicategory
      _ = 𝟙 _ ⊗≫ (X ≫ p) ◁ monadUnit p ⊗≫ ((α_ X p p).inv ≫ s ▷ p ≫ s) := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ X ◁ (p ◁ monadUnit p ≫ monadMul p) ≫ s := by rw [← hm]; bicategory
      _ = _ := by rw [h]; bicategory
  simpa only [reassoc_of% hs, hs] using congrArg (t ≫ ·) h'

end Modules

section Completion

open MonadBimod

/-- A separable monad as a condensation monad, by a chosen section of its multiplication. -/
noncomputable def toObj (P : SeparableMonad B) : KarObj B :=
  ⟨P.obj, P.p, sectionMonad P.sep⟩

variable {P Q R S : SeparableMonad B}

/-- A bimodule over separable monads as a condensation bimodule. -/
noncomputable def toBimod (M : MonadBimod P.p Q.p) : CondBimod (toObj P) (toObj Q) where
  X := M.X
  actL := M.actDom
  coactL := coactDom P.sep M.actDom
  actR := M.actCod
  coactR := coactCod Q.sep M.actCod
  coactL_actL := coactDom_act P.sep M.toMonadRMod
  coactR_actR := coactCod_act Q.sep M.toMonadLMod
  mul_actL := M.mul_actDom
  actR_mul := M.actCod_assoc
  coactL_comul := coactDom_comul P.sep M.toMonadRMod
  coactR_comul := coactCod_comul Q.sep M.toMonadLMod
  actL_coactL := act_coactDom' P.sep M.toMonadRMod
  actR_coactR := act_coactCod' Q.sep M.toMonadLMod
  actL_actR := M.middle_assoc.symm

/-- A map of bimodules as a map of condensation bimodules. -/
def toBimodMap {M N : MonadBimod P.p Q.p} (f : M ⟶ N) : toBimod M ⟶ toBimod N where
  hom := f.hom
  actL := f.commDom
  actR := f.commCod

/-- The two idempotents whose images are the relative composites agree. -/
theorem relIdem_toBimod (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    CondBimod.relIdem (toBimod M) (toBimod N) =
      Bicategory.relIdem Q.sep M.toMonadLMod N.toMonadRMod := by
  change coactCod Q.sep M.actCod ▷ N.X ≫ (α_ M.X Q.p N.X).hom ≫ M.X ◁ N.actDom = _
  rw [coactCod, Bicategory.relIdem]
  bicategory

variable [∀ a b : B, IsIdempotentComplete (a ⟶ b)] [HomSplitting B]

omit [∀ a b : B, IsIdempotentComplete (a ⟶ b)] in
/-- The composite of condensation bimodules splits the idempotent of the bimodules. -/
theorem compπ_compι_toBimod (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    CondBimod.compπ (toBimod M) (toBimod N) ≫ CondBimod.compι (toBimod M) (toBimod N) =
      Bicategory.relIdem Q.sep M.toMonadLMod N.toMonadRMod :=
  (CondBimod.compπ_compι _ _).trans (relIdem_toBimod M N)

omit [∀ a b : B, IsIdempotentComplete (a ⟶ b)] in
/-- The idempotent of the bimodules is absorbed by the projection. -/
theorem relIdem_compπ_toBimod (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    Bicategory.relIdem Q.sep M.toMonadLMod N.toMonadRMod ≫
      CondBimod.compπ (toBimod M) (toBimod N) = CondBimod.compπ (toBimod M) (toBimod N) :=
  (congrArg (· ≫ _) (relIdem_toBimod M N).symm).trans (CondBimod.relIdem_compπ _ _)

open IdempotentCompletion in
/-- The relative composites of bimodules and of condensation bimodules agree. -/
noncomputable def toBimodComp (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    toBimod (comp M N) ≅ CondBimod.comp (toBimod M) (toBimod N) :=
  CondBimod.isoOfHom
    { hom := (rel M N).ι ≫ CondBimod.compπ (toBimod M) (toBimod N)
      actL := dom_chase (rel M N).actDom_eq (rel M N).π_ι
        ((CondBimod.compπ_compι _ _).trans (relIdem_toBimod M N)) (rel M N).ι_relIdem
        ((congrArg (· ≫ _) (relIdem_toBimod M N).symm).trans (CondBimod.relIdem_compπ _ _))
      actR := cod_chase (rel M N).actCod_eq (rel M N).π_ι
        ((CondBimod.compπ_compι _ _).trans (relIdem_toBimod M N)) (rel M N).ι_relIdem
        ((congrArg (· ≫ _) (relIdem_toBimod M N).symm).trans (CondBimod.relIdem_compπ _ _)) }
    (CondBimod.compι (toBimod M) (toBimod N) ≫ (rel M N).π)
    (split_chase ((CondBimod.compπ_compι _ _).trans (relIdem_toBimod M N)) (rel M N).ι_relIdem
      (rel M N).ι_π)
    (split_chase (rel M N).π_ι
      ((congrArg (_ ≫ ·) (relIdem_toBimod M N).symm).trans (CondBimod.compι_relIdem _ _))
      (CondBimod.compι_compπ _ _))

/-- The regular bimodule of a separable monad is the regular condensation bimodule. -/
noncomputable def toBimodRegular (P : SeparableMonad B) :
    toBimod (regular P.p) ≅ CondBimod.regular (toObj P) :=
  CondBimod.isoOfHom
    { hom := 𝟙 P.p
      actL := (Category.comp_id _).trans
        ((congrArg (· ≫ monadMul P.p) (Bicategory.whiskerLeft_id _ _)).trans
          (Category.id_comp _)).symm
      actR := (Category.comp_id _).trans
        ((congrArg (· ≫ monadMul P.p) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm }
    (𝟙 P.p) (Category.comp_id _) (Category.comp_id _)

open IdempotentCompletion CondBimod in
/-- The completion by separable monads inside the completion by condensation monads. -/
noncomputable def toKar : SeparableMonad B ⥤ᵖ KarObj B where
  obj := toObj
  map := toBimod
  map₂ := toBimodMap
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId := toBimodRegular
  mapComp := toBimodComp
  map₂_whisker_left M N N' g := CondBimod.hom_ext <| whisker_chase (rel M N).ι_π
    (π_whiskerLeftHom M g) (compπ_whiskerLeft_hom (toBimod M) (toBimodMap g))
    ((compπ_compι _ _).trans (relIdem_toBimod M N')) (rel M N').relIdem_π
  map₂_whisker_right f N := CondBimod.hom_ext <| whisker_chase (rel _ N).ι_π
    (π_whiskerRightHom f N) (compπ_whiskerRight_hom (toBimodMap f) (toBimod N))
    ((compπ_compι _ _).trans (relIdem_toBimod _ N)) (rel _ N).relIdem_π
  map₂_associator M N O := CondBimod.hom_ext <| cancel_π₂ M N O <| (π_assocHom M N O).trans <|
    comp_assoc_chase (rel M N).π_ι (relIdem_compπ_toBimod M N) (rel (comp M N) O).π_ι
      (relIdem_compπ_toBimod (comp M N) O)
      (compπ_whiskerRight_hom (toBimodComp M N).hom (toBimod O))
      (compπ_compAssoc_hom (toBimod M) (toBimod N) (toBimod O))
      (compπ_whiskerLeft_hom (toBimod M) (toBimodComp N O).inv)
      (compπ_compι_toBimod N O) (rel N O).relIdem_π
      (compπ_compι_toBimod M (comp N O)) (rel M (comp N O)).relIdem_π
  map₂_left_unitor M := CondBimod.hom_ext <| (rel _ M).cancel_π <| (π_leftUnitorHom M).trans <|
    left_unitor_chase (rel _ M).π_ι (relIdem_compπ_toBimod _ M)
      (compπ_whiskerRight_hom (toBimodRegular _).hom (toBimod M))
      (compπ_compLeftUnitor_hom (toBimod M))
  map₂_right_unitor M := CondBimod.hom_ext <| (rel M _).cancel_π <| (π_rightUnitorHom M).trans <|
    right_unitor_chase (rel M _).π_ι (relIdem_compπ_toBimod M _)
      (compπ_whiskerLeft_hom (toBimod M) (toBimodRegular _).hom)
      (compπ_compRightUnitor_hom (toBimod M))

omit [∀ a b : B, IsIdempotentComplete (a ⟶ b)] [HomSplitting B] in
/-- Every condensation bimodule over separable monads is a bimodule. -/
theorem exists_toBimod_iso (N : CondBimod (toObj P) (toObj Q)) :
    ∃ M : MonadBimod P.p Q.p, Nonempty (toBimod M ≅ N) :=
  ⟨{ X := N.X
     actDom := N.actL
     one_actDom := one_actDom_of_section (a := P.obj) (b := Q.obj) N.mul_actL N.coactL_actL
     mul_actDom := N.mul_actL
     actCod := N.actR
     actCod_one := actCod_one_of_section (a := Q.obj) (b := P.obj) N.actR_mul N.coactR_actR
     actCod_assoc := N.actR_mul
     middle_assoc := N.actL_actR.symm },
    ⟨CondBimod.isoOfHom
      { hom := 𝟙 N.X
        actL := (Category.comp_id _).trans
          ((congrArg (· ≫ N.actL) (Bicategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm
        actR := (Category.comp_id _).trans
          ((congrArg (· ≫ N.actR) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm }
      (𝟙 N.X) (Category.comp_id _) (Category.comp_id _)⟩⟩

/-- Bimodules and condensation bimodules over separable monads are equivalent. -/
instance (P Q : SeparableMonad B) : ((toKar (B := B)).mapFunctor P Q).IsEquivalence where
  faithful := ⟨fun h => MonadBimod.hom_ext (congrArg CondBimod.Hom.hom h)⟩
  full := ⟨fun θ => ⟨⟨θ.hom, θ.actL, θ.actR⟩, rfl⟩⟩
  essSurj := ⟨exists_toBimod_iso⟩

end Completion

end Checks.KaroubiComplete
