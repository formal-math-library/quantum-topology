import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.DoubleDualAlgebra

universe w v₁ u₁ v₃ u₃

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

section ConjugationDescent

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {X A : C}
  [MonObj A]

/-- The action of the conjugation algebra `X ⊗ A ⊗ X∗` on `X ⊗ A` commutes with the right action
of `A`: `(b ▹ y) a = b ▹ (y a)`, by the associativity of `A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1 (the passage
on right module maps, with `ρ̃_V ⊗ id_(D⊠1)∗ = ρ∗∗_V`), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationAct_mul :
    conjugationAct X A ▷ A ≫ (α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) =
      (α_ _ _ _).hom ≫
        (X ⊗ (A ⊗ (Xᘁ : C))) ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫
        conjugationAct X A := by
  have h := whisker_exchange (ε_ X (Xᘁ : C)) (MonObj.mul : A ⊗ A ⟶ A)
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ A) ⊗≫
        X ◁ ((MonObj.mul : A ⊗ A ⟶ A) ▷ A ≫ (MonObj.mul : A ⊗ A ⟶ A)) := by
        simp only [conjugationAct]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ A) ⊗≫
        X ◁ ((α_ A A A).hom ≫ A ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫
          (MonObj.mul : A ⊗ A ⟶ A)) := by
        rw [MonObj.mul_assoc]
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (ε_ X (Xᘁ : C) ▷ (A ⊗ A) ≫ 𝟙_ C ◁ (MonObj.mul : A ⊗ A ⟶ A)) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (((Xᘁ : C) ⊗ X) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫
          ε_ X (Xᘁ : C) ▷ A) ⊗≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        rw [h]
    _ = _ := by simp only [conjugationAct]; monoidal

/-- The unit of the conjugation algebra acts on `X ⊗ A` as the identity (the zigzag identity of
`(X, X∗)` and the unit law of `A`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationOne_act :
    ExactPairing.conjugationOne X (Xᘁ : C) A ▷ (X ⊗ A) ≫ conjugationAct X A = (λ_ _).hom := by
  have h := whisker_exchange (MonObj.one : 𝟙_ C ⟶ A) (ε_ X (Xᘁ : C))
  calc _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ (X ⊗ A) ⊗≫
        X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ ((Xᘁ : C) ⊗ X) ≫ A ◁ ε_ X (Xᘁ : C)) ▷ A ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        simp only [ExactPairing.conjugationOne, conjugationAct]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ (X ⊗ A) ⊗≫
        X ◁ (𝟙_ C ◁ ε_ X (Xᘁ : C) ≫ (MonObj.one : 𝟙_ C ⟶ A) ▷ 𝟙_ C) ▷ A ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        rw [h]
    _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ A ⊗≫
        X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ A ≫ (MonObj.mul : A ⊗ A ⟶ A)) := by
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'', MonObj.one_mul]; monoidal

/-- The action of the conjugation algebra on `X ⊗ A` is associative: acting by `b b'` is acting
by `b'`, then by `b`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationMul_act :
    ExactPairing.conjugationMul X (Xᘁ : C) A ▷ (X ⊗ A) ≫ conjugationAct X A =
      (α_ _ _ _).hom ≫ (X ⊗ (A ⊗ (Xᘁ : C))) ◁ conjugationAct X A ≫ conjugationAct X A := by
  have h₁ := whisker_exchange (X ◁ (MonObj.mul : A ⊗ A ⟶ A)) (ε_ X (Xᘁ : C) ▷ A)
  have h₂ := whisker_exchange (ε_ X (Xᘁ : C)) (A ◁ ε_ X (Xᘁ : C))
  have h₃ := whisker_exchange (ε_ X (Xᘁ : C)) (MonObj.mul : A ⊗ A ⟶ A)
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ⊗≫
        ((X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ▷ (((Xᘁ : C) ⊗ X) ⊗ A) ≫
          (X ⊗ A) ◁ (ε_ X (Xᘁ : C) ▷ A)) ⊗≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        simp only [ExactPairing.conjugationMul, conjugationAct]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ⊗≫
        ((X ⊗ (A ⊗ A)) ◁ (ε_ X (Xᘁ : C) ▷ A) ≫
          (X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ▷ (𝟙_ C ⊗ A)) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        rw [h₁]
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ⊗≫
        (X ⊗ A ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
        X ◁ ((MonObj.mul : A ⊗ A ⟶ A) ▷ A ≫ (MonObj.mul : A ⊗ A ⟶ A)) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ⊗≫
        (X ⊗ A ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
        X ◁ ((α_ A A A).hom ≫ A ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫
          (MonObj.mul : A ⊗ A ⟶ A)) := by
        rw [MonObj.mul_assoc]
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (ε_ X (Xᘁ : C) ▷ (A ⊗ ((Xᘁ : C) ⊗ X)) ≫
          𝟙_ C ◁ (A ◁ ε_ X (Xᘁ : C))) ▷ A ⊗≫
        X ◁ A ◁ (MonObj.mul : A ⊗ A ⟶ A) ⊗≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (((Xᘁ : C) ⊗ X) ◁ (A ◁ ε_ X (Xᘁ : C)) ≫
          ε_ X (Xᘁ : C) ▷ (A ⊗ 𝟙_ C)) ▷ A ⊗≫
        X ◁ A ◁ (MonObj.mul : A ⊗ A ⟶ A) ⊗≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        rw [h₂]
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
        (X ⊗ A) ◁ (ε_ X (Xᘁ : C) ▷ (A ⊗ A) ≫ 𝟙_ C ◁ (MonObj.mul : A ⊗ A ⟶ A)) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
        (X ⊗ A) ◁ (((Xᘁ : C) ⊗ X) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ X (Xᘁ : C) ▷ A) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) := by
        rw [h₃]
    _ = _ := by simp only [conjugationAct]; monoidal

variable {M N N' : C}

variable (X A) in
/-- The free extension `m ⊗ y ↦ r(m) · y` of `r : M ⟶ N ⊗ (X ⊗ A ⊗ X∗)` to
`M ⊗ (X ⊗ A) ⟶ N ⊗ (X ⊗ A)`, through the action `conjugationAct` of the conjugation algebra on
`X ⊗ A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1 (`ρ̃_V` of
`(V∗∗ ⊠ 1) ⊗ (D ⊠ 1) ⊗ A`), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
def conjugationExtend (r : M ⟶ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C)))) : M ⊗ (X ⊗ A) ⟶ N ⊗ (X ⊗ A) :=
  r ▷ (X ⊗ A) ≫ (α_ _ _ _).hom ≫ N ◁ conjugationAct X A

/-- The free extension is a map of right `A`-modules (`A` acting on `M ⊗ (X ⊗ A)` and
`N ⊗ (X ⊗ A)` by multiplication on the last factor).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1 (the passage
on right module maps), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationExtend_mul (r : M ⟶ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C)))) :
    conjugationExtend X A r ▷ A ≫ (α_ N (X ⊗ A) A).hom ≫
        N ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) =
      (α_ M (X ⊗ A) A).hom ≫ M ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫
        conjugationExtend X A r := by
  have h := whisker_exchange r ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A))
  calc _ = (r ▷ (X ⊗ A)) ▷ A ⊗≫
        N ◁ (conjugationAct X A ▷ A ≫ (α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) := by
        simp only [conjugationExtend]; monoidal
    _ = (r ▷ (X ⊗ A)) ▷ A ⊗≫
        N ◁ ((α_ _ _ _).hom ≫
          (X ⊗ (A ⊗ (Xᘁ : C))) ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫
          conjugationAct X A) := by
        rw [conjugationAct_mul]
    _ = (α_ M (X ⊗ A) A).hom ≫ (r ▷ ((X ⊗ A) ⊗ A) ≫ (N ⊗ (X ⊗ (A ⊗ (Xᘁ : C)))) ◁
          ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A))) ⊗≫ N ◁ conjugationAct X A := by
        monoidal
    _ = (α_ M (X ⊗ A) A).hom ≫ (M ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫
          r ▷ (X ⊗ A)) ⊗≫ N ◁ conjugationAct X A := by
        rw [h]
    _ = _ := by simp only [conjugationExtend]; monoidal

/-- Free extensions compose: extending `r` and then `r'` is extending `r` followed by the
`B`-linear extension of `r'` to `N ⊗ B ⟶ N' ⊗ B`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationExtend_comp (r : M ⟶ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C))))
    (r' : N ⟶ N' ⊗ (X ⊗ (A ⊗ (Xᘁ : C)))) :
    conjugationExtend X A r ≫ conjugationExtend X A r' =
      conjugationExtend X A (r ≫ r' ▷ _ ≫ (α_ _ _ _).hom ≫
        N' ◁ ExactPairing.conjugationMul X (Xᘁ : C) A) := by
  have h := whisker_exchange r' (conjugationAct X A)
  calc _ = r ▷ (X ⊗ A) ≫ (α_ _ _ _).hom ≫ (N ◁ conjugationAct X A ≫ r' ▷ (X ⊗ A)) ≫
        (α_ _ _ _).hom ≫ N' ◁ conjugationAct X A := by
        simp only [conjugationExtend, Category.assoc]
    _ = r ▷ (X ⊗ A) ≫ (α_ _ _ _).hom ≫
        (r' ▷ ((X ⊗ (A ⊗ (Xᘁ : C))) ⊗ (X ⊗ A)) ≫
          (N' ⊗ (X ⊗ (A ⊗ (Xᘁ : C)))) ◁ conjugationAct X A) ≫
        (α_ _ _ _).hom ≫ N' ◁ conjugationAct X A := by
        rw [h]
    _ = (r ≫ r' ▷ _) ▷ (X ⊗ A) ⊗≫
        N' ◁ ((α_ _ _ _).hom ≫ (X ⊗ (A ⊗ (Xᘁ : C))) ◁ conjugationAct X A ≫
          conjugationAct X A) := by
        monoidal
    _ = (r ≫ r' ▷ _) ▷ (X ⊗ A) ⊗≫
        N' ◁ (ExactPairing.conjugationMul X (Xᘁ : C) A ▷ (X ⊗ A) ≫ conjugationAct X A) := by
        rw [conjugationMul_act]
    _ = _ := by simp only [conjugationExtend]; monoidal

variable (X A) in
/-- EGNO's passage from `g : M ⊗ A∗∗ ⟶ N ⊗ A∗∗` to `g̃ : M ⊗ (X ⊗ A) ⟶ N ⊗ (X ⊗ A)`, with
`A∗∗ = X ⊗ A ⊗ X∗` read through (7.65): `g̃ (m ⊗ y) = g(m ⊗ 1) · y`, the free extension
`conjugationExtend` of the restriction `m ↦ g(m ⊗ 1)` of `g` along the unit. For `g` a map of
right `B`-modules it is the unique map of right `A`-modules with `g̃ ⊗ id_X∗ = g`
(`conjugationDescend_whiskerRight`); this is how the corresponding step of the printed proof
is formalized. For a `g` that is not `B`-linear the value is still defined (and is not a junk
value: it is the extension of the restriction), but the clause fails (not proved here).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
def conjugationDescend (g : M ⊗ (X ⊗ (A ⊗ (Xᘁ : C))) ⟶ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C)))) :
    M ⊗ (X ⊗ A) ⟶ N ⊗ (X ⊗ A) :=
  conjugationExtend X A ((ρ_ M).inv ≫ M ◁ ExactPairing.conjugationOne X (Xᘁ : C) A ≫ g)

/-- `g̃` is a map of right `A`-modules: the descent `conjugationDescend X A g` intertwines the
right `A`-actions on `M ⊗ (X ⊗ A)` and `N ⊗ (X ⊗ A)` given by the multiplication of `A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationDescend_mul (g : M ⊗ (X ⊗ (A ⊗ (Xᘁ : C))) ⟶ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C)))) :
    conjugationDescend X A g ▷ A ≫ (α_ N (X ⊗ A) A).hom ≫
        N ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) =
      (α_ M (X ⊗ A) A).hom ≫ M ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫
        conjugationDescend X A g :=
  conjugationExtend_mul _

/-- A map `g : M ⊗ B ⟶ N ⊗ B` of right `B`-modules (`B = X ⊗ A ⊗ X∗` the conjugation algebra,
acting by multiplication on the last factor) is the `B`-linear extension of its restriction
`m ↦ g(m ⊗ 1)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem eq_of_conjugationMul (g : M ⊗ (X ⊗ (A ⊗ (Xᘁ : C))) ⟶ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C))))
    (hg : g ▷ _ ≫ (α_ _ _ _).hom ≫ N ◁ ExactPairing.conjugationMul X (Xᘁ : C) A =
      (α_ _ _ _).hom ≫ M ◁ ExactPairing.conjugationMul X (Xᘁ : C) A ≫ g) :
    g = ((ρ_ M).inv ≫ M ◁ ExactPairing.conjugationOne X (Xᘁ : C) A ≫ g) ▷ _ ≫
      (α_ _ _ _).hom ≫ N ◁ ExactPairing.conjugationMul X (Xᘁ : C) A := by
  symm
  calc _ = (ρ_ M).inv ▷ _ ≫ (M ◁ ExactPairing.conjugationOne X (Xᘁ : C) A) ▷ _ ≫
        (g ▷ _ ≫ (α_ _ _ _).hom ≫ N ◁ ExactPairing.conjugationMul X (Xᘁ : C) A) := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = (ρ_ M).inv ▷ _ ≫ (M ◁ ExactPairing.conjugationOne X (Xᘁ : C) A) ▷ _ ≫
        ((α_ _ _ _).hom ≫ M ◁ ExactPairing.conjugationMul X (Xᘁ : C) A ≫ g) := by
        rw [hg]
    _ = ((ρ_ M).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        M ◁ (ExactPairing.conjugationOne X (Xᘁ : C) A ▷ _ ≫
          ExactPairing.conjugationMul X (Xᘁ : C) A)) ≫ g := by
        rw [MonoidalCategory.whiskerLeft_comp, associator_naturality_middle_assoc]
        simp only [Category.assoc]
    _ = g := by
        rw [ExactPairing.conjugationOne_mul]; monoidal

/-- EGNO's defining clause `g̃ ⊗ id_X∗ = g` (the print: `ρ̃_V ⊗ id_(D⊠1)∗ = ρ∗∗_V`), up to the
associators, for `g` a map of right modules over the conjugation algebra `B = X ⊗ A ⊗ X∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationDescend_whiskerRight
    (g : M ⊗ (X ⊗ (A ⊗ (Xᘁ : C))) ⟶ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C))))
    (hg : g ▷ _ ≫ (α_ _ _ _).hom ≫ N ◁ ExactPairing.conjugationMul X (Xᘁ : C) A =
      (α_ _ _ _).hom ≫ M ◁ ExactPairing.conjugationMul X (Xᘁ : C) A ≫ g) :
    conjugationDescend X A g ▷ (Xᘁ : C) =
      (α_ M (X ⊗ A) (Xᘁ : C)).hom ≫ M ◁ (α_ X A (Xᘁ : C)).hom ≫ g ≫
        N ◁ (α_ X A (Xᘁ : C)).inv ≫ (α_ N (X ⊗ A) (Xᘁ : C)).inv := by
  conv_rhs => rw [eq_of_conjugationMul g hg]
  simp only [conjugationDescend, conjugationExtend, conjugationAct,
    ExactPairing.conjugationMul]
  monoidal

/-- A map of right `A`-modules `h : M ⊗ (X ⊗ A) ⟶ N ⊗ (X ⊗ A)` is determined by `h ⊗ id_X∗`: it
is the extension of its restriction along the unit of `A`, and that restriction
`M ⊗ X ⟶ N ⊗ (X ⊗ A)` is recovered from its tensor with `X∗` by the zigzag of `(X, X∗)`. With
`conjugationDescend_whiskerRight` this makes `g̃` the unique map with the property required in
EGNO's proof, with no invertibility of `X`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem eq_of_whiskerRight_of_mul (h h' : M ⊗ (X ⊗ A) ⟶ N ⊗ (X ⊗ A))
    (hh : h ▷ A ≫ (α_ N (X ⊗ A) A).hom ≫ N ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) =
      (α_ M (X ⊗ A) A).hom ≫ M ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫ h)
    (hh' : h' ▷ A ≫ (α_ N (X ⊗ A) A).hom ≫ N ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) =
      (α_ M (X ⊗ A) A).hom ≫ M ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫ h')
    (e : h ▷ (Xᘁ : C) = h' ▷ (Xᘁ : C)) : h = h' := by
  have key : ∀ k : M ⊗ (X ⊗ A) ⟶ N ⊗ (X ⊗ A),
      k ▷ A ≫ (α_ N (X ⊗ A) A).hom ≫ N ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) =
        (α_ M (X ⊗ A) A).hom ≫ M ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫ k →
      k = (α_ M X A).inv ≫ ((ρ_ (M ⊗ X)).inv ≫ (M ⊗ X) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫
        (α_ M X A).hom ≫ k) ▷ A ≫ (α_ N (X ⊗ A) A).hom ≫
        N ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) := by
    intro k hk
    symm
    calc _ = (α_ M X A).inv ≫ ((ρ_ (M ⊗ X)).inv ≫ (M ⊗ X) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫
          (α_ M X A).hom) ▷ A ≫ (k ▷ A ≫ (α_ N (X ⊗ A) A).hom ≫
          N ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A))) := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = (α_ M X A).inv ≫ ((ρ_ (M ⊗ X)).inv ≫ (M ⊗ X) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫
          (α_ M X A).hom) ▷ A ≫ ((α_ M (X ⊗ A) A).hom ≫
          M ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫ k) := by
          rw [hk]
      _ = (𝟙 _ ⊗≫ M ◁ X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ A ≫ (MonObj.mul : A ⊗ A ⟶ A)) ⊗≫
          𝟙 _) ≫ k := by
          monoidal
      _ = k := by
          rw [MonObj.one_mul]; monoidal
  have hr : (ρ_ (M ⊗ X)).inv ≫ (M ⊗ X) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ (α_ M X A).hom ≫ h =
      (ρ_ (M ⊗ X)).inv ≫ (M ⊗ X) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ (α_ M X A).hom ≫ h' := by
    apply (tensorRightHomEquiv M X (Xᘁ : C) _).injective
    simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, e]
  rw [key h hh, key h' hh', hr]

/-- `g ↦ g̃` preserves identities.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationDescend_id : conjugationDescend X A (𝟙 (M ⊗ (X ⊗ (A ⊗ (Xᘁ : C))))) =
    𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ M ◁ (ExactPairing.conjugationOne X (Xᘁ : C) A ▷ (X ⊗ A) ≫
        conjugationAct X A) := by
        simp only [conjugationDescend, conjugationExtend, Category.comp_id]; monoidal
    _ = 𝟙 _ := by rw [conjugationOne_act]; monoidal

/-- `g ↦ g̃` preserves composites, the second factor a map of right `B`-modules.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationDescend_comp (g : M ⊗ (X ⊗ (A ⊗ (Xᘁ : C))) ⟶ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C))))
    (g' : N ⊗ (X ⊗ (A ⊗ (Xᘁ : C))) ⟶ N' ⊗ (X ⊗ (A ⊗ (Xᘁ : C))))
    (hg' : g' ▷ _ ≫ (α_ _ _ _).hom ≫ N' ◁ ExactPairing.conjugationMul X (Xᘁ : C) A =
      (α_ _ _ _).hom ≫ N ◁ ExactPairing.conjugationMul X (Xᘁ : C) A ≫ g') :
    conjugationDescend X A (g ≫ g') = conjugationDescend X A g ≫ conjugationDescend X A g' := by
  rw [conjugationDescend, conjugationDescend, conjugationDescend, conjugationExtend_comp]
  congr 1
  conv_lhs => rw [eq_of_conjugationMul g' hg']
  simp only [Category.assoc]

/-- The inverse of an isomorphism of right `B`-modules is a map of right `B`-modules.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationMul_inv (e : M ⊗ (X ⊗ (A ⊗ (Xᘁ : C))) ≅ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C))))
    (he : e.hom ▷ _ ≫ (α_ _ _ _).hom ≫ N ◁ ExactPairing.conjugationMul X (Xᘁ : C) A =
      (α_ _ _ _).hom ≫ M ◁ ExactPairing.conjugationMul X (Xᘁ : C) A ≫ e.hom) :
    e.inv ▷ _ ≫ (α_ _ _ _).hom ≫ M ◁ ExactPairing.conjugationMul X (Xᘁ : C) A =
      (α_ _ _ _).hom ≫ N ◁ ExactPairing.conjugationMul X (Xᘁ : C) A ≫ e.inv := by
  rw [← cancel_epi (e.hom ▷ _), ← cancel_mono e.hom]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  exact he.symm

variable (X A) in
/-- EGNO's `ρ̃` from `ρ∗∗`, at the level of isomorphisms: an isomorphism `e : M ⊗ B ≅ N ⊗ B` of
right modules over the conjugation algebra `B = X ⊗ A ⊗ X∗` descends to the isomorphism
`ẽ : M ⊗ (X ⊗ A) ≅ N ⊗ (X ⊗ A)` of right `A`-modules with `ẽ ⊗ id_X∗ = e`. `he` is the clause
that `e` is `B`-linear.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
def conjugationDescendIso (e : M ⊗ (X ⊗ (A ⊗ (Xᘁ : C))) ≅ N ⊗ (X ⊗ (A ⊗ (Xᘁ : C))))
    (he : e.hom ▷ _ ≫ (α_ _ _ _).hom ≫ N ◁ ExactPairing.conjugationMul X (Xᘁ : C) A =
      (α_ _ _ _).hom ≫ M ◁ ExactPairing.conjugationMul X (Xᘁ : C) A ≫ e.hom) :
    M ⊗ (X ⊗ A) ≅ N ⊗ (X ⊗ A) where
  hom := conjugationDescend X A e.hom
  inv := conjugationDescend X A e.inv
  hom_inv_id := by
    rw [← conjugationDescend_comp _ _ (conjugationMul_inv e he), Iso.hom_inv_id,
      conjugationDescend_id]
  inv_hom_id := by
    rw [← conjugationDescend_comp _ _ he, Iso.inv_hom_id, conjugationDescend_id]

end ConjugationDescent

section DoubleDualTensor

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- The dual `e∗ : Y∗ ≅ X∗` of an isomorphism `e : X ≅ Y`: its map is the right adjoint mate
`(e.hom)∗`, its inverse `(e.inv)∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.10 (the dual `f∗` of a
morphism), pdf p. 57; used for `ρ∗∗_V` in the proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
@[simps]
noncomputable def rightAdjointMateIso {X Y : C} (e : X ≅ Y) : (Yᘁ : C) ≅ (Xᘁ : C) where
  hom := (e.hom)ᘁ
  inv := (e.inv)ᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]

/-- `(M ⊗ A)∗∗ ≅ M∗∗ ⊗ A∗∗`: the dual of `(M ⊗ A)∗ ≅ A∗ ⊗ M∗`, then `(A∗ ⊗ M∗)∗ ≅ M∗∗ ⊗ A∗∗`
(Mathlib's `rightDualTensorIso` twice). EGNO write `ρ∗∗_V` with source `(V∗∗ ⊠ 1) ⊗ A∗∗`: this
is the identification of `((V ⊠ 1) ⊗ A)∗∗` with `(V ⊠ 1)∗∗ ⊗ A∗∗` used there.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59; proof
of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def doubleDualTensorIso (M A : C) :
    (((M ⊗ A)ᘁ : C)ᘁ : C) ≅ ((Mᘁ : C)ᘁ : C) ⊗ ((Aᘁ : C)ᘁ : C) :=
  rightAdjointMateIso (rightDualTensorIso M A).symm ≪≫ rightDualTensorIso (Aᘁ : C) (Mᘁ : C)

/-- `(X ⊗ Y)∗ ≅ Y∗ ⊗ X∗` is natural in `X`: `(p ⊗ id_Y)∗` is `id_Y∗ ⊗ p∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59; used
for `ρ∗∗_V` in the proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem whiskerLeft_rightAdjointMate_rightDualTensorIso_inv {X X' : C} (p : X ⟶ X') (Y : C) :
    (Yᘁ : C) ◁ pᘁ ≫ (rightDualTensorIso X Y).inv =
      (rightDualTensorIso X' Y).inv ≫ (p ▷ Y)ᘁ := by
  apply eq_of_whiskerRight_evaluation
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightDualTensorIso_inv_evaluation, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualTensorIso_inv_evaluation]
  calc _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((pᘁ ▷ X ≫ ε_ X (Xᘁ : C)) ▷ Y) ⊗≫ ε_ Y (Yᘁ : C) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (((X'ᘁ : C) ◁ p ≫ ε_ X' (X'ᘁ : C)) ▷ Y) ⊗≫ ε_ Y (Yᘁ : C) := by
        rw [rightAdjointMate_comp_evaluation]
    _ = _ := by monoidal

/-- `(X ⊗ Y)∗ ≅ Y∗ ⊗ X∗` is natural in `Y`: `(id_X ⊗ q)∗` is `q∗ ⊗ id_X∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59; used
for `ρ∗∗_V` in the proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem rightAdjointMate_whiskerRight_rightDualTensorIso_inv (X : C) {Y Y' : C} (q : Y ⟶ Y') :
    qᘁ ▷ (Xᘁ : C) ≫ (rightDualTensorIso X Y).inv =
      (rightDualTensorIso X Y').inv ≫ (X ◁ q)ᘁ := by
  apply eq_of_whiskerRight_evaluation
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightDualTensorIso_inv_evaluation, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualTensorIso_inv_evaluation]
  have h₁ := whisker_exchange (rightAdjointMate q) (ε_ X (Xᘁ : C))
  have h₂ := whisker_exchange (ε_ X (Xᘁ : C)) q
  calc _ = 𝟙 _ ⊗≫ (qᘁ ▷ ((Xᘁ : C) ⊗ X) ≫ (Yᘁ : C) ◁ ε_ X (Xᘁ : C)) ▷ Y ⊗≫
        ε_ Y (Yᘁ : C) := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((Y'ᘁ : C) ◁ ε_ X (Xᘁ : C) ≫ qᘁ ▷ 𝟙_ C) ▷ Y ⊗≫ ε_ Y (Yᘁ : C) := by
        rw [← h₁]
    _ = 𝟙 _ ⊗≫ (Y'ᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ Y) ⊗≫ (qᘁ ▷ Y ≫ ε_ Y (Yᘁ : C)) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Y'ᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ Y) ⊗≫ ((Y'ᘁ : C) ◁ q ≫ ε_ Y' (Y'ᘁ : C)) := by
        rw [rightAdjointMate_comp_evaluation]
    _ = 𝟙 _ ⊗≫ (Y'ᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ Y ≫ 𝟙_ C ◁ q) ⊗≫ ε_ Y' (Y'ᘁ : C) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Y'ᘁ : C) ◁ (((Xᘁ : C) ⊗ X) ◁ q ≫ ε_ X (Xᘁ : C) ▷ Y') ⊗≫
        ε_ Y' (Y'ᘁ : C) := by
        rw [h₂]
    _ = _ := by monoidal

/-- The naturality of `(X ⊗ Y)∗ ≅ Y∗ ⊗ X∗` in `X`, written with its map.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59.

Catalogue: qt-def-spherical-structure-2. -/
theorem rightAdjointMate_whiskerRight_rightDualTensorIso_hom {X X' : C} (p : X ⟶ X') (Y : C) :
    (p ▷ Y)ᘁ ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X' Y).hom ≫ (Yᘁ : C) ◁ pᘁ := by
  rw [← Iso.inv_comp_eq, ← reassoc_of% (whiskerLeft_rightAdjointMate_rightDualTensorIso_inv p Y),
    Iso.inv_hom_id, Category.comp_id]

/-- The naturality of `(X ⊗ Y)∗ ≅ Y∗ ⊗ X∗` in `Y`, written with its map.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59.

Catalogue: qt-def-spherical-structure-2. -/
theorem rightAdjointMate_whiskerLeft_rightDualTensorIso_hom (X : C) {Y Y' : C} (q : Y ⟶ Y') :
    (X ◁ q)ᘁ ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X Y').hom ≫ qᘁ ▷ (Xᘁ : C) := by
  rw [← Iso.inv_comp_eq,
    ← reassoc_of% (rightAdjointMate_whiskerRight_rightDualTensorIso_inv X q),
    Iso.inv_hom_id, Category.comp_id]

/-- `(X ⊗ Y)∗ ≅ Y∗ ⊗ X∗` is compatible with the associators: the two ways from
`Z∗ ⊗ (Y∗ ⊗ X∗)` to `((X ⊗ Y) ⊗ Z)∗` agree.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59.

Catalogue: qt-def-spherical-structure-2. -/
theorem rightDualTensorIso_inv_assoc (X Y Z : C) :
    (α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).inv ≫ (rightDualTensorIso Y Z).inv ▷ (Xᘁ : C) ≫
        (rightDualTensorIso X (Y ⊗ Z)).inv ≫ ((α_ X Y Z).hom)ᘁ =
      (Zᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso (X ⊗ Y) Z).inv := by
  apply eq_of_whiskerRight_evaluation
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_evaluation, rightDualTensorIso_inv_evaluation]
  have h₁ := whisker_exchange (rightDualTensorIso Y Z).inv (ε_ X (Xᘁ : C))
  calc _ = 𝟙 _ ⊗≫ ((Zᘁ : C) ⊗ (Yᘁ : C) ⊗ (Xᘁ : C)) ◁ (α_ X Y Z).hom ⊗≫
        ((rightDualTensorIso Y Z).inv ▷ ((Xᘁ : C) ⊗ X) ≫
          ((Y ⊗ Z)ᘁ : C) ◁ ε_ X (Xᘁ : C)) ▷ (Y ⊗ Z) ⊗≫ ε_ (Y ⊗ Z) ((Y ⊗ Z)ᘁ : C) := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((Zᘁ : C) ⊗ (Yᘁ : C) ⊗ (Xᘁ : C)) ◁ (α_ X Y Z).hom ⊗≫
        (((Zᘁ : C) ⊗ (Yᘁ : C)) ◁ ε_ X (Xᘁ : C) ≫
          (rightDualTensorIso Y Z).inv ▷ 𝟙_ C) ▷ (Y ⊗ Z) ⊗≫
        ε_ (Y ⊗ Z) ((Y ⊗ Z)ᘁ : C) := by
        rw [← h₁]
    _ = 𝟙 _ ⊗≫ ((Zᘁ : C) ⊗ (Yᘁ : C) ⊗ (Xᘁ : C)) ◁ (α_ X Y Z).hom ⊗≫
        ((Zᘁ : C) ⊗ (Yᘁ : C)) ◁ (ε_ X (Xᘁ : C) ▷ (Y ⊗ Z)) ⊗≫
        ((rightDualTensorIso Y Z).inv ▷ (Y ⊗ Z) ≫ ε_ (Y ⊗ Z) ((Y ⊗ Z)ᘁ : C)) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Zᘁ : C) ◁ (((rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫
          ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C)) ▷ Z) ⊗≫ ε_ Z (Zᘁ : C) := by
        rw [rightDualTensorIso_inv_evaluation, rightDualTensorIso_inv_evaluation]
        monoidal
    _ = _ := by monoidal

/-- The compatibility of `(X ⊗ Y)∗ ≅ Y∗ ⊗ X∗` with the associators, written with its maps.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59.

Catalogue: qt-def-spherical-structure-2. -/
theorem rightDualTensorIso_hom_assoc (X Y Z : C) :
    ((α_ X Y Z).hom)ᘁ ≫ (rightDualTensorIso (X ⊗ Y) Z).hom ≫
        (Zᘁ : C) ◁ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X (Y ⊗ Z)).hom ≫ (rightDualTensorIso Y Z).hom ▷ (Xᘁ : C) ≫
        (α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).hom := by
  have E := rightDualTensorIso_inv_assoc X Y Z
  rw [← cancel_epi ((α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).inv ≫
    (rightDualTensorIso Y Z).inv ▷ (Xᘁ : C) ≫ (rightDualTensorIso X (Y ⊗ Z)).inv)]
  simp only [Category.assoc]
  rw [reassoc_of% E]
  simp

/-- The map of `(M ⊗ A)∗∗ ≅ M∗∗ ⊗ A∗∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualTensorIso_hom (M A : C) :
    (doubleDualTensorIso M A).hom =
      ((rightDualTensorIso M A).inv)ᘁ ≫ (rightDualTensorIso (Aᘁ : C) (Mᘁ : C)).hom :=
  rfl

/-- `(M ⊗ A)∗∗ ≅ M∗∗ ⊗ A∗∗` is natural in `M`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59; proof
of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualTensorIso_natural_left {X X' : C} (p : X ⟶ X') (Y : C) :
    ((p ▷ Y)ᘁ)ᘁ ≫ (doubleDualTensorIso X' Y).hom =
      (doubleDualTensorIso X Y).hom ≫ (pᘁ)ᘁ ▷ ((Yᘁ : C)ᘁ : C) := by
  rw [doubleDualTensorIso_hom, doubleDualTensorIso_hom, ← comp_rightAdjointMate_assoc,
    ← whiskerLeft_rightAdjointMate_rightDualTensorIso_inv, comp_rightAdjointMate,
    Category.assoc, rightAdjointMate_whiskerLeft_rightDualTensorIso_hom]
  simp only [Category.assoc]

/-- `(M ⊗ A)∗∗ ≅ M∗∗ ⊗ A∗∗` is natural in `A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59; proof
of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualTensorIso_natural_right (X : C) {Y Y' : C} (q : Y ⟶ Y') :
    ((X ◁ q)ᘁ)ᘁ ≫ (doubleDualTensorIso X Y').hom =
      (doubleDualTensorIso X Y).hom ≫ ((Xᘁ : C)ᘁ : C) ◁ (qᘁ)ᘁ := by
  rw [doubleDualTensorIso_hom, doubleDualTensorIso_hom, ← comp_rightAdjointMate_assoc,
    ← rightAdjointMate_whiskerRight_rightDualTensorIso_inv, comp_rightAdjointMate,
    Category.assoc, rightAdjointMate_whiskerRight_rightDualTensorIso_hom]
  simp only [Category.assoc]

/-- `(M ⊗ A)∗∗ ≅ M∗∗ ⊗ A∗∗` is compatible with the associators: the double dual functor, with
this isomorphism, is monoidal on objects of the form `X ⊗ Y ⊗ Z`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b), pdf p. 59; proof
of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualTensorIso_assoc (X Y Z : C) :
    (((α_ X Y Z).hom)ᘁ)ᘁ ≫ (doubleDualTensorIso X (Y ⊗ Z)).hom ≫
        ((Xᘁ : C)ᘁ : C) ◁ (doubleDualTensorIso Y Z).hom =
      (doubleDualTensorIso (X ⊗ Y) Z).hom ≫ (doubleDualTensorIso X Y).hom ▷ ((Zᘁ : C)ᘁ : C) ≫
        (α_ _ _ _).hom := by
  have E := (Iso.inv_comp_eq _).mp (rightDualTensorIso_inv_assoc X Y Z)
  have k₁ : (((α_ X Y Z).hom)ᘁ)ᘁ ≫ ((rightDualTensorIso X (Y ⊗ Z)).inv)ᘁ ≫
      ((rightDualTensorIso Y Z).inv ▷ (Xᘁ : C))ᘁ =
      ((α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).hom ≫ (Zᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫
        (rightDualTensorIso (X ⊗ Y) Z).inv)ᘁ := by
    rw [← E]
    simp only [comp_rightAdjointMate, Category.assoc]
  have k₂ := rightAdjointMate_whiskerRight_rightDualTensorIso_hom
    (rightDualTensorIso Y Z).inv (Xᘁ : C)
  have k₃ := rightDualTensorIso_hom_assoc (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)
  have k₄ := rightAdjointMate_whiskerLeft_rightDualTensorIso_hom (Zᘁ : C)
    (rightDualTensorIso X Y).inv
  simp only [doubleDualTensorIso_hom, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [← reassoc_of% k₂, reassoc_of% k₁]
  simp only [comp_rightAdjointMate, Category.assoc]
  rw [k₃, reassoc_of% k₄]

/-- The multiplication `doubleDualMul` of `A∗∗` is the double dual of the multiplication of `A`,
read through `(A ⊗ A)∗∗ ≅ A∗∗ ⊗ A∗∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualMul_eq (A : C) [MonObj A] :
    doubleDualMul A = (doubleDualTensorIso A A).inv ≫ ((MonObj.mul : A ⊗ A ⟶ A)ᘁ)ᘁ := by
  rw [doubleDualMul, dualComul, comp_rightAdjointMate]
  simp [doubleDualTensorIso]

/-- The double dual of a map `f : M ⊗ A ⟶ N ⊗ A` of free right `A`-modules, read through
`(M ⊗ A)∗∗ ≅ M∗∗ ⊗ A∗∗`, is a map of free right `A∗∗`-modules (`A∗∗` with `doubleDualMul`).
This linearity of `ρ∗∗_V` is not printed; the descent needs it.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDual_linear {M N A : C} [MonObj A] (f : M ⊗ A ⟶ N ⊗ A)
    (hf : (α_ M A A).hom ≫ M ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ f =
      f ▷ A ≫ (α_ N A A).hom ≫ N ◁ (MonObj.mul : A ⊗ A ⟶ A)) :
    ((doubleDualTensorIso M A).inv ≫ (fᘁ)ᘁ ≫ (doubleDualTensorIso N A).hom) ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ doubleDualMul A =
      (α_ _ _ _).hom ≫ _ ◁ doubleDualMul A ≫
        (doubleDualTensorIso M A).inv ≫ (fᘁ)ᘁ ≫ (doubleDualTensorIso N A).hom := by
  have hD := congrArg (fun g => rightAdjointMate (rightAdjointMate g)) hf
  simp only [comp_rightAdjointMate, Category.assoc] at hD
  have nL := doubleDualTensorIso_natural_left f A
  have nRM := doubleDualTensorIso_natural_right M (MonObj.mul : A ⊗ A ⟶ A)
  have nRN := doubleDualTensorIso_natural_right N (MonObj.mul : A ⊗ A ⟶ A)
  have asM := doubleDualTensorIso_assoc M A A
  have asN := doubleDualTensorIso_assoc N A A
  rw [← cancel_epi ((doubleDualTensorIso (M ⊗ A) A).hom ≫
    (doubleDualTensorIso M A).hom ▷ _)]
  rw [doubleDualMul_eq]
  calc _ = (doubleDualTensorIso (M ⊗ A) A).hom ≫ (fᘁ)ᘁ ▷ _ ≫
        (doubleDualTensorIso N A).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (doubleDualTensorIso A A).inv ≫ _ ◁ ((MonObj.mul : A ⊗ A ⟶ A)ᘁ)ᘁ := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          hom_inv_whiskerRight_assoc]
    _ = ((f ▷ A)ᘁ)ᘁ ≫ (((α_ N A A).hom)ᘁ)ᘁ ≫ ((N ◁ (MonObj.mul : A ⊗ A ⟶ A))ᘁ)ᘁ ≫
        (doubleDualTensorIso N A).hom := by
        rw [← reassoc_of% nL, ← reassoc_of% asN, nRN]
        simp
    _ = (((α_ M A A).hom)ᘁ)ᘁ ≫ ((M ◁ (MonObj.mul : A ⊗ A ⟶ A))ᘁ)ᘁ ≫ (fᘁ)ᘁ ≫
        (doubleDualTensorIso N A).hom := by
        rw [reassoc_of% hD]
    _ = _ := by
        rw [← cancel_mono (doubleDualTensorIso N A).inv]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [← reassoc_of% asM]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
        rw [← reassoc_of% nRM, Iso.hom_inv_id_assoc]

end DoubleDualTensor

section Transport

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Linearity of a map of free modules is carried along an isomorphism `Φ : A' ≅ B` of algebras
(given by `mB ≫ Φ⁻¹ = (Φ⁻¹ ⊗ Φ⁻¹) ≫ mA`): conjugating a right `A'`-linear map `F` by `Φ` gives
a right `B`-linear map. This is used with the algebra isomorphism (7.65) of EGNO.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem whiskerLeft_conj_linear {M N A' B : C} (Φ : A' ≅ B) (mA : A' ⊗ A' ⟶ A')
    (mB : B ⊗ B ⟶ B) (hΦ : mB ≫ Φ.inv = (Φ.inv ⊗ₘ Φ.inv) ≫ mA) (F : M ⊗ A' ⟶ N ⊗ A')
    (hF : F ▷ A' ≫ (α_ _ _ _).hom ≫ N ◁ mA = (α_ _ _ _).hom ≫ M ◁ mA ≫ F) :
    (M ◁ Φ.inv ≫ F ≫ N ◁ Φ.hom) ▷ B ≫ (α_ _ _ _).hom ≫ N ◁ mB =
      (α_ _ _ _).hom ≫ M ◁ mB ≫ M ◁ Φ.inv ≫ F ≫ N ◁ Φ.hom := by
  have hB : mB = (Φ.inv ⊗ₘ Φ.inv) ≫ mA ≫ Φ.hom := by
    rw [← reassoc_of% hΦ, Iso.inv_hom_id, Category.comp_id]
  have aux : (N ◁ Φ.hom) ▷ B ≫ (α_ N B B).hom ≫ N ◁ (Φ.inv ▷ B) = (α_ N A' B).hom := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  rw [hB]
  calc _ = (M ◁ Φ.inv) ▷ B ≫ F ▷ B ≫
        ((N ◁ Φ.hom) ▷ B ≫ (α_ N B B).hom ≫ N ◁ (Φ.inv ▷ B)) ≫ N ◁ (A' ◁ Φ.inv) ≫
        N ◁ mA ≫ N ◁ Φ.hom := by
        simp only [comp_whiskerRight, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
    _ = (M ◁ Φ.inv) ▷ B ≫ (F ▷ B ≫ (N ⊗ A') ◁ Φ.inv) ≫ (α_ N A' A').hom ≫ N ◁ mA ≫
        N ◁ Φ.hom := by
        rw [aux, ← associator_naturality_right_assoc]
        simp only [Category.assoc]
    _ = (M ◁ Φ.inv) ▷ B ≫ ((M ⊗ A') ◁ Φ.inv ≫ F ▷ A') ≫ (α_ N A' A').hom ≫ N ◁ mA ≫
        N ◁ Φ.hom := by
        rw [whisker_exchange]
    _ = (M ◁ Φ.inv) ▷ B ≫ (M ⊗ A') ◁ Φ.inv ≫ (α_ M A' A').hom ≫ M ◁ mA ≫ F ≫
        N ◁ Φ.hom := by
        rw [Category.assoc, reassoc_of% hF]
    _ = _ := by
        simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          whiskerLeft_hom_inv_assoc]
        monoidal

end Transport

end MonoidalCategory

namespace EnvelopingCategory.DualDistinguishedObject

open MonoidalCategory.MonoidalLeftAction

open scoped RightMod

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] {E : EnvelopingCategory k T P}
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T] [RightRigidCategory P]
  {hE : E.IsNaturalAction}
  (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)

attribute [local instance] internalHomModFunctorLeftLinear

/-- EGNO's `ρ_V : (V ⊠ 1) ⊗ A ≅ (1 ⊠ V) ⊗ A` of (7.55) as an isomorphism of `P` (forgetting the
right `A`-module structures of `EnvelopingCategory.hopfFreeSwapIso`), with `A` written as the
canonical algebra `((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), formula
(7.55), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def hopfFreeSwapBaseIso (V : T) :
    (E.tensor.obj V).obj (𝟙_ T) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≅
      (E.tensor.obj (𝟙_ T)).obj V ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) where
  hom := (hopfFreeSwapIso φ V).hom.hom
  inv := (hopfFreeSwapIso φ V).inv.hom
  hom_inv_id := congrArg Mod.Hom.hom (hopfFreeSwapIso φ V).hom_inv_id
  inv_hom_id := congrArg Mod.Hom.hom (hopfFreeSwapIso φ V).inv_hom_id

/-- `ρ_1` is the identity in `P` too.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), formula
(7.55), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapBaseIso_unit : hopfFreeSwapBaseIso (E := E) φ (𝟙_ T) = Iso.refl _ := by
  ext
  change (hopfFreeSwapIso φ (𝟙_ T)).hom.hom = 𝟙 _
  rw [hopfFreeSwapIso_unit]
  rfl

/-- `ρ_V` in `P` is a map of free right `A`-modules, `A` acting by its multiplication on the last
factor (EGNO: `ρ_V` is an isomorphism of right `A`-modules).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), formula
(7.55), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapBaseIso_mul (V : T) :
    (α_ _ _ _).hom ≫ _ ◁ (MonObj.mul :
        ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⟶ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))) ≫
        (hopfFreeSwapBaseIso (E := E) φ V).hom =
      (hopfFreeSwapBaseIso φ V).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (MonObj.mul :
        ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⟶ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))) := by
  have h : ((α_ _ _ _).hom ≫ _ ◁ (MonObj.mul :
        ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⟶ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))) ≫
        (hopfFreeSwapBaseIso (E := E) φ V).hom =
      (hopfFreeSwapBaseIso φ V).hom ▷ _ ≫ ((α_ _ _ _).hom ≫ _ ◁ (MonObj.mul :
        ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⟶ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))) :=
    (hopfFreeSwapIso φ V).hom.isModHom.smul_hom
  simpa only [Category.assoc] using h

/-- EGNO's `ρ∗∗_V`, the double dual of the isomorphism `ρ_V : (V ⊠ 1) ⊗ A ≅ (1 ⊠ V) ⊗ A` of
(7.55) (`EnvelopingCategory.hopfFreeSwapIso`, its underlying map in `P`), read as an
isomorphism `(V ⊠ 1)∗∗ ⊗ A∗∗ ≅ (1 ⊠ V)∗∗ ⊗ A∗∗` through `doubleDualTensorIso` and then, as in
EGNO's proof, with `A∗∗` replaced by
`(D ⊠ 1) ⊗ A ⊗ (D ⊠ 1)∗` through (7.65) (`doubleDualIso`). EGNO's `V∗∗ ⊠ 1`, `1 ⊠ ∗∗V` stand
here as `(V ⊠ 1)∗∗`, `(1 ⊠ V)∗∗`. It depends on the supplied `φ` (through `ρ_V`) and on `D`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def hopfFreeSwapDoubleDualIso (D : E.DualDistinguishedObject hE) (V : T) :
    ((((E.tensor.obj V).obj (𝟙_ T))ᘁ : P)ᘁ : P) ⊗ ((E.tensor.obj D.obj).obj (𝟙_ T) ⊗
        (((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗ (((E.tensor.obj D.obj).obj (𝟙_ T))ᘁ : P))) ≅
      ((((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P)ᘁ : P) ⊗ ((E.tensor.obj D.obj).obj (𝟙_ T) ⊗
        (((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗ (((E.tensor.obj D.obj).obj (𝟙_ T))ᘁ : P))) :=
  whiskerLeftIso _ D.doubleDualIso.symm ≪≫ (MonoidalCategory.doubleDualTensorIso _ _).symm ≪≫
    MonoidalCategory.rightAdjointMateIso
      (MonoidalCategory.rightAdjointMateIso (hopfFreeSwapBaseIso φ V)) ≪≫
    MonoidalCategory.doubleDualTensorIso _ _ ≪≫ whiskerLeftIso _ D.doubleDualIso

/-- `ρ∗∗_V`, read through (7.65), is a map of right modules over the conjugation algebra
`(D ⊠ 1) ⊗ A ⊗ (D ⊠ 1)∗`: the double dual of the module map `ρ_V` is a module map for `A∗∗`
(`MonoidalCategory.doubleDual_linear`), carried along the algebra isomorphism (7.65)
(`doubleDualIso_inv_mul`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapDoubleDualIso_linear (D : E.DualDistinguishedObject hE) (V : T) :
    (hopfFreeSwapDoubleDualIso φ D V).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ExactPairing.conjugationMul _ _ _ =
      (α_ _ _ _).hom ≫ _ ◁ ExactPairing.conjugationMul _ _ _ ≫
        (hopfFreeSwapDoubleDualIso φ D V).hom := by
  have := MonoidalCategory.whiskerLeft_conj_linear D.doubleDualIso _ _ (doubleDualIso_inv_mul D)
    _ (MonoidalCategory.doubleDual_linear _ (hopfFreeSwapBaseIso_mul φ V))
  simp only [Category.assoc] at this
  simpa only [hopfFreeSwapDoubleDualIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    MonoidalCategory.rightAdjointMateIso_hom, Category.assoc] using this

/-- EGNO's `ρ̃_V : (V∗∗ ⊠ 1) ⊗ (D ⊠ 1) ⊗ A ⟶ (1 ⊠ ∗∗V) ⊗ (D ⊠ 1) ⊗ A` (here with `(V ⊠ 1)∗∗`,
`(1 ⊠ V)∗∗`), defined as the descent
`MonoidalCategory.conjugationDescend` of `ρ∗∗_V` along the conjugation algebra
`(D ⊠ 1) ⊗ A ⊗ (D ⊠ 1)∗`. It is a map of right `A`-modules (`hopfFreeSwapTilde_mul`), satisfies
the defining clause (`hopfFreeSwapTilde_whiskerRight`), is invertible (`hopfFreeSwapTildeIso`)
and `ρ̃_1 = id` (`hopfFreeSwapTilde_unit`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def hopfFreeSwapTilde (D : E.DualDistinguishedObject hE) (V : T) :
    ((((E.tensor.obj V).obj (𝟙_ T))ᘁ : P)ᘁ : P) ⊗
        ((E.tensor.obj D.obj).obj (𝟙_ T) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))) ⟶
      ((((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P)ᘁ : P) ⊗
        ((E.tensor.obj D.obj).obj (𝟙_ T) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))) :=
  MonoidalCategory.conjugationDescend _ _ (hopfFreeSwapDoubleDualIso φ D V).hom

/-- `ρ̃_V` is a map of right `A`-modules, as asserted in EGNO's proof: it commutes with the right
action of `A` given by its multiplication.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapTilde_mul (D : E.DualDistinguishedObject hE) (V : T) :
    hopfFreeSwapTilde φ D V ▷ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫ (α_ _ _ _).hom ≫
        _ ◁ ((α_ _ _ _).hom ≫ _ ◁ (MonObj.mul :
          ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⟶ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))) =
      (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫ _ ◁ (MonObj.mul :
          ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⟶ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))) ≫
        hopfFreeSwapTilde φ D V :=
  MonoidalCategory.conjugationDescend_mul _

/-- `ρ∗∗_1` is the identity, since `ρ_1` is (`hopfFreeSwapIso_unit`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1 (the unit
clause of the properties of `ρ∗∗_V`), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapDoubleDualIso_unit (D : E.DualDistinguishedObject hE) :
    (hopfFreeSwapDoubleDualIso φ D (𝟙_ T)).hom = 𝟙 _ := by
  have h₁ : ∀ Z : P, MonoidalCategory.rightAdjointMateIso (Iso.refl Z) = Iso.refl _ := fun Z =>
    Iso.ext (by simp)
  rw [hopfFreeSwapDoubleDualIso, hopfFreeSwapBaseIso_unit, h₁, h₁, Iso.refl_trans,
    Iso.symm_self_id_assoc]
  simp

/-- `ρ̃_1` is the identity (the unit clause of EGNO's ⸢tensor isomorphism⸣ `ρ̃`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapTilde_unit (D : E.DualDistinguishedObject hE) :
    hopfFreeSwapTilde φ D (𝟙_ T) = 𝟙 _ := by
  rw [hopfFreeSwapTilde, hopfFreeSwapDoubleDualIso_unit, MonoidalCategory.conjugationDescend_id]

/-- EGNO's defining clause `ρ̃_V ⊗ id_(D⊠1)∗ = ρ∗∗_V`, up to the associators.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapTilde_whiskerRight (D : E.DualDistinguishedObject hE) (V : T) :
    hopfFreeSwapTilde φ D V ▷ (((E.tensor.obj D.obj).obj (𝟙_ T))ᘁ : P) =
      (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom ≫ (hopfFreeSwapDoubleDualIso φ D V).hom ≫
        _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv :=
  MonoidalCategory.conjugationDescend_whiskerRight _ (hopfFreeSwapDoubleDualIso_linear φ D V)

/-- EGNO's `ρ̃_V` as an isomorphism of right `A`-modules, as used in EGNO's proof: the descent
`conjugationDescendIso` of `ρ∗∗_V`; its map is
`hopfFreeSwapTilde` (`hopfFreeSwapTildeIso_hom`). Its tensoriality is not proved here.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def hopfFreeSwapTildeIso (D : E.DualDistinguishedObject hE) (V : T) :
    ((((E.tensor.obj V).obj (𝟙_ T))ᘁ : P)ᘁ : P) ⊗
        ((E.tensor.obj D.obj).obj (𝟙_ T) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))) ≅
      ((((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P)ᘁ : P) ⊗
        ((E.tensor.obj D.obj).obj (𝟙_ T) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))) :=
  MonoidalCategory.conjugationDescendIso _ _ _ (hopfFreeSwapDoubleDualIso_linear φ D V)

/-- The map of the isomorphism `hopfFreeSwapTildeIso` is `ρ̃_V`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapTildeIso_hom (D : E.DualDistinguishedObject hE) (V : T) :
    (hopfFreeSwapTildeIso φ D V).hom = hopfFreeSwapTilde φ D V :=
  rfl

end EnvelopingCategory.DualDistinguishedObject

end CategoryTheory
