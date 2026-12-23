/-
Invariance and cancellation of the axioms of a monoidal transformation, over plain cells.
-/
import Canon.Lemmas.Bicategory.CompositeTransformationAssoc

/-!
# Transport and cancellation of pasting identities of monoidal transformations

The axioms of a monoidal transformation are commutations of prisms in the target bicategory.
Each of them is invariant under invertible 2-cells of its edges that commute with its faces
(`UnitAxiomPrism.of_iso`, `AssocAxiomPrism.of_iso`, `braidingPrism_of_iso`,
`tensorNatPrism_of_iso`), and the commutation of a composite prism and of its first factor gives
that of the second factor, whiskered by an edge of the first
(`UnitAxiomPrism.of_comp`, `AssocAxiomPrism.of_comp`, `braidingPrism_of_comp`,
`tensorNatPrism_of_comp`).
-/

open CategoryTheory Bicategory

namespace SymBicatGeneral

variable {C : Type*} [Bicategory C]

/-- The unit prism is invariant under invertible 2-cells of its edges that commute with its
faces. -/
theorem UnitAxiomPrism.of_iso {P₀ Q₀ P₁ P₂ X₁ X₂ Y₁ Y₂ : C} {a₁ : P₀ ⟶ P₁} {m m' : P₁ ⟶ P₂}
    {χ₁ : P₁ ⟶ X₁} {χ₂ : P₂ ⟶ X₂} {n n' : X₁ ⟶ X₂} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂}
    {k k' : Y₁ ⟶ Y₂} {t t' : P₀ ⟶ Q₀} {a₂ : Q₀ ⟶ P₂} {l₁ : P₀ ⟶ Y₁} {l₂ : Q₀ ⟶ Y₂}
    {P : m ≫ χ₂ ≅ χ₁ ≫ n} {P' : m' ≫ χ₂ ≅ χ₁ ≫ n'} {N : h₁ ≫ k ≅ n ≫ h₂}
    {N' : h₁ ≫ k' ≅ n' ≫ h₂} {g₁ : a₁ ≫ χ₁ ≫ h₁ ≅ l₁} {g₂ : a₂ ≫ χ₂ ≫ h₂ ≅ l₂}
    {L : t ≫ l₂ ≅ l₁ ≫ k} {L' : t' ≫ l₂ ≅ l₁ ≫ k'} {μ : a₁ ≫ m ≅ t ≫ a₂}
    {μ' : a₁ ≫ m' ≅ t' ≫ a₂} (eM : m ≅ m') (eN : n ≅ n') (eK : k ≅ k') (eT : t ≅ t')
    (hP : eM.hom ▷ χ₂ ≫ P'.hom = P.hom ≫ χ₁ ◁ eN.hom)
    (hN : h₁ ◁ eK.hom ≫ N'.hom = N.hom ≫ eN.hom ▷ h₂)
    (hL : eT.hom ▷ l₂ ≫ L'.hom = L.hom ≫ l₁ ◁ eK.hom)
    (hμ : a₁ ◁ eM.hom ≫ μ'.hom = μ.hom ≫ eT.hom ▷ a₂)
    (h : UnitAxiomPrism P N g₁ g₂ L μ) : UnitAxiomPrism P' N' g₁ g₂ L' μ' := by
  have hN' : eN.hom ▷ h₂ ≫ N'.inv = N.inv ≫ h₁ ◁ eK.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, hN, Iso.inv_hom_id_assoc]
  have hL' : l₁ ◁ eK.hom ≫ L'.inv = L.inv ≫ eT.hom ▷ l₂ := by
    rw [Iso.comp_inv_eq, Category.assoc, hL, Iso.inv_hom_id_assoc]
  unfold UnitAxiomPrism at h ⊢
  rw [← cancel_epi (a₁ ◁ eM.hom ▷ (χ₂ ≫ h₂))]
  calc _ = 𝟙 _ ⊗≫ a₁ ◁ (eM.hom ▷ χ₂ ≫ P'.hom) ▷ h₂ ⊗≫ a₁ ◁ χ₁ ◁ N'.inv ⊗≫
        g₁.hom ▷ k' ⊗≫ L'.inv := by bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ P.hom ▷ h₂ ⊗≫ a₁ ◁ χ₁ ◁ (eN.hom ▷ h₂ ≫ N'.inv) ⊗≫
        g₁.hom ▷ k' ⊗≫ L'.inv := by rw [hP]; bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ P.hom ▷ h₂ ⊗≫ a₁ ◁ χ₁ ◁ N.inv ⊗≫
        ((a₁ ≫ χ₁ ≫ h₁) ◁ eK.hom ≫ g₁.hom ▷ k') ⊗≫ L'.inv := by rw [hN']; bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ P.hom ▷ h₂ ⊗≫ a₁ ◁ χ₁ ◁ N.inv ⊗≫ g₁.hom ▷ k ⊗≫
        (l₁ ◁ eK.hom ≫ L'.inv) := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (a₁ ◁ ((α_ m χ₂ h₂).inv ≫ P.hom ▷ h₂ ≫ (α_ χ₁ n h₂).hom ≫ χ₁ ◁ N.inv ≫
        (α_ χ₁ h₁ k).inv) ≫ (α_ a₁ (χ₁ ≫ h₁) k).inv ≫ g₁.hom ▷ k ≫ L.inv) ⊗≫
        eT.hom ▷ l₂ := by rw [hL']; bicategory
    _ = 𝟙 _ ⊗≫ μ.hom ▷ (χ₂ ≫ h₂) ⊗≫ (t ◁ g₂.hom ≫ eT.hom ▷ l₂) := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (μ.hom ≫ eT.hom ▷ a₂) ▷ (χ₂ ≫ h₂) ⊗≫ t' ◁ g₂.hom := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [← hμ]; bicategory

/-- If a composite unit prism and its first factor commute, then so does the second factor,
whiskered by the edge `t` of the first. -/
theorem UnitAxiomPrism.of_comp {P₀ Q₀ R₀ P₁ P₂ P₃ X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} {a₁ : P₀ ⟶ P₁}
    {m : P₁ ⟶ P₂} {χ₁ : P₁ ⟶ X₁} {χ₂ : P₂ ⟶ X₂} {n : X₁ ⟶ X₂} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂}
    {k : Y₁ ⟶ Y₂} {t : P₀ ⟶ Q₀} {a₂ : Q₀ ⟶ P₂} {l₁ : P₀ ⟶ Y₁} {l₂ : Q₀ ⟶ Y₂} {m' : P₂ ⟶ P₃}
    {χ₃ : P₃ ⟶ X₃} {n' : X₂ ⟶ X₃} {h₃ : X₃ ⟶ Y₃} {k' : Y₂ ⟶ Y₃} {t' : Q₀ ⟶ R₀} {a₃ : R₀ ⟶ P₃}
    {l₃ : R₀ ⟶ Y₃} {mc : P₁ ⟶ P₃} {tc : P₀ ⟶ R₀}
    {P : m ≫ χ₂ ≅ χ₁ ≫ n} {N : h₁ ≫ k ≅ n ≫ h₂} {g₁ : a₁ ≫ χ₁ ≫ h₁ ≅ l₁}
    {g₂ : a₂ ≫ χ₂ ≫ h₂ ≅ l₂} {L : t ≫ l₂ ≅ l₁ ≫ k} {μ : a₁ ≫ m ≅ t ≫ a₂}
    {P' : m' ≫ χ₃ ≅ χ₂ ≫ n'} {N' : h₂ ≫ k' ≅ n' ≫ h₃} {g₃ : a₃ ≫ χ₃ ≫ h₃ ≅ l₃}
    {L' : t' ≫ l₃ ≅ l₂ ≫ k'} {μ' : a₂ ≫ m' ≅ t' ≫ a₃} {τ : m ≫ m' ≅ mc} {τt : t ≫ t' ≅ tc}
    (h : UnitAxiomPrism P N g₁ g₂ L μ)
    (hc : UnitAxiomPrism
      (whiskerRightIso τ.symm χ₃ ≪≫ α_ m m' χ₃ ≪≫ whiskerLeftIso m P' ≪≫ (α_ m χ₂ n').symm ≪≫
        whiskerRightIso P n' ≪≫ α_ χ₁ n n')
      (pasteNat N N') g₁ g₃
      (whiskerRightIso τt.symm l₃ ≪≫ α_ t t' l₃ ≪≫ whiskerLeftIso t L' ≪≫ (α_ t l₂ k').symm ≪≫
        whiskerRightIso L k' ≪≫ α_ l₁ k k')
      (whiskerLeftIso a₁ τ.symm ≪≫ (α_ a₁ m m').symm ≪≫ whiskerRightIso μ m' ≪≫ α_ t a₂ m' ≪≫
        whiskerLeftIso t μ' ≪≫ (α_ t t' a₃).symm ≪≫ whiskerRightIso τt a₃))
    (hinj : ∀ {x y : Q₀ ⟶ Y₃} (p q : x ⟶ y), t ◁ p = t ◁ q → p = q) :
    UnitAxiomPrism P' N' g₂ g₃ L' μ' := by
  unfold UnitAxiomPrism at h hc ⊢
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at hc
  apply hinj
  let X : a₁ ≫ mc ≫ χ₃ ≫ h₃ ≅ t ≫ a₂ ≫ m' ≫ χ₃ ≫ h₃ :=
    whiskerLeftIso a₁ (whiskerRightIso τ.symm (χ₃ ≫ h₃) ≪≫ α_ m m' (χ₃ ≫ h₃)) ≪≫
      (α_ a₁ m (m' ≫ χ₃ ≫ h₃)).symm ≪≫ whiskerRightIso μ (m' ≫ χ₃ ≫ h₃) ≪≫
      α_ t a₂ (m' ≫ χ₃ ≫ h₃)
  let Y : t ≫ t' ≫ l₃ ≅ tc ≫ l₃ := (α_ t t' l₃).symm ≪≫ whiskerRightIso τt l₃
  rw [← cancel_epi X.hom, ← cancel_mono Y.hom]
  simp only [X, Y, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  have e₁ : 𝟙 (a₁ ≫ mc ≫ χ₃ ≫ h₃) ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫ μ.hom ▷ (m' ≫ χ₃ ≫ h₃) ⊗≫
      t ◁ (a₂ ◁ ((α_ m' χ₃ h₃).inv ≫ P'.hom ▷ h₃ ≫ (α_ χ₂ n' h₃).hom ≫ χ₂ ◁ N'.inv ≫
        (α_ χ₂ h₂ k').inv) ≫ (α_ a₂ (χ₂ ≫ h₂) k').inv ≫ g₂.hom ▷ k' ≫ L'.inv) ⊗≫
      τt.hom ▷ l₃ = 𝟙 (a₁ ≫ mc ≫ χ₃ ≫ h₃) ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫
        (a₁ ≫ m) ◁ P'.hom ▷ h₃ ⊗≫ a₁ ◁ (P.hom ▷ (n' ≫ h₃) ≫ (χ₁ ≫ n) ◁ N'.inv) ⊗≫
        a₁ ◁ χ₁ ◁ N.inv ▷ k' ⊗≫ g₁.hom ▷ k ▷ k' ⊗≫ L.inv ▷ k' ⊗≫ t ◁ L'.inv ⊗≫
        τt.hom ▷ l₃ := by
    symm
    calc _ = 𝟙 _ ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫
          (a₁ ≫ m) ◁ ((α_ _ _ _).inv ≫ P'.hom ▷ h₃ ≫ (α_ _ _ _).hom ≫ χ₂ ◁ N'.inv ≫
            (α_ _ _ _).inv) ⊗≫
          (a₁ ◁ ((α_ m χ₂ h₂).inv ≫ P.hom ▷ h₂ ≫ (α_ χ₁ n h₂).hom ≫ χ₁ ◁ N.inv ≫
            (α_ χ₁ h₁ k).inv) ≫ (α_ a₁ (χ₁ ≫ h₁) k).inv ≫ g₁.hom ▷ k ≫ L.inv) ▷ k' ⊗≫
          t ◁ L'.inv ⊗≫ τt.hom ▷ l₃ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫
          ((a₁ ≫ m) ◁ ((α_ _ _ _).inv ≫ P'.hom ▷ h₃ ≫ (α_ _ _ _).hom ≫ χ₂ ◁ N'.inv ≫
            (α_ _ _ _).inv) ≫ μ.hom ▷ ((χ₂ ≫ h₂) ≫ k')) ⊗≫ t ◁ g₂.hom ▷ k' ⊗≫
          t ◁ L'.inv ⊗≫ τt.hom ▷ l₃ := by
          rw [h]; bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  calc _ = 𝟙 (a₁ ≫ mc ≫ χ₃ ≫ h₃) ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫ μ.hom ▷ (m' ≫ χ₃ ≫ h₃) ⊗≫
        t ◁ (a₂ ◁ ((α_ m' χ₃ h₃).inv ≫ P'.hom ▷ h₃ ≫ (α_ χ₂ n' h₃).hom ≫ χ₂ ◁ N'.inv ≫
          (α_ χ₂ h₂ k').inv) ≫ (α_ a₂ (χ₂ ≫ h₂) k').inv ≫ g₂.hom ▷ k' ≫ L'.inv) ⊗≫
        τt.hom ▷ l₃ := by bicategory
    _ = 𝟙 (a₁ ≫ mc ≫ χ₃ ≫ h₃) ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫ μ.hom ▷ (m' ≫ χ₃ ≫ h₃) ⊗≫
        t ◁ μ'.hom ▷ (χ₃ ≫ h₃) ⊗≫ (τt.hom ▷ (a₃ ≫ χ₃ ≫ h₃) ≫ tc ◁ g₃.hom) := by
        rw [e₁]
        refine Eq.trans ?_ (Eq.trans hc ?_) <;> bicategory
    _ = 𝟙 (a₁ ≫ mc ≫ χ₃ ≫ h₃) ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫ μ.hom ▷ (m' ≫ χ₃ ≫ h₃) ⊗≫
        t ◁ μ'.hom ▷ (χ₃ ≫ h₃) ⊗≫ ((t ≫ t') ◁ g₃.hom ≫ τt.hom ▷ l₃) := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The hexagonal prism is invariant under invertible 2-cells of its edges that commute with
its faces. -/
theorem AssocAxiomPrism.of_iso {O₀ O₄ O₅ O₆ O₇ O₈ R₁ R₂ R₃ V₂ V₃ W₁ : C} {m₃ m₄ : O₀ ⟶ O₅}
    {c₂ : O₅ ⟶ O₆} {χ₂' : O₆ ⟶ O₇} {h₂ : O₇ ⟶ O₈} {a₁ : O₀ ⟶ R₁} {d₁ : R₁ ⟶ R₂}
    {χ₁'' : R₂ ⟶ R₃} {k k' : R₃ ⟶ O₈} {c₁ : O₀ ⟶ V₂} {m₁₂ m₁₂' : V₂ ⟶ O₆} {χ₁' : V₂ ⟶ V₃}
    {n n' : V₃ ⟶ O₇} {h₁ : V₃ ⟶ R₃} {a₂ : O₅ ⟶ O₄} {d₂ : O₄ ⟶ W₁} {χ₂'' : W₁ ⟶ O₈}
    {m₃' m₄' : R₁ ⟶ O₄} {m₂₃ m₂₃' : R₂ ⟶ W₁}
    {E₁ : m₃ ≫ c₂ ≅ c₁ ≫ m₁₂} {F₁ : m₄ ≫ c₂ ≅ c₁ ≫ m₁₂'}
    {P' : m₁₂ ≫ χ₂' ≅ χ₁' ≫ n} {Q' : m₁₂' ≫ χ₂' ≅ χ₁' ≫ n'}
    {N : h₁ ≫ k ≅ n ≫ h₂} {N' : h₁ ≫ k' ≅ n' ≫ h₂}
    {ω₁ : c₁ ≫ χ₁' ≫ h₁ ≅ a₁ ≫ d₁ ≫ χ₁''} {ω₂ : c₂ ≫ χ₂' ≫ h₂ ≅ a₂ ≫ d₂ ≫ χ₂''}
    {A : m₃ ≫ a₂ ≅ a₁ ≫ m₃'} {B : m₄ ≫ a₂ ≅ a₁ ≫ m₄'}
    {E₂ : m₃' ≫ d₂ ≅ d₁ ≫ m₂₃} {F₂ : m₄' ≫ d₂ ≅ d₁ ≫ m₂₃'}
    {P'' : m₂₃ ≫ χ₂'' ≅ χ₁'' ≫ k} {Q'' : m₂₃' ≫ χ₂'' ≅ χ₁'' ≫ k'}
    (e₃ : m₃ ≅ m₄) (e₁₂ : m₁₂ ≅ m₁₂') (eN : n ≅ n') (eK : k ≅ k') (e₃' : m₃' ≅ m₄')
    (e₂₃ : m₂₃ ≅ m₂₃')
    (hE₁ : e₃.hom ▷ c₂ ≫ F₁.hom = E₁.hom ≫ c₁ ◁ e₁₂.hom)
    (hP' : e₁₂.hom ▷ χ₂' ≫ Q'.hom = P'.hom ≫ χ₁' ◁ eN.hom)
    (hN : h₁ ◁ eK.hom ≫ N'.hom = N.hom ≫ eN.hom ▷ h₂)
    (hA : e₃.hom ▷ a₂ ≫ B.hom = A.hom ≫ a₁ ◁ e₃'.hom)
    (hE₂ : e₃'.hom ▷ d₂ ≫ F₂.hom = E₂.hom ≫ d₁ ◁ e₂₃.hom)
    (hP'' : e₂₃.hom ▷ χ₂'' ≫ Q''.hom = P''.hom ≫ χ₁'' ◁ eK.hom)
    (h : AssocAxiomPrism E₁ P' N ω₁ ω₂ A E₂ P'') :
    AssocAxiomPrism F₁ Q' N' ω₁ ω₂ B F₂ Q'' := by
  have hN' : eN.hom ▷ h₂ ≫ N'.inv = N.inv ≫ h₁ ◁ eK.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, hN, Iso.inv_hom_id_assoc]
  unfold AssocAxiomPrism at h ⊢
  rw [← cancel_epi (e₃.hom ▷ (c₂ ≫ χ₂' ≫ h₂))]
  calc _ = 𝟙 _ ⊗≫ (e₃.hom ▷ c₂ ≫ F₁.hom) ▷ (χ₂' ≫ h₂) ⊗≫ c₁ ◁ Q'.hom ▷ h₂ ⊗≫
        c₁ ◁ χ₁' ◁ N'.inv ⊗≫ ω₁.hom ▷ k' ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k') := by bicategory
    _ = 𝟙 _ ⊗≫ E₁.hom ▷ (χ₂' ≫ h₂) ⊗≫ c₁ ◁ (e₁₂.hom ▷ χ₂' ≫ Q'.hom) ▷ h₂ ⊗≫
        c₁ ◁ χ₁' ◁ N'.inv ⊗≫ ω₁.hom ▷ k' ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k') := by
        rw [hE₁]; bicategory
    _ = 𝟙 _ ⊗≫ E₁.hom ▷ (χ₂' ≫ h₂) ⊗≫ c₁ ◁ P'.hom ▷ h₂ ⊗≫
        c₁ ◁ χ₁' ◁ (eN.hom ▷ h₂ ≫ N'.inv) ⊗≫ ω₁.hom ▷ k' ⊗≫
        𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k') := by rw [hP']; bicategory
    _ = 𝟙 _ ⊗≫ E₁.hom ▷ (χ₂' ≫ h₂) ⊗≫ c₁ ◁ P'.hom ▷ h₂ ⊗≫ c₁ ◁ χ₁' ◁ N.inv ⊗≫
        ((c₁ ≫ χ₁' ≫ h₁) ◁ eK.hom ≫ ω₁.hom ▷ k') ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k') := by
        rw [hN']; bicategory
    _ = 𝟙 _ ⊗≫ ((α_ m₃ c₂ (χ₂' ≫ h₂)).inv ≫ E₁.hom ▷ (χ₂' ≫ h₂) ≫
        (α_ c₁ m₁₂ (χ₂' ≫ h₂)).hom ≫
        c₁ ◁ ((α_ m₁₂ χ₂' h₂).inv ≫ P'.hom ▷ h₂ ≫ (α_ χ₁' n h₂).hom ≫ χ₁' ◁ N.inv ≫
          (α_ χ₁' h₁ k).inv) ≫
        (α_ c₁ (χ₁' ≫ h₁) k).inv ≫ ω₁.hom ▷ k ≫ (α_ a₁ (d₁ ≫ χ₁'') k).hom ≫
        a₁ ◁ (α_ d₁ χ₁'' k).hom) ⊗≫ a₁ ◁ d₁ ◁ χ₁'' ◁ eK.hom := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ m₃ ◁ ω₂.hom ⊗≫ A.hom ▷ (d₂ ≫ χ₂'') ⊗≫ a₁ ◁ E₂.hom ▷ χ₂'' ⊗≫
        a₁ ◁ d₁ ◁ (P''.hom ≫ χ₁'' ◁ eK.hom) := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ m₃ ◁ ω₂.hom ⊗≫ A.hom ▷ (d₂ ≫ χ₂'') ⊗≫
        a₁ ◁ (E₂.hom ≫ d₁ ◁ e₂₃.hom) ▷ χ₂'' ⊗≫ a₁ ◁ d₁ ◁ Q''.hom := by
        rw [← hP'']; bicategory
    _ = 𝟙 _ ⊗≫ m₃ ◁ ω₂.hom ⊗≫ (A.hom ≫ a₁ ◁ e₃'.hom) ▷ (d₂ ≫ χ₂'') ⊗≫
        a₁ ◁ F₂.hom ▷ χ₂'' ⊗≫ a₁ ◁ d₁ ◁ Q''.hom := by rw [← hE₂]; bicategory
    _ = 𝟙 _ ⊗≫ (m₃ ◁ ω₂.hom ≫ e₃.hom ▷ (a₂ ≫ d₂ ≫ χ₂'')) ⊗≫ B.hom ▷ (d₂ ≫ χ₂'') ⊗≫
        a₁ ◁ F₂.hom ▷ χ₂'' ⊗≫ a₁ ◁ d₁ ◁ Q''.hom := by rw [← hA]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- If a composite hexagonal prism and its first factor commute, then so does the second
factor, whiskered by the edge `m₃` of the first. -/
theorem AssocAxiomPrism.of_comp {O₀ O₄ O₅ O₆ O₇ O₈ R₁ R₂ R₃ V₂ V₃ W₁ : C}
    {O₄' O₅' O₆' O₇' O₈' W₁' : C}
    {m₃ : O₀ ⟶ O₅} {c₂ : O₅ ⟶ O₆}
    {χ₂' : O₆ ⟶ O₇} {h₂ : O₇ ⟶ O₈} {a₁ : O₀ ⟶ R₁} {d₁ : R₁ ⟶ R₂} {χ₁'' : R₂ ⟶ R₃}
    {k : R₃ ⟶ O₈} {c₁ : O₀ ⟶ V₂} {m₁₂ : V₂ ⟶ O₆} {χ₁' : V₂ ⟶ V₃} {n : V₃ ⟶ O₇} {h₁ : V₃ ⟶ R₃}
    {a₂ : O₅ ⟶ O₄} {d₂ : O₄ ⟶ W₁} {χ₂'' : W₁ ⟶ O₈} {m₃' : R₁ ⟶ O₄} {m₂₃ : R₂ ⟶ W₁}
    {E₁ : m₃ ≫ c₂ ≅ c₁ ≫ m₁₂} {P' : m₁₂ ≫ χ₂' ≅ χ₁' ≫ n} {N : h₁ ≫ k ≅ n ≫ h₂}
    {ω₁ : c₁ ≫ χ₁' ≫ h₁ ≅ a₁ ≫ d₁ ≫ χ₁''} {ω₂ : c₂ ≫ χ₂' ≫ h₂ ≅ a₂ ≫ d₂ ≫ χ₂''}
    {A : m₃ ≫ a₂ ≅ a₁ ≫ m₃'} {E₂ : m₃' ≫ d₂ ≅ d₁ ≫ m₂₃} {P'' : m₂₃ ≫ χ₂'' ≅ χ₁'' ≫ k}
    {l₃ : O₅ ⟶ O₅'} {c₃ : O₅' ⟶ O₆'} {χ₃' : O₆' ⟶ O₇'} {h₃ : O₇' ⟶ O₈'} {k' : O₈ ⟶ O₈'}
    {l₁₂ : O₆ ⟶ O₆'} {n' : O₇ ⟶ O₇'} {a₃ : O₅' ⟶ O₄'} {d₃ : O₄' ⟶ W₁'} {χ₃'' : W₁' ⟶ O₈'}
    {l₃' : O₄ ⟶ O₄'} {l₂₃ : W₁ ⟶ W₁'}
    {F₁ : l₃ ≫ c₃ ≅ c₂ ≫ l₁₂} {Q' : l₁₂ ≫ χ₃' ≅ χ₂' ≫ n'} {N' : h₂ ≫ k' ≅ n' ≫ h₃}
    {ω₃ : c₃ ≫ χ₃' ≫ h₃ ≅ a₃ ≫ d₃ ≫ χ₃''}
    {B : l₃ ≫ a₃ ≅ a₂ ≫ l₃'} {F₂ : l₃' ≫ d₃ ≅ d₂ ≫ l₂₃} {Q'' : l₂₃ ≫ χ₃'' ≅ χ₂'' ≫ k'}
    {mc₃ : O₀ ⟶ O₅'} {mc₁₂ : V₂ ⟶ O₆'} {mc₃' : R₁ ⟶ O₄'} {mc₂₃ : R₂ ⟶ W₁'}
    {τ₃ : m₃ ≫ l₃ ≅ mc₃} {τ₁₂ : m₁₂ ≫ l₁₂ ≅ mc₁₂} {τ₃' : m₃' ≫ l₃' ≅ mc₃'}
    {τ₂₃ : m₂₃ ≫ l₂₃ ≅ mc₂₃}
    (h : AssocAxiomPrism E₁ P' N ω₁ ω₂ A E₂ P'')
    (hc : AssocAxiomPrism
      (whiskerRightIso τ₃.symm c₃ ≪≫ α_ m₃ l₃ c₃ ≪≫ whiskerLeftIso m₃ F₁ ≪≫
        (α_ m₃ c₂ l₁₂).symm ≪≫ whiskerRightIso E₁ l₁₂ ≪≫ α_ c₁ m₁₂ l₁₂ ≪≫ whiskerLeftIso c₁ τ₁₂)
      (whiskerRightIso τ₁₂.symm χ₃' ≪≫ α_ m₁₂ l₁₂ χ₃' ≪≫ whiskerLeftIso m₁₂ Q' ≪≫
        (α_ m₁₂ χ₂' n').symm ≪≫ whiskerRightIso P' n' ≪≫ α_ χ₁' n n')
      (pasteNat N N') ω₁ ω₃
      (whiskerRightIso τ₃.symm a₃ ≪≫ α_ m₃ l₃ a₃ ≪≫ whiskerLeftIso m₃ B ≪≫
        (α_ m₃ a₂ l₃').symm ≪≫ whiskerRightIso A l₃' ≪≫ α_ a₁ m₃' l₃' ≪≫ whiskerLeftIso a₁ τ₃')
      (whiskerRightIso τ₃'.symm d₃ ≪≫ α_ m₃' l₃' d₃ ≪≫ whiskerLeftIso m₃' F₂ ≪≫
        (α_ m₃' d₂ l₂₃).symm ≪≫ whiskerRightIso E₂ l₂₃ ≪≫ α_ d₁ m₂₃ l₂₃ ≪≫ whiskerLeftIso d₁ τ₂₃)
      (whiskerRightIso τ₂₃.symm χ₃'' ≪≫ α_ m₂₃ l₂₃ χ₃'' ≪≫ whiskerLeftIso m₂₃ Q'' ≪≫
        (α_ m₂₃ χ₂'' k').symm ≪≫ whiskerRightIso P'' k' ≪≫ α_ χ₁'' k k'))
    (hinj : ∀ {x y : O₅ ⟶ O₈'} (p q : x ⟶ y), m₃ ◁ p = m₃ ◁ q → p = q) :
    AssocAxiomPrism F₁ Q' N' ω₂ ω₃ B F₂ Q'' := by
  unfold AssocAxiomPrism at h hc ⊢
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at hc
  apply hinj
  let X : mc₃ ≫ c₃ ≫ χ₃' ≫ h₃ ≅ m₃ ≫ l₃ ≫ c₃ ≫ χ₃' ≫ h₃ :=
    whiskerRightIso τ₃.symm (c₃ ≫ χ₃' ≫ h₃) ≪≫ α_ m₃ l₃ (c₃ ≫ χ₃' ≫ h₃)
  let Y : m₃ ≫ a₂ ≫ d₂ ≫ χ₂'' ≫ k' ≅ a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k' :=
    (α_ m₃ a₂ (d₂ ≫ χ₂'' ≫ k')).symm ≪≫ whiskerRightIso A (d₂ ≫ χ₂'' ≫ k') ≪≫
      α_ a₁ m₃' (d₂ ≫ χ₂'' ≫ k') ≪≫
      whiskerLeftIso a₁ ((α_ m₃' d₂ (χ₂'' ≫ k')).symm ≪≫ whiskerRightIso E₂ (χ₂'' ≫ k') ≪≫
        α_ d₁ m₂₃ (χ₂'' ≫ k') ≪≫ whiskerLeftIso d₁ ((α_ m₂₃ χ₂'' k').symm ≪≫
          whiskerRightIso P'' k' ≪≫ α_ χ₁'' k k'))
  rw [← cancel_epi X.hom, ← cancel_mono Y.hom]
  simp only [X, Y, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  calc _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫
          m₃ ◁ ((α_ l₃ c₃ (χ₃' ≫ h₃)).inv ≫ F₁.hom ▷ (χ₃' ≫ h₃) ≫ (α_ c₂ l₁₂ (χ₃' ≫ h₃)).hom ≫
            c₂ ◁ ((α_ l₁₂ χ₃' h₃).inv ≫ Q'.hom ▷ h₃ ≫ (α_ χ₂' n' h₃).hom ≫ χ₂' ◁ N'.inv ≫
              (α_ χ₂' h₂ k').inv) ≫ (α_ c₂ (χ₂' ≫ h₂) k').inv) ⊗≫
          (m₃ ◁ ω₂.hom ≫ (α_ m₃ a₂ (d₂ ≫ χ₂'')).inv ≫ A.hom ▷ (d₂ ≫ χ₂'') ≫
            (α_ a₁ m₃' (d₂ ≫ χ₂'')).hom ≫
            a₁ ◁ ((α_ m₃' d₂ χ₂'').inv ≫ E₂.hom ▷ χ₂'' ≫ (α_ d₁ m₂₃ χ₂'').hom ≫
              d₁ ◁ P''.hom)) ▷ k' ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        bicategory
    _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫ m₃ ◁ F₁.hom ▷ (χ₃' ≫ h₃) ⊗≫
          ((m₃ ≫ c₂) ◁ ((α_ l₁₂ χ₃' h₃).inv ≫ Q'.hom ▷ h₃ ≫ (α_ χ₂' n' h₃).hom ≫
            χ₂' ◁ N'.inv) ≫ E₁.hom ▷ (χ₂' ≫ h₂ ≫ k')) ⊗≫
          c₁ ◁ P'.hom ▷ (h₂ ≫ k') ⊗≫
          c₁ ◁ χ₁' ◁ N.inv ▷ k' ⊗≫ ω₁.hom ▷ (k ≫ k') ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [← h]; bicategory
    _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫ m₃ ◁ F₁.hom ▷ (χ₃' ≫ h₃) ⊗≫
          E₁.hom ▷ (l₁₂ ≫ χ₃' ≫ h₃) ⊗≫ c₁ ◁ m₁₂ ◁ Q'.hom ▷ h₃ ⊗≫
          c₁ ◁ ((m₁₂ ≫ χ₂') ◁ N'.inv ≫ P'.hom ▷ (h₂ ≫ k')) ⊗≫
          c₁ ◁ χ₁' ◁ N.inv ▷ k' ⊗≫ ω₁.hom ▷ (k ≫ k') ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [whisker_exchange E₁.hom]; bicategory
    _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫ m₃ ◁ F₁.hom ▷ (χ₃' ≫ h₃) ⊗≫
          E₁.hom ▷ (l₁₂ ≫ χ₃' ≫ h₃) ⊗≫ c₁ ◁ ((τ₁₂.hom ≫ τ₁₂.inv) ▷ (χ₃' ≫ h₃)) ⊗≫
          c₁ ◁ m₁₂ ◁ Q'.hom ▷ h₃ ⊗≫ c₁ ◁ (P'.hom ▷ (n' ≫ h₃) ≫ (χ₁' ≫ n) ◁ N'.inv) ⊗≫
          c₁ ◁ χ₁' ◁ N.inv ▷ k' ⊗≫ ω₁.hom ▷ (k ≫ k') ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [whisker_exchange P'.hom, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫ (mc₃ ◁ ω₃.hom ≫ τ₃.inv ▷ (a₃ ≫ d₃ ≫ χ₃'')) ⊗≫ m₃ ◁ B.hom ▷ (d₃ ≫ χ₃'') ⊗≫
          A.hom ▷ (l₃' ≫ d₃ ≫ χ₃'') ⊗≫ a₁ ◁ ((τ₃'.hom ≫ τ₃'.inv) ▷ (d₃ ≫ χ₃'')) ⊗≫
          a₁ ◁ m₃' ◁ F₂.hom ▷ χ₃'' ⊗≫ a₁ ◁ E₂.hom ▷ (l₂₃ ≫ χ₃'') ⊗≫
          a₁ ◁ d₁ ◁ ((τ₂₃.hom ≫ τ₂₃.inv) ▷ χ₃'') ⊗≫ a₁ ◁ d₁ ◁ m₂₃ ◁ Q''.hom ⊗≫
          a₁ ◁ d₁ ◁ P''.hom ▷ k' ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        refine Eq.trans ?_ (Eq.trans hc ?_) <;> bicategory
    _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫ m₃ ◁ l₃ ◁ ω₃.hom ⊗≫
          m₃ ◁ B.hom ▷ (d₃ ≫ χ₃'') ⊗≫
          (A.hom ▷ (l₃' ≫ d₃ ≫ χ₃'') ≫ (a₁ ≫ m₃') ◁ ((α_ l₃' d₃ χ₃'').inv ≫ F₂.hom ▷ χ₃'')) ⊗≫
          a₁ ◁ (E₂.hom ▷ (l₂₃ ≫ χ₃'') ≫ (d₁ ≫ m₂₃) ◁ Q''.hom) ⊗≫
          a₁ ◁ d₁ ◁ P''.hom ▷ k' ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [whisker_exchange τ₃.inv, Iso.hom_inv_id, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ τ₃.inv ▷ (c₃ ≫ χ₃' ≫ h₃) ⊗≫ m₃ ◁ l₃ ◁ ω₃.hom ⊗≫
          m₃ ◁ B.hom ▷ (d₃ ≫ χ₃'') ⊗≫ m₃ ◁ a₂ ◁ F₂.hom ▷ χ₃'' ⊗≫
          (A.hom ▷ (d₂ ≫ l₂₃ ≫ χ₃'') ≫ (a₁ ≫ m₃') ◁ d₂ ◁ Q''.hom) ⊗≫
          a₁ ◁ E₂.hom ▷ (χ₂'' ≫ k') ⊗≫
          a₁ ◁ d₁ ◁ P''.hom ▷ k' ⊗≫ 𝟙 (a₁ ≫ d₁ ≫ χ₁'' ≫ k ≫ k') := by
        rw [← whisker_exchange A.hom, ← whisker_exchange E₂.hom]; bicategory
    _ = _ := by rw [← whisker_exchange A.hom]; bicategory

/-- The modification law of a tensor constraint is invariant under invertible 2-cells of its
edges that commute with its faces. -/
theorem tensorNatPrism_of_iso {p₁ p₁' p₂ p₂' z₁ z₁' z₂ z₂' : C} {F₁ : p₁ ⟶ p₁'} {F₂ : p₂ ⟶ p₂'}
    {K L : p₁ ⟶ p₂} {K' L' : p₁' ⟶ p₂'} {χ₁ : p₁ ⟶ z₁} {χ₁' : p₁' ⟶ z₁'} {χ₂ : p₂ ⟶ z₂}
    {χ₂' : p₂' ⟶ z₂'} {h₁ : z₁ ⟶ z₁'} {h₂ : z₂ ⟶ z₂'} {e l : z₁ ⟶ z₂} {e' l' : z₁' ⟶ z₂'}
    {t : F₁ ≫ K' ≅ K ≫ F₂} {s : F₁ ≫ L' ≅ L ≫ F₂} {N₁ : F₁ ≫ χ₁' ≅ χ₁ ≫ h₁}
    {N₂ : F₂ ≫ χ₂' ≅ χ₂ ≫ h₂} {ρ : h₁ ≫ e' ≅ e ≫ h₂} {σ : h₁ ≫ l' ≅ l ≫ h₂}
    {P : K ≫ χ₂ ≅ χ₁ ≫ e} {P' : K' ≫ χ₂' ≅ χ₁' ≫ e'}
    {Q : L ≫ χ₂ ≅ χ₁ ≫ l} {Q' : L' ≫ χ₂' ≅ χ₁' ≫ l'}
    (eK : K ≅ L) (eK' : K' ≅ L') (ee : e ≅ l) (ee' : e' ≅ l')
    (hP : eK.hom ▷ χ₂ ≫ Q.hom = P.hom ≫ χ₁ ◁ ee.hom)
    (hP' : eK'.hom ▷ χ₂' ≫ Q'.hom = P'.hom ≫ χ₁' ◁ ee'.hom)
    (ht : F₁ ◁ eK'.hom ≫ s.hom = t.hom ≫ eK.hom ▷ F₂)
    (hρ : h₁ ◁ ee'.hom ≫ σ.hom = ρ.hom ≫ ee.hom ▷ h₂)
    (h : F₁ ◁ P'.hom ≫ (pasteNat N₁ ρ).hom = (pasteNat t N₂).hom ≫ P.hom ▷ h₂) :
    F₁ ◁ Q'.hom ≫ (pasteNat N₁ σ).hom = (pasteNat s N₂).hom ≫ Q.hom ▷ h₂ := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h ⊢
  rw [← cancel_epi (F₁ ◁ eK'.hom ▷ χ₂')]
  calc _ = F₁ ◁ (eK'.hom ▷ χ₂' ≫ Q'.hom) ⊗≫ N₁.hom ▷ l' ⊗≫ χ₁ ◁ σ.hom ⊗≫
        𝟙 ((χ₁ ≫ l) ≫ h₂) := by bicategory
    _ = F₁ ◁ P'.hom ⊗≫ ((F₁ ≫ χ₁') ◁ ee'.hom ≫ N₁.hom ▷ l') ⊗≫ χ₁ ◁ σ.hom ⊗≫
        𝟙 ((χ₁ ≫ l) ≫ h₂) := by rw [hP']; bicategory
    _ = F₁ ◁ P'.hom ⊗≫ N₁.hom ▷ e' ⊗≫ χ₁ ◁ (h₁ ◁ ee'.hom ≫ σ.hom) ⊗≫
        𝟙 ((χ₁ ≫ l) ≫ h₂) := by rw [whisker_exchange]; bicategory
    _ = (F₁ ◁ P'.hom ≫ (α_ _ _ _).inv ≫ N₁.hom ▷ e' ≫ (α_ _ _ _).hom ≫ χ₁ ◁ ρ.hom ≫
        (α_ _ _ _).inv) ⊗≫ χ₁ ◁ ee.hom ▷ h₂ ⊗≫ 𝟙 ((χ₁ ≫ l) ≫ h₂) := by
        rw [hρ]; bicategory
    _ = 𝟙 _ ⊗≫ t.hom ▷ χ₂' ⊗≫ K ◁ N₂.hom ⊗≫ (P.hom ≫ χ₁ ◁ ee.hom) ▷ h₂ := by
        rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ t.hom ▷ χ₂' ⊗≫ (K ◁ N₂.hom ≫ eK.hom ▷ (χ₂ ≫ h₂)) ⊗≫ Q.hom ▷ h₂ := by
        rw [← hP]; bicategory
    _ = 𝟙 _ ⊗≫ (t.hom ≫ eK.hom ▷ F₂) ▷ χ₂' ⊗≫ L ◁ N₂.hom ⊗≫ Q.hom ▷ h₂ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [← ht]; bicategory

/-- If the modification law holds for a composite tensor constraint and for its first factor,
then it holds for the second factor, whiskered by the edge `K` of the first. -/
theorem tensorNatPrism_of_comp
    {p₁ p₁' p₂ p₂' p₃ p₃' z₁ z₁' z₂ z₂' z₃ z₃' : C} {F₁ : p₁ ⟶ p₁'} {F₂ : p₂ ⟶ p₂'}
    {F₃ : p₃ ⟶ p₃'} {K : p₁ ⟶ p₂} {K' : p₁' ⟶ p₂'} {L : p₂ ⟶ p₃} {L' : p₂' ⟶ p₃'}
    {KL : p₁ ⟶ p₃} {KL' : p₁' ⟶ p₃'} {χ₁ : p₁ ⟶ z₁} {χ₁' : p₁' ⟶ z₁'} {χ₂ : p₂ ⟶ z₂}
    {χ₂' : p₂' ⟶ z₂'} {χ₃ : p₃ ⟶ z₃} {χ₃' : p₃' ⟶ z₃'} {h₁ : z₁ ⟶ z₁'} {h₂ : z₂ ⟶ z₂'}
    {h₃ : z₃ ⟶ z₃'} {e : z₁ ⟶ z₂} {e' : z₁' ⟶ z₂'} {k : z₂ ⟶ z₃} {k' : z₂' ⟶ z₃'}
    {tens : K ≫ L ≅ KL} {tens' : K' ≫ L' ≅ KL'} {t : F₁ ≫ K' ≅ K ≫ F₂}
    {t' : F₂ ≫ L' ≅ L ≫ F₃} {tN : F₁ ≫ KL' ≅ KL ≫ F₃} {N₁ : F₁ ≫ χ₁' ≅ χ₁ ≫ h₁}
    {N₂ : F₂ ≫ χ₂' ≅ χ₂ ≫ h₂} {N₃ : F₃ ≫ χ₃' ≅ χ₃ ≫ h₃} {ρ : h₁ ≫ e' ≅ e ≫ h₂}
    {ρ' : h₂ ≫ k' ≅ k ≫ h₃} {P : K ≫ χ₂ ≅ χ₁ ≫ e} {P' : K' ≫ χ₂' ≅ χ₁' ≫ e'}
    {Q : L ≫ χ₃ ≅ χ₂ ≫ k} {Q' : L' ≫ χ₃' ≅ χ₂' ≫ k'}
    (hθ : F₁ ◁ P'.hom ≫ (pasteNat N₁ ρ).hom = (pasteNat t N₂).hom ≫ P.hom ▷ h₂)
    (hT : tN.hom = F₁ ◁ tens'.inv ≫ (α_ _ _ _).inv ≫ t.hom ▷ L' ≫ (α_ _ _ _).hom ≫
      K ◁ t'.hom ≫ (α_ _ _ _).inv ≫ tens.hom ▷ F₃)
    (hc : F₁ ◁ (whiskerRightIso tens'.symm χ₃' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso K' Q' ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso P' k' ≪≫ α_ _ _ _).hom ≫
      (pasteNat N₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso ρ k' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso e ρ' ≪≫ (α_ _ _ _).symm)).hom =
    (pasteNat tN N₃).hom ≫ (whiskerRightIso tens.symm χ₃ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso K Q ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso P k ≪≫ α_ _ _ _).hom ▷ h₃)
    (hinj : ∀ {x y : p₂ ⟶ z₃'} (a b : x ⟶ y), K ◁ a = K ◁ b → a = b) :
    F₂ ◁ Q'.hom ≫ (pasteNat N₂ ρ').hom = (pasteNat t' N₃).hom ≫ Q.hom ▷ h₃ := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at hθ hc ⊢
  rw [hT] at hc
  apply hinj
  let X : F₁ ≫ KL' ≫ χ₃' ≅ K ≫ F₂ ≫ L' ≫ χ₃' :=
    whiskerLeftIso F₁ (whiskerRightIso tens'.symm χ₃' ≪≫ α_ K' L' χ₃') ≪≫
      (α_ F₁ K' (L' ≫ χ₃')).symm ≪≫ whiskerRightIso t (L' ≫ χ₃') ≪≫ α_ K F₂ (L' ≫ χ₃')
  let Y : K ≫ (χ₂ ≫ k) ≫ h₃ ≅ (χ₁ ≫ e ≫ k) ≫ h₃ :=
    (α_ K (χ₂ ≫ k) h₃).symm ≪≫ whiskerRightIso ((α_ K χ₂ k).symm ≪≫ whiskerRightIso P k ≪≫
      α_ χ₁ e k) h₃
  rw [← cancel_epi X.hom, ← cancel_mono Y.hom]
  simp only [X, Y, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  calc _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ (t.hom ▷ (L' ≫ χ₃') ≫ (K ≫ F₂) ◁ Q'.hom) ⊗≫
        K ◁ (N₂.hom ▷ k') ⊗≫ ((K ≫ χ₂) ◁ ρ'.hom ≫ P.hom ▷ (k ≫ h₃)) ⊗≫
        𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by bicategory
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ (F₁ ≫ K') ◁ Q'.hom ⊗≫
        ((α_ _ _ _).inv ≫ t.hom ▷ χ₂' ≫ (α_ _ _ _).hom ≫ K ◁ N₂.hom ≫ (α_ _ _ _).inv ≫
          P.hom ▷ h₂) ▷ k' ⊗≫ (χ₁ ≫ e) ◁ ρ'.hom ⊗≫ 𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        rw [← whisker_exchange t.hom Q'.hom, whisker_exchange P.hom ρ'.hom]; bicategory
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ (F₁ ≫ K') ◁ Q'.hom ⊗≫
        (F₁ ◁ P'.hom ≫ (α_ _ _ _).inv ≫ N₁.hom ▷ e' ≫ (α_ _ _ _).hom ≫ χ₁ ◁ ρ.hom ≫
          (α_ _ _ _).inv) ▷ k' ⊗≫ (χ₁ ≫ e) ◁ ρ'.hom ⊗≫ 𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        rw [hθ]
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ t.hom ▷ (L' ≫ χ₃') ⊗≫ K ◁ (t'.hom ▷ χ₃') ⊗≫
        (tens.hom ▷ (F₃ ≫ χ₃') ≫ KL ◁ N₃.hom) ⊗≫ tens.inv ▷ (χ₃ ≫ h₃) ⊗≫
        K ◁ (Q.hom ▷ h₃) ⊗≫ P.hom ▷ (k ≫ h₃) ⊗≫ 𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        refine Eq.trans ?_ (Eq.trans hc ?_) <;> bicategory
    _ = F₁ ◁ (tens'.inv ▷ χ₃') ⊗≫ t.hom ▷ (L' ≫ χ₃') ⊗≫ K ◁ (t'.hom ▷ χ₃') ⊗≫
        (K ≫ L) ◁ N₃.hom ⊗≫ (tens.hom ≫ tens.inv) ▷ (χ₃ ≫ h₃) ⊗≫
        K ◁ (Q.hom ▷ h₃) ⊗≫ P.hom ▷ (k ≫ h₃) ⊗≫ 𝟙 ((χ₁ ≫ e ≫ k) ≫ h₃) := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id, id_whiskerRight]; bicategory

/-- The braiding law is invariant under invertible 2-cells of its edges that commute with its
faces. -/
theorem braidingPrism_of_iso {P Q Ps Qs X1 X2 Y1 Y2 : C}
    {p p' : P ⟶ Q} {q q' : Ps ⟶ Qs} {b1 : P ⟶ Ps} {b2 : Q ⟶ Qs} {x1 : P ⟶ X1} {x2 : Q ⟶ X2}
    {y1 : Ps ⟶ Y1} {y2 : Qs ⟶ Y2} {t t' : X1 ⟶ X2} {s s' : Y1 ⟶ Y2} {h1 : X1 ⟶ Y1}
    {h2 : X2 ⟶ Y2} {u1 : b1 ≫ y1 ≅ x1 ≫ h1} {u2 : b2 ≫ y2 ≅ x2 ≫ h2}
    {P1 : p ≫ x2 ≅ x1 ≫ t} {P1' : p' ≫ x2 ≅ x1 ≫ t'}
    {Q1 : q ≫ y2 ≅ y1 ≫ s} {Q1' : q' ≫ y2 ≅ y1 ≫ s'}
    {n : h1 ≫ s ≅ t ≫ h2} {n' : h1 ≫ s' ≅ t' ≫ h2}
    {B : p ≫ b2 ≅ b1 ≫ q} {B' : p' ≫ b2 ≅ b1 ≫ q'}
    (ep : p ≅ p') (eq : q ≅ q') (et : t ≅ t') (es : s ≅ s')
    (hP : ep.hom ▷ x2 ≫ P1'.hom = P1.hom ≫ x1 ◁ et.hom)
    (hQ : eq.hom ▷ y2 ≫ Q1'.hom = Q1.hom ≫ y1 ◁ es.hom)
    (hn : h1 ◁ es.hom ≫ n'.hom = n.hom ≫ et.hom ▷ h2)
    (hB : ep.hom ▷ b2 ≫ B'.hom = B.hom ≫ b1 ◁ eq.hom)
    (h : p ◁ u2.hom ≫ (α_ _ _ _).inv ≫ P1.hom ▷ h2 ≫ (α_ _ _ _).hom ≫ x1 ◁ n.inv =
      (α_ _ _ _).inv ≫ B.hom ▷ y2 ≫ (α_ _ _ _).hom ≫ b1 ◁ Q1.hom ≫ (α_ _ _ _).inv ≫
        u1.hom ▷ s ≫ (α_ _ _ _).hom) :
    p' ◁ u2.hom ≫ (α_ _ _ _).inv ≫ P1'.hom ▷ h2 ≫ (α_ _ _ _).hom ≫ x1 ◁ n'.inv =
      (α_ _ _ _).inv ≫ B'.hom ▷ y2 ≫ (α_ _ _ _).hom ≫ b1 ◁ Q1'.hom ≫ (α_ _ _ _).inv ≫
        u1.hom ▷ s' ≫ (α_ _ _ _).hom := by
  have hn' : et.hom ▷ h2 ≫ n'.inv = n.inv ≫ h1 ◁ es.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  rw [← cancel_epi (ep.hom ▷ (b2 ≫ y2))]
  calc _ = 𝟙 _ ⊗≫ (ep.hom ▷ (b2 ≫ y2) ≫ p' ◁ u2.hom) ⊗≫ P1'.hom ▷ h2 ⊗≫ x1 ◁ n'.inv := by
        bicategory
    _ = 𝟙 _ ⊗≫ p ◁ u2.hom ⊗≫ (ep.hom ▷ x2 ≫ P1'.hom) ▷ h2 ⊗≫ x1 ◁ n'.inv := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ p ◁ u2.hom ⊗≫ P1.hom ▷ h2 ⊗≫ x1 ◁ (et.hom ▷ h2 ≫ n'.inv) := by
        rw [hP]; bicategory
    _ = 𝟙 _ ⊗≫ (p ◁ u2.hom ≫ (α_ _ _ _).inv ≫ P1.hom ▷ h2 ≫ (α_ _ _ _).hom ≫ x1 ◁ n.inv) ⊗≫
        x1 ◁ h1 ◁ es.hom := by rw [hn']; bicategory
    _ = 𝟙 _ ⊗≫ B.hom ▷ y2 ⊗≫ b1 ◁ Q1.hom ⊗≫ (u1.hom ▷ s ≫ (x1 ≫ h1) ◁ es.hom) ⊗≫
        𝟙 (x1 ≫ h1 ≫ s') := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ B.hom ▷ y2 ⊗≫ b1 ◁ (Q1.hom ≫ y1 ◁ es.hom) ⊗≫ u1.hom ▷ s' ⊗≫
        𝟙 (x1 ≫ h1 ≫ s') := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (B.hom ≫ b1 ◁ eq.hom) ▷ y2 ⊗≫ b1 ◁ Q1'.hom ⊗≫ u1.hom ▷ s' ⊗≫
        𝟙 (x1 ≫ h1 ≫ s') := by rw [← hQ]; bicategory
    _ = _ := by rw [← hB]; bicategory

/-- If the braiding law holds for a composite and for its first factor, then it holds for the
second factor, whiskered by the edge `p1` of the first. -/
theorem braidingPrism_of_comp {P Q R Ps Qs Rs X1 X2 X3 Y1 Y2 Y3 : C}
    {p1 : P ⟶ Q} {p2 : Q ⟶ R} {pc : P ⟶ R} {q1 : Ps ⟶ Qs} {q2 : Qs ⟶ Rs} {qc : Ps ⟶ Rs}
    {b1 : P ⟶ Ps} {b2 : Q ⟶ Qs} {b3 : R ⟶ Rs} {x1 : P ⟶ X1} {x2 : Q ⟶ X2} {x3 : R ⟶ X3}
    {y1 : Ps ⟶ Y1} {y2 : Qs ⟶ Y2} {y3 : Rs ⟶ Y3} {t : X1 ⟶ X2} {t' : X2 ⟶ X3}
    {s : Y1 ⟶ Y2} {s' : Y2 ⟶ Y3} {h1 : X1 ⟶ Y1} {h2 : X2 ⟶ Y2} {h3 : X3 ⟶ Y3}
    {τ : p1 ≫ p2 ≅ pc} {τs : q1 ≫ q2 ≅ qc}
    {u1 : b1 ≫ y1 ≅ x1 ≫ h1} {u2 : b2 ≫ y2 ≅ x2 ≫ h2} {u3 : b3 ≫ y3 ≅ x3 ≫ h3}
    {P1 : p1 ≫ x2 ≅ x1 ≫ t} {P2 : p2 ≫ x3 ≅ x2 ≫ t'}
    {Q1 : q1 ≫ y2 ≅ y1 ≫ s} {Q2 : q2 ≫ y3 ≅ y2 ≫ s'}
    {n1 : h1 ≫ s ≅ t ≫ h2} {n2 : h2 ≫ s' ≅ t' ≫ h3}
    {B1 : p1 ≫ b2 ≅ b1 ≫ q1} {B2 : p2 ≫ b3 ≅ b2 ≫ q2} {N : h1 ≫ s ≫ s' ≅ (t ≫ t') ≫ h3}
    (hN : N.inv = (α_ _ _ _).hom ≫ t ◁ n2.inv ≫ (α_ _ _ _).inv ≫ n1.inv ▷ s' ≫ (α_ _ _ _).hom)
    (hθ : p1 ◁ u2.hom ≫ (α_ _ _ _).inv ≫ P1.hom ▷ h2 ≫ (α_ _ _ _).hom ≫ x1 ◁ n1.inv =
      (α_ _ _ _).inv ≫ B1.hom ▷ y2 ≫ (α_ _ _ _).hom ≫ b1 ◁ Q1.hom ≫ (α_ _ _ _).inv ≫
        u1.hom ▷ s ≫ (α_ _ _ _).hom)
    (hc : pc ◁ u3.hom ≫ (α_ _ _ _).inv ≫
        (τ.inv ▷ x3 ≫ (α_ _ _ _).hom ≫ p1 ◁ P2.hom ≫ (α_ _ _ _).inv ≫ P1.hom ▷ t' ≫
          (α_ _ _ _).hom) ▷ h3 ≫ (α_ _ _ _).hom ≫
        x1 ◁ N.inv =
      (α_ _ _ _).inv ≫ (τ.inv ▷ b3 ≫ (α_ _ _ _).hom ≫ p1 ◁ B2.hom ≫ (α_ _ _ _).inv ≫
          B1.hom ▷ q2 ≫ (α_ _ _ _).hom ≫ b1 ◁ τs.hom) ▷ y3 ≫ (α_ _ _ _).hom ≫
        b1 ◁ (τs.inv ▷ y3 ≫ (α_ _ _ _).hom ≫ q1 ◁ Q2.hom ≫ (α_ _ _ _).inv ≫ Q1.hom ▷ s' ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ u1.hom ▷ (s ≫ s') ≫ (α_ _ _ _).hom)
    (hinj : ∀ {x y : Q ⟶ Y3} (a b : x ⟶ y), p1 ◁ a = p1 ◁ b → a = b) :
    p2 ◁ u3.hom ≫ (α_ _ _ _).inv ≫ P2.hom ▷ h3 ≫ (α_ _ _ _).hom ≫ x2 ◁ n2.inv =
      (α_ _ _ _).inv ≫ B2.hom ▷ y3 ≫ (α_ _ _ _).hom ≫ b2 ◁ Q2.hom ≫ (α_ _ _ _).inv ≫
        u2.hom ▷ s' ≫ (α_ _ _ _).hom := by
  rw [hN] at hc
  apply hinj
  let X : pc ≫ b3 ≫ y3 ≅ p1 ≫ p2 ≫ b3 ≫ y3 :=
    whiskerRightIso τ.symm (b3 ≫ y3) ≪≫ α_ p1 p2 (b3 ≫ y3)
  let Y : p1 ≫ x2 ≫ h2 ≫ s' ≅ x1 ≫ h1 ≫ s ≫ s' :=
    (α_ p1 x2 (h2 ≫ s')).symm ≪≫ whiskerRightIso P1 (h2 ≫ s') ≪≫ α_ x1 t (h2 ≫ s') ≪≫
      whiskerLeftIso x1 ((α_ t h2 s').symm ≪≫ whiskerRightIso n1.symm s' ≪≫ α_ h1 s s')
  rw [← cancel_epi X.hom, ← cancel_mono Y.hom]
  simp only [X, Y, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  calc _ = 𝟙 _ ⊗≫ τ.inv ▷ (b3 ≫ y3) ⊗≫ (p1 ≫ p2) ◁ u3.hom ⊗≫ p1 ◁ P2.hom ▷ h3 ⊗≫
          ((p1 ≫ x2) ◁ n2.inv ≫ P1.hom ▷ (h2 ≫ s')) ⊗≫ x1 ◁ n1.inv ▷ s' ⊗≫
          𝟙 (x1 ≫ h1 ≫ s ≫ s') := by
        bicategory
    _ = 𝟙 _ ⊗≫ (τ.inv ▷ (b3 ≫ y3) ≫ (p1 ≫ p2) ◁ u3.hom) ⊗≫ p1 ◁ P2.hom ▷ h3 ⊗≫
          P1.hom ▷ (t' ≫ h3) ⊗≫ x1 ◁ t ◁ n2.inv ⊗≫ x1 ◁ n1.inv ▷ s' ⊗≫
          𝟙 (x1 ≫ h1 ≫ s ≫ s') := by
        rw [whisker_exchange P1.hom n2.inv]; bicategory
    _ = 𝟙 _ ⊗≫ τ.inv ▷ (b3 ≫ y3) ⊗≫ p1 ◁ B2.hom ▷ y3 ⊗≫ B1.hom ▷ q2 ▷ y3 ⊗≫
          b1 ◁ ((τs.hom ≫ τs.inv) ▷ y3) ⊗≫ b1 ◁ q1 ◁ Q2.hom ⊗≫ b1 ◁ Q1.hom ▷ s' ⊗≫
          u1.hom ▷ s ▷ s' ⊗≫ 𝟙 (x1 ≫ h1 ≫ s ≫ s') := by
        rw [← whisker_exchange τ.inv]
        refine Eq.trans ?_ (Eq.trans hc ?_) <;> bicategory
    _ = 𝟙 _ ⊗≫ τ.inv ▷ (b3 ≫ y3) ⊗≫ p1 ◁ B2.hom ▷ y3 ⊗≫
          (B1.hom ▷ (q2 ≫ y3) ≫ (b1 ≫ q1) ◁ Q2.hom) ⊗≫ b1 ◁ Q1.hom ▷ s' ⊗≫
          u1.hom ▷ s ▷ s' ⊗≫ 𝟙 (x1 ≫ h1 ≫ s ≫ s') := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫ τ.inv ▷ (b3 ≫ y3) ⊗≫ p1 ◁ B2.hom ▷ y3 ⊗≫ (p1 ≫ b2) ◁ Q2.hom ⊗≫
          ((α_ p1 b2 y2).inv ≫ B1.hom ▷ y2 ≫ (α_ b1 q1 y2).hom ≫ b1 ◁ Q1.hom ≫
            (α_ b1 y1 s).inv ≫ u1.hom ▷ s ≫ (α_ x1 h1 s).hom) ▷ s' ⊗≫
          𝟙 (x1 ≫ h1 ≫ s ≫ s') := by
        rw [← whisker_exchange B1.hom]; bicategory
    _ = _ := by rw [← hθ]; bicategory

end SymBicatGeneral
