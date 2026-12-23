/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Relation
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveSlabs

/-!
# The values of the drawings of the pattern `{1, 4}`

Slab values along a chain of rows from the bottom to the top compose.  For the shapes of the two
drawings of the pattern `{1, 4}`, in both signs, an identity of the composites of their coupons
passes to the values of the drawings.

## Main definitions

* `RibbonGraphB.Diagram.IsRowChain`: rows from the bottom to the top with levels between.

## Main results

* `RibbonGraphB.Diagram.IsRowChain.trans`: composition along a chain.
* `DefectTQFT.SurgeryHQFT.oneFour_presentedVal`,
  `DefectTQFT.SurgeryHQFT.oneFour_presentedVal_opposite`: the relation of the values.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **A chain of rows**: from the bottom to the top, increasing, with the inner ones at levels. -/
structure IsRowChain {n : ℕ} (D : Diagram A B) (L : Set ℝ) (R : Fin (n + 1) → D.Row) : Prop where
  bottom : (R 0).height = 0
  top : (R (Fin.last n)).height = 1
  levels : ∀ i, i ≠ 0 → i ≠ Fin.last n → (R i).height ∈ L
  strictMono : StrictMono fun i => (R i).height
  subset : L ⊆ Ioo 0 1

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {D : Diagram A B} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {n : ℕ}
  {R : Fin (n + 1) → D.Row}

/-- **Slab values compose along a chain.** -/
theorem IsRowChain.trans (h : D.IsRowChain L R) {i j k : Fin (n + 1)} {u v w : List (C × Bool)}
    {hu : (R i).word = u} {hv : (R j).word = v} {hw : (R k).word = w}
    {f : listObj signedObj u ⟶ listObj signedObj v} {g : listObj signedObj v ⟶ listObj signedObj w}
    (hf : HasSlabValue hθ D W L (R i) (R j)
      ((castIso signedObj hu).hom ≫ f ≫ (castIso signedObj hv).inv))
    (hg : HasSlabValue hθ D W L (R j) (R k)
      ((castIso signedObj hv).hom ≫ g ≫ (castIso signedObj hw).inv))
    (hij : i < j) (hjk : j < k) :
    HasSlabValue hθ D W L (R i) (R k)
      ((castIso signedObj hu).hom ≫ (f ≫ g) ≫ (castIso signedObj hw).inv) := by
  have hne : ∀ l, l ≠ Fin.last n → (R l).height ∈ insert 0 L := fun l hl => by
    by_cases h0 : l = 0
    · exact Or.inl (h0 ▸ h.bottom)
    · exact Or.inr (h.levels l h0 hl)
  have hj0 : j ≠ 0 := ((Fin.zero_le i).trans_lt hij).ne'
  refine hf.trans_of_words hg
    (h.levels j hj0 (hjk.trans_le (Fin.le_last k)).ne)
    (hne i (hij.trans_le (Fin.le_last j)).ne) ?_ h.subset (h.strictMono hij) (h.strictMono hjk)
  by_cases hk : k = Fin.last n
  · exact Or.inl (hk ▸ h.top)
  · exact Or.inr (h.levels k ((Fin.zero_le j).trans_lt hjk).ne' hk)

end RibbonGraphB.Diagram

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {X Y : Boundary C} (hX : X.IsCentred)
  (hY : Y.IsCentred) {D D' : Diagram X Y} {W W' : Finset (ℝ × ℝ)} {L L' : Set ℝ}
  {A B E F G Q S T V Z : C} {d : k}

/-- **The values of the drawings of `{1, 4}`**: coupons and three crossings, and three coupons. -/
theorem oneFour_presentedVal (hD : D.IsLevelled W L) (hD' : D'.IsLevelled W' L')
    {R : Fin 6 → D.Row} (hR : D.IsRowChain L R) {R' : Fin 4 → D'.Row} (hR' : D'.IsRowChain L' R')
    {u₁ : F ⊗ Q ⟶ B ⊗ Z} {u₂ : A ⊗ B ⟶ E ⊗ V} {t₁ : A ⊗ F ⟶ G ⊗ S} {t₂ : S ⊗ Q ⟶ T ⊗ V}
    {t₃ : G ⊗ T ⟶ E ⊗ Z}
    (e₀ : (R 0).word = [(A, true), (F, true), (Q, true)])
    (e₁ : (R 1).word = [(A, true), (B, true), (Z, true)])
    (e₂ : (R 2).word = [(A, true), (Z, true), (B, true)])
    (e₃ : (R 3).word = [(Z, true), (A, true), (B, true)])
    (e₄ : (R 4).word = [(Z, true), (E, true), (V, true)])
    (e₅ : (R 5).word = [(E, true), (Z, true), (V, true)])
    (h₁ : Diagram.HasSlabValue hθ D W L (R 0) (R 1) ((castIso signedObj e₀).hom ≫
      couponSlab [(A, true)] [(F, true), (Q, true)] [(B, true), (Z, true)] [] u₁ ≫
        (castIso signedObj e₁).inv))
    (h₂ : Diagram.HasSlabValue hθ D W L (R 1) (R 2) ((castIso signedObj e₁).hom ≫
      crossSlab [(A, true)] false (B, true) (Z, true) [] ≫ (castIso signedObj e₂).inv))
    (h₃ : Diagram.HasSlabValue hθ D W L (R 2) (R 3) ((castIso signedObj e₂).hom ≫
      crossSlab [] false (A, true) (Z, true) [(B, true)] ≫ (castIso signedObj e₃).inv))
    (h₄ : Diagram.HasSlabValue hθ D W L (R 3) (R 4) ((castIso signedObj e₃).hom ≫
      couponSlab [(Z, true)] [(A, true), (B, true)] [(E, true), (V, true)] [] u₂ ≫
        (castIso signedObj e₄).inv))
    (h₅ : Diagram.HasSlabValue hθ D W L (R 4) (R 5) ((castIso signedObj e₄).hom ≫
      crossSlab [] true (Z, true) (E, true) [(V, true)] ≫ (castIso signedObj e₅).inv))
    (e₀' : (R' 0).word = [(A, true), (F, true), (Q, true)])
    (e₁' : (R' 1).word = [(G, true), (S, true), (Q, true)])
    (e₂' : (R' 2).word = [(G, true), (T, true), (V, true)])
    (e₃' : (R' 3).word = [(E, true), (Z, true), (V, true)])
    (k₁ : Diagram.HasSlabValue hθ D' W' L' (R' 0) (R' 1) ((castIso signedObj e₀').hom ≫
      couponSlab [] [(A, true), (F, true)] [(G, true), (S, true)] [(Q, true)] t₁ ≫
        (castIso signedObj e₁').inv))
    (k₂ : Diagram.HasSlabValue hθ D' W' L' (R' 1) (R' 2) ((castIso signedObj e₁').hom ≫
      couponSlab [(G, true)] [(S, true), (Q, true)] [(T, true), (V, true)] [] t₂ ≫
        (castIso signedObj e₂').inv))
    (k₃ : Diagram.HasSlabValue hθ D' W' L' (R' 2) (R' 3) ((castIso signedObj e₂').hom ≫
      couponSlab [] [(G, true), (T, true)] [(E, true), (Z, true)] [(V, true)] t₃ ≫
        (castIso signedObj e₃').inv))
    (h : (α_ A F Q).inv ≫ t₁ ▷ Q ≫ (α_ _ _ _).hom ≫ G ◁ t₂ ≫ (α_ _ _ _).inv ≫ t₃ ▷ V ≫
        (α_ _ _ _).hom =
      d • (A ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ Z ≫ (α_ _ _ _).hom ≫ E ◁ (β_ Z V).inv)) :
    D'.presentedVal hθ hX hY = d • D.presentedVal hθ hX hY := by
  have h12 := hR.trans h₁ h₂ (by decide) (by decide)
  have h13 := hR.trans h12 h₃ (by decide) (by decide)
  have h14 := hR.trans h13 h₄ (by decide) (by decide)
  have h15 := hR.trans h14 h₅ (by decide) (by decide)
  have k12 := hR'.trans k₁ k₂ (by decide) (by decide)
  have k13 := hR'.trans k12 k₃ (by decide) (by decide)
  have hrel := oneFour_slabs h
  rw [← oneFour_two_slabs] at hrel
  refine Diagram.presentedVal_smul_of_slabValues hθ hX hY hD hD' hR.bottom hR.top hR'.bottom hR'.top
    e₀ e₅ e₀' e₃' h15 k13 ?_
  simpa only [Category.assoc] using hrel

/-- **The values of the drawings of `{1, 4}`** with the signs changed. -/
theorem oneFour_presentedVal_opposite (hD : D.IsLevelled W L) (hD' : D'.IsLevelled W' L')
    {R : Fin 6 → D.Row} (hR : D.IsRowChain L R) {R' : Fin 4 → D'.Row} (hR' : D'.IsRowChain L' R')
    {u₁ : E ⊗ V ⟶ A ⊗ B} {u₂ : B ⊗ Z ⟶ F ⊗ Q} {t₁ : E ⊗ Z ⟶ G ⊗ T} {t₂ : T ⊗ V ⟶ S ⊗ Q}
    {t₃ : G ⊗ S ⟶ A ⊗ F}
    (e₀ : (R 0).word = [(E, true), (Z, true), (V, true)])
    (e₁ : (R 1).word = [(Z, true), (E, true), (V, true)])
    (e₂ : (R 2).word = [(Z, true), (A, true), (B, true)])
    (e₃ : (R 3).word = [(A, true), (Z, true), (B, true)])
    (e₄ : (R 4).word = [(A, true), (B, true), (Z, true)])
    (e₅ : (R 5).word = [(A, true), (F, true), (Q, true)])
    (h₁ : Diagram.HasSlabValue hθ D W L (R 0) (R 1) ((castIso signedObj e₀).hom ≫
      crossSlab [] false (E, true) (Z, true) [(V, true)] ≫ (castIso signedObj e₁).inv))
    (h₂ : Diagram.HasSlabValue hθ D W L (R 1) (R 2) ((castIso signedObj e₁).hom ≫
      couponSlab [(Z, true)] [(E, true), (V, true)] [(A, true), (B, true)] [] u₁ ≫
        (castIso signedObj e₂).inv))
    (h₃ : Diagram.HasSlabValue hθ D W L (R 2) (R 3) ((castIso signedObj e₂).hom ≫
      crossSlab [] true (Z, true) (A, true) [(B, true)] ≫ (castIso signedObj e₃).inv))
    (h₄ : Diagram.HasSlabValue hθ D W L (R 3) (R 4) ((castIso signedObj e₃).hom ≫
      crossSlab [(A, true)] true (Z, true) (B, true) [] ≫ (castIso signedObj e₄).inv))
    (h₅ : Diagram.HasSlabValue hθ D W L (R 4) (R 5) ((castIso signedObj e₄).hom ≫
      couponSlab [(A, true)] [(B, true), (Z, true)] [(F, true), (Q, true)] [] u₂ ≫
        (castIso signedObj e₅).inv))
    (e₀' : (R' 0).word = [(E, true), (Z, true), (V, true)])
    (e₁' : (R' 1).word = [(G, true), (T, true), (V, true)])
    (e₂' : (R' 2).word = [(G, true), (S, true), (Q, true)])
    (e₃' : (R' 3).word = [(A, true), (F, true), (Q, true)])
    (k₁ : Diagram.HasSlabValue hθ D' W' L' (R' 0) (R' 1) ((castIso signedObj e₀').hom ≫
      couponSlab [] [(E, true), (Z, true)] [(G, true), (T, true)] [(V, true)] t₁ ≫
        (castIso signedObj e₁').inv))
    (k₂ : Diagram.HasSlabValue hθ D' W' L' (R' 1) (R' 2) ((castIso signedObj e₁').hom ≫
      couponSlab [(G, true)] [(T, true), (V, true)] [(S, true), (Q, true)] [] t₂ ≫
        (castIso signedObj e₂').inv))
    (k₃ : Diagram.HasSlabValue hθ D' W' L' (R' 2) (R' 3) ((castIso signedObj e₂').hom ≫
      couponSlab [] [(G, true), (S, true)] [(A, true), (F, true)] [(Q, true)] t₃ ≫
        (castIso signedObj e₃').inv))
    (h : (α_ E Z V).inv ≫ t₁ ▷ V ≫ (α_ _ _ _).hom ≫ G ◁ t₂ ≫ (α_ _ _ _).inv ≫ t₃ ▷ Q ≫
        (α_ _ _ _).hom =
      d • (E ◁ (β_ Z V).hom ≫ (α_ _ _ _).inv ≫ u₁ ▷ Z ≫ (α_ _ _ _).hom ≫ A ◁ u₂)) :
    D'.presentedVal hθ hX hY = d • D.presentedVal hθ hX hY := by
  have h12 := hR.trans h₁ h₂ (by decide) (by decide)
  have h13 := hR.trans h12 h₃ (by decide) (by decide)
  have h14 := hR.trans h13 h₄ (by decide) (by decide)
  have h15 := hR.trans h14 h₅ (by decide) (by decide)
  have k12 := hR'.trans k₁ k₂ (by decide) (by decide)
  have k13 := hR'.trans k12 k₃ (by decide) (by decide)
  have hrel := oneFour_slabs_opposite h
  rw [← oneFour_two_slabs_opposite] at hrel
  refine Diagram.presentedVal_smul_of_slabValues hθ hX hY hD hD' hR.bottom hR.top hR'.bottom hR'.top
    e₀ e₅ e₀' e₃' h15 k13 ?_
  simpa only [Category.assoc] using hrel

end DefectTQFT.SurgeryHQFT

end
