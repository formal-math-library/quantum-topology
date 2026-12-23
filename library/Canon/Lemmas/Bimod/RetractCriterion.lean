import Canon.Lemmas.Bimod.Splitting

/-!
# A criterion for a tensor product of bimodules to be a retract of a bimodule

Let `M`, `N`, `W` be bimodules over an algebra `A` of a monoidal category. A morphism
`j : M.X ⊗ N.X ⟶ W.X` that identifies the two actions of `A` in the middle and commutes with
the outer actions factors through a morphism of bimodules `M ⊗_A N ⟶ W`
(`BimodCatB.descHom`); a morphism `r : W.X ⟶ M.X ⊗ N.X` whose composite with the projection
onto `M ⊗_A N` commutes with the actions is a morphism of bimodules `W ⟶ M ⊗_A N`
(`BimodCatB.homOfπ`); and if `j ≫ r` followed by the projection is the projection, then
`M ⊗_A N` is a retract of `W` (`BimodCatB.nonempty_retract_tensor`).
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace BimodCatB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Mon C}
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A morphism out of `M.X ⊗ N.X` that identifies the two actions of `A` in the middle and
commutes with the outer actions induces a morphism of bimodules out of `M ⊗_A N`. -/
noncomputable def descHom (M N W : BimodCatB A) (j : M.X ⊗ N.X ⟶ W.X)
    (hbal : M.actRight ▷ N.X ≫ j = (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ j)
    (hl : (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ j = A.X ◁ j ≫ W.actLeft)
    (hr : (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫ j = j ▷ A.X ≫ W.actRight) :
    M ⊗ N ⟶ W where
  hom := desc M N j hbal
  left_act_hom := by
    rw [← cancel_epi (A.X ◁ π M N), whiskerLeft_π_actLeft_assoc, π_desc,
      ← whiskerLeft_comp_assoc, π_desc, hl]
  right_act_hom := by
    rw [← cancel_epi (π M N ▷ A.X), π_whiskerRight_actRight_assoc, π_desc,
      ← comp_whiskerRight_assoc, π_desc, hr]

/-- The morphism of bimodules out of a tensor product induced by a balanced morphism restricts
to that morphism along the projection. -/
@[reassoc (attr := simp)]
theorem π_descHom_hom (M N W : BimodCatB A) (j : M.X ⊗ N.X ⟶ W.X)
    (hbal : M.actRight ▷ N.X ≫ j = (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ j)
    (hl : (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ j = A.X ◁ j ≫ W.actLeft)
    (hr : (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫ j = j ▷ A.X ≫ W.actRight) :
    π M N ≫ (descHom M N W j hbal hl hr).hom = j :=
  π_desc M N j hbal

/-- A morphism `r : W.X ⟶ M.X ⊗ N.X` whose composite with the projection onto `M ⊗_A N`
commutes with the actions of `A` gives a morphism of bimodules `W ⟶ M ⊗_A N`. -/
noncomputable def homOfπ (M N W : BimodCatB A) (r : W.X ⟶ M.X ⊗ N.X)
    (hl : A.X ◁ r ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ π M N = W.actLeft ≫ r ≫ π M N)
    (hr : r ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫ π M N =
      W.actRight ≫ r ≫ π M N) : W ⟶ M ⊗ N where
  hom := r ≫ π M N
  left_act_hom := by
    rw [← hl, MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_π_actLeft]
  right_act_hom := by
    rw [← hr, comp_whiskerRight, Category.assoc, π_whiskerRight_actRight]

/-- **The retract criterion.** If `j : M.X ⊗ N.X ⟶ W.X` identifies the two middle actions
and commutes with the outer ones, `r : W.X ⟶ M.X ⊗ N.X` commutes with the actions after
projection onto `M ⊗_A N`, and `j ≫ r` followed by the projection is the projection, then
`M ⊗_A N` is a retract of `W` in the category of bimodules. -/
theorem nonempty_retract_tensor (M N W : BimodCatB A) (j : M.X ⊗ N.X ⟶ W.X)
    (hbal : M.actRight ▷ N.X ≫ j = (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ j)
    (hjl : (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ j = A.X ◁ j ≫ W.actLeft)
    (hjr : (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫ j = j ▷ A.X ≫ W.actRight)
    (r : W.X ⟶ M.X ⊗ N.X)
    (hrl : A.X ◁ r ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ π M N = W.actLeft ≫ r ≫ π M N)
    (hrr : r ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫ π M N =
      W.actRight ≫ r ≫ π M N)
    (h : j ≫ r ≫ π M N = π M N) : Nonempty (Retract (M ⊗ N) W) :=
  ⟨{ i := descHom M N W j hbal hjl hjr
     r := homOfπ M N W r hrl hrr
     retract := by
       apply Bimod.hom_ext
       rw [← cancel_epi (π M N)]
       change π M N ≫ (descHom M N W j hbal hjl hjr).hom ≫ r ≫ π M N = π M N ≫ 𝟙 _
       rw [π_descHom_hom_assoc, h, Category.comp_id] }⟩

section Splitting

variable (b : 𝟙_ C ⟶ A.X ⊗ A.X)
  (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
    (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `m ↦ ∑ m b' ⊗ b''` commutes with the left actions of `A`:
`∑ (a m) b' ⊗ b'' = ∑ a (m b') ⊗ b''`. -/
private theorem actLeft_coactRight (M : BimodCatB A) :
    M.actLeft ≫ coactRight b M =
      A.X ◁ coactRight b M ≫ (α_ A.X M.X A.X).inv ≫ M.actLeft ▷ A.X := by
  have h := BimodCatB.middle_assoc M
  calc M.actLeft ≫ coactRight b M
      = (ρ_ (A.X ⊗ M.X)).inv ≫ (M.actLeft ▷ 𝟙_ C ≫ M.X ◁ b) ≫ (α_ M.X A.X A.X).inv ≫
          M.actRight ▷ A.X := by
        simp only [coactRight]
        monoidal
    _ = (ρ_ (A.X ⊗ M.X)).inv ≫ ((A.X ⊗ M.X) ◁ b ≫ M.actLeft ▷ (A.X ⊗ A.X)) ≫
          (α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X := by
        rw [whisker_exchange]
    _ = (ρ_ (A.X ⊗ M.X)).inv ≫ (A.X ⊗ M.X) ◁ b ≫ (α_ (A.X ⊗ M.X) A.X A.X).inv ≫
          (M.actLeft ▷ A.X ≫ M.actRight) ▷ A.X := by
        monoidal
    _ = (ρ_ (A.X ⊗ M.X)).inv ≫ (A.X ⊗ M.X) ◁ b ≫ (α_ (A.X ⊗ M.X) A.X A.X).inv ≫
          ((α_ A.X M.X A.X).hom ≫ A.X ◁ M.actRight ≫ M.actLeft) ▷ A.X := by
        rw [h]
    _ = A.X ◁ coactRight b M ≫ (α_ A.X M.X A.X).inv ≫ M.actLeft ▷ A.X := by
        simp only [coactRight]
        monoidal

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` commutes with the left actions of `A`. -/
theorem actLeft_splitAux (M N : BimodCatB A) :
    (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ splitAux b M N =
      A.X ◁ splitAux b M N ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X := by
  calc (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ splitAux b M N
      = (α_ A.X M.X N.X).inv ≫ (M.actLeft ≫ coactRight b M) ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫
          M.X ◁ N.actLeft := by
        simp only [splitAux]
        monoidal
    _ = (α_ A.X M.X N.X).inv ≫
          (A.X ◁ coactRight b M ≫ (α_ A.X M.X A.X).inv ≫ M.actLeft ▷ A.X) ▷ N.X ≫
          (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        rw [actLeft_coactRight]
    _ = A.X ◁ (coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom) ≫ (α_ A.X M.X (A.X ⊗ N.X)).inv ≫
          (M.actLeft ▷ (A.X ⊗ N.X) ≫ M.X ◁ N.actLeft) := by
        monoidal
    _ = A.X ◁ (coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom) ≫ (α_ A.X M.X (A.X ⊗ N.X)).inv ≫
          ((A.X ⊗ M.X) ◁ N.actLeft ≫ M.actLeft ▷ N.X) := by
        rw [whisker_exchange]
    _ = A.X ◁ splitAux b M N ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X := by
        simp only [splitAux]
        monoidal

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` commutes with the right actions of `A`. -/
theorem actRight_splitAux (M N : BimodCatB A) :
    (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫ splitAux b M N =
      splitAux b M N ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight := by
  have h : A.X ◁ N.actRight ≫ N.actLeft =
      (α_ A.X N.X A.X).inv ≫ N.actLeft ▷ A.X ≫ N.actRight := by
    rw [BimodCatB.middle_assoc, Iso.inv_hom_id_assoc]
  calc (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫ splitAux b M N
      = (α_ M.X N.X A.X).hom ≫ (M.X ◁ N.actRight ≫ coactRight b M ▷ N.X) ≫
          (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        simp only [splitAux, Category.assoc]
    _ = (α_ M.X N.X A.X).hom ≫ (coactRight b M ▷ (N.X ⊗ A.X) ≫ (M.X ⊗ A.X) ◁ N.actRight) ≫
          (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        rw [whisker_exchange]
    _ = (coactRight b M ▷ N.X) ▷ A.X ≫ (α_ (M.X ⊗ A.X) N.X A.X).hom ≫
          (α_ M.X A.X (N.X ⊗ A.X)).hom ≫ M.X ◁ (A.X ◁ N.actRight ≫ N.actLeft) := by
        monoidal
    _ = (coactRight b M ▷ N.X) ▷ A.X ≫ (α_ (M.X ⊗ A.X) N.X A.X).hom ≫
          (α_ M.X A.X (N.X ⊗ A.X)).hom ≫
          M.X ◁ ((α_ A.X N.X A.X).inv ≫ N.actLeft ▷ A.X ≫ N.actRight) := by
        rw [h]
    _ = splitAux b M N ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight := by
        simp only [splitAux]
        monoidal

/-- The section of the projection onto `M ⊗_A N` commutes with the left actions of `A`. -/
theorem actLeft_splitting (M N : BimodCatB A) :
    (M ⊗ N : BimodCatB A).actLeft ≫ splitting b hc M N =
      A.X ◁ splitting b hc M N ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X := by
  rw [← cancel_epi (A.X ◁ π M N), whiskerLeft_π_actLeft_assoc, π_splitting,
    ← whiskerLeft_comp_assoc, π_splitting, actLeft_splitAux]

/-- The section of the projection onto `M ⊗_A N` commutes with the right actions of `A`. -/
theorem actRight_splitting (M N : BimodCatB A) :
    (M ⊗ N : BimodCatB A).actRight ≫ splitting b hc M N =
      splitting b hc M N ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight := by
  rw [← cancel_epi (π M N ▷ A.X), π_whiskerRight_actRight_assoc, π_splitting,
    ← comp_whiskerRight_assoc, π_splitting, actRight_splitAux]

end Splitting

end BimodCatB
