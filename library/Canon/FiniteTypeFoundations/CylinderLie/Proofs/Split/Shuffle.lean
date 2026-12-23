/-
The word of crossings which interleaves two rows of arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.PairTwists

/-!
# Two rows of arcs interleaved

The legs of two rows of arcs, one row after the other, are interleaved as pairs of parallel legs by
crossings each of which joins the two rows.  On bands this word is the shuffle of the rows.

## Main definitions

* `FiniteTypeFoundations.shuffleWord`: the word.

## Main results

* `FiniteTypeFoundations.crossTo_block`: two blocks crossed among further bands.
* `FiniteTypeFoundations.crossTo_shuffleWord`: the word on the bands.
-/

open CategoryTheory MonoidalCategory Braid
open TangleB TangleB.RibbonCat
open FiniteTypeFoundations.LinkedRings

universe u₁ u₂

noncomputable section

namespace FiniteTypeFoundations

/-- The word which interleaves two rows of `m` arcs. -/
def shuffleWord : ℕ → List (ℕ × Bool)
  | 0 => []
  | m + 1 => shiftBy 2 (blockWord false (2 * m) 2) ++ shiftBy 1 (blockWord false 1 2) ++
      shiftBy 4 (shuffleWord m)

theorem shiftBy_shiftBy (a b : ℕ) (w : List (ℕ × Bool)) :
    shiftBy a (shiftBy b w) = shiftBy (a + b) w := by
  simp [shiftBy, Function.comp_def, Nat.add_left_comm, Nat.add_comm]

theorem shiftBy_append (a : ℕ) (w w' : List (ℕ × Bool)) :
    shiftBy a (w ++ w') = shiftBy a w ++ shiftBy a w' := List.map_append

section Bands

variable {C : Type u₁} [Category.{u₂} C] [MonoidalCategory C] [BraidedCategory C]

/-- Words one after the other. -/
theorem crossTo_comp {w w' : List (ℕ × Bool)} {L M N : List C} {f : prodList L ⟶ prodList M}
    {h : prodList M ⟶ prodList N} (hw : crossTo w L = ⟨M, f⟩) (hw' : crossTo w' M = ⟨N, h⟩) :
    crossTo (w ++ w') L = ⟨N, f ≫ h⟩ := by
  rw [crossTo_append]
  exact (congrArg (fun y : Σ M' : List C, prodList L ⟶ prodList M' =>
    afterTo y.2 (crossTo w' y.1)) hw).trans (congrArg (afterTo f) hw')

/-- A word between equal lists. -/
theorem crossTo_ofEq {w : List (ℕ × Bool)} {L L' M M' : List C} (hL : L = L') (hM : M' = M)
    {f : prodList L' ⟶ prodList M'} (h : crossTo w L' = ⟨M', f⟩) :
    crossTo w L = ⟨M, eqToHom (congrArg prodList hL) ≫ f ≫ eqToHom (congrArg prodList hM)⟩ := by
  subst hL hM
  simpa using h

/-- The shuffle of one arc more. -/
theorem shuffleArcs_succ (s s' : C) (m : ℕ) :
    shuffleArcs s s' (m + 1) =
      ((α_ (s ⊗ s') (arcsObj s s' m) _).hom ≫
        (s ⊗ s') ◁ ((α_ _ _ _).inv ≫
          (β_ (s ⊗ s') (arcsObj s s' m)).inv ▷ arcsObj s s' m ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv) ≫
      shufflePair s s' ▷ (arcsObj s s' m ⊗ arcsObj s s' m) ≫
        ((s ⊗ s) ⊗ (s' ⊗ s')) ◁ shuffleArcs s s' m := by
  show ((α_ _ _ _).hom ≫ (s ⊗ s') ◁ ((α_ _ _ _).inv ≫
      (β_ (s ⊗ s') (arcsObj s s' m)).inv ▷ arcsObj s s' m ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ pairArcs s s' s s' m) ≫
      (shufflePair s s' ⊗ₘ tensorMany (shufflePair s s') m) = _
  simp only [Category.assoc, MonoidalCategory.tensorHom_def, shuffleArcs,
    MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc (shufflePair s s')]

/-- The shuffle of one pair. -/
theorem shufflePair_eq (s s' : C) : shufflePair s s' =
    (α_ s s' (s ⊗ s')).hom ≫ s ◁ (β_ (s ⊗ s') s').inv ≫ s ◁ (α_ s s' s').hom ≫
      (α_ s s (s' ⊗ s')).inv := by
  simp only [shufflePair]
  monoidal

end Bands

/-- **Two blocks crossed among further bands.** -/
theorem crossTo_block (p : Bool) (P A B R : List RibbonCat) {a b : RibbonCat}
    (ha : prodList A = a) (hb : prodList B = b) :
    crossTo (shiftBy P.length (blockWord p A.length B.length)) (P ++ (A ++ (B ++ R))) =
      ⟨P ++ (B ++ (A ++ R)),
        eqToHom (show prodList (P ++ (A ++ (B ++ R))) = prodList P ⊗ ((a ⊗ b) ⊗ prodList R) by
            simp only [← prodList_append, ha, hb, associator_eq]) ≫
          prodList P ◁ (crossPair p a b ▷ prodList R) ≫
            eqToHom (show prodList P ⊗ ((b ⊗ a) ⊗ prodList R) = prodList (P ++ (B ++ (A ++ R))) by
              simp only [← prodList_append, ha, hb, associator_eq])⟩ := by
  subst ha hb
  refine (crossTo_shiftBy P _ _).trans ((congrArg (preTo P) (crossTo_blockWord p A B R)).trans ?_)
  refine Sigma.ext rfl (heq_of_eq ?_)
  simp [preTo, appendIso_hom, appendIso_inv, associator_hom_eq, associator_inv_eq,
    MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]

variable {s s' : RibbonCat}

/-- The product of two rows among further bands. -/
theorem prodList_twoRows (P R : List RibbonCat) (m : ℕ) :
    prodList (P ++ (legsList s s' m ++ (legsList s s' m ++ R))) =
      prodList P ⊗ ((arcsObj s s' m ⊗ arcsObj s s' m) ⊗ prodList R) := by
  simp only [← prodList_append, prodList_legsList, associator_eq]

/-- **The word is the shuffle of the rows.** -/
theorem crossTo_shuffleWord : ∀ (m : ℕ) (P R : List RibbonCat),
    crossTo (shiftBy P.length (shuffleWord m))
        (P ++ (legsList s s' m ++ (legsList s s' m ++ R))) =
      ⟨P ++ (twiceEach (legsList s s' m) ++ R),
        eqToHom (prodList_twoRows P R m) ≫ prodList P ◁ (shuffleArcs s s' m ▷ prodList R) ≫
          eqToHom (prodList_twiceLegs P R m).symm⟩
  | 0, P, R => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    show 𝟙 _ = eqToHom _ ≫ prodList P ◁
      (((λ_ (𝟙_ RibbonCat)).hom ≫ 𝟙 (𝟙_ RibbonCat)) ▷ prodList R) ≫ eqToHom _
    simp only [leftUnitor_hom_eq]
    erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, eqToHom_trans]
    rfl
  | m + 1, P, R => by
    have hlA : (legsList s s' m).length = 2 * m := length_legsList _ _ _
    have hpA : prodList (legsList s s' m) = arcsObj s s' m := prodList_legsList _ _ _
    have hp₂ : prodList [s, s'] = s ⊗ s' := congrArg (s ⊗ ·) (tensorUnit_eq s')
    have h₁ := crossTo_block false (P ++ [s, s']) (legsList s s' m) [s, s'] ((legsList s s' m) ++ R) hpA hp₂
    have h₂ := crossTo_block false (P ++ [s]) [s'] [s, s'] ((legsList s s' m) ++ ((legsList s s' m) ++ R)) (tensorUnit_eq s') hp₂
    have h₃ := crossTo_shuffleWord m (P ++ [s, s, s', s']) R
    rw [hlA, show (P ++ [s, s']).length = P.length + 2 by simp] at h₁
    rw [show (P ++ [s]).length = P.length + 1 by simp] at h₂
    rw [show (P ++ [s, s, s', s']).length = P.length + 4 by simp] at h₃
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at h₁ h₂
    have h₂' := crossTo_ofEq (L := (P ++ [s, s']) ++ ([s, s'] ++ ((legsList s s' m) ++ ((legsList s s' m) ++ R))))
      (M := (P ++ [s, s, s', s']) ++ ((legsList s s' m) ++ ((legsList s s' m) ++ R))) (by simp) (by simp) h₂
    rw [shuffleWord, shiftBy_append, shiftBy_append, shiftBy_shiftBy, shiftBy_shiftBy,
      shiftBy_shiftBy]
    refine (crossTo_ofEq
      (L := P ++ (legsList s s' (m + 1) ++ (legsList s s' (m + 1) ++ R)))
      (M := P ++ (twiceEach (legsList s s' (m + 1)) ++ R))
      (L' := (P ++ [s, s']) ++ ((legsList s s' m) ++ ([s, s'] ++ ((legsList s s' m) ++ R))))
      (M' := (P ++ [s, s, s', s']) ++ (twiceEach (legsList s s' m) ++ R))
      (by simp [legsList]) (by simp [legsList, twiceEach])
      (crossTo_comp (crossTo_comp h₁ h₂') h₃)).trans ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    have e₁ : prodList (P ++ [s, s']) = prodList P ⊗ (s ⊗ s') := by
      rw [← prodList_append, hp₂]
    have e₂ : prodList (P ++ [s]) = prodList P ⊗ s :=
      (prodList_append P [s]).symm.trans (congrArg (prodList P ⊗ ·) (tensorUnit_eq s))
    have e₃ : prodList (P ++ [s, s, s', s']) = prodList P ⊗ ((s ⊗ s) ⊗ (s' ⊗ s')) := by
      rw [← prodList_append]
      refine congrArg (prodList P ⊗ ·) ?_
      show s ⊗ (s ⊗ (s' ⊗ (s' ⊗ 𝟙_ RibbonCat))) = _
      rw [tensorUnit_eq]
      exact (associator_eq s s (s' ⊗ s')).symm
    have eR : prodList ((legsList s s' m) ++ R) = arcsObj s s' m ⊗ prodList R := by rw [← prodList_append, hpA]
    have eR₂ : prodList ((legsList s s' m) ++ ((legsList s s' m) ++ R)) =
        (arcsObj s s' m ⊗ arcsObj s s' m) ⊗ prodList R := by
      rw [← prodList_append, hpA, eR, associator_eq]
    have key : ∀ {V W X₁ X₂ X₃ X₄ X₅ X₆ : RibbonCat} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄)
        (f₄ : X₄ ⟶ X₅) (f₅ : X₅ ⟶ X₆),
        V ◁ (((f₁ ≫ f₂ ≫ f₃) ≫ f₄ ≫ f₅) ▷ W) = V ◁ (f₁ ▷ W) ≫ V ◁ (f₂ ▷ W) ≫ V ◁ (f₃ ▷ W) ≫
          V ◁ (f₄ ▷ W) ≫ V ◁ (f₅ ▷ W) := by
      intros
      simp
    erw [shuffleArcs_succ, shufflePair_eq, key]
    rw [whiskerLeft_cast e₁, whiskerLeft_cast e₂,
      whiskerLeft_cast e₃, whiskerRight_cast eR, whiskerRight_cast eR₂]
    simp [crossPair, associator_hom_eq, associator_inv_eq, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc]
    have key₂ : ∀ {V W X₁ X₂ X₃ X₄ T : RibbonCat} (h : X₁ = X₂) (f : X₂ ⟶ X₃) (h' : X₃ = X₄)
        (k : V ⊗ (X₄ ⊗ W) ⟶ T), V ◁ ((eqToHom h ≫ f ≫ eqToHom h') ▷ W) ≫ k =
          eqToHom (by rw [h]) ≫ V ◁ (f ▷ W) ≫ eqToHom (by rw [h']) ≫ k := by
      intro V W X₁ X₂ X₃ X₄ T h f h' k
      subst h h'
      simp
    have key₁ : ∀ {V W X₁ X₂ T : RibbonCat} (h : X₁ = X₂) (k : V ⊗ (X₂ ⊗ W) ⟶ T),
        V ◁ (eqToHom h ▷ W) ≫ k = eqToHom (by rw [h]) ≫ k := by
      intro V W X₁ X₂ T h k
      subst h
      simp
    erw [key₂, key₁]
    simp only [eqToHom_trans_assoc, eqToHom_trans, associator_hom_eq, associator_inv_eq,
      MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, whisker_assoc]

end FiniteTypeFoundations

end
