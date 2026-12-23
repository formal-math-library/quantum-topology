/-
Actions on the line merge the last end of a word into the absorbed one.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleRow

/-!
# Actions on the line

A row is filled by a word whose last end is absorbed into the tail.  When the last copy of `A` in
the row acts on the tail, the last two ends of the word are merged.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.Step.lastMerge`: the last two points of a row merged into one.

## Main results

* `DefectTQFT.FrobeniusNetwork.Fills.merge`: an action on the tail.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TangleB.RibbonCat Autonomous

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- The last two points of a row merged into one. -/
def Step.lastMerge : ∀ m : ℕ, Step (m + 1 + 1) (m + 1)
  | 0 => .merge 0
  | m + 1 => .cons (Step.lastMerge m)

/-- The merged points have the colour of the new one. -/
theorem Step.count_lastMerge : ∀ {m : ℕ} (F : Col (m + 1 + 1) → ℕ) (t : Col m) (b : Bool),
    (Step.lastMerge m).count F (Col.snoc t b) = F (Col.snoc (Col.snoc t b) b)
  | 0, _, (), _ => rfl
  | _ + 1, F, (c, t), b => Step.count_lastMerge (fun u => F (c, u)) t b

/-- A word with its last two ends merged has the colouring with the last colour on both. -/
theorem count_lastMerge_list {m : ℕ} (w : Word (m + 1 + 1)) (α : List Bool) (b : Bool)
    (T : Col (m + 1)) (hT : List.ofFn (ofCol T) = α ++ [b])
    (S : Col (m + 1 + 1)) (hS : List.ofFn (ofCol S) = α ++ [b] ++ [b]) :
    (Word.snoc w (Step.lastMerge m)).count T = w.count S := by
  obtain ⟨t, b', rfl⟩ := Col.exists_eq_snoc T
  rw [ofFn_ofCol_snoc] at hT
  obtain ⟨h1, h2⟩ := List.append_inj' hT rfl
  simp only [List.cons.injEq, and_true] at h2
  subst h2
  refine (Step.count_lastMerge w.count t b').trans (congrArg w.count (ofFn_ofCol_injective ?_))
  rw [ofFn_ofCol_snoc, ofFn_ofCol_snoc, h1, hS]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- The merge of the last two points. -/
theorem Step.eval_lastMerge_lastOut (R : C) : ∀ m : ℕ,
    (Step.lastMerge m).eval A ▷ R ≫ lastOut A R m =
      lastOut A R (m + 1) ≫ (carry A (A ⊗ R) m).inv ≫
        powBeforeMap A ((α_ A A R).inv ≫ μ[A] ▷ R) m
  | 0 => by
    show ((α_ A A (𝟙_ C)).inv ≫ μ[A] ▷ 𝟙_ C) ▷ R ≫ (ρ_ A).hom ▷ R =
      ((α_ A (A ⊗ 𝟙_ C) R).hom ≫ A ◁ (ρ_ A).hom ▷ R) ≫ 𝟙 _ ≫ (α_ A A R).inv ≫ μ[A] ▷ R
    monoidal
  | m + 1 => by
    show (A ◁ (Step.lastMerge m).eval A) ▷ R ≫ (α_ A _ R).hom ≫ A ◁ lastOut A R m =
      ((α_ A _ R).hom ≫ A ◁ lastOut A R (m + 1)) ≫
        A ◁ (carry A (A ⊗ R) m).inv ≫ A ◁ powBeforeMap A ((α_ A A R).inv ≫ μ[A] ▷ R) m
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Step.eval_lastMerge_lastOut R m]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

variable {A}

/-- An action on the line merges the last two ends of a word. -/
theorem Word.act_lastMerge {m : ℕ} (w : Word (m + 1 + 1)) {R L L' : C} {φ : A ⊗ R ⟶ L}
    {χ : A ⊗ L ⟶ L'} {φ' : A ⊗ R ⟶ L'} (h : A ◁ φ ≫ χ = (α_ A A R).inv ≫ μ[A] ▷ R ≫ φ') :
    (Word.snoc w (Step.lastMerge m)).act φ' =
      w.act φ ≫ (carry A L m).inv ≫ powBeforeMap A χ m := by
  have e : powBeforeMap A φ (m + 1) ≫ (carry A L m).inv =
      (carry A (A ⊗ R) m).inv ≫ powBeforeMap A (A ◁ φ) m := by
    rw [Iso.comp_inv_eq, Category.assoc, carry_naturality, Iso.inv_hom_id_assoc]
  show (λ_ R).inv ≫ (w.eval A ≫ (Step.lastMerge m).eval A) ▷ R ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, reassoc_of% (Step.eval_lastMerge_lastOut A R m)]
  simp only [Word.act, Category.assoc, reassoc_of% e, ← powBeforeMap_comp, h]

variable [RightRigidCategory C]

/-- **An action on the tail** of the last copy of `A` before it. -/
theorem Fills.merge {u v τ τ' : List (C × Bool)} {f : listObj signedObj u ⟶ listObj signedObj v}
    {m : ℕ} {w : Word (m + 1 + 1)} {φ : A ⊗ listObj signedObj u ⟶ listObj signedObj τ}
    (hf : Fills A f τ w φ) {l : List Bool} (hv : v = row A l ++ (A, true) :: τ)
    (G : listObj signedObj ((A, true) :: τ) ⟶ listObj signedObj τ')
    {φ' : A ⊗ listObj signedObj u ⟶ listObj signedObj τ'}
    (hG : A ◁ φ ≫ G = (α_ A A _).inv ≫ μ[A] ▷ _ ≫ φ') {v' : List (C × Bool)}
    (hv' : v' = row A l ++ τ') :
    Fills A (f ≫ (castIso signedObj hv).hom ≫ listWhiskerLeft signedObj (row A l) G ≫
      (castIso signedObj hv').inv) τ' (Word.snoc w (Step.lastMerge m)) φ' := by
  obtain ⟨l₁, hv₁, hm, e⟩ := hf
  have hrow : row A (l ++ [true]) ++ τ = row A l ++ (A, true) :: τ := by simp [row]
  obtain rfl : l₁ = l ++ [true] := by
    simpa [row, List.map_map, Function.comp_def] using congrArg (List.map Prod.snd)
      (List.append_cancel_right ((hv₁.symm.trans hv).trans hrow.symm))
  obtain rfl : l.length = m := by simpa using hm
  subst hv hv'
  refine ⟨l, rfl, rfl, ?_⟩
  have key := tailIso_snoc A τ true l hrow hm
  rw [show (signIso A true).hom ▷ listObj signedObj τ = 𝟙 _ from id_whiskerRight _ _] at key
  erw [powBeforeMap_id, Category.id_comp] at key
  rw [Word.act_lastMerge w hG, ← e, key]
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
    castIso_hom_trans_assoc, eqToHom_refl, Category.assoc, listWhiskerLeft_tailIso A G l]
  exact congrArg (f ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg _ (Iso.hom_inv_id_assoc _ _))).symm

end DefectTQFT.FrobeniusNetwork

end
