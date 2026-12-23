import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeAlgebra
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal

/-!
# Snakes of a diagram of categories over Segal's category

In the fold calculus of a diagram of categories over Segal's category, a pairing out of the fold
of an object over two labels has a snake when it is an inner component of two arrows between the
bracketings of an object over three labels with invertible outer components and invertible
composite of folds.  With a snake on either component it is the evaluation of an exact pairing.

## Main results

* `FusionFieldTheory.SegalSnake.fold_split₂_id`: folding the components is the comparison.
* `FusionFieldTheory.SegalSnake.exists_isIso_snake_of_fold`: the snake of folded arrows.
* `FusionFieldTheory.SegalSnake.exists_exactPairing_of_folds`: the exact pairing.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram

noncomputable section

namespace FusionFieldTheory.SegalSnake

section Braided

variable {D : Type*} [Category D] [MonoidalCategory D] [SymmetricCategory D] {x y : D}

/-- An invertible snake of a pairing with its factors exchanged is one of the pairing on the
other factor. -/
theorem isIso_snake_right_of_braiding (e : x ⊗ y ⟶ 𝟙_ D) (c : 𝟙_ D ⟶ x ⊗ y)
    (h : IsIso (y ◁ c ≫ (α_ y x y).inv ≫ ((β_ y x).hom ≫ e) ▷ y)) :
    IsIso ((c ≫ (β_ x y).hom) ▷ y ≫ (α_ y x y).hom ≫ y ◁ e) := by
  have key : (c ≫ (β_ x y).hom) ▷ y ≫ (α_ y x y).hom ≫ y ◁ e =
      (β_ (𝟙_ D) y).hom ≫ (y ◁ c ≫ (α_ y x y).inv ≫ ((β_ y x).hom ≫ e) ▷ y) ≫
        (β_ (𝟙_ D) y).hom := by
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [BraidedCategory.braiding_naturality_left e y,
      ← BraidedCategory.braiding_naturality_left_assoc c y,
      BraidedCategory.braiding_tensor_left_hom]
    have s₁ : (β_ x y).hom ▷ y ≫ (β_ y x).hom ▷ y = 𝟙 _ := by
      rw [← MonoidalCategory.comp_whiskerRight, SymmetricCategory.symmetry, id_whiskerRight]
    have s₂ : x ◁ (β_ y y).hom ≫ x ◁ (β_ y y).hom = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, SymmetricCategory.symmetry, whiskerLeft_id]
    simp [reassoc_of% s₁, reassoc_of% s₂]
  rw [key]
  infer_instance

end Braided

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : SegalDiagram P)

/-- Folding the two components is the comparison of pairs. -/
theorem fold_split₂_id (X : gammaLevel P 2) :
    hP.fold (W := X) split₂ (𝟙 _) (𝟙 _) = hP.pairIso.hom.app X := by
  let s : GammaSplit (SegalGamma.segalMorphism 2 0) (SegalGamma.segalMorphism 2 1) gammaFold :=
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _, Category.id_comp _⟩
  have hs : (split₂ : GammaSplit (SegalGamma.segalMorphism 2 0) (SegalGamma.segalMorphism 2 1)
      gammaFold) = s := by
    have h := GammaSplit.map_eq split₂ s
    revert h
    generalize (split₂ : GammaSplit (SegalGamma.segalMorphism 2 0) (SegalGamma.segalMorphism 2 1)
      gammaFold) = t
    obtain ⟨f, _, _, _⟩ := t
    rintro rfl
    rfl
  have hX : (gammaPr P s.map).obj X = X := by
    change (P.map (𝟙 _)).toFunctor.obj X = X
    rw [P.map_id]
    rfl
  have e : ∀ {X X' Y Y' : gammaLevel P 1} (h₁ : X = X') (h₂ : Y = Y'),
      hP.tensorFunctor.map (eqToHom h₁ ×ₘ eqToHom h₂) =
        eqToHom (congrArg₂ (fun a b => hP.tensorFunctor.obj (a, b)) h₁ h₂) := by
    intro X X' Y Y' h₁ h₂
    subst h₁ h₂
    exact hP.tensorFunctor.map_id _
  rw [hs, hP.fold_eq, NatTrans.congr hP.pairIso.hom hX, e,
    show hP.tensorFunctor.map (𝟙 _ ×ₘ 𝟙 _) = 𝟙 _ from hP.tensorFunctor.map_id _]
  rw [eqToHom_map, eqToHom_map]
  simp

variable {T : gammaLevel P 3} {S S' X : gammaLevel P 2} {O x y : gammaLevel P 1}

/-- The bracketing of three labels folding the last two. -/
abbrev foldLastMap : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![1, 2, 2]

/-- The bracketing of three labels folding the first two. -/
abbrev foldHeadMap : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![1, 1, 2]

/-- The first two of three labels. -/
abbrev headPairMap : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![1, 2, 0]

/-- The two bracketings have the same fold. -/
theorem foldLastMap_gammaFold : (gammaPr P gammaFold).obj ((gammaPr P foldLastMap).obj T) =
    (gammaPr P gammaFold).obj ((gammaPr P foldHeadMap).obj T) :=
  ((Functor.congr_obj (pr_comp foldLastMap gammaFold (c := SegalGamma.ofFun ![1, 1, 1])
    (SegalGamma.hom_ext (by decide))) T).symm.trans
    (Functor.congr_obj (pr_comp foldHeadMap gammaFold (SegalGamma.hom_ext (by decide))) T))

/-- The first component of the bracketing to the left is the fold of the first two. -/
theorem foldHeadMap_fst :
    (gammaPr P (SegalGamma.segalMorphism 2 0)).obj ((gammaPr P foldHeadMap).obj T) =
      (gammaPr P gammaFold).obj ((gammaPr P headPairMap).obj T) :=
  ((Functor.congr_obj (pr_comp foldHeadMap (SegalGamma.segalMorphism 2 0)
    (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))) T).symm.trans
    (Functor.congr_obj (pr_comp headPairMap gammaFold (SegalGamma.hom_ext (by decide))) T))

/-- **The snake of folded arrows.** -/
theorem exists_isIso_snake_of_fold (f : S ⟶ (gammaPr P foldLastMap).obj T)
    (g : (gammaPr P foldHeadMap).obj T ⟶ S') (r : (gammaPr P headPairMap).obj T ≅ X)
    (k : (gammaPr P (SegalGamma.segalMorphism 3 2)).obj T ≅
      (gammaPr P (SegalGamma.segalMorphism 2 0)).obj X)
    (u : (gammaPr P (SegalGamma.segalMorphism 2 1)).obj S ≅ O)
    (i : O ≅ (gammaPr P (SegalGamma.segalMorphism 2 0)).obj S') (υ : hP.unitObj ≅ O)
    (ε : (gammaPr P gammaFold).obj X ⟶ O)
    (a : x ≅ (gammaPr P (SegalGamma.segalMorphism 2 0)).obj X)
    (b : y ≅ (gammaPr P (SegalGamma.segalMorphism 2 1)).obj X)
    (hf : IsIso ((gammaPr P (SegalGamma.segalMorphism 2 0)).map f))
    (hg : IsIso ((gammaPr P (SegalGamma.segalMorphism 2 1)).map g))
    (hfg : IsIso ((gammaPr P gammaFold).map f ≫ eqToHom foldLastMap_gammaFold ≫
      (gammaPr P gammaFold).map g))
    (hcap : (gammaPr P (SegalGamma.segalMorphism 2 0)).map g =
      eqToHom foldHeadMap_fst ≫ (gammaPr P gammaFold).map r.hom ≫ ε ≫ i.hom) :
    letI := hP.monoidalCategory
    ∃ c : 𝟙_ (gammaLevel P 1) ⟶ y ⊗ x,
      IsIso (x ◁ c ≫ (α_ x y x).inv ≫ (hP.fold split₂ a.hom b.hom ≫ ε ≫ υ.inv) ▷ x) := by
  let := hP.monoidalCategory
  let s₀ := SegalGamma.segalMorphism 3 0
  let s₁ := SegalGamma.segalMorphism 3 1
  let s₂ := SegalGamma.segalMorphism 3 2
  let q₀₁ : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 0]
  let q₁₂ : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![0, 1, 1]
  let q : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 1]
  have l₀ : foldLastMap ≫ SegalGamma.segalMorphism 2 0 = s₀ := SegalGamma.hom_ext (by decide)
  have l₁ : foldLastMap ≫ SegalGamma.segalMorphism 2 1 = q₁₂ := SegalGamma.hom_ext (by decide)
  have l₂ : foldLastMap ≫ gammaFold = q := SegalGamma.hom_ext (by decide)
  have h₀ : foldHeadMap ≫ SegalGamma.segalMorphism 2 0 = q₀₁ := SegalGamma.hom_ext (by decide)
  have h₁ : foldHeadMap ≫ SegalGamma.segalMorphism 2 1 = s₂ := SegalGamma.hom_ext (by decide)
  have h₂ : foldHeadMap ≫ gammaFold = q := SegalGamma.hom_ext (by decide)
  have p₀ : headPairMap ≫ SegalGamma.segalMorphism 2 0 = s₀ := SegalGamma.hom_ext (by decide)
  have p₁ : headPairMap ≫ SegalGamma.segalMorphism 2 1 = s₁ := SegalGamma.hom_ext (by decide)
  have p₂ : headPairMap ≫ gammaFold = q₀₁ := SegalGamma.hom_ext (by decide)
  let L := fun {a : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} {c} (h : foldLastMap ≫ a = c) ↦
    (SegalDiagram.cmp (P := P) foldLastMap a h).app T
  let H := fun {a : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} {c} (h : foldHeadMap ≫ a = c) ↦
    (SegalDiagram.cmp (P := P) foldHeadMap a h).app T
  let t₀₁ := hP.foldIso (W := T) split₁₂ (Iso.refl _) (Iso.refl _)
  let t₁₂ := hP.foldIso (W := T) split₂₃ (Iso.refl _) (Iso.refl _)
  let tl := hP.foldIso (W := T) split₁₂₃' (Iso.refl _) (Iso.refl _)
  let th := hP.foldIso (W := T) split₁₂₃ (Iso.refl _) (Iso.refl _)
  let f₀ := (gammaPr P (SegalGamma.segalMorphism 2 0)).map f ≫ (L l₀).inv
  let fc := (gammaPr P (SegalGamma.segalMorphism 2 1)).map f ≫ (L l₁).inv
  let g₀ := (H h₀).hom ≫ (gammaPr P (SegalGamma.segalMorphism 2 0)).map g
  let g₁ := (H h₁).hom ≫ (gammaPr P (SegalGamma.segalMorphism 2 1)).map g
  have hassoc : (α_ _ _ _).hom ≫ (gammaPr P s₀).obj T ◁ t₁₂.hom ≫ tl.hom =
      t₀₁.hom ▷ (gammaPr P s₂).obj T ≫ th.hom := by
    change (hP.assocIso _ _ _).hom ≫
        hP.tensorFunctor.map (𝟙 _ ×ₘ hP.fold split₂₃ (𝟙 _) (𝟙 _)) ≫
          hP.fold split₁₂₃' (𝟙 _) (𝟙 _) =
      hP.tensorFunctor.map (hP.fold split₁₂ (𝟙 _) (𝟙 _) ×ₘ 𝟙 _) ≫
        hP.fold split₁₂₃ (𝟙 _) (𝟙 _)
    rw [hP.map_comp_fold, hP.map_comp_fold]
    simp only [Category.comp_id]
    exact hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃' _ _ _
  have e₁ : hP.fold (W := S) split₂ (𝟙 _) (𝟙 _) ≫ (gammaPr P gammaFold).map f =
      (f₀ ⊗ₘ fc) ≫ tl.hom ≫ (L l₂).hom := by
    change _ = hP.tensorFunctor.map (f₀ ×ₘ fc) ≫ hP.fold split₁₂₃' (𝟙 _) (𝟙 _) ≫ _
    rw [← Category.assoc, hP.map_comp_fold, hP.fold_comp_map,
      hP.fold_comp split₂ foldLastMap l₀ l₁ l₂ split₁₂₃']
    simp [f₀, fc, L]
  have e₂ : th.hom ≫ (H h₂).hom ≫ (gammaPr P gammaFold).map g =
      (g₀ ⊗ₘ g₁) ≫ hP.fold (W := S') split₂ (𝟙 _) (𝟙 _) := by
    change hP.fold split₁₂₃ (𝟙 _) (𝟙 _) ≫ _ = hP.tensorFunctor.map (g₀ ×ₘ g₁) ≫ _
    rw [← Category.assoc, hP.map_comp_fold,
      hP.fold_comp split₂ foldHeadMap h₀ h₁ h₂ split₁₂₃, hP.fold_comp_map]
    simp [g₀, g₁, H]
  have hiso : IsIso ((f₀ ⊗ₘ fc) ≫ tl.hom ≫ th.inv ≫ (g₀ ⊗ₘ g₁)) := by
    have hm : eqToHom (foldLastMap_gammaFold (P := P) (T := T)) = (L l₂).inv ≫ (H h₂).hom := by
      simp [L, H, SegalDiagram.cmp]
    have := (asIso (hP.fold (W := S') split₂ (𝟙 _) (𝟙 _))).isIso_inv
    have e : (f₀ ⊗ₘ fc) ≫ tl.hom ≫ th.inv ≫ (g₀ ⊗ₘ g₁) =
        hP.fold (W := S) split₂ (𝟙 _) (𝟙 _) ≫ ((gammaPr P gammaFold).map f ≫
          eqToHom foldLastMap_gammaFold ≫ (gammaPr P gammaFold).map g) ≫
          inv (hP.fold (W := S') split₂ (𝟙 _) (𝟙 _)) := by
      rw [← cancel_mono (hP.fold (W := S') split₂ (𝟙 _) (𝟙 _))]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← e₂, Iso.inv_hom_id_assoc]
      rw [reassoc_of% e₁, hm]
      simp
    rw [e]
    infer_instance
  have : IsIso f₀ := inferInstanceAs (IsIso (_ ≫ _))
  have : IsIso g₁ := inferInstanceAs (IsIso (_ ≫ _))
  have key := CobordismLow.DimensionOne.isIso_snake_left tl th t₁₂ t₀₁ hassoc hiso
  let R₀ := (SegalDiagram.cmp headPairMap (SegalGamma.segalMorphism 2 0) p₀).app T ≪≫
    (gammaPr P (SegalGamma.segalMorphism 2 0)).mapIso r
  let R₁ := (SegalDiagram.cmp headPairMap (SegalGamma.segalMorphism 2 1) p₁).app T ≪≫
    (gammaPr P (SegalGamma.segalMorphism 2 1)).mapIso r
  refine CobordismLow.DimensionOne.exists_isIso_snake_left (a ≪≫ R₀.symm) (b ≪≫ R₁.symm)
    (a ≪≫ k.symm) (υ ≪≫ i) (υ ≪≫ u.symm) _ ?_ key
  have hH : (H h₀).hom ≫ eqToHom foldHeadMap_fst =
      ((SegalDiagram.cmp headPairMap gammaFold p₂).app T).hom := by
    simp [H, SegalDiagram.cmp]
  change hP.fold split₁₂ (𝟙 _) (𝟙 _) ≫ g₀ = _
  simp only [g₀, hcap]
  rw [reassoc_of% hH, reassoc_of% (hP.fold_comp split₂ headPairMap p₀ p₁ p₂ split₁₂ (W := T)
    (𝟙 _) (𝟙 _))]
  rw [reassoc_of% (hP.fold_comp_map split₂ _ _ r.hom)]
  change _ = hP.tensorFunctor.map (_ ×ₘ _) ≫ _
  simp only [Iso.trans_inv, Category.assoc, Iso.trans_hom, Iso.symm_inv, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (hP.map_comp_fold split₂ (R₀.hom ≫ a.inv) (R₁.hom ≫ b.inv) a.hom b.hom)]
  simp [R₀, R₁]

/-- **The exact pairing of folded snakes**: a pairing out of a fold with a snake on the first
component, and one on the second for the object with its components exchanged, is an evaluation. -/
theorem exists_exactPairing_of_folds {W : gammaLevel P 2} (a : x ≅ (gammaPr P
      (SegalGamma.segalMorphism 2 0)).obj W)
    (b : y ≅ (gammaPr P (SegalGamma.segalMorphism 2 1)).obj W) (υ : hP.unitObj ≅ O)
    (ε : (gammaPr P gammaFold).obj W ⟶ O)
    (h₁ : letI := hP.monoidalCategory; ∃ c : 𝟙_ (gammaLevel P 1) ⟶ y ⊗ x,
      IsIso (x ◁ c ≫ (α_ x y x).inv ≫ (hP.fold split₂ a.hom b.hom ≫ ε ≫ υ.inv) ▷ x))
    {e' : hP.tensorFunctor.obj (y, x) ⟶ hP.unitObj}
    (he : e' = hP.fold split₂.symm b.hom a.hom ≫ ε ≫ υ.inv)
    (h₂ : letI := hP.monoidalCategory; ∃ c : 𝟙_ (gammaLevel P 1) ⟶ x ⊗ y,
      IsIso (y ◁ c ≫ (α_ y x y).inv ≫ e' ▷ y)) :
    letI := hP.monoidalCategory
    ∃ p : ExactPairing y x, p.evaluation' = hP.fold split₂ a.hom b.hom ≫ ε ≫ υ.inv := by
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  obtain ⟨c, hc⟩ := h₁
  subst he
  obtain ⟨c', hc'⟩ := h₂
  refine CobordismLow.DimensionOne.exists_exactPairing_of_isIso_snakes _ c (c' ≫ (β_ x y).hom) hc
    (isIso_snake_right_of_braiding _ c' ?_)
  have e : (β_ y x).hom ≫ hP.fold split₂ a.hom b.hom = hP.fold split₂.symm b.hom a.hom :=
    hP.braidIso_fold split₂.symm split₂ b.hom a.hom
  rwa [reassoc_of% e]

end FusionFieldTheory.SegalSnake
