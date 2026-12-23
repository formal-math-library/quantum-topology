import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Coherence
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.PivotUnit

noncomputable section

namespace CategoryTheory.PivotalWord

open CategoryTheory MonoidalCategory PivotalCategory PivotalIsotopy PivotalUnit

attribute [-instance] hasLeftDualUnit

universe w v u

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

omit [LeftRigidCategory C] in
/-- The counits of two left duals of `Y` are matched by `leftDualIso`. -/
theorem whisker_leftDualIso_ev {X₁ X₂ Y : C} (p : ExactPairing X₁ Y) (q : ExactPairing X₂ Y) :
    Y ◁ (leftDualIso p q).hom ≫ ε_ X₂ Y = ε_ X₁ Y := by
  have h := @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 _)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

omit [LeftRigidCategory C] in
/-- Uniqueness of left duals: a morphism matching the counits is `(leftDualIso p q).hom`. -/
theorem leftDualIso_hom_eq {X₁ X₂ Y : C} (p : ExactPairing X₁ Y) (q : ExactPairing X₂ Y)
    (f : X₁ ⟶ X₂) (hf : Y ◁ f ≫ ε_ X₂ Y = ε_ X₁ Y) : (leftDualIso p q).hom = f :=
  eq_of_whisker_comp_ev (Y := Y) (by rw [whisker_leftDualIso_ev, hf])

variable [PivotalCategory C]

/-- The flipped counit of a pairing `(P, Y)`: `P ⊗ Y ⟶ 𝟙`, through `P ≅ ᘁY` and `ẽ_Y`. -/
def fe {P Y : C} (p : ExactPairing P Y) : P ⊗ Y ⟶ 𝟙_ C :=
  (leftDualIso p (inferInstance : ExactPairing (ᘁY : C) Y)).hom ▷ Y ≫ pe Y

/-- `fe` of a pairing transported on the left. -/
theorem fe_congrLeft {X X' Y : C} (p : ExactPairing X' Y) (e : X ≅ X') :
    fe (exactPairingCongrLeft (X := X) (X' := X') (Y := Y) e) = e.hom ▷ Y ≫ fe p := by
  simp only [fe]
  rw [← comp_whiskerRight_assoc]
  congr 2
  apply leftDualIso_hom_eq
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whisker_leftDualIso_ev]
  rfl

omit [PivotalCategory C] in
/-- The comparison `ψ` of a tensor pairing is the tensor of the comparisons, through
`leftDualTensorIso`. -/
theorem leftDualIso_tensor {X₁ X₂ Y₁ Y₂ : C} (p₁ : ExactPairing X₁ Y₁)
    (p₂ : ExactPairing X₂ Y₂) :
    (leftDualIso (ExactPairing.tensor (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂))
      (inferInstance : ExactPairing (ᘁ(Y₂ ⊗ Y₁) : C) (Y₂ ⊗ Y₁))).hom =
      ((leftDualIso p₁ (inferInstance : ExactPairing (ᘁY₁ : C) Y₁)).hom ⊗ₘ
        (leftDualIso p₂ (inferInstance : ExactPairing (ᘁY₂ : C) Y₂)).hom) ≫
        (leftDualTensorIso Y₂ Y₁).inv := by
  apply leftDualIso_hom_eq
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whisker_leftDualTensorIso_inv,
    ExactPairing.tensor_evaluation]
  have h₁ := whisker_leftDualIso_ev p₁ (inferInstance : ExactPairing (ᘁY₁ : C) Y₁)
  have h₂ := whisker_leftDualIso_ev p₂ (inferInstance : ExactPairing (ᘁY₂ : C) Y₂)
  generalize (leftDualIso p₁ (inferInstance : ExactPairing (ᘁY₁ : C) Y₁)).hom = f₁ at h₁ ⊢
  generalize (leftDualIso p₂ (inferInstance : ExactPairing (ᘁY₂ : C) Y₂)).hom = f₂ at h₂ ⊢
  rw [← h₁, ← h₂]
  calc (Y₂ ⊗ Y₁) ◁ (f₁ ⊗ₘ f₂) ≫ (𝟙 _ ⊗≫ Y₂ ◁ (ε_ (ᘁY₁ : C) Y₁ ▷ (ᘁY₂ : C)) ⊗≫
        ε_ (ᘁY₂ : C) Y₂)
      = 𝟙 _ ⊗≫ Y₂ ◁ ((Y₁ ◁ f₁) ▷ X₂ ≫ ((Y₁ ⊗ (ᘁY₁ : C)) ◁ f₂ ≫
          ε_ (ᘁY₁ : C) Y₁ ▷ (ᘁY₂ : C))) ⊗≫ ε_ (ᘁY₂ : C) Y₂ := by
        rw [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ Y₂ ◁ ((Y₁ ◁ f₁) ▷ X₂ ≫ (ε_ (ᘁY₁ : C) Y₁ ▷ X₂ ≫ 𝟙_ C ◁ f₂)) ⊗≫
          ε_ (ᘁY₂ : C) Y₂ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- `fe` of a tensor pairing is the nested pair of `fe`s (`pivot_tensor`, through `pe_tensor`). -/
theorem fe_tensor {X₁ X₂ Y₁ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂) :
    fe (ExactPairing.tensor (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁) (Y₂ := Y₂)) =
      𝟙 _ ⊗≫ X₁ ◁ (fe p₂ ▷ Y₁) ⊗≫ fe p₁ := by
  simp only [fe]
  rw [leftDualIso_tensor p₁ p₂, pe_tensor, ← comp_whiskerRight_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  generalize (leftDualIso p₁ (inferInstance : ExactPairing (ᘁY₁ : C) Y₁)).hom = f₁
  generalize (leftDualIso p₂ (inferInstance : ExactPairing (ᘁY₂ : C) Y₂)).hom = f₂
  calc (f₁ ⊗ₘ f₂) ▷ (Y₂ ⊗ Y₁) ≫ (𝟙 _ ⊗≫ (ᘁY₁ : C) ◁ (pe Y₂ ▷ Y₁) ⊗≫ pe Y₁)
      = 𝟙 _ ⊗≫ (X₁ ◁ (f₂ ▷ Y₂) ≫ (f₁ ▷ ((ᘁY₂ : C) ⊗ Y₂) ≫ (ᘁY₁ : C) ◁ pe Y₂)) ▷ Y₁ ⊗≫
          pe Y₁ := by rw [tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ (X₁ ◁ (f₂ ▷ Y₂) ≫ (X₁ ◁ pe Y₂ ≫ f₁ ▷ 𝟙_ C)) ▷ Y₁ ⊗≫ pe Y₁ := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

/-- `fe` of the unit pairing is `ρ`: this is U (through `s = 1`, `pivotUnit_and_unitScalar`). -/
theorem fe_unit : fe (exactPairingUnit (C := C)) = (ρ_ (𝟙_ C)).hom := by
  have hψ : (leftDualIso (exactPairingUnit (C := C))
      (inferInstance : ExactPairing (ᘁ(𝟙_ C) : C) (𝟙_ C))).hom = (unitDualIso C).inv := by
    apply leftDualIso_hom_eq
    have he : ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) = (λ_ _).hom ≫ (unitDualIso C).hom := by
      simp only [unitDualIso, Iso.hom_inv_id_assoc]
    rw [he, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id, unitors_equal]
    rfl
  have hs := (pivotUnit_and_unitScalar (C := C)).2
  simp only [unitScalar] at hs
  simp only [fe, hψ]
  rw [(Iso.inv_comp_eq _).1 hs, Category.comp_id, unitors_equal]

/-- `fe` of a pairing transported on the right (dinaturality of `ẽ`, `pe_dinat`). -/
theorem fe_congrRight {X Y Y' : C} (p : ExactPairing X Y') (j : Y ≅ Y') :
    fe (exactPairingCongrRight (X := X) (Y := Y) (Y' := Y') j) = X ◁ j.hom ≫ fe p := by
  have hψ : (leftDualIso (exactPairingCongrRight (X := X) (Y := Y) (Y' := Y') j)
      (inferInstance : ExactPairing (ᘁY : C) Y)).hom =
      (leftDualIso p (inferInstance : ExactPairing (ᘁY' : C) Y')).hom ≫ (ᘁj.hom) := by
    apply leftDualIso_hom_eq
    rw [MonoidalCategory.whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation,
      whisker_exchange_assoc, whisker_leftDualIso_ev]
    rfl
  simp only [fe, hψ, comp_whiskerRight, Category.assoc]
  rw [← pe_dinat, whisker_exchange_assoc]

end Pairing

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] {S : AutonomousSignature.{w}} (c : S.Obj → C)

/-- The counit of the word pairing of `u`: `wordObj u ⊗ wordObj (bar u) ⟶ 𝟙`. -/
def ev (u : Word S) : wordObj c u ⊗ wordObj c (bar u) ⟶ 𝟙_ C :=
  letI := wordPairing c u
  ε_ (wordObj c (bar u)) (wordObj c u)

/-- W5 at `w` from the counit equation `key`: the counit of the pairing of `bar w`, read on `w`
through `bar (bar w) = w`, is the flipped counit of the pairing of `w` (uniqueness of left
duals: `jW` and `pivot` are matched by the same counit). -/
theorem wordPivot_of_key (w : Word S)
    (hk : wordObj c (bar w) ◁ eqToHom (congrArg (wordObj c) (bar_bar w).symm) ≫ ev c (bar w) =
      fe (wordPairing c w)) :
    (jW c w).hom = (pivot (wordObj c w)).hom := by
  let r : ExactPairing (ᘁ(ᘁ(wordObj c w)) : C) (wordObj c (bar w)) :=
    exactPairingCongrRight (leftDualIso (wordPairing c w)
      (inferInstance : ExactPairing (ᘁ(wordObj c w) : C) (wordObj c w)))
  refine @eq_of_whisker_comp_ev C _ _ _ _ _ r _ _ ?_
  have hJ := whisker_leftDualIso_ev (wordPairing c (bar w)) r
  unfold jW
  simp only [Iso.trans_hom, eqToIso.hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hJ]
  change _ ≫ ev c (bar w) = _
  rw [hk]
  simp only [fe, pe]
  rw [← whisker_exchange_assoc]
  rfl

/-- `fe` of the rigid pairing `(ᘁY, Y)` is `ẽ_Y`. -/
theorem fe_rigid (Y : C) : fe (inferInstance : ExactPairing (ᘁY : C) Y) = pe Y := by
  simp only [fe, leftDualIso_id, Iso.refl_hom, id_whiskerRight, Category.id_comp]

omit [LeftRigidCategory C] [PivotalCategory C] in
/-- The counit of a pairing transported on both sides (definitional). -/
theorem ev_congr {X X' Y Y' : C} (p : ExactPairing X' Y') (i : X ≅ X') (j : Y ≅ Y') :
    (haveI : ExactPairing X' Y := exactPairingCongrRight j
     haveI : ExactPairing X Y := exactPairingCongrLeft i
     ε_ X Y) = Y ◁ i.hom ≫ j.hom ▷ X' ≫ ε_ X' Y' := rfl

/-- `fe` at a letter of label 0: the counit of the letter of label 1. -/
theorem fe_wire_zero (a : C) :
    fe (wirePairing a 0) = wireObj a (0 + 1) ◁
      eqToHom (congrArg (wireObj a) (by decide : (0 : ZMod 2) = 0 + 1 + 1)) ≫
      (letI := wirePairing a (0 + 1); ε_ (wireObj a (0 + 1 + 1)) (wireObj a (0 + 1))) := by
  unfold wirePairing
  rw [dif_pos rfl, dif_neg (by decide)]
  simp only [exactPairingCongr]
  rw [fe_congrLeft, fe_congrRight, fe_rigid, ev_congr]
  dsimp only [eqToIso.hom]
  rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [eqToHom_trans]
  · rfl
  · exact if_pos (by decide)

/-- `fe` at a letter of label 1: the counit of the letter of label 0 (H6, through `s = 1`). -/
theorem fe_wire_one (a : C) :
    fe (wirePairing a 1) = wireObj a (1 + 1) ◁
      eqToHom (congrArg (wireObj a) (by decide : (1 : ZMod 2) = 1 + 1 + 1)) ≫
      (letI := wirePairing a (1 + 1); ε_ (wireObj a (1 + 1 + 1)) (wireObj a (1 + 1))) := by
  unfold wirePairing
  rw [dif_neg (by decide), dif_pos (by decide)]
  simp only [exactPairingCongr]
  rw [fe_congrLeft, fe_congrRight, fe_congrLeft, fe_rigid, ev_congr, pivot_whiskerRight_pe,
    (pivotUnit_and_unitScalar (C := C)).2, Category.comp_id]
  dsimp only [eqToIso.hom]
  rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [eqToHom_trans]
  rfl

/-- The flipped counit at any letter (`fe_wire_zero`, `fe_wire_one`). -/
theorem fe_wire (a : C) (n : ZMod 2) :
    fe (wirePairing a n) = wireObj a (n + 1) ◁
      eqToHom (congrArg (wireObj a) (by revert n; decide : n = n + 1 + 1)) ≫
      (letI := wirePairing a (n + 1); ε_ (wireObj a (n + 1 + 1)) (wireObj a (n + 1))) := by
  fin_cases n
  · exact fe_wire_zero a
  · exact fe_wire_one a

/-- The counit of the letter `a`: `wireObj a.1 a.2 ⊗ wireObj a.1 (a.2 + 1) ⟶ 𝟙`. -/
def wev (a : S.Obj × ZMod 2) : wireObj (c a.1) a.2 ⊗ wireObj (c a.1) (a.2 + 1) ⟶ 𝟙_ C :=
  letI := wirePairing (c a.1) a.2
  ε_ (wireObj (c a.1) (a.2 + 1)) (wireObj (c a.1) a.2)

omit [PivotalCategory C] in
/-- `bar` of a snoc word is a cons word. -/
theorem bar_snoc (u : Word S) (b : S.Obj × ZMod 2) :
    bar (u ++ [b]) = (b.1, b.2 + 1) :: bar u := by
  simp only [bar, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]

omit [PivotalCategory C] in
/-- `bar` of a cons word is a snoc word. -/
theorem bar_cons (a : S.Obj × ZMod 2) (u : Word S) :
    bar (a :: u) = bar u ++ [(a.1, a.2 + 1)] := by
  simp only [bar, List.map_cons, List.reverse_cons]

/-- The counit of the pairing of `a :: u`, unfolded (definitional). -/
theorem ev_cons (a : S.Obj × ZMod 2) (u : Word S) :
    ev c (a :: u) = wordObj c (a :: u) ◁
      (eqToHom (congrArg (wordObj c) (bar_cons a u)) ≫
        (wordObjAppendIso c (bar u) [(a.1, a.2 + 1)]).hom ≫ _ ◁ (ρ_ _).hom) ≫
      (𝟙 _ ⊗≫ wireObj (c a.1) a.2 ◁ (ev c u ▷ wireObj (c a.1) (a.2 + 1)) ⊗≫ wev c a :
        (wireObj (c a.1) a.2 ⊗ wordObj c u) ⊗ (wordObj c (bar u) ⊗
          wireObj (c a.1) (a.2 + 1)) ⟶ 𝟙_ C) := rfl

omit [PivotalCategory C] in
/-- `bar` of the empty word (definitional). -/
theorem bar_nil : bar ([] : Word S) = [] := rfl

/-- The base case of `ev_snoc`, with `bar []` read as `[]`. -/
theorem ev_snoc_nil_shape (b : S.Obj × ZMod 2) (X : Word S)
    (hX : X = [] ++ [(b.1, b.2 + 1)]) (hX' : X = (b.1, b.2 + 1) :: []) :
    wordObj c [b] ◁ (eqToHom (congrArg (wordObj c) hX) ≫
        (wordObjAppendIso c [] [(b.1, b.2 + 1)]).hom ≫ _ ◁ (ρ_ _).hom) ≫
      (𝟙 _ ⊗≫ wireObj (c b.1) b.2 ◁ (ev c [] ▷ wireObj (c b.1) (b.2 + 1)) ⊗≫ wev c b :
        (wireObj (c b.1) b.2 ⊗ wordObj c []) ⊗ (wordObj c (bar []) ⊗
          wireObj (c b.1) (b.2 + 1)) ⟶ 𝟙_ C) =
    wordObj c ([] ++ [b]) ◁ eqToHom (congrArg (wordObj c) hX') ≫
      (wordObjAppendIso c [] [b]).hom ▷ _ ≫
      (𝟙 _ ⊗≫ wordObj c [] ◁ (wev c b ▷ wordObj c (bar [])) ⊗≫ ev c [] :
        (wordObj c [] ⊗ (wireObj (c b.1) b.2 ⊗ 𝟙_ C)) ⊗
          (wireObj (c b.1) (b.2 + 1) ⊗ wordObj c (bar [])) ⟶ 𝟙_ C) := by
  subst hX
  rw [show eqToHom (congrArg (wordObj c) hX') = 𝟙 _ from rfl, PivotalIsotopy.wAI_nil_hom, PivotalIsotopy.wAI_nil_hom,
    show ev c [] = (ρ_ _).hom from rfl]
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  dsimp only [bar_nil, wordObj]
  monoidal

/-- The shape of the inductive step of `ev_snoc`, with every word a variable: the casts are
removed by `subst`; the one exchange moves the append iso of `B ++ [a']` to the front. -/
theorem ev_snoc_shape (a b : S.Obj × ZMod 2) (u' B V Y X : Word S)
    (hV : V = (b.1, b.2 + 1) :: B) (hY : Y = B ++ [(a.1, a.2 + 1)])
    (hX : X = V ++ [(a.1, a.2 + 1)]) (hX' : X = (b.1, b.2 + 1) :: Y)
    (E : wordObj c u' ⊗ wordObj c B ⟶ 𝟙_ C) :
    (wireObj (c a.1) a.2 ⊗ wordObj c (u' ++ [b])) ◁
      (eqToHom (congrArg (wordObj c) hX) ≫
        (wordObjAppendIso c V [(a.1, a.2 + 1)]).hom ≫ _ ◁ (ρ_ _).hom) ≫
      (𝟙 _ ⊗≫ wireObj (c a.1) a.2 ◁ ((wordObj c (u' ++ [b]) ◁
        eqToHom (congrArg (wordObj c) hV) ≫ (wordObjAppendIso c u' [b]).hom ▷ _ ≫
        (𝟙 _ ⊗≫ wordObj c u' ◁ (wev c b ▷ wordObj c B) ⊗≫ E :
          (wordObj c u' ⊗ (wireObj (c b.1) b.2 ⊗ 𝟙_ C)) ⊗
            (wireObj (c b.1) (b.2 + 1) ⊗ wordObj c B) ⟶ 𝟙_ C)) ▷
          wireObj (c a.1) (a.2 + 1)) ⊗≫ wev c a :
        (wireObj (c a.1) a.2 ⊗ wordObj c (u' ++ [b])) ⊗ (wordObj c V ⊗
          wireObj (c a.1) (a.2 + 1)) ⟶ 𝟙_ C) =
    (wireObj (c a.1) a.2 ⊗ wordObj c (u' ++ [b])) ◁ eqToHom (congrArg (wordObj c) hX') ≫
      (wordObjAppendIso c (a :: u') [b]).hom ▷ _ ≫
      (𝟙 _ ⊗≫ wordObj c (a :: u') ◁ (wev c b ▷ wordObj c Y) ⊗≫
        (wordObj c (a :: u') ◁ (eqToHom (congrArg (wordObj c) hY) ≫
          (wordObjAppendIso c B [(a.1, a.2 + 1)]).hom ≫ _ ◁ (ρ_ _).hom) ≫
        (𝟙 _ ⊗≫ wireObj (c a.1) a.2 ◁ (E ▷ wireObj (c a.1) (a.2 + 1)) ⊗≫ wev c a :
          (wireObj (c a.1) a.2 ⊗ wordObj c u') ⊗ (wordObj c B ⊗
            wireObj (c a.1) (a.2 + 1)) ⟶ 𝟙_ C)) :
        (wordObj c (a :: u') ⊗ (wireObj (c b.1) b.2 ⊗ 𝟙_ C)) ⊗
          (wireObj (c b.1) (b.2 + 1) ⊗ wordObj c Y) ⟶ 𝟙_ C) := by
  subst hV hY hX
  rw [show eqToHom (congrArg (wordObj c) hX') = 𝟙 _ from rfl, PivotalIsotopy.wAI_cons_hom, PivotalIsotopy.wAI_cons_hom]
  simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  obtain ⟨fU, hfU⟩ : ∃ f : wordObj c (u' ++ [b]) ⟶
      wordObj c u' ⊗ (wireObj (c b.1) b.2 ⊗ 𝟙_ C), f = (wordObjAppendIso c u' [b]).hom :=
    ⟨_, rfl⟩
  obtain ⟨fB, hfB⟩ : ∃ f : wordObj c (B ++ [(a.1, a.2 + 1)]) ⟶
      wordObj c B ⊗ (wireObj (c a.1) (a.2 + 1) ⊗ 𝟙_ C),
      f = (wordObjAppendIso c B [(a.1, a.2 + 1)]).hom := ⟨_, rfl⟩
  rw [← hfU, ← hfB]
  dsimp only [wordObj]
  symm
  calc _ = (α_ _ _ _).inv ≫ ((wireObj (c a.1) a.2 ◁ fU) ▷ wireObj (c b.1) (b.2 + 1) ⊗≫
          (wireObj (c a.1) a.2 ⊗ wordObj c u') ◁ wev c b ⊗≫ 𝟙 _ :
          (wireObj (c a.1) a.2 ⊗ wordObj c (u' ++ [b])) ⊗ wireObj (c b.1) (b.2 + 1) ⟶
            wireObj (c a.1) a.2 ⊗ wordObj c u') ▷ wordObj c (B ++ [(a.1, a.2 + 1)]) ≫
        (wireObj (c a.1) a.2 ⊗ wordObj c u') ◁
          (fB ≫ wordObj c B ◁ (ρ_ (wireObj (c a.1) (a.2 + 1))).hom) ≫
        (𝟙 _ ⊗≫ wireObj (c a.1) a.2 ◁ (E ▷ wireObj (c a.1) (a.2 + 1)) ⊗≫ wev c a :
          (wireObj (c a.1) a.2 ⊗ wordObj c u') ⊗ (wordObj c B ⊗
            wireObj (c a.1) (a.2 + 1)) ⟶ 𝟙_ C) := by monoidal
    _ = _ := by rw [← whisker_exchange_assoc]
    _ = _ := by monoidal

/-- The snoc form of the counit of a word pairing: `ev (u ++ [b])` is the counit of the letter
`b` inside, the counit of `u` outside (induction on `u`). -/
theorem ev_snoc (u : Word S) (b : S.Obj × ZMod 2) :
    ev c (u ++ [b]) = wordObj c (u ++ [b]) ◁ eqToHom (congrArg (wordObj c) (bar_snoc u b)) ≫
      (wordObjAppendIso c u [b]).hom ▷ _ ≫
      (𝟙 _ ⊗≫ wordObj c u ◁ (wev c b ▷ wordObj c (bar u)) ⊗≫ ev c u :
        (wordObj c u ⊗ (wireObj (c b.1) b.2 ⊗ 𝟙_ C)) ⊗
          (wireObj (c b.1) (b.2 + 1) ⊗ wordObj c (bar u)) ⟶ 𝟙_ C) := by
  induction u with
  | nil =>
    show ev c [b] = _
    rw [ev_cons]
    exact ev_snoc_nil_shape c b _ (bar_cons b []) (bar_snoc [] b)
  | cons a u' ih =>
    show ev c (a :: (u' ++ [b])) = _
    rw [ev_cons c a (u' ++ [b]), ih, ev_cons c a u']
    exact ev_snoc_shape c a b u' (bar u') (bar (u' ++ [b])) (bar (a :: u'))
      (bar (a :: (u' ++ [b]))) (bar_snoc u' b) (bar_cons a u') (bar_cons a (u' ++ [b]))
      (bar_snoc (a :: u') b) (ev c u')

/-- The counit of a word pairing, transported along an equality of words. -/
theorem ev_of_eq {L L' : Word S} (h : L = L') :
    ev c L = eqToHom (congrArg (wordObj c) h) ▷ _ ≫
      _ ◁ eqToHom (congrArg (fun K => wordObj c (bar K)) h) ≫ ev c L' := by
  subst h
  simp only [eqToHom_refl, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- `fe` of the pairing of `a :: w`, unfolded (`fe_congrLeft`, `fe_tensor`). -/
theorem fe_wordPairing_cons (a : S.Obj × ZMod 2) (w : Word S) :
    fe (wordPairing c (a :: w)) =
      (eqToHom (congrArg (wordObj c) (bar_cons a w)) ≫
        (wordObjAppendIso c (bar w) [(a.1, a.2 + 1)]).hom ≫ _ ◁ (ρ_ _).hom) ▷ _ ≫
      (𝟙 _ ⊗≫ wordObj c (bar w) ◁ (fe (wirePairing (c a.1) a.2) ▷ wordObj c w) ⊗≫
        fe (wordPairing c w) :
        (wordObj c (bar w) ⊗ wireObj (c a.1) (a.2 + 1)) ⊗ (wireObj (c a.1) a.2 ⊗ wordObj c w) ⟶
          𝟙_ C) := by
  simp only [wordPairing]
  refine (fe_congrLeft _ _).trans ?_
  exact congrArg (fun t => _ ≫ t) (fe_tensor _ _)

omit [PivotalCategory C] in
/-- The shape of the inductive step of `key`, with every word a variable. -/
theorem key_shape (x : S.Obj) (n m : ZMod 2) (w D BB X Z Z' : Word S)
    (hX : X = D ++ [(x, n + 1)]) (h0 : (x, n) :: w = Z) (hZ' : Z' = (x, m) :: BB)
    (hBB : w = BB) (hm : n = m) (h2 : Z = Z')
    (wv : wireObj (c x) (n + 1) ⊗ wireObj (c x) m ⟶ 𝟙_ C) (E : wordObj c D ⊗ wordObj c BB ⟶ 𝟙_ C) :
    wordObj c X ◁ eqToHom (congrArg (wordObj c) h0) ≫
      (eqToHom (congrArg (wordObj c) hX) ▷ wordObj c Z ≫
        wordObj c (D ++ [(x, n + 1)]) ◁ eqToHom (congrArg (wordObj c) h2) ≫
        (wordObj c (D ++ [(x, n + 1)]) ◁ eqToHom (congrArg (wordObj c) hZ') ≫
          (wordObjAppendIso c D [(x, n + 1)]).hom ▷ _ ≫
          (𝟙 _ ⊗≫ wordObj c D ◁ (wv ▷ wordObj c BB) ⊗≫ E :
            (wordObj c D ⊗ (wireObj (c x) (n + 1) ⊗ 𝟙_ C)) ⊗
              (wireObj (c x) m ⊗ wordObj c BB) ⟶ 𝟙_ C))) =
    (eqToHom (congrArg (wordObj c) hX) ≫
        (wordObjAppendIso c D [(x, n + 1)]).hom ≫ _ ◁ (ρ_ _).hom) ▷ _ ≫
      (𝟙 _ ⊗≫ wordObj c D ◁ ((wireObj (c x) (n + 1) ◁
          eqToHom (congrArg (wireObj (c x)) hm) ≫ wv) ▷ wordObj c w) ⊗≫
        (wordObj c D ◁ eqToHom (congrArg (wordObj c) hBB) ≫ E) :
        (wordObj c D ⊗ wireObj (c x) (n + 1)) ⊗ (wireObj (c x) n ⊗ wordObj c w) ⟶
          𝟙_ C) := by
  subst hX h0 hZ' hm hBB
  simp only [eqToHom_refl, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  obtain ⟨fD, hfD⟩ : ∃ f : wordObj c (D ++ [(x, n + 1)]) ⟶
      wordObj c D ⊗ (wireObj (c x) (n + 1) ⊗ 𝟙_ C),
      f = (wordObjAppendIso c D [(x, n + 1)]).hom := ⟨_, rfl⟩
  rw [← hfD]
  dsimp only [wordObj]
  monoidal

/-- W5 in counit form: the counit of the pairing of `bar w`, read on `w`, is the flipped counit
of the pairing of `w` (induction on `w`: `fe_unit` at `[]`; at `a :: w`, `fe_tensor` with
`fe_wire` and the snoc form `ev_snoc` of the pairing of `bar (a :: w) = bar w ++ [a']`). -/
theorem key (w : Word S) :
    wordObj c (bar w) ◁ eqToHom (congrArg (wordObj c) (bar_bar w).symm) ≫ ev c (bar w) =
      fe (wordPairing c w) := by
  induction w with
  | nil =>
    rw [show wordObj c (bar ([] : Word S)) ◁
        eqToHom (congrArg (wordObj c) (bar_bar ([] : Word S)).symm) = 𝟙 _ from
        MonoidalCategory.whiskerLeft_id _ _]
    exact (Category.id_comp _).trans fe_unit.symm
  | cons a w ih =>
    obtain ⟨x, n⟩ := a
    rw [fe_wordPairing_cons, fe_wire, ← ih, ev_of_eq c (bar_cons (x, n) w),
      ev_snoc c (bar w) (x, n + 1)]
    exact key_shape c x n (n + 1 + 1) w (bar w) (bar (bar w)) _ _ _ (bar_cons (x, n) w)
      (bar_bar _).symm (bar_snoc _ _) (bar_bar w).symm (by revert n; decide)
      (congrArg bar (bar_cons (x, n) w)) _ _

/-- W5 (`WordPivotProp`): the letter-by-letter comparison `jW` of every word is the pivotal
isomorphism of its object. From U and H6 (`pivotUnit_and_unitScalar`), `pivot_tensor` at every
`::` (`fe_tensor`, through `pe_tensor`) and uniqueness of left duals (`wordPivot_of_key`). -/
theorem wordPivot : WordPivotProp.{w} C := fun _ c w => wordPivot_of_key c w (key c w)

end Words

end CategoryTheory.PivotalWord
