/-
Twist elements as turns of feet.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.RowTurns
import Canon.Lemmas.DefectTQFT.AGS.GapLoop
import Canon.Lemmas.DefectTQFT.AGS.LoopElementNaturality
import Canon.Lemmas.DefectTQFT.AGS.CurveTwistOperator

/-!
# Twist elements as turns of feet

On the legs of the coend the inverse twist element of the second loop of a handle is, up to a
Gauss sum, the turn of the second foot of the handle, and that of the loop over a gap is the turn
of the two feet at the gap.

## Main results

* `DefectTQFT.HandlebodyModel.exists_turnsLegs_meridian`
* `DefectTQFT.HandlebodyModel.exists_turnsLegs_gap`
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory RibbonGraphB DGGPR
  DGGPR.Spanning TensorCat

noncomputable section

universe w v u

namespace DefectTQFT.HandlebodyModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C}

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
theorem length_pairRow : ∀ {n : ℕ} (X : Fin n → C), (pairRow X).length = 2 * n
  | 0, _ => rfl
  | n + 1, X => by
    rw [pairRow_succ, List.length_append, length_pairRow]
    rfl

omit [BraidedCategory C] in
/-- The twist of a whole row. -/
theorem rowTurn_self (θ : 𝟭 C ≅ 𝟭 C) (S : List (C × Bool)) :
    rowTurn θ S 0 S.length = θ.hom.app (rowObj S) := by
  have h := rowTurn_append_zero θ S []
  have e : (rowAppendIso S []).hom ≫ eqToHom (congrArg rowObj (List.append_nil S)) =
      (ρ_ (rowObj S)).hom := by
    show ((tensorListAppend (S.map endColour) []).hom ≫
      eqToHom (congrArg RibbonGraphB.tensorList
        (List.map_append (f := endColour) (l₁ := S) (l₂ := [])).symm)) ≫
        eqToHom (congrArg rowObj (List.append_nil S)) = _
    rw [tensorListAppend_nil_right]
    have hgen : ∀ {P A B D : C} (f : P ⟶ A) (a : A = B) (b : B = D) (c : D = A),
        ((f ≫ eqToHom a) ≫ eqToHom b) ≫ eqToHom c = f := fun f a b c => by
      subst a b
      simp
    exact hgen _ _ _ _
  have hc := rowTurn_congr θ (List.append_nil S) 0 S.length
  have h' := congrArg (· ≫ eqToHom (congrArg rowObj (List.append_nil S))) h
  simp only [Category.assoc, ← hc] at h'
  rw [reassoc_of% e, e] at h'
  exact (cancel_epi (ρ_ (rowObj S)).hom).1 (h'.trans (rightUnitor_naturality _))

omit [BraidedCategory C] in
/-- The twist of the second of two feet. -/
theorem rowTurn_pair (θ : 𝟭 C ≅ 𝟭 C) (a : C) :
    rowTurn θ [(a, false), (a, true)] 1 1 = (aᘁ : C) ◁ θ.hom.app a := by
  rw [rowTurn_cons]
  erw [rowTurn_self θ [(a, true)]]
  exact (Category.id_comp _).trans (Category.comp_id _)

omit [BraidedCategory C] in
/-- The two feet of a handle in front of those of another. -/
theorem rowAppendIso_pair (a b : C) :
    (rowAppendIso [(a, false), (a, true)] [(b, false), (b, true)]).hom =
      (α_ (aᘁ : C) a ((bᘁ : C) ⊗ b)).hom := by
  rw [rowAppendIso_cons, rowAppendIso_cons, rowAppendIso_nil]
  show 𝟙 ((aᘁ : C) ⊗ a) ▷ ((bᘁ : C) ⊗ b) ≫ (α_ _ _ _).hom ≫
    (aᘁ : C) ◁ ((ρ_ a).inv ▷ ((bᘁ : C) ⊗ b) ≫ (α_ _ _ _).hom ≫
      a ◁ (λ_ ((bᘁ : C) ⊗ b)).hom ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp

omit [BraidedCategory C] in
/-- The twist of the middle two of four feet. -/
theorem rowTurn_middle (θ : 𝟭 C ≅ 𝟭 C) (a b : C) :
    rowTurn θ [(a, false), (a, true), (b, false), (b, true)] 1 2 =
      (aᘁ : C) ◁ ((α_ a (bᘁ : C) b).inv ≫ θ.hom.app (a ⊗ (bᘁ : C)) ▷ b ≫
        (α_ a (bᘁ : C) b).hom) := by
  have e : (rowAppendIso [(a, true), (b, false)] [(b, true)]).hom = (α_ a (bᘁ : C) b).hom := by
    rw [rowAppendIso_cons, rowAppendIso_cons, rowAppendIso_nil]
    show 𝟙 (a ⊗ (bᘁ : C)) ▷ b ≫ (α_ _ _ _).hom ≫
      a ◁ ((ρ_ (bᘁ : C)).inv ▷ b ≫ (α_ _ _ _).hom ≫ (bᘁ : C) ◁ (λ_ b).hom ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp
  have h := rowTurn_append_zero θ [(a, true), (b, false)] [(b, true)]
  rw [e] at h
  rw [rowTurn_cons]
  refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
  exact congrArg ((aᘁ : C) ◁ ·) ((Iso.eq_inv_comp _).2 h)

/-- The legs are those of the first handles beside the last. -/
theorem pairLegs_succ (F : CoendAlgebra C) {n : ℕ} (X : Fin (n + 1) → C) :
    pairLegs F (n + 1) X = eqToHom (congrArg rowObj (pairRow_succ X)) ≫
      (rowAppendIso (pairRow fun j : Fin n => X j.castSucc)
        [(X (Fin.last n), false), (X (Fin.last n), true)]).inv ≫
      (pairLegs F n (fun j => X j.castSucc) ⊗ₘ F.ι (X (Fin.last n))) := by
  refine congrArg (eqToHom _ ≫ ·) ?_
  exact (Category.assoc _ _ _).symm

omit [BraidedCategory C] in
/-- Two cuts of a row in turn. -/
theorem rowAppendIso_inv_assoc {R R' A B T : List (C × Bool)} (h : R = R' ++ A)
    (h' : T = R ++ B) (h'' : T = R' ++ (A ++ B)) :
    eqToHom (congrArg rowObj h') ≫ (rowAppendIso R B).inv ≫
        (eqToHom (congrArg rowObj h) ≫ (rowAppendIso R' A).inv) ▷ rowObj B =
      eqToHom (congrArg rowObj h'') ≫ (rowAppendIso R' (A ++ B)).inv ≫
        rowObj R' ◁ (rowAppendIso A B).inv ≫ (α_ _ _ _).inv := by
  subst h
  subst h'
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, Iso.inv_comp_eq,
    ← cancel_epi ((rowAppendIso R' A).hom ▷ rowObj B), hom_inv_whiskerRight,
    reassoc_of% rowAppendIso_assoc R' A B]
  simp

/-- The legs are those of the first handles beside the last two. -/
theorem pairLegs_succ_succ (F : CoendAlgebra C) {n : ℕ} (X : Fin (n + 1 + 1) → C)
    (h : pairRow X = pairRow (fun j : Fin n => X j.castSucc.castSucc) ++
      ([(X (Fin.last n).castSucc, false), (X (Fin.last n).castSucc, true)] ++
        [(X (Fin.last (n + 1)), false), (X (Fin.last (n + 1)), true)])) :
    pairLegs F (n + 1 + 1) X = eqToHom (congrArg rowObj h) ≫ (rowAppendIso _ _).inv ≫
      rowObj _ ◁ (rowAppendIso [(X (Fin.last n).castSucc, false), (X (Fin.last n).castSucc, true)]
        [(X (Fin.last (n + 1)), false), (X (Fin.last (n + 1)), true)]).inv ≫
      (pairLegs F n (fun j => X j.castSucc.castSucc) ⊗ₘ
        (F.ι (X (Fin.last n).castSucc) ⊗ₘ F.ι (X (Fin.last (n + 1))))) ≫ (α_ _ _ _).inv := by
  rw [pairLegs_succ F X, pairLegs_succ F fun j : Fin (n + 1) => X j.castSucc]
  have hgen : ∀ {T T₁ T₂ T₃ T₄ R A B W K : C} (e₁ : T ⟶ T₁) (e₁' : T₁ ⟶ T₂ ⊗ B)
      (e₂ : T₂ ⟶ T₃) (e₂' : T₃ ⟶ R ⊗ A) (f₁ : T ⟶ T₄) {T₅ : C} (f₂ : T₄ ⟶ R ⊗ T₅)
      (f₃ : R ⊗ T₅ ⟶ R ⊗ (A ⊗ B)) (l : R ⟶ W) (x : A ⟶ K) (y : B ⟶ K),
      e₁ ≫ e₁' ≫ (e₂ ≫ e₂') ▷ B = f₁ ≫ f₂ ≫ f₃ ≫ (α_ _ _ _).inv →
      e₁ ≫ e₁' ≫ ((e₂ ≫ e₂' ≫ (l ⊗ₘ x)) ⊗ₘ y) =
        f₁ ≫ f₂ ≫ f₃ ≫ (l ⊗ₘ (x ⊗ₘ y)) ≫ (α_ _ _ _).inv := by
    intros
    rename_i hyp
    rw [associator_inv_naturality, ← reassoc_of% hyp, ← tensorHom_id, tensorHom_comp_tensorHom]
    simp
  exact hgen _ _ _ _ _ _ _ _ _ _ (rowAppendIso_inv_assoc
    (pairRow_succ fun j : Fin (n + 1) => X j.castSucc) (pairRow_succ X) h)

/-- The power of the coend on which the loops act is the one in which the legs end. -/
theorem tensorPow_eq_rec (F : CoendAlgebra C) : ∀ n : ℕ,
    GluingPattern.tensorPow F.X n =
      Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ (Y : C) => Y ⊗ F.X) n
  | 0 => rfl
  | n + 1 => by
    have h := congrArg (fun Y : C => Y ⊗ F.X) (tensorPow_eq_rec F n)
    exact h

/-- The legs, ending in the power of the coend on which the loops act. -/
def powLegs (F : CoendAlgebra C) (n : ℕ) (X : Fin n → C) :
    rowObj (pairRow X) ⟶ GluingPattern.tensorPow F.X n :=
  pairLegs F n X ≫ eqToHom (tensorPow_eq_rec F n).symm

theorem powLegs_succ (F : CoendAlgebra C) {n : ℕ} (X : Fin (n + 1) → C) :
    powLegs F (n + 1) X = eqToHom (congrArg rowObj (pairRow_succ X)) ≫
      (rowAppendIso (pairRow fun j : Fin n => X j.castSucc)
        [(X (Fin.last n), false), (X (Fin.last n), true)]).inv ≫
      (powLegs F n (fun j => X j.castSucc) ⊗ₘ F.ι (X (Fin.last n))) := by
  have hgen : ∀ {T T₁ R A P Q B : C} (e : Q = P) (e' : Q ⊗ B = P ⊗ B) (f : T ⟶ T₁)
      (g : T₁ ⟶ R ⊗ A) (l : R ⟶ Q) (x : A ⟶ B),
      (f ≫ g ≫ (l ⊗ₘ x)) ≫ eqToHom e' = f ≫ g ≫ ((l ≫ eqToHom e) ⊗ₘ x) := by
    intro T T₁ R A P Q B e e' f g l x
    subst e
    simp
  show pairLegs F (n + 1) X ≫ eqToHom (tensorPow_eq_rec F (n + 1)).symm = _
  rw [pairLegs_succ F X]
  exact hgen (tensorPow_eq_rec F n).symm (tensorPow_eq_rec F (n + 1)).symm _ _ _ _

theorem powLegs_succ_succ (F : CoendAlgebra C) {n : ℕ} (X : Fin (n + 1 + 1) → C)
    (h : pairRow X = pairRow (fun j : Fin n => X j.castSucc.castSucc) ++
      ([(X (Fin.last n).castSucc, false), (X (Fin.last n).castSucc, true)] ++
        [(X (Fin.last (n + 1)), false), (X (Fin.last (n + 1)), true)])) :
    powLegs F (n + 1 + 1) X = eqToHom (congrArg rowObj h) ≫ (rowAppendIso _ _).inv ≫
      rowObj _ ◁ (rowAppendIso [(X (Fin.last n).castSucc, false), (X (Fin.last n).castSucc, true)]
        [(X (Fin.last (n + 1)), false), (X (Fin.last (n + 1)), true)]).inv ≫
      (powLegs F n (fun j => X j.castSucc.castSucc) ⊗ₘ
        (F.ι (X (Fin.last n).castSucc) ⊗ₘ F.ι (X (Fin.last (n + 1))))) ≫ (α_ _ _ _).inv := by
  have hgen : ∀ {T T₁ T₂ R A P Q B B' : C} (e : Q = P) (e' : (Q ⊗ B) ⊗ B' = (P ⊗ B) ⊗ B')
      (f : T ⟶ T₁) (g : T₁ ⟶ T₂) (g' : T₂ ⟶ R ⊗ A) (l : R ⟶ Q) (x : A ⟶ B ⊗ B'),
      (f ≫ g ≫ g' ≫ (l ⊗ₘ x) ≫ (α_ Q B B').inv) ≫ eqToHom e' =
        f ≫ g ≫ g' ≫ ((l ≫ eqToHom e) ⊗ₘ x) ≫ (α_ P B B').inv := by
    intro T T₁ T₂ R A P Q B B' e e' f g g' l x
    subst e
    simp
  show pairLegs F (n + 1 + 1) X ≫ eqToHom (tensorPow_eq_rec F (n + 1 + 1)).symm = _
  rw [pairLegs_succ_succ F X h]
  exact hgen (tensorPow_eq_rec F n).symm (tensorPow_eq_rec F (n + 1 + 1)).symm _ _ _ _ _

theorem pairLegs_comp_of_powLegs (F : CoendAlgebra C) {n : ℕ} {X : Fin n → C}
    {r : rowObj (pairRow X) ⟶ rowObj (pairRow X)}
    {K : GluingPattern.tensorPow F.X n ⟶ GluingPattern.tensorPow F.X n}
    (h : powLegs F n X ≫ K = r ≫ powLegs F n X) :
    pairLegs F n X ≫ eqToHom (tensorPow_eq_rec F n).symm ≫ K ≫ eqToHom (tensorPow_eq_rec F n) =
      r ≫ pairLegs F n X := by
  have h' := congrArg (· ≫ eqToHom (tensorPow_eq_rec F n)) h
  simpa only [powLegs, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h'

section Families

variable {W Y : C}

omit [RightRigidCategory C] in
/-- The loop of the two factors at a gap, read behind the others. -/
theorem whiskerLeft_associator_comp (W : C) (V : C) (p : V ⊗ Y ⟶ V ⊗ Y)
    (q : V ⊗ Y ⟶ V ⊗ Y) :
    V ◁ (α_ W Y Y).hom ≫ conjLeft W (conjLeft Y p ≫ AGS.extendRight Y q) =
      (conjLeft (W ⊗ Y) p ≫ AGS.extendRight Y (conjLeft W q)) ≫ V ◁ (α_ W Y Y).hom := by
  rw [conjLeft_comp, conjLeft_tensor, AGS.conjLeft_extendRight]
  simp [AGS.extendRight]

omit [RightRigidCategory C] in
/-- A loop past a pair of feet, regrouped. -/
theorem whiskerLeft_regroup_conjLeft (A a B b V : C) (h : V ⊗ B ⟶ V ⊗ B) :
    V ◁ (A ◁ (α_ a B b).hom ≫ (α_ A a (B ⊗ b)).inv) ≫
        conjLeft (A ⊗ a) (AGS.extendRight b h) =
      conjLeft A (AGS.extendRight b (conjLeft a h)) ≫
        V ◁ (A ◁ (α_ a B b).hom ≫ (α_ A a (B ⊗ b)).inv) := by
  simp only [conjLeft, AGS.extendRight, braiding_tensor_right_hom, braiding_tensor_right_inv,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

omit [RightRigidCategory C] in
/-- A loop round the second of four feet, regrouped. -/
theorem whiskerLeft_regroup_extendRight (A a B b V : C) (h : V ⊗ a ⟶ V ⊗ a) :
    V ◁ (A ◁ (α_ a B b).hom ≫ (α_ A a (B ⊗ b)).inv) ≫
        AGS.extendRight (B ⊗ b) (conjLeft A h) =
      conjLeft A (AGS.extendRight b (AGS.extendRight B h)) ≫
        V ◁ (A ◁ (α_ a B b).hom ≫ (α_ A a (B ⊗ b)).inv) := by
  simp only [conjLeft, AGS.extendRight, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  monoidal

end Families

variable {Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X}
  (hΨ : ∀ (V X : C) [HasRightDual X], V ◁ F.ι X ≫ Ψ V =
    conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ F.ι X)

include hΨ in
/-- The loop of a gap on two pairs of feet: it is the loop round the inner two. -/
theorem whiskerLeft_gapLegs (hΨa : AGS.IsActionFamily Ψ) (a b V : C) :
    V ◁ (((aᘁ : C) ◁ (α_ a (bᘁ : C) b).hom ≫ (α_ (aᘁ : C) a ((bᘁ : C) ⊗ b)).inv) ≫
        (F.ι a ⊗ₘ F.ι b)) ≫
        (conjLeft F.X (footFamily F hΨa V) ≫ AGS.extendRight F.X (Ψ V)) =
      conjLeft (aᘁ : C) (AGS.extendRight b
          ((β_ V (a ⊗ (bᘁ : C))).hom ≫ (β_ (a ⊗ (bᘁ : C)) V).hom)) ≫
        V ◁ (((aᘁ : C) ◁ (α_ a (bᘁ : C) b).hom ≫ (α_ (aᘁ : C) a ((bᘁ : C) ⊗ b)).inv) ≫
          (F.ι a ⊗ₘ F.ι b)) := by
  have h₁ : V ◁ (F.ι a ⊗ₘ F.ι b) ≫ conjLeft F.X (footFamily F hΨa V) =
      conjLeft ((aᘁ : C) ⊗ a) (AGS.extendRight b
        ((β_ V (bᘁ : C)).hom ≫ (β_ (bᘁ : C) V).hom)) ≫ V ◁ (F.ι a ⊗ₘ F.ι b) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← conjLeft_whiskerLeft F.X (F.ι b), ← conjLeft_comp,
      whiskerLeft_ι_comp_footFamily F hΨa hΨ, conjLeft_comp,
      conjLeft_naturality_assoc]
  have h₂ : V ◁ (F.ι a ⊗ₘ F.ι b) ≫ AGS.extendRight F.X (Ψ V) =
      AGS.extendRight ((bᘁ : C) ⊗ b) (conjLeft (aᘁ : C) ((β_ V a).hom ≫ (β_ a V).hom)) ≫
        V ◁ (F.ι a ⊗ₘ F.ι b) := by
    have h := congrArg (fun f => (α_ V ((aᘁ : C) ⊗ a) ((bᘁ : C) ⊗ b)).inv ≫
      (V ⊗ ((aᘁ : C) ⊗ a)) ◁ F.ι b ≫ f ▷ F.X ≫ (α_ V F.X F.X).hom) (hΨ V a)
    simp only [comp_whiskerRight, Category.assoc] at h
    rw [MonoidalCategory.tensorHom_def']
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [AGS.extendRight]; monoidal
    · rw [whisker_exchange_assoc]; simp only [AGS.extendRight]; monoidal
  rw [monodromy_tensor_right, MonoidalCategory.whiskerLeft_comp V _ (F.ι a ⊗ₘ F.ι b),
    Category.assoc, reassoc_of% h₁, h₂, reassoc_of% whiskerLeft_regroup_conjLeft,
    ← Category.assoc (V ◁ _) (AGS.extendRight _ _), whiskerLeft_regroup_extendRight,
    Category.assoc]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
  rw [← conjLeft_comp]
  refine congrArg (conjLeft (aᘁ : C)) ?_
  simp

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] (hθ : IsModular k θ)

omit [IsAlgClosed k] [IsFusion k C] [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] [BraidedCategory C] in
/-- A turn in the first of two rows through legs of the rows. -/
theorem legs_turn_left (θ : 𝟭 C ≅ 𝟭 C) {T R L : List (C × Bool)} (h : T = R ++ L) {i m : ℕ}
    (hm : i + m ≤ R.length) {W Y : C} (l : rowObj R ⟶ W) (f : rowObj L ⟶ Y) {t : W ⟶ W} {c : k}
    (ht : l ≫ t = c • (rowTurn θ R i m ≫ l)) :
    (eqToHom (congrArg rowObj h) ≫ (rowAppendIso R L).inv ≫ (l ⊗ₘ f)) ≫ t ▷ Y =
      c • (rowTurn θ T i m ≫ eqToHom (congrArg rowObj h) ≫ (rowAppendIso R L).inv ≫ (l ⊗ₘ f)) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [← cancel_epi (rowAppendIso R L).hom, Iso.hom_inv_id_assoc, Linear.comp_smul,
    reassoc_of% rowTurn_append_left θ R L i m hm, Iso.hom_inv_id_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.comp_id, ht, MonoidalCategory.tensorHom_def,
    MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    comp_whiskerRight, Category.assoc]

omit [IsAlgClosed k] [IsFusion k C] [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] [BraidedCategory C] in
/-- A turn in the second of two rows through legs of the rows. -/
theorem legs_turn_right (θ : 𝟭 C ≅ 𝟭 C) {T R L : List (C × Bool)} (h : T = R ++ L) {i m : ℕ}
    {W Y : C} (l : rowObj R ⟶ W) (f : rowObj L ⟶ Y) {t : Y ⟶ Y} {c : k}
    (ht : f ≫ t = c • (rowTurn θ L i m ≫ f)) :
    (eqToHom (congrArg rowObj h) ≫ (rowAppendIso R L).inv ≫ (l ⊗ₘ f)) ≫ W ◁ t =
      c • (rowTurn θ T (R.length + i) m ≫
        eqToHom (congrArg rowObj h) ≫ (rowAppendIso R L).inv ≫ (l ⊗ₘ f)) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [← cancel_epi (rowAppendIso R L).hom, Iso.hom_inv_id_assoc, Linear.comp_smul,
    reassoc_of% rowTurn_append_right θ L i m R, Iso.hom_inv_id_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, ht, MonoidalCategory.tensorHom_def',
    MonoidalCategory.tensorHom_def', MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

include hθ hΨ in
/-- The element of a meridian on the legs. -/
theorem pairLegs_comp_meridian : ∀ (n j : ℕ), j < n → ∀ X : Fin n → C,
    powLegs F n X ≫ twistElementInv k θ (slotFamily F Ψ n j) =
      gaussSum k θ (-1) • (rowTurn θ (pairRow X) (2 * j + 1) 1 ≫ powLegs F n X)
  | 0, j, h, _ => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h, X => by
    have hlen : (pairRow fun i : Fin n => X i.castSucc).length = 2 * n := length_pairRow _
    rw [powLegs_succ]
    rcases Nat.lt_or_ge j n with hj | hj
    · have hs : slotFamily F Ψ (n + 1) j = fun V => AGS.extendRight F.X (slotFamily F Ψ n j V) :=
        funext fun V => by simp [slotFamily, hj]; rfl
      erw [hs, twistElementInv_extendRight]
      exact legs_turn_left θ (pairRow_succ X) (by omega) _ _ (pairLegs_comp_meridian n j hj _)
    · obtain rfl : j = n := by omega
      have hs : slotFamily F Ψ (j + 1) j =
          fun V => conjLeft (GluingPattern.tensorPow F.X j) (Ψ V) :=
        funext fun V => by simp [slotFamily]; rfl
      have hι : F.ι (X (Fin.last j)) ≫ twistElementInv k θ Ψ = gaussSum k θ (-1) •
          (rowTurn θ [(X (Fin.last j), false), (X (Fin.last j), true)] 1 1 ≫
            F.ι (X (Fin.last j))) := by
        rw [twistElementInv_intertwine _ fun V => hΨ V _, twistElementInv_conjLeft,
          twistElementInv_monodromy hθ F, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
          rowTurn_pair]
        rfl
      erw [hs, twistElementInv_conjLeft]
      rw [← hlen]
      exact legs_turn_right θ (pairRow_succ X) _ _ hι

include hθ hΨ in
/-- The element of the loop over a gap on the legs. -/
theorem pairLegs_comp_gap (hΨa : AGS.IsActionFamily Ψ) : ∀ (n i : ℕ), i + 1 < n →
    ∀ X : Fin n → C,
    powLegs F n X ≫ twistElementInv k θ
        (productFamily (slotFamily F Ψ n i) (slotFamily F (footFamily F hΨa) n (i + 1))) =
      gaussSum k θ (-1) • (rowTurn θ (pairRow X) (2 * i + 1) 2 ≫ powLegs F n X)
  | 0, i, h, _ => absurd h (by omega)
  | n + 1, i, h, X => by
    rcases Nat.lt_or_ge (i + 1) n with hj | hj
    · have hlen : (pairRow fun i : Fin n => X i.castSucc).length = 2 * n := length_pairRow _
      have hs : productFamily (slotFamily F Ψ (n + 1) i)
          (slotFamily F (footFamily F hΨa) (n + 1) (i + 1)) =
          fun V => AGS.extendRight F.X (productFamily (slotFamily F Ψ n i)
            (slotFamily F (footFamily F hΨa) n (i + 1)) V) :=
        funext fun V => by
          have e : ∀ x y : V ⊗ GluingPattern.tensorPow F.X n ⟶ V ⊗ GluingPattern.tensorPow F.X n,
              AGS.extendRight F.X (x ≫ y) = AGS.extendRight F.X x ≫ AGS.extendRight F.X y :=
            fun x y => by simp [AGS.extendRight]
          simp only [productFamily, slotFamily]
          exact (congrArg₂ (· ≫ ·) (if_pos hj) (if_pos (show i < n by omega))).trans (e _ _).symm
      rw [powLegs_succ]
      erw [hs, twistElementInv_extendRight]
      exact legs_turn_left θ (pairRow_succ X) (by omega) _ _ (pairLegs_comp_gap hΨa n i hj _)
    · obtain rfl : n = i + 1 := by omega
      set W := GluingPattern.tensorPow F.X i
      set a := X (Fin.last i).castSucc
      set b := X (Fin.last (i + 1))
      set R := pairRow fun j : Fin i => X j.castSucc.castSucc with hR
      have hlen : R.length = 2 * i := length_pairRow _
      have hrow : pairRow X = R ++ ([(a, false), (a, true)] ++ [(b, false), (b, true)]) := by
        rw [pairRow_succ X, pairRow_succ fun j : Fin (i + 1) => X j.castSucc, List.append_assoc]
      set Γ := fun V => conjLeft F.X (footFamily F hΨa V) ≫ AGS.extendRight F.X (Ψ V) with hΓ
      have hP : (α_ W F.X F.X).hom ≫ twistElementInv k θ (fun V => conjLeft W (Γ V)) =
          twistElementInv k θ (productFamily (slotFamily F Ψ (i + 1 + 1) i)
            (slotFamily F (footFamily F hΨa) (i + 1 + 1) (i + 1))) ≫ (α_ W F.X F.X).hom :=
        twistElementInv_intertwine _ fun V => by
          simp only [hΓ, productFamily, slotFamily, lt_irrefl, Nat.lt_succ_self]
          exact whiskerLeft_associator_comp W V _ _
      have hι : ((rowAppendIso [(a, false), (a, true)] [(b, false), (b, true)]).inv ≫
          (F.ι a ⊗ₘ F.ι b)) ≫ twistElementInv k θ Γ = gaussSum k θ (-1) •
          (rowTurn θ [(a, false), (a, true), (b, false), (b, true)] 1 2 ≫
            (rowAppendIso [(a, false), (a, true)] [(b, false), (b, true)]).inv ≫
              (F.ι a ⊗ₘ F.ι b)) := by
        have hgen : ∀ {Z A B U : C} (e : Z ≅ A) (al : A ≅ B) (f : A ⟶ U) (t : U ⟶ U) (p : Z ⟶ Z)
            (r : B ⟶ B) (c : k), (e.hom ≫ f) ≫ t = c • (p ≫ e.hom ≫ f) →
            r = al.inv ≫ e.inv ≫ p ≫ e.hom ≫ al.hom →
            (al.inv ≫ f) ≫ t = c • (r ≫ al.inv ≫ f) := by
          intro Z A B U e al f t p r c h hr
          subst hr
          rw [← cancel_epi (e.hom ≫ al.hom)]
          simpa [Linear.comp_smul] using h
        have h := twistElementInv_intertwine (k := k) (θ := θ)
          (((aᘁ : C) ◁ (α_ a (bᘁ : C) b).hom ≫ (α_ (aᘁ : C) a ((bᘁ : C) ⊗ b)).inv) ≫
            (F.ι a ⊗ₘ F.ι b)) (whiskerLeft_gapLegs hΨ hΨa a b)
        rw [twistElementInv_conjLeft, twistElementInv_extendRight,
          twistElementInv_monodromy hθ F, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp] at h
        rw [show rowAppendIso [(a, false), (a, true)] [(b, false), (b, true)] =
          α_ (aᘁ : C) a ((bᘁ : C) ⊗ b) from Iso.ext (rowAppendIso_pair a b)]
        exact hgen (whiskerLeftIso (aᘁ : C) (α_ a (bᘁ : C) b) ≪≫ (α_ _ _ _).symm) _ _ _ _ _ _ h
          ((rowTurn_middle θ a b).trans (by
            simp only [whiskerLeftIso_inv, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_hom,
              Iso.symm_hom, Iso.symm_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
            erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
            rfl))
      have hstep := legs_turn_right θ hrow
        (powLegs F i fun j => X j.castSucc.castSucc) _ hι
      rw [powLegs_succ_succ F X hrow, hlen] at *
      rw [twistElementInv_conjLeft] at hP
      have hgen : ∀ {T T₁ R A B Z U U' : C} (f₁ : T ⟶ T₁) (f₂ : T₁ ⟶ R ⊗ A) (g : A ⟶ B)
          (l : R ⟶ Z) (x : B ⟶ U) (al : U' ≅ Z ⊗ U) (t : U' ⟶ U') (t' : Z ⊗ U ⟶ Z ⊗ U)
          (c : k) (r : T ⟶ T), al.inv ≫ t = t' ≫ al.inv →
          (f₁ ≫ f₂ ≫ (l ⊗ₘ (g ≫ x))) ≫ t' = c • (r ≫ f₁ ≫ f₂ ≫ (l ⊗ₘ (g ≫ x))) →
          (f₁ ≫ f₂ ≫ R ◁ g ≫ (l ⊗ₘ x) ≫ al.inv) ≫ t =
            c • (r ≫ f₁ ≫ f₂ ≫ R ◁ g ≫ (l ⊗ₘ x) ≫ al.inv) := by
        intro T T₁ R A B Z U U' f₁ f₂ g l x al t t' c r ht h
        have h' := congrArg (· ≫ al.inv) h
        simp only [Category.assoc, Linear.smul_comp, ← ht] at h'
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
        simpa only [Category.assoc] using h'
      exact hgen _ _ _ _ _ (α_ W F.X F.X) _ _ _ _ ((Iso.eq_comp_inv _).2
        ((Category.assoc _ _ _).trans ((congrArg ((α_ W F.X F.X).inv ≫ ·) hP.symm).trans
          (Iso.inv_hom_id_assoc _ _)))) hstep

omit [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
include hθ in
/-- The Gauss sum of the inverse twist is not zero. -/
theorem gaussSum_neg_one_ne_zero : gaussSum k θ (-1) ≠ 0 := by
  classical
  intro h
  have := hθ.gaussSum_mul_gaussSum k
  rw [h, mul_zero] at this
  exact (hθ.isUnit_premodularDim k).ne_zero this.symm

include hθ hΨ in
/-- **The turn of the second foot of a handle** is the inverse twist of its second loop. -/
theorem exists_turnsLegs_meridian {n : ℕ} (j : Fin n)
    (hr : AGS.IsActionFamily (slotFamily F Ψ n j)) :
    ∃ (K : GluingPattern.tensorPow F.X n ⟶ GluingPattern.tensorPow F.X n) (c : k),
      c ≠ 0 ∧ TurnsLegs θ F n (2 * j + 1) 1
        (eqToHom (tensorPow_eq_rec F n).symm ≫ K ≫ eqToHom (tensorPow_eq_rec F n)) ∧
        K = c • (twistAut hθ F hr).inv := by
  classical
  have hg := gaussSum_neg_one_ne_zero hθ
  have hd := (hθ.isUnit_premodularDim k).ne_zero
  refine ⟨(gaussSum k θ (-1))⁻¹ • twistElementInv k θ (slotFamily F Ψ n j),
    (gaussSum k θ (-1))⁻¹ * premodularDim k θ, mul_ne_zero (inv_ne_zero hg) hd,
    fun X => pairLegs_comp_of_powLegs F ?_, ?_⟩
  · rw [Linear.comp_smul, pairLegs_comp_meridian hΨ hθ n j j.isLt, smul_smul, inv_mul_cancel₀ hg,
      one_smul]
  · show _ = _ • ((premodularDim k θ)⁻¹ • _)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hd, mul_one]

include hθ hΨ in
/-- **The turn of the two feet at a gap** is the inverse twist of the loop joining the two handles,
carried by the turn of the second handle. -/
theorem exists_turnsLegs_gap (hΨa : AGS.IsActionFamily Ψ) (htw : ∀ V : C, η_ V (Vᘁ : C) ≫
      (θ.hom.app V ≫ θ.hom.app V) ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
        (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C)) {n : ℕ}
    (hφ : AGS.IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) n (loopSlotFamily F Ψ n))
    {i i' : Fin n} (h : (i' : ℕ) = i + 1) :
    ∃ (K : GluingPattern.tensorPow F.X n ⟶ GluingPattern.tensorPow F.X n) (c : k),
      c ≠ 0 ∧ TurnsLegs θ F n (2 * i + 1) 2
        (eqToHom (tensorPow_eq_rec F n).symm ≫ K ≫ eqToHom (tensorPow_eq_rec F n)) ∧
        K = c • (gapImplementer F hθ hφ i' *
          twistAut hθ F (isActionFamily_chain hφ (show (i : ℕ) < i' by omega)) *
            (gapImplementer F hθ hφ i')⁻¹).inv := by
  classical
  have hg := gaussSum_neg_one_ne_zero hθ
  have hd := (hθ.isUnit_premodularDim k).ne_zero
  have hc := conjFamily_gapImplementer_chain F hΨa hΨ hθ hφ htw (show (i : ℕ) < i' by omega)
  refine ⟨(gaussSum k θ (-1))⁻¹ • twistElementInv k θ
      (productFamily (slotFamily F Ψ n i) (slotFamily F (footFamily F hΨa) n i')),
    (gaussSum k θ (-1))⁻¹ * premodularDim k θ, mul_ne_zero (inv_ne_zero hg) hd,
    fun X => pairLegs_comp_of_powLegs F ?_, ?_⟩
  · rw [Linear.comp_smul, h, pairLegs_comp_gap hΨ hθ hΨa n i (by omega), smul_smul,
      inv_mul_cancel₀ hg, one_smul]
  · rw [← hc]
    erw [twistElementInv_conjFamily (k := k) (θ := θ)]
    show _ = ((gaussSum k θ (-1))⁻¹ * premodularDim k θ) • (((gapImplementer F hθ hφ i').inv ≫
      ((premodularDim k θ)⁻¹ • _)) ≫ (gapImplementer F hθ hφ i').hom)
    rw [Linear.comp_smul, Linear.smul_comp, Category.assoc, smul_smul, mul_assoc,
      mul_inv_cancel₀ hd, mul_one]

end DefectTQFT.HandlebodyModel

end
