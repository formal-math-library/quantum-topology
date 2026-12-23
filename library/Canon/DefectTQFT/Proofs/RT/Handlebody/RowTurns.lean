/-
Turns of segments of a row made of smaller rows.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Turns

/-!
# Turns in an appended row

A turn of a segment of one of two rows is, on the appended row, the turn beside the other row.

## Main definitions

* `DefectTQFT.HandlebodyModel.rowAppendIso`: the object of an appended row.

## Main results

* `DefectTQFT.HandlebodyModel.rowTurn_append_left`
* `DefectTQFT.HandlebodyModel.rowTurn_append_right`
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of an appended row is the product of those of the two rows. -/
def rowAppendIso (R L : List (C × Bool)) : rowObj R ⊗ rowObj L ≅ rowObj (R ++ L) :=
  tensorListAppend _ _ ≪≫ eqToIso (congrArg RibbonGraphB.tensorList List.map_append.symm)

omit [RightRigidCategory C] in
/-- One more object in front, up to an equality of lists. -/
theorem tensorListAppend_cons_eq (a : C) {M N K : List C} (h : M ++ N = K) :
    (tensorListAppend (a :: M) N).hom ≫
        eqToHom (congrArg (fun L => RibbonGraphB.tensorList (a :: L)) h) =
      (tensorListCons a M).hom ▷ RibbonGraphB.tensorList N ≫ (α_ a _ _).hom ≫
        a ◁ ((tensorListAppend M N).hom ≫ eqToHom (congrArg RibbonGraphB.tensorList h)) ≫
          (tensorListCons a K).inv := by
  subst h
  simp [tensorListAppend_cons_hom]

omit [RightRigidCategory C] in
/-- Appending is associative, up to equalities of lists. -/
theorem tensorListAppend_assoc_eq {A B D AB BD E E' : List C} (h₁ : A ++ B = AB)
    (h₂ : B ++ D = BD) (h₃ : AB ++ D = E) (h₄ : A ++ BD = E') (h : E = E') :
    ((tensorListAppend A B).hom ≫ eqToHom (congrArg RibbonGraphB.tensorList h₁)) ▷
        RibbonGraphB.tensorList D ≫
      ((tensorListAppend AB D).hom ≫ eqToHom (congrArg RibbonGraphB.tensorList h₃)) ≫
        eqToHom (congrArg RibbonGraphB.tensorList h) =
      (α_ _ _ _).hom ≫ RibbonGraphB.tensorList A ◁
          ((tensorListAppend B D).hom ≫ eqToHom (congrArg RibbonGraphB.tensorList h₂)) ≫
        ((tensorListAppend A BD).hom ≫ eqToHom (congrArg RibbonGraphB.tensorList h₄)) := by
  subst h₁ h₂ h₃ h₄
  simpa using tensorListAppend_assoc A B D

/-- One end taken off the front of a row. -/
def rowConsIso (a : C × Bool) (R : List (C × Bool)) :
    rowObj (a :: R) ≅ endColour a ⊗ rowObj R :=
  tensorListCons (endColour a) (R.map endColour)

/-- Nothing in front. -/
theorem rowAppendIso_nil (L : List (C × Bool)) :
    (rowAppendIso [] L).hom = (λ_ (rowObj L)).hom :=
  Category.comp_id _

/-- One more end in front. -/
theorem rowAppendIso_cons (a : C × Bool) (R L : List (C × Bool)) :
    (rowAppendIso (a :: R) L).hom =
      (rowConsIso a R).hom ▷ rowObj L ≫
        (α_ (endColour a) (rowObj R) (rowObj L)).hom ≫
          endColour a ◁ (rowAppendIso R L).hom ≫ (rowConsIso a (R ++ L)).inv :=
  tensorListAppend_cons_eq (endColour a)
    (List.map_append.symm : R.map endColour ++ L.map endColour = (R ++ L).map endColour)

/-- Appending is associative. -/
theorem rowAppendIso_assoc (R L L' : List (C × Bool)) :
    (rowAppendIso R L).hom ▷ rowObj L' ≫ (rowAppendIso (R ++ L) L').hom ≫
        eqToHom (congrArg rowObj (List.append_assoc R L L')) =
      (α_ (rowObj R) (rowObj L) (rowObj L')).hom ≫ rowObj R ◁ (rowAppendIso L L').hom ≫
        (rowAppendIso R (L ++ L')).hom :=
  tensorListAppend_assoc_eq List.map_append.symm List.map_append.symm List.map_append.symm
    List.map_append.symm (congrArg (List.map endColour) (List.append_assoc R L L'))

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

omit [BraidedCategory C] in
/-- The turn read in a cut of the row. -/
theorem rowTurn_eq {R P S Q : List (C × Bool)} {i m : ℕ} (hP : R.take i = P)
    (hS : (R.drop i).take m = S) (hQ : (R.drop i).drop m = Q) (hR : R = P ++ (S ++ Q)) :
    rowTurn θ R i m = eqToHom (congrArg rowObj hR) ≫ (rowAppendIso P (S ++ Q)).inv ≫
      rowObj P ◁ ((rowAppendIso S Q).inv ≫ θ.hom.app (rowObj S) ▷ rowObj Q ≫
        (rowAppendIso S Q).hom) ≫
      (rowAppendIso P (S ++ Q)).hom ≫ eqToHom (congrArg rowObj hR.symm) := by
  subst hP hS hQ
  have hgen : ∀ {O T U P' M M' N : C} (a : O = T) (c : O = U) (d : T = U) (f : M' = M)
      (φ : P' ⊗ M ≅ T) (ψ : N ≅ M') (x : N ⟶ N),
      (eqToIso a ≪≫ φ.symm ≪≫ whiskerLeftIso P' (eqToIso f.symm ≪≫ ψ.symm)).hom ≫ P' ◁ x ≫
          (eqToIso a ≪≫ φ.symm ≪≫ whiskerLeftIso P' (eqToIso f.symm ≪≫ ψ.symm)).inv =
        eqToHom c ≫ (φ ≪≫ eqToIso d).inv ≫
          P' ◁ ((ψ ≪≫ eqToIso f).inv ≫ x ≫ (ψ ≪≫ eqToIso f).hom) ≫
            (φ ≪≫ eqToIso d).hom ≫ eqToHom c.symm := by
    intros
    subst_vars
    simp
  exact hgen _ _ _ _ _ _ _

omit [BraidedCategory C] in
/-- Turns in equal rows. -/
theorem rowTurn_congr {R R' : List (C × Bool)} (h : R = R') (i m : ℕ) :
    eqToHom (congrArg rowObj h) ≫ rowTurn θ R' i m =
      rowTurn θ R i m ≫ eqToHom (congrArg rowObj h) := by
  subst h
  simp

omit [BraidedCategory C] in
/-- The turn of an initial segment. -/
theorem rowTurn_append_zero (S Q : List (C × Bool)) :
    (rowAppendIso S Q).hom ≫ rowTurn θ (S ++ Q) 0 S.length =
      θ.hom.app (rowObj S) ▷ rowObj Q ≫ (rowAppendIso S Q).hom := by
  rw [rowTurn_eq θ (R := S ++ Q) (P := []) (S := S) (Q := Q) rfl (by simp) (by simp) rfl]
  have e := rowAppendIso_nil (S ++ Q)
  have e' : (rowAppendIso [] (S ++ Q)).inv = (λ_ (rowObj (S ++ Q))).inv :=
    Iso.inv_eq_inv _ _ |>.2 e
  simp only [eqToHom_refl, Category.id_comp, e, e']
  erw [Category.comp_id]
  show _ ≫ (λ_ _).inv ≫ 𝟙_ C ◁ _ ≫ (λ_ _).hom = _
  rw [leftUnitor_naturality, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

omit [BraidedCategory C] in
/-- The turn of a segment behind the first end. -/
theorem rowTurn_cons (a : C × Bool) (R : List (C × Bool)) (i m : ℕ) :
    rowTurn θ (a :: R) (i + 1) m =
      (rowConsIso a R).hom ≫ endColour a ◁ rowTurn θ R i m ≫ (rowConsIso a R).inv := by
  obtain ⟨P, S, Q, hP, hS, hQ, hR⟩ : ∃ P S Q, R.take i = P ∧ (R.drop i).take m = S ∧
      (R.drop i).drop m = Q ∧ R = P ++ (S ++ Q) :=
    ⟨_, _, _, rfl, rfl, rfl, (take_append_segment R i m).symm⟩
  have hR' : a :: R = (a :: P) ++ (S ++ Q) := congrArg (List.cons a) hR
  rw [rowTurn_eq θ (R := a :: R) (i := i + 1) (P := a :: P) (by simp [hP]) (by simpa using hS)
    (by simpa using hQ) hR', rowTurn_eq θ hP hS hQ hR]
  subst hR
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  generalize (rowAppendIso S Q).inv ≫ θ.hom.app (rowObj S) ▷ rowObj Q ≫
    (rowAppendIso S Q).hom = t
  refine (Iso.inv_comp_eq _).2 ?_
  rw [rowAppendIso_cons]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
    whiskerLeft_hom_inv_assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc]

omit [BraidedCategory C] in
/-- **A turn in the first of two rows.** -/
theorem rowTurn_append_left : ∀ (R L : List (C × Bool)) (i m : ℕ), i + m ≤ R.length →
    (rowAppendIso R L).hom ≫ rowTurn θ (R ++ L) i m =
      rowTurn θ R i m ▷ rowObj L ≫ (rowAppendIso R L).hom
  | R, L, 0, m, h => by
    obtain ⟨S, Q, rfl, rfl⟩ : ∃ S Q, R = S ++ Q ∧ m = S.length :=
      ⟨R.take m, R.drop m, (List.take_append_drop m R).symm,
        by rw [List.length_take, min_eq_left (by omega)]⟩
    have hA := rowAppendIso_assoc S Q L
    have h₁ := rowTurn_congr θ (List.append_assoc S Q L) 0 S.length
    have h₂ := rowTurn_append_zero θ S (Q ++ L)
    have h₃ := congrArg (fun f => f ▷ rowObj L) (rowTurn_append_zero θ S Q)
    simp only [comp_whiskerRight] at h₃
    rw [← cancel_epi ((rowAppendIso S Q).hom ▷ rowObj L),
      ← cancel_mono (eqToHom (congrArg rowObj (List.append_assoc S Q L)))]
    simp only [Category.assoc]
    rw [← h₁, reassoc_of% hA, h₂, whisker_exchange_assoc, reassoc_of% h₃, hA,
      associator_naturality_left_assoc]
    rfl
  | a :: R, L, i + 1, m, h => by
    show (rowAppendIso (a :: R) L).hom ≫ rowTurn θ (a :: (R ++ L)) (i + 1) m = _
    rw [rowTurn_cons, rowTurn_cons, rowAppendIso_cons]
    have ih := congrArg (endColour a ◁ ·)
      (rowTurn_append_left R L i m (by simpa [add_right_comm] using h))
    simp only [MonoidalCategory.whiskerLeft_comp] at ih
    simp only [Category.assoc, comp_whiskerRight, Iso.inv_hom_id_assoc,
      inv_hom_whiskerRight_assoc]
    rw [reassoc_of% ih, ← associator_naturality_middle_assoc]
  | [], _, _ + 1, _, h => absurd h (by simp)

omit [BraidedCategory C] in
/-- **A turn in the second of two rows.** -/
theorem rowTurn_append_right (L : List (C × Bool)) (i m : ℕ) : ∀ R : List (C × Bool),
    (rowAppendIso R L).hom ≫ rowTurn θ (R ++ L) (R.length + i) m =
      rowObj R ◁ rowTurn θ L i m ≫ (rowAppendIso R L).hom
  | [] => by
    have e := rowAppendIso_nil L
    simp only [List.length_nil, Nat.zero_add, e]
    exact (leftUnitor_naturality (rowTurn θ L i m)).symm
  | a :: R => by
    show (rowAppendIso (a :: R) L).hom ≫ rowTurn θ (a :: (R ++ L)) (R.length + 1 + i) m = _
    rw [Nat.add_right_comm, rowTurn_cons, rowAppendIso_cons]
    have ih := congrArg (endColour a ◁ ·) (rowTurn_append_right L i m R)
    simp only [MonoidalCategory.whiskerLeft_comp] at ih
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% ih, whisker_exchange_assoc, ← associator_naturality_right_assoc]

end DefectTQFT.HandlebodyModel

end
