/-
The effects of the primitive operations on a line of identical anyons.
-/
import Canon.Anyon.LineProtocol
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.Anyon.MeasurementOnly.CurveProjection
import Canon.Lemmas.Anyon.ProtocolProbability

/-!
# The primitive operations of line protocols

The identifications of products of charges are unitary, so inserting a block in a unit state is an
isometry and an exchange is unitary; an effect keeps every total charge and acts linearly.

* `Anyon.dagger_lineSplit`, `Anyon.insertBlock_comp_dagger`, `Anyon.lineExchange_comp_dagger`.
* `Anyon.lineNormSq_single`: the norm of a state of one number of anyons.
* `Anyon.applyHistory_sector_eq_zero`: no record changes the total charge.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The identification that splits a product of charges is unitary. -/
theorem dagger_appendIso : ∀ l l' : List C, dagger (appendIso l l').hom = (appendIso l l').inv
  | [], l' => by
    change dagger (λ_ (chargeTensor l')).inv = (λ_ (chargeTensor l')).hom
    rw [← IsUnitaryFusion.dagger_leftUnitor, dagger_dagger]
  | a :: l, l' => by
    change dagger (a ◁ (appendIso l l').hom ≫ (α_ a (chargeTensor l) (chargeTensor l')).inv) =
      (α_ a (chargeTensor l) (chargeTensor l')).hom ≫ a ◁ (appendIso l l').inv
    rw [dagger_comp, IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_whiskerLeft,
      dagger_appendIso l l']

/-- Splitting a line is unitary. -/
theorem dagger_lineSplit (x : C) (j k : ℕ) :
    dagger (lineSplit x j k).hom = (lineSplit x j k).inv := by
  simp [lineSplit, dagger_comp, dagger_appendIso, DaggerCategory.dagger_eqToHom]

/-- Rejoining a line is unitary. -/
theorem dagger_lineSplit_inv (x : C) (j k : ℕ) :
    dagger (lineSplit x j k).inv = (lineSplit x j k).hom := by
  rw [← dagger_lineSplit, dagger_dagger]

/-- A unit state of total charge `1` is an isometry. -/
theorem comp_dagger_of_isUnitState {X : C} {v : 𝟙_ C ⟶ X} (hv : IsUnitState v) :
    v ≫ dagger v = 𝟙 (𝟙_ C) := by
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  rw [comp_dagger_self_eq_stateNormSq, hv, Complex.ofReal_one, one_smul]

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- A composite of isometries is an isometry. -/
private theorem isometry_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ dagger f = 𝟙 X)
    (hg : g ≫ dagger g = 𝟙 Y) : (f ≫ g) ≫ dagger (f ≫ g) = 𝟙 X := by
  rw [dagger_comp, Category.assoc, ← Category.assoc g, hg, Category.id_comp, hf]

/-- Inserting a block in a unit state is an isometry. -/
theorem insertBlock_comp_dagger (x : C) (p q : ℕ) {k : ℕ}
    {v : 𝟙_ C ⟶ chargeTensor (List.replicate k x)} (hv : IsUnitState v) :
    insertBlock x p q v ≫ dagger (insertBlock x p q v) = 𝟙 _ := by
  have hL : ∀ {X Y : C} {f : X ⟶ Y} (Z : C), f ≫ dagger f = 𝟙 X →
      (Z ◁ f) ≫ dagger (Z ◁ f) = 𝟙 _ := fun {X Y f} Z h => by
    rw [IsUnitaryFusion.dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, h,
      MonoidalCategory.whiskerLeft_id]
  refine isometry_comp (by rw [dagger_lineSplit, Iso.hom_inv_id])
    (isometry_comp (hL _ (isometry_comp ?_ (isometry_comp ?_ ?_))) ?_)
  · rw [← IsUnitaryFusion.dagger_leftUnitor, dagger_dagger, IsUnitaryFusion.dagger_leftUnitor,
      Iso.inv_hom_id]
  · rw [IsUnitaryFusion.dagger_whiskerRight, ← comp_whiskerRight, comp_dagger_of_isUnitState hv,
      id_whiskerRight]
  · rw [dagger_lineSplit_inv, Iso.inv_hom_id]
  · rw [dagger_lineSplit_inv, Iso.inv_hom_id]

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- Splitting off an empty segment at the end is the right unitor. -/
theorem appendIso_nil : ∀ l : List C,
    (appendIso l []).hom ≫ (ρ_ (chargeTensor l)).hom =
      eqToHom (congrArg chargeTensor (List.append_nil l))
  | [] => by
    change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    rw [← unitors_equal, Iso.inv_hom_id]
  | a :: l => by
    change (a ◁ (appendIso l []).hom ≫ (α_ a (chargeTensor l) (𝟙_ C)).inv) ≫
      (ρ_ (a ⊗ chargeTensor l)).hom = _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (a ◁ (appendIso l []).hom ≫ ·)
      (MonoidalCategory.whiskerLeft_rightUnitor a (chargeTensor l)).symm).trans ?_
    refine (MonoidalCategory.whiskerLeft_comp a _ _).symm.trans ?_
    exact (congrArg (a ◁ ·) (appendIso_nil l)).trans (whiskerLeft_eqToHom a _)

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- The product of the states of one block is the state of that block. -/
theorem blockProduct_one (x y : C) (m : ℕ) (f : Fin 1 → (y ⟶ chargeTensor (List.replicate m x))) :
    blockProduct x y m 1 f = (ρ_ y).hom ≫ f 0 ≫
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (one_mul m).symm) := by
  have h0 : ∀ (N : ℕ) (hN : 0 = N), (f 0 ⊗ₘ (eqToHom (congrArg
      (fun N => chargeTensor (List.replicate N x)) hN) : 𝟙_ C ⟶ chargeTensor (List.replicate N x))) ≫
        (lineSplit x m N).inv = (ρ_ y).hom ≫ f 0 ≫ eqToHom (congrArg
          (fun N => chargeTensor (List.replicate N x)) (by omega : m = m + N)) := by
    rintro _ rfl
    have h1 := appendIso_nil (List.replicate m x)
    have h2 : (lineSplit x m 0).hom ≫ (ρ_ (chargeTensor (List.replicate m x))).hom =
        eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (add_zero m)) := by
      simp only [lineSplit, Iso.trans_hom, eqToIso.hom]
      exact (Category.assoc _ _ _).trans
        ((congrArg (eqToHom _ ≫ ·) h1).trans (eqToHom_trans _ _))
    have h3 : (lineSplit x m 0).inv =
        (ρ_ (chargeTensor (List.replicate m x))).hom ≫
          eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (add_zero m).symm) := by
      refine (cancel_epi (lineSplit x m 0).hom).1 ?_
      rw [Iso.hom_inv_id]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (fun e => e ≫ eqToHom _) h2.symm)
      simp
    rw [h3]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (fun e => e ≫ eqToHom _) ?_
    change (f 0 ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom = _
    rw [tensorHom_id]
    exact rightUnitor_naturality (f 0)
  change (f 0 ⊗ₘ eqToHom _) ≫ (lineSplit x m (0 * m)).inv ≫ eqToHom _ = _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun e => e ≫ eqToHom _) (h0 (0 * m) (by simp))).trans ?_
  simp

variable [BraidedCategory C] [IsUnitaryBraidedFusion C]

omit [IsCStarFusion C] in
/-- An exchange is unitary. -/
theorem lineExchange_comp_dagger (x : C) {N : ℕ} (i : Fin (N - 1)) (ε : Bool) :
    lineExchange x i ε ≫ dagger (lineExchange x i ε) = 𝟙 _ := by
  simp only [lineExchange, dagger_comp, DaggerCategory.dagger_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [dagger_braidMor _ _ _ _ (fun _ => rfl), ← Category.assoc (braidMor _ _ _ _)]
  generalize (if ε = true then Braid.BraidGroup.σ i else (Braid.BraidGroup.σ i)⁻¹) = g
  rw [← braidMor_mul g⁻¹ g (fun _ => x) (fun _ => x) (fun _ => x) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl), braidMor_congr (inv_mul_cancel g), braidMor_one, Category.id_comp,
    eqToHom_trans, eqToHom_refl]

omit [BraidedCategory C] [IsUnitaryBraidedFusion C]

/-- The squared norm of the zero state is zero. -/
theorem totalNormSq_zero {X : C} : totalNormSq (0 : TotalState X) = 0 := by
  rw [totalNormSq]
  exact finsum_eq_zero_of_forall_eq_zero fun c => (stateNormSq_eq_zero_iff _).2 rfl

/-- The squared norm of a state of one number of anyons is its own. -/
theorem lineNormSq_single (x : C) (N : ℕ)
    (Φ : TotalState (chargeTensor (List.replicate N x))) :
    lineNormSq (Pi.single N Φ : LineState x) = totalNormSq Φ := by
  rw [lineNormSq, finsum_eq_single _ N fun M h => by rw [Pi.single_eq_of_ne h, totalNormSq_zero],
    Pi.single_eq_same]

/-- The squared norm of the zero state of lines is zero. -/
theorem lineNormSq_zero (x : C) : lineNormSq (0 : LineState x) = 0 := by
  rw [lineNormSq]
  exact finsum_eq_zero_of_forall_eq_zero fun _ => totalNormSq_zero

variable [BraidedCategory C]

/-- An effect keeps the total charge: where all states of charge `c` vanish, they still do. -/
theorem LineOperation.effect_sector_eq_zero {x : C} (op : LineOperation x) (o c : SimpleClass C)
    (Φ : LineState x) (hΦ : ∀ N, Φ N c = 0) (N : ℕ) : op.effect o Φ N c = 0 := by
  have key : ∀ {M M' : ℕ}
      (f : chargeTensor (List.replicate M x) ⟶ chargeTensor (List.replicate M' x)),
      (Pi.single M' (applyTotal f (Φ M)) : LineState x) N c = 0 := by
    intro M M' f
    by_cases h : N = M'
    · subst h
      rw [Pi.single_eq_same, applyTotal, hΦ, Limits.zero_comp]
    · rw [Pi.single_eq_of_ne h]
      rfl
  cases op with
  | measure M i => exact key _
  | exchange M i ε =>
    simp only [LineOperation.effect]
    split_ifs
    · exact key _
    · rfl
  | create p q v hv =>
    simp only [LineOperation.effect]
    split_ifs
    · exact key _
    · rfl
  | remove p q v hv =>
    simp only [LineOperation.effect]
    split_ifs
    · exact key _
    · rfl

/-- No record changes the total charge. -/
theorem applyHistory_sector_eq_zero {x : C} (c : SimpleClass C) :
    ∀ (h : List (SimpleClass C)) (P : AdaptiveProtocol (LineOperation x) (SimpleClass C))
      (Φ : LineState x), (∀ N, Φ N c = 0) →
        ∀ N, (P.applyHistory LineOperation.effect h Φ) N c = 0
  | [], _, _, hΦ, N => by simp [AdaptiveProtocol.applyHistory, hΦ N]
  | o :: h, P, Φ, hΦ, N => by
    rw [AdaptiveProtocol.applyHistory]
    cases P.next [] with
    | none => rfl
    | some m =>
      exact applyHistory_sector_eq_zero c h _ _ (fun M => m.effect_sector_eq_zero o c Φ hΦ M) N

end Anyon
