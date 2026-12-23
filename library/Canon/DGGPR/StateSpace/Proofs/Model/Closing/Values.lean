/-
The values of the closings of fillings with rows.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.CapCoupon
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Halves
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Trace
import Canon.DGGPR.StateSpace.Proofs.Twists.FootTurns

/-!
# The values of closings

The object of the middle level of a closing is that of the row beside the ends of the loops.  With
a suitable coupon on the linking feet, the trace at this level of the upper half followed by the
lower is the trace of the bent coupon of the filling, the legs and any given morphism.  So with any
closing form every reading of a coupon is traced by one drawing above the level, for all colours
of the loops of the filling.

## Main results

* `FieldTheoryResults.DGGPR.rowObjIso_loopRow`: the ends of the loops as one row.
* `FieldTheoryResults.DGGPR.exists_linkCoupon_trace`: the trace at the middle level of a closing.
* `FieldTheoryResults.DGGPR.exists_linkCoupon_couponReading`,
  `FieldTheoryResults.DGGPR.exists_linkCoupon_pairReading`: that trace through the readings of coupons.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR.Spanning DGGPR.StateSpace TensorCat
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot footColour holeRow linkRow holeLegs linkLegs
  linkLanesValue capHoleValue capArchValue nestedPairing rowAppendIso rowAppendIso_cons
  rowAppendIso_nil pairRow)

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [Category.{v} C] [MonoidalCategory C] in
/-- The ends of the loops in order. -/
theorem ends_loopRow : ∀ (n : ℕ) (X : Fin n → C), RibbonDiagramB.ends (loopRow n X) = pairRow X
  | 0, _ => rfl
  | n + 1, X => by
    rw [pairRow_cons]
    exact congrArg (_ :: _ :: ·) (ends_loopRow n fun j => X j.succ)

section Rows

variable [RightRigidCategory C]

/-- Two ends in front of a row. -/
theorem rowAppendIso_two (a b : C × Bool) (R : List (C × Bool)) :
    rowAppendIso [a, b] R = (splitTwo a b R).symm := by
  refine Iso.ext ?_
  rw [rowAppendIso_cons, rowAppendIso_cons, rowAppendIso_nil]
  show 𝟙 (endColour a ⊗ endColour b) ▷ rowObj R ≫ (α_ _ _ _).hom ≫
    endColour a ◁ ((ρ_ (endColour b)).inv ▷ rowObj R ≫ (α_ _ _ _).hom ≫
      endColour b ◁ (λ_ (rowObj R)).hom ≫ (DefectTQFT.HandlebodyModel.rowConsIso b R).inv) ≫
        (DefectTQFT.HandlebodyModel.rowConsIso a (b :: R)).inv =
    ((α_ _ _ _).hom ≫ endColour a ◁ (DefectTQFT.HandlebodyModel.rowConsIso b R).inv) ≫
      (DefectTQFT.HandlebodyModel.rowConsIso a (b :: R)).inv
  simp

/-- The pair of ends of a loop as one row. -/
theorem rowObjIso_pair (V : C) :
    (rowObjIso ((FreeMonoidalCategory.of (V, false)).tensor (.of (V, true))) rfl).hom =
      𝟙 ((Vᘁ : C) ⊗ V) := by
  have e : (rowAppendIso [(V, false)] [(V, true)]).hom = 𝟙 ((Vᘁ : C) ⊗ V) := by
    refine (rowAppendIso_cons (V, false) [] [(V, true)]).trans ?_
    rw [rowAppendIso_nil]
    show (ρ_ (Vᘁ : C)).inv ▷ V ≫ (α_ (Vᘁ : C) (𝟙_ C) V).hom ≫ (Vᘁ : C) ◁ (λ_ V).hom ≫
      𝟙 ((Vᘁ : C) ⊗ V) = _
    simp
  refine (rowObjIso_tensor _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  show (𝟙 (Vᘁ : C) ≫ 𝟙 (Vᘁ : C)) ⊗ₘ (𝟙 V ≫ 𝟙 V) =
    (rowAppendIso [(V, false)] [(V, true)]).hom ≫ 𝟙 ((Vᘁ : C) ⊗ V)
  rw [Category.id_comp, Category.id_comp, id_tensorHom_id]
  exact ((congrArg (· ≫ 𝟙 _) e).trans (Category.comp_id _)).symm

/-- **The ends of the loops as one row.** -/
theorem rowObjIso_loopRow : ∀ (n : ℕ) (X : Fin n → C),
    (rowObjIso (loopRow n X) (ends_loopRow n X)).hom = (loopRowSplit n X).hom
  | 0, _ => Category.comp_id _
  | n + 1, X => by
    have key : ∀ {l : List (C × Bool)} (h : RibbonDiagramB.ends (loopRow n fun j => X j.succ) = l),
        (rowAppendIso [(X 0, false), (X 0, true)]
            (RibbonDiagramB.ends (loopRow n fun j => X j.succ))).inv ≫
          (𝟙 (((X 0)ᘁ : C) ⊗ X 0) ⊗ₘ (rowObjIso (loopRow n fun j => X j.succ) rfl).hom) =
        eqToHom (congrArg (fun l => rowObj ((X 0, false) :: (X 0, true) :: l)) h) ≫
          (splitTwo (X 0, false) (X 0, true) l).hom ≫
            (((X 0)ᘁ : C) ⊗ X 0) ◁ (rowObjIso (loopRow n fun j => X j.succ) h).hom := by
      rintro l rfl
      rw [eqToHom_refl, Category.id_comp]
      exact (congrArg (· ≫ _) (congrArg Iso.inv (rowAppendIso_two _ _ _))).trans
        (congrArg (_ ≫ ·) (id_tensorHom _ _))
    rw [loopRowSplit_succ, rowObjIso_cast, ← rowObjIso_loopRow n fun j => X j.succ]
    refine (congrArg (_ ≫ ·) ((rowObjIso_tensor _ _).trans
      ((congrArg (fun m => _ ≫ (m ⊗ₘ _)) (rowObjIso_pair (X 0))).trans
        (key (ends_loopRow n fun j => X j.succ))))).trans ?_
    exact eqToHom_trans_assoc _ _ _

/-- The ends of a row and of loops, compared with the split row. -/
theorem rowObjIso_tensor_loopRow (g : ℕ) (R : FreeMonoidalCategory (C × Bool))
    (X : Fin (g + 1) → C) (h : RibbonDiagramB.ends (R.tensor (loopRow (g + 1) X)) =
      fillingRow g (RibbonDiagramB.ends R) X) :
    (rowObjIso (R.tensor (loopRow (g + 1) X)) h).hom =
      (rowSplit g (RibbonDiagramB.ends R) X).hom ≫
        (rowObjIso R rfl).hom ▷ RibbonDiagramB.obj (loopRow (g + 1) X) := by
  have key : ∀ {l : List (C × Bool)} (e : RibbonDiagramB.ends (loopRow (g + 1) X) = l)
      (h : RibbonDiagramB.ends (R.tensor (loopRow (g + 1) X)) = RibbonDiagramB.ends R ++ l),
      (rowObjIso (R.tensor (loopRow (g + 1) X)) h).hom =
        (rowAppendIso (RibbonDiagramB.ends R) l).inv ≫
          ((rowObjIso R rfl).hom ⊗ₘ (rowObjIso (loopRow (g + 1) X) e).hom) := by
    rintro l rfl h
    exact rowObjIso_tensor R _
  refine (key (ends_loopRow (g + 1) X) h).trans ?_
  refine (congrArg (fun m => _ ≫ (_ ⊗ₘ m)) (rowObjIso_loopRow (g + 1) X)).trans ?_
  exact (congrArg (_ ≫ ·) (MonoidalCategory.tensorHom_def' _ _)).trans
    (Category.assoc _ _ _).symm

end Rows

section Values

variable [BraidedCategory C] [RigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
  (g : ℕ) (R : FreeMonoidalCategory (C × Bool)) {Y : ℕ → C}

/-- **The trace at the middle level of a closing.**  With a coupon on the linking feet whose form
is `b` against the twisted evaluation, it is the trace of the bent coupon of the filling, the legs
and `b`, for all colours of the loops of the filling. -/
theorem trace_closingCap (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hw : IsLeftCoendPairing F i w) (hP : isProjective C ((RibbonDiagramB.obj R)ᘁ : C))
    {b : BraidRep.tensorPow F (g + 1) ⟶ ((RibbonDiagramB.obj R)ᘁ : C)}
    {f : RibbonDiagramB.obj R ⟶ labelObj (footColour Y Y) (linkRow (g + 1))}
    (hf : (f ≫ linkLegs Y Y (toRightCoendLeg i) (g + 1)) ▷ GluingPattern.tensorPow F (g + 1) ≫
        nestedPairing w (g + 1) =
      RibbonDiagramB.obj R ◁ ((powIso F (g + 1)).hom ≫ b) ≫
        ModifiedTrace.twistedEvaluation θ (RibbonDiagramB.obj R))
    (X : ℕ → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j))
    (L : Diagram (levelBoundary g R (footColour X Y)) (Boundary.empty : Boundary C))
    (hL : ∀ e, L.presentedVal ht.1 (isCentred_levelBoundary g R _) Boundary.isCentred_empty =
      (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
        (f ≫ eqToHom (congrArg RibbonDiagramB.obj (labelRow_linkRow Y X Y (g + 1)))) ▷
            labelObj (footColour X Y) (holeRow (g + 1)) ≫
          (linkLanesValue X Y (g + 1) ≫ capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
            eqToHom Boundary.evalObj_empty.symm)
    (h : isProjective C (levelBoundary g R (footColour X Y)).evalObj) :
    t ⟨_, h⟩ (L.presentedVal ht.1 (isCentred_levelBoundary g R _) Boundary.isCentred_empty ≫
        eqToHom Boundary.evalObj_empty ≫ φ ≫ eqToHom (evalObj_levelBoundary g R X Y).symm) =
      t ⟨((RibbonDiagramB.obj R)ᘁ : C), hP⟩ (bend (k := k) (RibbonDiagramB.obj R) _
        (φ ≫ (rowSplit g (RibbonDiagramB.ends R) fun j => X j).hom ≫
          (rowObjIso R rfl).hom ▷ _) ≫ loopLegs i (g + 1) (fun j => X j) ≫ b) := by
  obtain ⟨s, hs⟩ := exists_rowMap_holeRow i X Y (g + 1)
  have ends : RibbonDiagramB.ends (R.tensor (loopRow (g + 1) fun j => X j)) =
      fillingRow g (RibbonDiagramB.ends R) fun j => X j :=
    congrArg (RibbonDiagramB.ends R ++ ·) (ends_loopRow (g + 1) fun j => X j)
  set sR : R.tensor (labelRow (footColour X Y) (holeRow (g + 1))) ⟶
    R.tensor (loopRow (g + 1) fun j => X j) := 𝟙 R ⊗ₘ s
  have e₀ : (levelBoundary g R (footColour X Y)).pointList.map Boundary.ptObj =
      (fillingRow g (RibbonDiagramB.ends R) fun j => X j).map endColour := by
    rw [pointList_levelBoundary]
    refine (map_ptObj_point _ (levelAbscissa g R) (levelLabel R (footColour X Y))).trans ?_
    rw [map_levelLabel]
    exact List.map_congr_left fun ⟨V, d⟩ _ => by cases d <;> rfl
  have e : (levelBoundary g R (footColour X Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) :=
    e₀.trans ((congrArg (List.map endColour) ends).symm.trans
      ((endObjs_eq_map_endColour _).symm.trans (RibbonDiagramB.endObjs_eq_of_hom sR).symm))
  set lvl := eqToIso (evalObj_levelBoundary g R X Y) ≪≫
    rowObjIso (R.tensor (loopRow (g + 1) fun j => X j)) ends with hlvl
  -- the comparison of the level, rebracketed
  have hc : (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
      RibbonDiagramB.obj R ◁ RibbonDiagramB.rowMap s = lvl.hom := by
    have he : RibbonDiagramB.rowMap sR = RibbonDiagramB.obj R ◁ RibbonDiagramB.rowMap s :=
      (RibbonDiagramB.rowMap_tensor (𝟙 R) s).trans
        ((congrArg (· ⊗ₘ RibbonDiagramB.rowMap s) (RibbonDiagramB.rowMap_id R)).trans
          (id_tensorHom _ _))
    have key : ∀ {A B B' D E : C} (p : A = B) (q : B = D) (p' : A = B') (q' : B' = D) (r : D ⟶ E),
        eqToHom p ≫ eqToHom q ≫ r = eqToHom p' ≫ eqToHom q' ≫ r := fun p q p' q' r => by
      subst p q p'
      simp
    show (eqToHom (congrArg RibbonGraphB.tensorList e) ≫ (RibbonDiagramB.rowIso _).hom) ≫ _ = _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) he.symm).trans
      (RibbonDiagramB.rowIso_hom_comp_rowMap sR))).trans ?_)
    exact key _ _ (evalObj_levelBoundary g R X Y) (congrArg RibbonGraphB.tensorList
      ((congrArg (List.map endColour) ends).symm.trans (endObjs_eq_map_endColour _).symm)) _
  -- the upper half
  have key : ∀ {Q Λ Λ' H N P Z : C} (p : Q ⟶ Λ) (c : Λ ⟶ Λ') (a : Λ' ⊗ H ⟶ 𝟙_ C) (l : Λ' ⟶ N)
      (l₀ : Λ ⟶ N) (r : H ⟶ P) (n : N ⊗ P ⟶ 𝟙_ C) (z : 𝟙_ C ⟶ Z),
      a = (l ⊗ₘ r) ≫ n → c ≫ l = l₀ →
        (p ≫ c) ▷ H ≫ a ≫ z = (((p ≫ l₀) ⊗ₘ r) ≫ n) ≫ z := by
    intro Q Λ Λ' H N P Z p c a l l₀ r n z ha hc
    rw [← hc, ha, ← tensorHom_id, ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom,
      Category.assoc p c l, Category.id_comp]
  have key' : ∀ {A Q H G G' T D Z : C} (rc : A ⟶ Q ⊗ H) (lv : A ⟶ Q ⊗ T) (hl : H ⟶ G)
      (pw : G ⟶ G') (r : H ⟶ T) (ll : T ⟶ G') (b : G' ⟶ D) (tev : Q ⊗ D ⟶ 𝟙_ C) (z : 𝟙_ C ⟶ Z),
      rc ≫ Q ◁ r = lv → hl ≫ pw = r ≫ ll →
        rc ≫ (Q ◁ hl ≫ Q ◁ (pw ≫ b) ≫ tev) ≫ z = lv ≫ Q ◁ (ll ≫ b) ≫ tev ≫ z := by
    intro A Q H G G' T D Z rc lv hl pw r ll b tev z hlv hlg
    rw [← hlv]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hlg,
      MonoidalCategory.whiskerLeft_comp_assoc]
  have hup : L.presentedVal ht.1 (isCentred_levelBoundary g R _) Boundary.isCentred_empty =
      lvl.hom ≫ RibbonDiagramB.obj R ◁ (loopLegs i (g + 1) (fun j => X j) ≫ b) ≫
        ModifiedTrace.twistedEvaluation θ (RibbonDiagramB.obj R) ≫
          eqToHom Boundary.evalObj_empty.symm :=
    (hL e).trans ((congrArg (_ ≫ ·) ((key f _ _ _ _ _ _ _
      (DefectTQFT.HandlebodyModel.linkLanesValue_comp_caps X Y
        hw.isRightCoendPairing_toRightCoendLeg (g + 1))
      (eqToHom_comp_linkLegs i Y X Y (g + 1))).trans (congrArg (· ≫ _)
        ((closingCap_eq X Y (g + 1) f).trans (congrArg (_ ≫ ·) hf))))).trans
        (key' _ _ _ _ _ _ _ _ _ hc hs))
  have hQT : isProjective C (RibbonDiagramB.obj R ⊗
      RibbonDiagramB.obj (loopRow (g + 1) fun j => X j)) :=
    ht.2.1.1.of_retract (Retract.ofIso lvl.symm) h
  have key'' : ∀ {A Q T D Z : C} (lv : A ⟶ Q ⊗ T) (p : Q ⊗ T ⟶ Q ⊗ D) (tev : Q ⊗ D ⟶ 𝟙_ C)
      (e : 𝟙_ C = Z) (e' : Z = 𝟙_ C) (x : 𝟙_ C ⟶ A),
      (lv ≫ p ≫ tev ≫ eqToHom e) ≫ eqToHom e' ≫ x = lv ≫ (p ≫ tev) ≫ x := by
    intro A Q T D Z lv p tev e e' x
    subst e
    simp
  have hφ : eqToHom (evalObj_levelBoundary g R X Y).symm ≫ lvl.hom =
      (rowSplit g (RibbonDiagramB.ends R) fun j => X j).hom ≫
        (rowObjIso R rfl).hom ▷ _ :=
    (eqToHom_trans_assoc (evalObj_levelBoundary g R X Y).symm (evalObj_levelBoundary g R X Y)
      _).trans ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans
      ((Category.id_comp _).trans (rowObjIso_tensor_loopRow g R _ ends)))
  rw [hup]
  refine (congrArg (t ⟨_, h⟩) (key'' _ _ _ _ _ _)).trans ?_
  refine (ht.2.2.1 ⟨_, h⟩ ⟨_, hQT⟩ lvl.hom _).trans ?_
  refine (congrArg (t ⟨_, hQT⟩) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (φ ≫ ·) hφ))))).trans ?_
  exact trace_closingForm_comp ht hQT hP _ _

/-- **The coupon of a closing.**  One coupon on the linking feet gives, for all colours of the
loops of the filling, the trace of the bent coupon, the legs and `b`. -/
theorem exists_linkCoupon_trace (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w)
    (hY : ∀ j, Epi (toRightCoendLeg i (Y j))) (hQ : Projective (RibbonDiagramB.obj R))
    (hP : isProjective C ((RibbonDiagramB.obj R)ᘁ : C))
    (b : BraidRep.tensorPow F (g + 1) ⟶ ((RibbonDiagramB.obj R)ᘁ : C)) :
    ∃ f : RibbonDiagramB.obj R ⟶ labelObj (footColour Y Y) (linkRow (g + 1)), ∀ (X : ℕ → C)
      (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j))
      (L : Diagram (levelBoundary g R (footColour X Y)) (Boundary.empty : Boundary C)),
      (∀ e, L.presentedVal ht.1 (isCentred_levelBoundary g R _) Boundary.isCentred_empty =
        (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
          (f ≫ eqToHom (congrArg RibbonDiagramB.obj (labelRow_linkRow Y X Y (g + 1)))) ▷
              labelObj (footColour X Y) (holeRow (g + 1)) ≫
            (linkLanesValue X Y (g + 1) ≫ capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
              eqToHom Boundary.evalObj_empty.symm) →
      ∀ h : isProjective C (levelBoundary g R (footColour X Y)).evalObj,
        t ⟨_, h⟩ (L.presentedVal ht.1 (isCentred_levelBoundary g R _) Boundary.isCentred_empty ≫
          eqToHom Boundary.evalObj_empty ≫ φ ≫ eqToHom (evalObj_levelBoundary g R X Y).symm) =
        t ⟨((RibbonDiagramB.obj R)ᘁ : C), hP⟩ (bend (k := k) (RibbonDiagramB.obj R) _
          (φ ≫ (rowSplit g (RibbonDiagramB.ends R) fun j => X j).hom ≫
            (rowObjIso R rfl).hom ▷ _) ≫ loopLegs i (g + 1) (fun j => X j) ≫ b) := by
  obtain ⟨f, hf⟩ := exists_linkCoupon hnd hY hQ (g + 1)
    (RibbonDiagramB.obj R ◁ ((powIso F (g + 1)).hom ≫ b) ≫
      ModifiedTrace.twistedEvaluation θ (RibbonDiagramB.obj R))
  exact ⟨f, trace_closingCap g R ht hw hP hf⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A trace through an isomorphism of the objects. -/
theorem trace_comp_iso (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {Q P T G : C}
    (hQ : isProjective C Q) (hP : isProjective C P) (u : P ≅ Q) (y : Q ⟶ T) (l : T ⟶ G)
    (b : G ⟶ P) :
    t ⟨Q, hQ⟩ (y ≫ l ≫ b ≫ u.hom) = t ⟨P, hP⟩ (((u.hom ≫ y) ≫ l) ≫ b) := by
  have e := ht.2.2.1 ⟨Q, hQ⟩ ⟨P, hP⟩ (y ≫ l ≫ b) u.hom
  simpa only [Category.assoc] using e

omit [BraidedCategory C] in
/-- The dual of an object does not see isomorphisms. -/
theorem exists_iso_bend {Q Q' : C} (a : Q ≅ Q') :
    ∃ u : ((Q'ᘁ : C)) ≅ (Qᘁ : C), ∀ (X : C) (f : 𝟙_ C ⟶ Q ⊗ X),
      bend (k := k) Q' X (f ≫ a.hom ▷ X) = u.hom ≫ bend (k := k) Q X f := by
  have hη : ∀ P : C, bend (k := k) P (Pᘁ : C) (η_ P (Pᘁ : C)) = 𝟙 _ := fun P => by
    rw [bend_apply]
    simp [tensorLeftHomEquiv]
  have nat : ∀ {P P' : C} (a : P ≅ P') (X : C) (f : 𝟙_ C ⟶ P ⊗ X),
      bend (k := k) P' X (f ≫ a.hom ▷ X) =
        bend (k := k) P' (Pᘁ : C) (η_ P (Pᘁ : C) ≫ a.hom ▷ (Pᘁ : C)) ≫
          bend (k := k) P X f := fun {P P'} a X f => by
    have hf : f = η_ P (Pᘁ : C) ≫ P ◁ bend (k := k) P X f :=
      (bend (k := k) P X).injective (by rw [bend_comp, hη, Category.id_comp])
    rw [← bend_comp, Category.assoc, ← whisker_exchange, ← Category.assoc, ← hf]
  refine ⟨⟨bend (k := k) Q' (Qᘁ : C) (η_ Q (Qᘁ : C) ≫ a.hom ▷ (Qᘁ : C)),
    bend (k := k) Q (Q'ᘁ : C) (η_ Q' (Q'ᘁ : C) ≫ a.inv ▷ (Q'ᘁ : C)), ?_, ?_⟩, nat a⟩
  · rw [← nat a, Category.assoc, inv_hom_whiskerRight, Category.comp_id, hη]
  · refine (nat a.symm _ _).symm.trans ?_
    rw [Iso.symm_hom, Category.assoc, hom_inv_whiskerRight, Category.comp_id, hη]

/-- Traces of bent coupons are those of their readings, through an isomorphism of the duals of
the row. -/
theorem exists_iso_trace_couponReading (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hP : isProjective C ((rowObj (RibbonDiagramB.ends R))ᘁ : C)) :
    ∃ (u : ((rowObj (RibbonDiagramB.ends R))ᘁ : C) ≅ ((RibbonDiagramB.obj R)ᘁ : C))
      (hP' : isProjective C ((RibbonDiagramB.obj R)ᘁ : C)),
      ∀ (b : BraidRep.tensorPow F (g + 1) ⟶ ((rowObj (RibbonDiagramB.ends R))ᘁ : C)) (X : ℕ → C)
        (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j)),
        t ⟨_, hP'⟩ (bend (k := k) (RibbonDiagramB.obj R) _
            (φ ≫ (rowSplit g (RibbonDiagramB.ends R) fun j => X j).hom ≫
              (rowObjIso R rfl).hom ▷ _) ≫ loopLegs i (g + 1) (fun j => X j) ≫ b ≫ u.hom) =
          t ⟨_, hP⟩ (couponReading k i g (RibbonDiagramB.ends R) (fun j => X j) φ ≫ b) := by
  set a := rowObjIso R rfl
  obtain ⟨u, hu⟩ : ∃ u : ((rowObj (RibbonDiagramB.ends R))ᘁ : C) ≅
      ((RibbonDiagramB.obj R)ᘁ : C), ∀ (T : C) (f : 𝟙_ C ⟶ RibbonDiagramB.obj R ⊗ T),
      bend (k := k) (rowObj (RibbonDiagramB.ends R)) T (f ≫ a.inv ▷ T) =
        u.hom ≫ bend (k := k) (RibbonDiagramB.obj R) T f := exists_iso_bend a.symm
  have hP' : isProjective C ((RibbonDiagramB.obj R)ᘁ : C) :=
    ht.2.1.1.of_retract (Retract.ofIso u.symm) hP
  refine ⟨u, hP', fun b X φ => ?_⟩
  have e := hu _ (φ ≫ (rowSplit g (RibbonDiagramB.ends R) fun j => X j).hom ≫ a.hom ▷ _)
  simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id] at e
  rw [couponReading_eq_bend_comp, e]
  exact trace_comp_iso ht hP' hP u _ _ b

/-- **The trace at the middle level through the reading of a coupon.** -/
theorem exists_linkCoupon_couponReading (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w)
    (hY : ∀ j, Epi (toRightCoendLeg i (Y j)))
    (hQ : Projective (rowObj (RibbonDiagramB.ends R)))
    (hP : isProjective C ((rowObj (RibbonDiagramB.ends R))ᘁ : C))
    (b : BraidRep.tensorPow F (g + 1) ⟶ ((rowObj (RibbonDiagramB.ends R))ᘁ : C)) :
    ∃ f : RibbonDiagramB.obj R ⟶ labelObj (footColour Y Y) (linkRow (g + 1)), ∀ (X : ℕ → C)
      (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j))
      (L : Diagram (levelBoundary g R (footColour X Y)) (Boundary.empty : Boundary C)),
      (∀ e, L.presentedVal ht.1 (isCentred_levelBoundary g R _) Boundary.isCentred_empty =
        (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
          (f ≫ eqToHom (congrArg RibbonDiagramB.obj (labelRow_linkRow Y X Y (g + 1)))) ▷
              labelObj (footColour X Y) (holeRow (g + 1)) ≫
            (linkLanesValue X Y (g + 1) ≫ capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
              eqToHom Boundary.evalObj_empty.symm) →
      ∀ h : isProjective C (levelBoundary g R (footColour X Y)).evalObj,
        t ⟨_, h⟩ (L.presentedVal ht.1 (isCentred_levelBoundary g R _) Boundary.isCentred_empty ≫
          eqToHom Boundary.evalObj_empty ≫ φ ≫ eqToHom (evalObj_levelBoundary g R X Y).symm) =
        t ⟨((rowObj (RibbonDiagramB.ends R))ᘁ : C), hP⟩
          (couponReading k i g (RibbonDiagramB.ends R) (fun j => X j) φ ≫ b) := by
  obtain ⟨u, hP', hu⟩ := exists_iso_trace_couponReading (i := i) g R ht hP
  have hQ' : Projective (RibbonDiagramB.obj R) := Projective.of_iso (rowObjIso R rfl) hQ
  obtain ⟨f, hf⟩ := exists_linkCoupon_trace g R ht hw hnd hY hQ' hP' (b ≫ u.hom)
  exact ⟨f, fun X φ L hL h => (hf X φ L hL h).trans (hu b X φ)⟩

/-- **The trace at the middle level through the reading of a coupon on a row in two parts.** -/
theorem exists_linkCoupon_pairReading (R' : FreeMonoidalCategory (C × Bool))
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w)
    (hY : ∀ j, Epi (toRightCoendLeg i (Y j)))
    (hQ : Projective (rowObj (RibbonDiagramB.ends R ++ RibbonDiagramB.ends R')))
    (hP : isProjective C (((rowObj (RibbonDiagramB.ends R'))ᘁ : C) ⊗
      ((rowObj (RibbonDiagramB.ends R))ᘁ : C)))
    (b : BraidRep.tensorPow F (g + 1) ⟶
      ((rowObj (RibbonDiagramB.ends R'))ᘁ : C) ⊗ ((rowObj (RibbonDiagramB.ends R))ᘁ : C)) :
    ∃ f : RibbonDiagramB.obj (R.tensor R') ⟶ labelObj (footColour Y Y) (linkRow (g + 1)),
      ∀ (X : ℕ → C)
      (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends (R.tensor R')) fun j => X j))
      (L : Diagram (levelBoundary g (R.tensor R') (footColour X Y)) (Boundary.empty : Boundary C)),
      (∀ e, L.presentedVal ht.1 (isCentred_levelBoundary g _ _) Boundary.isCentred_empty =
        (rowComparison _ ((R.tensor R').tensor (labelRow (footColour X Y) (holeRow (g + 1))))
            e).hom ≫
          (f ≫ eqToHom (congrArg RibbonDiagramB.obj (labelRow_linkRow Y X Y (g + 1)))) ▷
              labelObj (footColour X Y) (holeRow (g + 1)) ≫
            (linkLanesValue X Y (g + 1) ≫ capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
              eqToHom Boundary.evalObj_empty.symm) →
      ∀ h : isProjective C (levelBoundary g (R.tensor R') (footColour X Y)).evalObj,
        t ⟨_, h⟩ (L.presentedVal ht.1 (isCentred_levelBoundary g _ _) Boundary.isCentred_empty ≫
          eqToHom Boundary.evalObj_empty ≫ φ ≫
            eqToHom (evalObj_levelBoundary g (R.tensor R') X Y).symm) =
        t ⟨_, hP⟩ (pairReading k i g (RibbonDiagramB.ends R) (RibbonDiagramB.ends R')
          (fun j => X j) φ ≫ b) := by
  set a := rowObjIso (R.tensor R') rfl
  obtain ⟨u, hu⟩ := exists_iso_bendPair (k := k) (a.symm ≪≫
    (rowAppendIso (RibbonDiagramB.ends R) (RibbonDiagramB.ends R')).symm)
  have hQ' : Projective (RibbonDiagramB.obj (R.tensor R')) := Projective.of_iso a hQ
  have hP' : isProjective C ((RibbonDiagramB.obj (R.tensor R'))ᘁ : C) :=
    ht.2.1.1.of_retract (Retract.ofIso u.symm) hP
  obtain ⟨f, hf⟩ := exists_linkCoupon_trace g (R.tensor R') ht hw hnd hY hQ' hP' (b ≫ u.hom)
  refine ⟨f, fun X φ L hL h => (hf X φ L hL h).trans ?_⟩
  have key : ∀ {Z Q W T T' : C} (p : T' ⟶ Z ⊗ T) (a : Z ≅ Q) (c : Z ≅ W) (x : 𝟙_ C ⟶ T'),
      (x ≫ p ≫ a.hom ▷ T) ≫ (a.symm ≪≫ c).hom ▷ T = x ≫ p ≫ c.hom ▷ T := fun p a c x => by
    simp
  have e := hu _ (φ ≫ (rowSplit g (RibbonDiagramB.ends (R.tensor R')) fun j => X j).hom ≫
    a.hom ▷ _)
  refine (trace_comp_iso ht hP' hP u _ _ b).trans (congrArg (fun m => t ⟨_, hP⟩ (m ≫ b)) ?_)
  exact ((congrArg (· ≫ _) (e.symm.trans (congrArg (bendPair (k := k) _ _ _)
    (key _ a _ φ)))).trans (pairReading_eq_bendPair_comp i φ).symm)

end Values

end FieldTheoryResults.DGGPR

end
