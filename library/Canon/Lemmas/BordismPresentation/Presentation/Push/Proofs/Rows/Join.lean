/-
Joins of colours on components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Pulls
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Join.Scan
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StandardSteps

/-!
# Two components joined

A closed component scans to its surface in front of the rest, so two of them scan to two surfaces,
and the join of these is a cell at the seam, scanned to the push of the join of the two newest
colours.  Hence on a bouquet this push is the join of the first two components and the pull their
split, and both are merged cells.

## Main results

* `Push.componentState_join_pushAt`, `Push.componentState_join_pullAt`.
* `Push.bouquetIso_join_pushAt`, `Push.bouquetIso_join_pullAt`.
* `Push.isMergedPush_join`, `Push.isMergedPull_join`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layers)
open BordismPresentation.MappingClass (surface)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {o : B} {Sa Sb Sc Pa Pb Pc PP X Y V U : o ⟶ o}

/-- Two cells read on paths joined, forward. -/
theorem seamRead (A : Sa ≅ Pa) (B' : Sb ≅ Pb) (C : Sc ≅ Pc) (E : PP ≅ Pa ≫ Pb)
    {ka : Pa ≫ Y ⟶ V} {kb : Pb ≫ X ⟶ Y} {kc : Pc ≫ X ⟶ U} {kab : PP ≫ X ⟶ V}
    (Ca : V ≅ Sa ≫ Y) (Cb : Y ≅ Sb ≫ X) (Cc : U ≅ Sc ≫ X)
    (ha : Ca.inv = A.hom ▷ Y ≫ ka) (hb : Cb.inv = B'.hom ▷ X ≫ kb)
    (hc : Cc.inv = C.hom ▷ X ≫ kc)
    (hab : kab = E.hom ▷ X ≫ (α_ _ _ _).hom ≫ Pa ◁ kb ≫ ka)
    {J : Sa ≫ Sb ⟶ Sc} {R : PP ⟶ Pc}
    (hJ : J ≫ C.hom = (whiskerRightIso A Sb ≪≫ whiskerLeftIso Pa B' ≪≫ E.symm).hom ≫ R)
    {T : V ⟶ U} (hR : R ▷ X ≫ kc = kab ≫ T) :
    T ≫ Cc.hom = Ca.hom ≫ Sa ◁ Cb.hom ≫ (α_ _ _ _).inv ≫ J ▷ X := by
  have h : (α_ _ _ _).inv ≫ J ▷ X ≫ Cc.inv = Sa ◁ Cb.inv ≫ Ca.inv ≫ T := by
    rw [hc, ← comp_whiskerRight_assoc, hJ, ha, hb]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      comp_whiskerRight, Category.assoc, hR, hab, inv_hom_whiskerRight_assoc,
      Bicategory.whiskerLeft_comp, whisker_exchange_assoc]
    simp
  rw [← Iso.eq_comp_inv, Category.assoc, Category.assoc, Category.assoc, h]
  simp

/-- Two cells read on paths joined, backward. -/
theorem seamRead_back (A : Sa ≅ Pa) (B' : Sb ≅ Pb) (C : Sc ≅ Pc) (E : PP ≅ Pa ≫ Pb)
    {ka : Pa ≫ Y ⟶ V} {kb : Pb ≫ X ⟶ Y} {kc : Pc ≫ X ⟶ U} {kab : PP ≫ X ⟶ V}
    (Ca : V ≅ Sa ≫ Y) (Cb : Y ≅ Sb ≫ X) (Cc : U ≅ Sc ≫ X)
    (ha : Ca.inv = A.hom ▷ Y ≫ ka) (hb : Cb.inv = B'.hom ▷ X ≫ kb)
    (hc : Cc.inv = C.hom ▷ X ≫ kc)
    (hab : kab = E.hom ▷ X ≫ (α_ _ _ _).hom ≫ Pa ◁ kb ≫ ka)
    {J : Sc ⟶ Sa ≫ Sb} {R : Pc ⟶ PP}
    (hJ : J ≫ (whiskerRightIso A Sb ≪≫ whiskerLeftIso Pa B' ≪≫ E.symm).hom = C.hom ≫ R)
    {T : U ⟶ V} (hR : R ▷ X ≫ kab = kc ≫ T) :
    T ≫ Ca.hom ≫ Sa ◁ Cb.hom = Cc.hom ≫ J ▷ X ≫ (α_ _ _ _).hom := by
  have h : J ▷ X ≫ (α_ _ _ _).hom ≫ Sa ◁ Cb.inv ≫ Ca.inv = Cc.inv ≫ T := by
    rw [hc, Category.assoc, ← hR, ← comp_whiskerRight_assoc, ← hJ, ha, hb]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      comp_whiskerRight, Category.assoc, hab, inv_hom_whiskerRight_assoc,
      Bicategory.whiskerLeft_comp, whisker_exchange_assoc]
    simp
  rw [← Iso.inv_comp_eq, ← reassoc_of% h]
  simp

/-- Two cells joined in front of a cell of the rest, forward. -/
theorem bouquetRead {Z : o ⟶ o} {Ca : V ≅ Sa ≫ Y} {Cb : Y ≅ Sb ≫ X} {Cc : U ≅ Sc ≫ X}
    {T : V ⟶ U} {J : Sa ≫ Sb ⟶ Sc}
    (hT : T ≫ Cc.hom = Ca.hom ≫ Sa ◁ Cb.hom ≫ (α_ _ _ _).inv ≫ J ▷ X) (β : X ≅ Z) :
    (Ca ≪≫ whiskerLeftIso Sa (Cb ≪≫ whiskerLeftIso Sb β)).inv ≫ T ≫
        (Cc ≪≫ whiskerLeftIso Sc β).hom =
      (α_ Sa Sb Z).inv ≫ J ▷ Z := by
  rw [Iso.inv_comp_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, reassoc_of% hT, Bicategory.whiskerLeft_comp,
    Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange]

/-- Two cells joined in front of a cell of the rest, backward. -/
theorem bouquetRead_back {Z : o ⟶ o} {Ca : V ≅ Sa ≫ Y} {Cb : Y ≅ Sb ≫ X} {Cc : U ≅ Sc ≫ X}
    {T : U ⟶ V} {J : Sc ⟶ Sa ≫ Sb}
    (hT : T ≫ Ca.hom ≫ Sa ◁ Cb.hom = Cc.hom ≫ J ▷ X ≫ (α_ _ _ _).hom) (β : X ≅ Z) :
    (Cc ≪≫ whiskerLeftIso Sc β).inv ≫ T ≫
        (Ca ≪≫ whiskerLeftIso Sa (Cb ≪≫ whiskerLeftIso Sb β)).hom =
      J ▷ Z ≫ (α_ Sa Sb Z).hom := by
  rw [Iso.inv_comp_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% hT, whisker_exchange_assoc, associator_naturality_right]

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A cell of paths between equal paths, scanned. -/
theorem pathCell_between {L L' : List PUnit.{u + 1}} {p p' q' q : Layers RibbonLayer L L'}
    (e : p = p') (e' : q' = q) (m : pathValue D p' ⟶ pathValue D q') (t : State L')
    {V U : State L} (ep : scanPath p t = V) (eq : scanPath q t = U)
    (e₂ : scanPath p' t = V) (e₂' : scanPath q' t = U) {T : V.value D ⟶ U.value D}
    (hm : conjugateCell m t ≫ eqToHom (congrArg (fun z => State.value D z) e₂') =
      eqToHom (congrArg (fun z => State.value D z) e₂) ≫ T) :
    (eqToHom (congrArg (pathValue D) e) ≫ m ≫ eqToHom (congrArg (pathValue D) e')) ▷ t.value D ≫
        (pathCell D q t).hom ≫ eqToHom (congrArg (fun z => State.value D z) eq) =
      ((pathCell D p t).hom ≫ eqToHom (congrArg (fun z => State.value D z) ep)) ≫ T := by
  subst e e' ep eq
  obtain rfl : conjugateCell m t = T := by simpa using hm
  simp [conjugateCell]

variable (h : D.RigidityLaw) (hB : D.BiadjointLaw)
  (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
  (hb : Forest.BraidUnit D.assoc D.leftUnit D.braid)
  (hn : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (ht : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsNatural D.assoc D.leftUnit)

/-- The value of a component in front of the rest is read on its path. -/
theorem componentState_inv_path (g : ℕ) (t : State.{u} []) :
    (componentState D h g t).inv =
      (surfacePath.{w, v, u₁, u} D h g).hom ▷ t.value D ≫
        (pathCell D (componentPath.{w, v, u₁, u} h g) t).hom ≫
          eqToHom (congrArg (fun z => State.value D z) (scanPath_closedComponent D h g t)) := by
  have key : ∀ {S S₁ P V W X : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (C : V ≅ S₁ ≫ X) (e : S = S₁) (c : S ≅ P) (σ : S₁ ≅ P) (k : P ≫ X ⟶ W) (k' : W ⟶ V),
      eqToIso e.symm ≪≫ c = σ → c.hom ▷ X ≫ k ≫ k' ≫ C.hom = eqToHom e ▷ X →
        C.inv = σ.hom ▷ X ≫ k ≫ k' := by
    rintro S S₁ P V W X C rfl c σ k k' rfl hC
    simp only [eqToHom_refl, id_whiskerRight] at hC
    rw [← cancel_mono C.hom, Iso.inv_hom_id]
    simpa using hC.symm
  exact key _ _ _ _ _ _ (closedPathIso_component D h g) (componentState_scan h g t)

/-- The paths of two components in succession scan to both of them. -/
theorem scanPath_twoComponents (a b : ℕ) (t : State.{u} []) :
    scanPath ((componentPath.{w, v, u₁, u} (D := D) h a).append (componentPath h b)) t =
      scanPath (componentPath.{w, v, u₁, u} (D := D) h a)
        ⟨t.count + 1, PUnit.unit, loops t.count b ++ t.pairs.map fun x => (x.1.succ, x.2.succ)⟩ :=
  (scanPath_append _ _ t).trans
    (congrArg (scanPath _) (scanPath_closedComponent D h b t))

/-- The scan of the paths of two components is that of each. -/
theorem pathCell_twoComponents (a b : ℕ) (t : State.{u} []) {V : State.{u} []}
    (e : scanPath (componentPath.{w, v, u₁, u} (D := D) h a)
      (⟨t.count + 1, PUnit.unit,
        loops t.count b ++ t.pairs.map fun x => (x.1.succ, x.2.succ)⟩ : State.{u} []) = V) :
    (pathCell D ((componentPath.{w, v, u₁, u} h a).append (componentPath h b)) t).hom ≫
        eqToHom (congrArg (fun z => State.value D z)
          ((scanPath_twoComponents D h a b t).trans e)) =
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f) _ _).hom ▷ t.value D ≫
        (α_ _ _ _).hom ≫ pathValue D (componentPath.{w, v, u₁, u} h a) ◁
          ((pathCell D (componentPath.{w, v, u₁, u} h b) t).hom ≫
            eqToHom (congrArg (fun z => State.value D z) (scanPath_closedComponent D h b t))) ≫
          (pathCell D (componentPath.{w, v, u₁, u} h a) _).hom ≫
            eqToHom (congrArg (fun z => State.value D z) e) := by
  subst e
  exact (pathCell_append_of_eq (componentPath.{w, v, u₁, u} (D := D) h a) (componentPath h b) t
      (scanPath_closedComponent D h b t) (scanPath_twoComponents D h a b t)).trans
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm)))

/-- A push at equal pairs. -/
theorem TailMove.pushAt_congr {q r : ℕ} (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' ps'' : List (Fin r × Fin r)} (h : T.source = ps) (h' : T.target = ps') (e : ps' = ps'') :
    T.pushAt.{w, v, u₁, u} h (h'.trans e) =
      T.pushAt h h' ≫ eqToHom (congrArg
        (fun x => (⟨r, PUnit.unit, x⟩ : State.{u} []).value D) e) := by
  subst e
  simp

/-- A pull at equal pairs. -/
theorem TailMove.pullAt_congr {q r : ℕ} (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' ps'' : List (Fin r × Fin r)} (h : T.source = ps) (h' : T.target = ps') (e : ps' = ps'') :
    T.pullAt.{w, v, u₁, u} h (h'.trans e) =
      eqToHom (congrArg (fun x => (⟨r, PUnit.unit, x⟩ : State.{u} []).value D) e.symm) ≫
        T.pullAt h h' := by
  subst e
  simp

/-- A cell between equal 1-cells with its target moved. -/
theorem eqToHom_step_right {C : Type*} [Category C] {X X' Y Y' Y'' : C} {p : X = X'} {p' : Y = Y'}
    {p'' : Y = Y''} (r : Y' = Y'') {c : X ⟶ Y} {T : X' ⟶ Y'} {T' : X' ⟶ Y''}
    (h : c ≫ eqToHom p' = eqToHom p ≫ T) (hT : T' = T ≫ eqToHom r) :
    c ≫ eqToHom p'' = eqToHom p ≫ T' := by
  subst r hT
  simpa using h

/-- A cell between equal 1-cells with its source moved. -/
theorem eqToHom_step_left {C : Type*} [Category C] {X X' X'' Y Y' : C} {p : X = X'} {p' : Y = Y'}
    {p'' : X = X''} (r : X'' = X') {c : X ⟶ Y} {T : X' ⟶ Y'} {T' : X'' ⟶ Y'}
    (h : c ≫ eqToHom p' = eqToHom p ≫ T) (hT : T' = eqToHom r ≫ T) :
    c ≫ eqToHom p' = eqToHom p'' ≫ T' := by
  subst r hT
  simpa using h

/-- Two rows of loops are one. -/
theorem loops_join (q a b : ℕ) (xs : List (Fin (q + 1) × Fin (q + 1))) :
    loops q a ++ (loops q b ++ xs) = loops q (b + a) ++ xs := by
  rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm a b]

include hB hu hb hn ht hj

/-- **Two components pushed along the join of their colours are joined.** -/
theorem componentState_join_pushAt {q : ℕ} (a b : ℕ) (ps : List (Fin q × Fin q))
    (hg : (TailMove.join D q (loops (q + 1) a ++
      (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)).map
        fun x => (x.1.succ, x.2.succ))).target =
      loops q (b + a) ++ ps.map fun x => (x.1.succ, x.2.succ)) :
    (TailMove.join D q _).pushAt.{w, v, u₁, u} rfl hg ≫
        (componentState D h (b + a) (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
      (componentState D h a ⟨q + 1, PUnit.unit,
          loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)⟩).hom ≫
        surface D a ◁ (componentState D h b (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
          (α_ _ _ _).inv ≫
            StandardHandle.join D a b ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D := by
  let t : State.{u} [] := ⟨q, PUnit.unit, ps⟩
  let t₁ : State.{u} [] := ⟨q + 1, PUnit.unit, loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)⟩
  have hg₀ := join_target_loops D a (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ))
  obtain ⟨e₂, e₂', hm⟩ :=
    conjugateCell_seam_muHead.{w, v, u₁, u} D h hB hu hb hn ht hj a b ps hg₀
  obtain ⟨e, e', hJ⟩ := exists_seam_join.{w, v, u₁, u} D h a b
  have ea := scanPath_closedComponent D h a t₁
  refine seamRead _ _ _ (Layers.evalAppend (letterValue D) (fun f => layerValue D f) _ _) _ _ _
    (componentState_inv_path D h a t₁) (componentState_inv_path D h b t)
    (componentState_inv_path D h (b + a) t) (pathCell_twoComponents D h a b t ea) hJ ?_
  refine pathCell_between D e e' _ t ((scanPath_twoComponents D h a b t).trans ea)
    (scanPath_closedComponent D h (b + a) t) e₂
    (e₂'.trans (congrArg (fun x => (⟨q + 1, PUnit.unit, x⟩ : State.{u} [])) (loops_join q a b _)))
    ?_
  exact eqToHom_step_right _ hm (TailMove.pushAt_congr D _ rfl hg₀ (loops_join q a b _))

/-- **A component pulled along the join of two colours is split.** -/
theorem componentState_join_pullAt {q : ℕ} (a b : ℕ) (ps : List (Fin q × Fin q))
    (hg : (TailMove.join D q (loops (q + 1) a ++
      (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)).map
        fun x => (x.1.succ, x.2.succ))).target =
      loops q (b + a) ++ ps.map fun x => (x.1.succ, x.2.succ)) :
    (TailMove.join D q _).pullAt.{w, v, u₁, u} rfl hg ≫
        (componentState D h a ⟨q + 1, PUnit.unit,
            loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)⟩).hom ≫
          surface D a ◁ (componentState D h b (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
      (componentState D h (b + a) (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
        StandardHandle.split D a b ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ≫
          (α_ _ _ _).hom := by
  let t : State.{u} [] := ⟨q, PUnit.unit, ps⟩
  let t₁ : State.{u} [] := ⟨q + 1, PUnit.unit, loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)⟩
  have hg₀ := join_target_loops D a (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ))
  obtain ⟨e₂, e₂', hm⟩ :=
    conjugateCell_seam_muDaggerHead.{w, v, u₁, u} D h hB hu hb hn ht hj a b ps hg₀
  obtain ⟨e, e', hJ⟩ := exists_seam_split.{w, v, u₁, u} D h a b
  have ea := scanPath_closedComponent D h a t₁
  refine seamRead_back _ _ _ (Layers.evalAppend (letterValue D) (fun f => layerValue D f) _ _) _ _ _
    (componentState_inv_path D h a t₁) (componentState_inv_path D h b t)
    (componentState_inv_path D h (b + a) t) (pathCell_twoComponents D h a b t ea) hJ ?_
  refine pathCell_between D e e' _ t (scanPath_closedComponent D h (b + a) t)
    ((scanPath_twoComponents D h a b t).trans ea)
    (e₂.trans (congrArg (fun x => (⟨q + 1, PUnit.unit, x⟩ : State.{u} [])) (loops_join q a b _)))
    e₂' ?_
  exact eqToHom_step_left _ hm (TailMove.pullAt_congr D _ rfl hg₀ (loops_join q a b _))

/-- **On a bouquet the push of the join is the join of the first two components.** -/
theorem bouquetIso_join_pushAt (a b : ℕ) (hs : List ℕ)
    (hg : (TailMove.join D hs.length (bouquetPairs (a :: b :: hs))).target =
      bouquetPairs ((b + a) :: hs)) :
    (bouquetIso.{w, v, u₁, u} D h (a :: b :: hs)).inv ≫
        (TailMove.join D hs.length (bouquetPairs (a :: b :: hs))).pushAt rfl hg ≫
          (bouquetIso D h ((b + a) :: hs)).hom =
      StandardHandle.joinFirst D a b hs := by
  exact bouquetRead
    (componentState_join_pushAt D h hB hu hb hn ht hj a b (bouquetPairs hs) hg) (bouquetIso D h hs)

/-- **On a bouquet the pull of the join is the split of the first component.** -/
theorem bouquetIso_join_pullAt (a b : ℕ) (hs : List ℕ)
    (hg : (TailMove.join D hs.length (bouquetPairs (a :: b :: hs))).target =
      bouquetPairs ((b + a) :: hs)) :
    (bouquetIso.{w, v, u₁, u} D h ((b + a) :: hs)).inv ≫
        (TailMove.join D hs.length (bouquetPairs (a :: b :: hs))).pullAt rfl hg ≫
          (bouquetIso D h (a :: b :: hs)).hom =
      StandardHandle.splitFirst D a b hs := by
  exact bouquetRead_back
    (componentState_join_pullAt D h hB hu hb hn ht hj a b (bouquetPairs hs) hg) (bouquetIso D h hs)

omit hB hu hb hn ht hj in
/-- The pairs of a bouquet carried by a join. -/
theorem join_target_bouquet (a b : ℕ) (hs : List ℕ) :
    (TailMove.join D hs.length (bouquetPairs (a :: b :: hs))).target =
      bouquetPairs ((b + a) :: hs) :=
  (join_target_loops D a _).trans (loops_join hs.length a b _)

omit hB hu hb hn ht hj in
/-- A composite between bouquets is a merged cell. -/
theorem IsComposite.merged_bouquet {hs hs' : List ℕ}
    {S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop}
    {z : (bouquet.{u} hs).value D ⟶ (bouquet hs').value D}
    (hz : IsComposite D S₀ ((bouquetIso D h hs).inv ≫ z ≫ (bouquetIso D h hs').hom)) :
    IsMergedCell D h S₀ (bouquet.{u} hs) (bouquet hs') z := by
  refine ⟨bouquetColours hs, bouquetColours hs', bouquetPairs_eq hs, bouquetPairs_eq hs', ?_⟩
  have fin : ∀ {X X' Y Y' A A' B B' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (hX : X = X') (hY : Y = Y') (hA : A = A') (hB : B = B') (M : X' ≅ A) (P : Y' ≅ B)
      (β : X ≅ A') (γ : Y ≅ B') (z : X ⟶ Y),
      eqToHom hX ≫ M.hom = β.hom ≫ eqToHom hA.symm → eqToHom hY ≫ P.hom = γ.hom ≫ eqToHom hB.symm →
        M.inv ≫ eqToHom hX.symm ≫ z ≫ eqToHom hY ≫ P.hom =
          eqToHom hA ≫ (β.inv ≫ z ≫ γ.hom) ≫ eqToHom hB.symm := by
    intro X X' Y Y' A A' B B' hX hY hA hB M P β γ z e e'
    subst hX hY hA hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e e' ⊢
    rw [Iso.ext e, Iso.ext e']
  refine (congrArg (IsComposite D S₀) ?_).mpr
    (hz.eqToHom_conj (handleCounts_bouquet hs) (handleCounts_bouquet hs').symm)
  exact fin _ _ (congrArg _ (handleCounts_bouquet hs)) (congrArg _ (handleCounts_bouquet hs'))
    _ _ _ _ z (mergedIso_bouquet D h hs) (mergedIso_bouquet D h hs')

/-- **The join of the first two colours of a bouquet pushes by a merged cell.** -/
theorem isMergedPush_join {hR : D.IsRibbon} (a b : ℕ) (hs : List ℕ) :
    IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR) (.join D hs.length [])
      (bouquetColours (a :: b :: hs)) := by
  have e : (TailMove.join D hs.length []).withPairs (loopsOf (bouquetColours (a :: b :: hs))) =
      TailMove.join D hs.length (loopsOf (bouquetColours (a :: b :: hs))) :=
    TailMove.ofDrop_withPairs D _ _ _ _ _
  have key : ∀ (xs : List (Fin (hs.length + 2) × Fin (hs.length + 2)))
      (ys : List (Fin (hs.length + 1) × Fin (hs.length + 1))),
      xs = bouquetPairs (a :: b :: hs) → ys = bouquetPairs ((b + a) :: hs) →
        ∀ hg : (TailMove.join D hs.length xs).target = ys,
          IsMergedCell D h (IsStandardCell D hR) (⟨hs.length + 2, PUnit.unit, xs⟩ : State.{u} [])
            ⟨hs.length + 1, PUnit.unit, ys⟩ ((TailMove.join D hs.length xs).pushAt rfl hg) := by
    rintro _ _ rfl rfl hg
    refine IsComposite.merged_bouquet (hs := a :: b :: hs) (hs' := (b + a) :: hs) D h ?_
    exact (congrArg (IsComposite D (IsStandardCell D hR))
      (bouquetIso_join_pushAt D h hB hu hb hn ht hj a b hs hg)).mpr
        (.single (IsStandardCell.join a b hs))
  unfold IsMergedPush
  rw [e, ← TailMove.pushAt_rfl]
  exact key _ _ (bouquetPairs_eq (a :: b :: hs)).symm
    ((congrArg (fun xs => (TailMove.join D hs.length xs).target)
      (bouquetPairs_eq (a :: b :: hs)).symm).trans (join_target_bouquet D a b hs)) _

/-- **The join of the first two colours of a bouquet pulls by a merged cell.** -/
theorem isMergedPull_join {hR : D.IsRibbon} (a b : ℕ) (hs : List ℕ) :
    IsMergedPull.{w, v, u₁, u} D h (IsStandardCell D hR) (.join D hs.length [])
      (bouquetColours (a :: b :: hs)) := by
  have e : (TailMove.join D hs.length []).withPairs (loopsOf (bouquetColours (a :: b :: hs))) =
      TailMove.join D hs.length (loopsOf (bouquetColours (a :: b :: hs))) :=
    TailMove.ofDrop_withPairs D _ _ _ _ _
  have key : ∀ (xs : List (Fin (hs.length + 2) × Fin (hs.length + 2)))
      (ys : List (Fin (hs.length + 1) × Fin (hs.length + 1))),
      xs = bouquetPairs (a :: b :: hs) → ys = bouquetPairs ((b + a) :: hs) →
        ∀ hg : (TailMove.join D hs.length xs).target = ys,
          IsMergedCell D h (IsStandardCell D hR) (⟨hs.length + 1, PUnit.unit, ys⟩ : State.{u} [])
            ⟨hs.length + 2, PUnit.unit, xs⟩ ((TailMove.join D hs.length xs).pullAt rfl hg) := by
    rintro _ _ rfl rfl hg
    refine IsComposite.merged_bouquet (hs := (b + a) :: hs) (hs' := a :: b :: hs) D h ?_
    exact (congrArg (IsComposite D (IsStandardCell D hR))
      (bouquetIso_join_pullAt D h hB hu hb hn ht hj a b hs hg)).mpr
        (.single (IsStandardCell.split a b hs))
  unfold IsMergedPull
  rw [e, ← TailMove.pullAt_rfl]
  exact key _ _ (bouquetPairs_eq (a :: b :: hs)).symm
    ((congrArg (fun xs => (TailMove.join D hs.length xs).target)
      (bouquetPairs_eq (a :: b :: hs)).symm).trans (join_target_bouquet D a b hs)) _

end BordismPresentation.Push
