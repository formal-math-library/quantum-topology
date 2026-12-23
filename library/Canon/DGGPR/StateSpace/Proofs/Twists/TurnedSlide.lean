/-
The slide of the linking feet with a turn of one of them.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Drawing
import Canon.DGGPR.StateSpace.Proofs.Twists.FootTurns
import Canon.DGGPR.StateSpace.Proofs.Twists.RimFigure
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedCap
import Canon.DefectTQFT.Proofs.RT.Handlebody.RowTurns

/-!
# The turned slide of the linking feet

The slide layer of a closing with a turn of the framing of the front foot at one hole has the
value of the layer after the kink on that foot.  So it serves as the slide of a closing whose
coupon on the linking feet is followed by that kink.

## Main definitions

* `FieldTheoryResults.DGGPR.turnedSlide`: the slide of the linking feet with the turn in a hole.

## Main results

* `FieldTheoryResults.DGGPR.exists_turnedLayer`: the turned layer with the feet round the holes, and its
  value.
* `FieldTheoryResults.DGGPR.exists_turnedLinkLayer`: the turned layer alone.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat DGGPR.Spanning
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot Foot footPoint footColour holeRow linkRow slotRow
  startPlace endPlace segFigure linkBoundary holeBoundary slotBoundary linkLanesValue slideLanes
  rowTurn rowAppendIso linkPair labels_linkRow_mem labels_holeRow_mem)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Turns in parts of a row -/

section Parts

variable (θ : 𝟭 C ≅ 𝟭 C)

omit [RightRigidCategory C] in
/-- An endomorphism of the first of two parts, carried. -/
theorem conj_left {P Q P' Q' T : C} (app : P ⊗ Q ≅ T) (iP : P ≅ P') (iQ : Q ≅ Q')
    (S : T ≅ P' ⊗ Q') (hS : S.hom = app.inv ≫ (iP.hom ⊗ₘ iQ.hom)) {t : T ⟶ T} {t' : P ⟶ P}
    {a : P' ⟶ P'} (ht : app.hom ≫ t = t' ▷ Q ≫ app.hom) (h : t' = iP.hom ≫ a ≫ iP.inv) :
    t = S.hom ≫ a ▷ Q' ≫ S.inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_epi app.hom, reassoc_of% ht, hS, h]
  simp [← tensorHom_id]

omit [RightRigidCategory C] in
/-- An endomorphism of the second of two parts, carried. -/
theorem conj_right {P Q P' Q' T : C} (app : P ⊗ Q ≅ T) (iP : P ≅ P') (iQ : Q ≅ Q')
    (S : T ≅ P' ⊗ Q') (hS : S.hom = app.inv ≫ (iP.hom ⊗ₘ iQ.hom)) {t : T ⟶ T} {t' : Q ⟶ Q}
    {a : Q' ⟶ Q'} (ht : app.hom ≫ t = P ◁ t' ≫ app.hom) (h : t' = iQ.hom ≫ a ≫ iQ.inv) :
    t = S.hom ≫ P' ◁ a ≫ S.inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_epi app.hom, reassoc_of% ht, hS, h]
  simp [← id_tensorHom]

/-- A turn of a single end is the twist of its object. -/
theorem rowTurn_of_rowObjIso (x : C × Bool) :
    rowTurn θ (RibbonDiagramB.ends (.of x)) 0 1 =
      (rowObjIso (.of x) rfl).hom ≫ θ.hom.app (RibbonDiagramB.obj (.of x)) ≫
        (rowObjIso (.of x) rfl).inv := by
  have h := DefectTQFT.HandlebodyModel.rowTurn_append_zero θ [x] []
  have e : (rowAppendIso [x] []).hom = (ρ_ (rowObj [x])).hom :=
    (Category.comp_id _).trans
      ((tensorListAppend_nil_right [endColour x]).trans (Category.comp_id (ρ_ (rowObj [x])).hom))
  rw [e] at h
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact (congrArg (· ≫ _) ((cancel_epi (ρ_ _).hom).1 (h.trans (rightUnitor_naturality _)))).trans
    (θ.hom.naturality (rowObjIso (.of x) rfl).hom).symm

/-- A turn in the first of two rows. -/
theorem rowTurn_tensor_left {A : FreeMonoidalCategory (C × Bool)}
    (B : FreeMonoidalCategory (C × Bool)) {i m : ℕ}
    {a : RibbonDiagramB.obj A ⟶ RibbonDiagramB.obj A} (hi : i + m ≤ (RibbonDiagramB.ends A).length)
    (h : rowTurn θ (RibbonDiagramB.ends A) i m =
      (rowObjIso A rfl).hom ≫ a ≫ (rowObjIso A rfl).inv) :
    rowTurn θ (RibbonDiagramB.ends A ++ RibbonDiagramB.ends B) i m =
      (rowObjIso (A.tensor B) rfl).hom ≫ a ▷ RibbonDiagramB.obj B ≫
        (rowObjIso (A.tensor B) rfl).inv := by
  exact conj_left (rowAppendIso (RibbonDiagramB.ends A) (RibbonDiagramB.ends B))
    (rowObjIso A rfl) (rowObjIso B rfl) (rowObjIso (A.tensor B) rfl) (rowObjIso_tensor A B)
    (DefectTQFT.HandlebodyModel.rowTurn_append_left θ _ (RibbonDiagramB.ends B) i m hi) h

/-- A turn in the second of two rows. -/
theorem rowTurn_tensor_right (A : FreeMonoidalCategory (C × Bool))
    {B : FreeMonoidalCategory (C × Bool)} {i m : ℕ}
    {b : RibbonDiagramB.obj B ⟶ RibbonDiagramB.obj B}
    (h : rowTurn θ (RibbonDiagramB.ends B) i m =
      (rowObjIso B rfl).hom ≫ b ≫ (rowObjIso B rfl).inv) :
    rowTurn θ (RibbonDiagramB.ends A ++ RibbonDiagramB.ends B)
        ((RibbonDiagramB.ends A).length + i) m =
      (rowObjIso (A.tensor B) rfl).hom ≫ RibbonDiagramB.obj A ◁ b ≫
        (rowObjIso (A.tensor B) rfl).inv := by
  exact conj_right (rowAppendIso (RibbonDiagramB.ends A) (RibbonDiagramB.ends B))
    (rowObjIso A rfl) (rowObjIso B rfl) (rowObjIso (A.tensor B) rfl) (rowObjIso_tensor A B)
    (DefectTQFT.HandlebodyModel.rowTurn_append_right θ (RibbonDiagramB.ends B) i m
      (RibbonDiagramB.ends A)) h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The position of the front foot at a hole in the linking feet. -/
theorem getElem?_linkRow_front {n i : ℕ} {j : Fin (n + 1)}
    (hi : (labels (linkRow (n + 1)))[i]? = some (Foot.front, (j : ℕ))) :
    (j = Fin.last n ∧ i = 1) ∨
      ∃ l : Fin n, j = l.castSucc ∧
        (labels (linkRow n))[i - 2]? = some (Foot.front, (l : ℕ)) ∧ 2 ≤ i := by
  rw [DefectTQFT.HandlebodyModel.labels_linkRow_succ] at hi
  rcases i with _ | _ | i
  · simp at hi
  · left
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, true_and] at hi
    exact ⟨Fin.ext hi.symm, rfl⟩
  · right
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at hi
    have hj := (labels_linkRow_mem.1 (List.mem_of_getElem? hi)).2
    exact ⟨⟨j, hj⟩, rfl, hi, by omega⟩

/-- **The kink on a front linking foot is the turn of that end.** -/
theorem rowTurn_linkRow (X Y : ℕ → C) : ∀ (n : ℕ) (j : Fin n) (i : ℕ),
    (labels (linkRow n))[i]? = some (Foot.front, (j : ℕ)) →
      rowTurn θ (RibbonDiagramB.ends (labelRow (footColour X Y) (linkRow n))) i 1 =
        (rowObjIso (labelRow (footColour X Y) (linkRow n)) rfl).hom ≫ footTurn θ X Y n j ≫
          (rowObjIso (labelRow (footColour X Y) (linkRow n)) rfl).inv
  | 0, j, _, _ => j.elim0
  | n + 1, j, i, hi => by
    rcases getElem?_linkRow_front hi with ⟨rfl, rfl⟩ | ⟨l, rfl, hl, h2⟩
    · rw [footTurn_last]
      exact rowTurn_tensor_left θ (labelRow (footColour X Y) (linkRow n))
        (A := (FreeMonoidalCategory.of (Y n, false)).tensor (.of (Y n, true))) (i := 1) (m := 1)
        le_rfl (rowTurn_tensor_right θ (FreeMonoidalCategory.of (Y n, false))
          (B := .of (Y n, true)) (i := 0) (m := 1)
          (rowTurn_of_rowObjIso θ (Y n, true)))
    · rw [footTurn_castSucc, show i = 2 + (i - 2) by omega]
      exact rowTurn_tensor_right θ (labelRow (footColour X Y) (linkPair n))
        (rowTurn_linkRow X Y n l (i - 2) hl)

end Parts

/-! ### The layers -/

variable (g : ℕ) (X Y : ℕ → C) (j : Fin (g + 1))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem front_mem_linkRow : (Foot.front, (j : ℕ)) ∈ labels (linkRow (g + 1)) :=
  labels_linkRow_mem.2 ⟨Or.inr rfl, j.2⟩

/-- The number of the front foot at the hole among the linking feet. -/
def turnIndex : Fin (labels (linkRow (g + 1))).length :=
  ⟨(labels (linkRow (g + 1))).idxOf (Foot.front, (j : ℕ)),
    List.idxOf_lt_length_of_mem (front_mem_linkRow g j)⟩

/-- **The slide of the linking feet with a turn of the front foot at a hole.** -/
def turnedSlide : Figure C :=
  (turnedTracks (slideLanes (g := g) (fun _ h => (labels_linkRow_mem.1 h).2)
      (DefectTQFT.HandlebodyModel.nodup_linkRow g))
    (fun i => (footColour X Y ((labels (linkRow (g + 1))).get i)).1)
    (fun i => (footColour X Y ((labels (linkRow (g + 1))).get i)).2) (turnIndex g j)
    (isTurning_rimPhase g j)).figure

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of a turned slide, foot by foot. -/
theorem figure_turnedTracks_slideLanes (pt : HoleFoot → C × Bool) {l : List HoleFoot}
    (hl : ∀ x ∈ l, x.2 < g + 1) (hnd : l.Nodup) {i₀ : Fin l.length} {x₀ : HoleFoot}
    (hi₀ : l.get i₀ = x₀) {b φ : ℝ → ℝ} (h : IsTurning b φ) :
    (turnedTracks (slideLanes hl hnd) (fun i => (pt (l.get i)).1) (fun i => (pt (l.get i)).2) i₀
        h).figure =
      ⨆ x ∈ l, curveFigure (fun s =>
          ((DefectTQFT.HandlebodyModel.stepPath (startPlace g) (endPlace g)
            (DefectTQFT.HandlebodyModel.footDepth g) x s).1,
          (DefectTQFT.HandlebodyModel.stepPath (startPlace g) (endPlace g)
            (DefectTQFT.HandlebodyModel.footDepth g) x s).2, s))
        (fun s => if x = x₀ then ((turnFrame b φ s).1, (turnFrame b φ s).2, 0) else (1, 0, 0))
        (outward (pt x).2) (pt x).1 := by
  rw [MovingPoints.figure_eq_iSup_curveFigure]
  refine Eq.trans (iSup_congr fun i => ?_) (DefectTQFT.HandlebodyModel.iSup_get l _)
  congr 1
  funext s
  by_cases hi : i = i₀
  · subst hi
    simp [MovingPoints.normal, turnedTracks, show l[(i : ℕ)] = x₀ from hi₀]
  · rw [if_neg fun e => hi (hnd.injective_get (e.trans hi₀.symm))]
    simp [MovingPoints.normal, turnedTracks, hi]

theorem exists_turnedLinkLayer {P M : Boundary C}
    (hP : P.pts = footPoint (footColour X Y) (startPlace g) '' {x | x ∈ labels (linkRow (g + 1))})
    (hM : M.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ labels (linkRow (g + 1))}) :
    ∃ L₁ : Diagram P M, L₁.figure = turnedSlide g X Y j := by
  obtain ⟨b0, b1⟩ := boundary_turnedTracks
    (fun i => (footColour X Y ((labels (linkRow (g + 1))).get i)).1)
    (fun i => (footColour X Y ((labels (linkRow (g + 1))).get i)).2) (turnIndex g j)
    (slideLanes (g := g) (fun _ h => (labels_linkRow_mem.1 h).2)
      (DefectTQFT.HandlebodyModel.nodup_linkRow g)) (isTurning_rimPhase g j)
  exact MovingPoints.exists_diagram _ P M
    ((hP.trans (DefectTQFT.HandlebodyModel.boundary_slideLanes _ _ false).symm).trans
      (congrArg Boundary.pts b0).symm)
    ((hM.trans (DefectTQFT.HandlebodyModel.boundary_slideLanes _ _ true).symm).trans
      (congrArg Boundary.pts b1).symm)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The turned layer and its value**: the kink on that foot, then the slide. -/
theorem exists_turnedLayer (hθ : IsRibbon θ) :
    ∃ L₀ : Diagram ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y)))
        (slotBoundary g (footColour X Y)),
      L₀.figure = turnedSlide g X Y j ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) 0 1 ∧
      ∀ hP hM eP eM, L₀.presentedVal hθ hP hM =
        (rowComparison _ (labelRow (footColour X Y) ((linkRow (g + 1)).tensor (holeRow (g + 1))))
            eP).hom ≫
          (footTurn θ X Y (g + 1) j ▷ labelObj (footColour X Y) (holeRow (g + 1)) ≫
            linkLanesValue X Y (g + 1)) ≫
          (rowComparison _ (labelRow (footColour X Y) (slotRow (g + 1))) eM).inv := by
  set pt := footColour X Y
  set l := labels ((linkRow (g + 1)).tensor (holeRow (g + 1))) with hldef
  have hl : ∀ x ∈ l, x.2 < g + 1 := fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1
  have hnd : l.Nodup := DefectTQFT.HandlebodyModel.nodup_startRow
  have happend : l = labels (linkRow (g + 1)) ++ labels (holeRow (g + 1)) := rfl
  set i₀ : Fin l.length := ⟨turnIndex g j, by
    rw [happend, List.length_append]; exact lt_of_lt_of_le (turnIndex g j).2 (Nat.le_add_right _ _)⟩
  have hturn : (labels (linkRow (g + 1)))[(turnIndex g j : ℕ)]? =
      some (Foot.front, (j : ℕ)) := by
    rw [List.getElem?_eq_getElem (turnIndex g j).2]
    exact congrArg some (List.getElem_idxOf (turnIndex g j).2)
  have hi₀ : l.get i₀ = (Foot.front, (j : ℕ)) := by
    have : l[(i₀ : ℕ)]? = some (Foot.front, (j : ℕ)) := by
      show (labels (linkRow (g + 1)) ++ labels (holeRow (g + 1)))[(turnIndex g j : ℕ)]? = _
      rw [List.getElem?_append_left (turnIndex g j).2]
      exact hturn
    exact Option.some.inj ((List.getElem?_eq_getElem i₀.2).symm.trans this)
  have hP := DefectTQFT.HandlebodyModel.pts_linkBoundary_tensor g pt
  have hsl := @DefectTQFT.HandlebodyModel.boundary_slideLanes g C pt l hl hnd
  have hM' : (slotBoundary g pt).pts = footPoint pt (endPlace g) '' {x | x ∈ l} :=
    congrArg (footPoint _ _ '' ·) (Set.ext fun x =>
      DefectTQFT.HandlebodyModel.perm_slotRow.mem_iff)
  obtain ⟨b0, b1⟩ := boundary_turnedTracks (fun i => (pt (l.get i)).1) (fun i => (pt (l.get i)).2)
    i₀ (slideLanes hl hnd) (isTurning_rimPhase g j)
  obtain ⟨L₀, hL₀⟩ := MovingPoints.exists_diagram
    (turnedTracks (slideLanes hl hnd) (fun i => (pt (l.get i)).1) (fun i => (pt (l.get i)).2) i₀
      (isTurning_rimPhase g j))
    ((linkBoundary g pt).tensor (holeBoundary g pt)) (slotBoundary g pt)
    ((hP.trans (hsl false).symm).trans (congrArg Boundary.pts b0).symm)
    ((hM'.trans (hsl true).symm).trans (congrArg Boundary.pts b1).symm)
  obtain ⟨D', hD'⟩ := MovingPoints.exists_diagram (labelTracks pt (slideLanes hl hnd) l.get)
    ((linkBoundary g pt).tensor (holeBoundary g pt)) (slotBoundary g pt)
    (hP.trans (hsl false).symm) (hM'.trans (hsl true).symm)
  refine ⟨L₀, ?_, fun hP' hM eP eM => ?_⟩
  · rw [hL₀, figure_turnedTracks_slideLanes g pt hl hnd hi₀, turnedSlide,
      figure_turnedTracks_slideLanes g pt _ _
        (i₀ := turnIndex g j) (x₀ := (Foot.front, (j : ℕ))) (List.getElem_idxOf (turnIndex g j).2)]
    rw [happend, DefectTQFT.HandlebodyModel.iSup_mem_append]
    refine congrArg₂ _ rfl (iSup_congr fun x => iSup_congr fun hx => ?_)
    have hne : x ≠ (Foot.front, (j : ℕ)) := by
      rintro rfl
      simpa using (labels_holeRow_mem.1 hx).1
    simp only [if_neg hne]
    refine DefectTQFT.HandlebodyModel.curveFigure_still pt x (startPlace_holeRow g hx) rfl ?_
    obtain ⟨f, k⟩ := x
    rcases (labels_holeRow_mem.1 hx).1 with rfl | rfl <;> rfl
  have h0 : StrictMono fun i => ((slideLanes hl hnd).pos i 0).2 := fun a b hab => by
    simp only [slideLanes, DefectTQFT.HandlebodyModel.stepLanes_pos_zero]
    exact List.pairwise_iff_getElem.1 DefectTQFT.HandlebodyModel.pairwise_startPlace a b a.2 b.2
      hab
  have hlist : RibbonDiagramB.ends (labelRow pt (linkRow (g + 1))) ++
      RibbonDiagramB.ends (labelRow pt (holeRow (g + 1))) =
      List.ofFn fun i => ((pt (l.get i)).1, (pt (l.get i)).2) := by
    rw [ends_labelRow, ends_labelRow, ← List.map_append, ← happend]
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  have eA : ((linkBoundary g pt).tensor (holeBoundary g pt)).evalObj =
      rowObj (List.ofFn fun i => ((pt (l.get i)).1, (pt (l.get i)).2)) := by
    refine congrArg RibbonGraphB.tensorList (eP.trans ?_)
    rw [endObjs_eq_map_endColour, ← hlist]
    rfl
  rw [presentedVal_turnedTracks hθ
      (by simp only [hi₀]; rfl) (slideLanes hl hnd) (isTurning_rimPhase g j) h0 hP' hM
      (hP.trans (hsl false).symm) (hM'.trans (hsl true).symm) hL₀ hD' eA,
    presentedVal_slideLanes_startRow g X Y hθ hD' hP' hM eP eM]
  have hT := rowTurn_tensor_left θ (labelRow pt (holeRow (g + 1))) (i := (turnIndex g j : ℕ))
    (m := 1) (A := labelRow pt (linkRow (g + 1))) (a := footTurn θ X Y (g + 1) j)
    (by rw [ends_labelRow, List.length_map]; exact (turnIndex g j).2)
    (rowTurn_linkRow θ X Y (g + 1) j (turnIndex g j) hturn)
  have hgen : ∀ {A L E O W : C} (e₁ : A = L) (e₂ : L = E) (e₃ : A = E) (r : E ≅ O) (a : O ⟶ O)
      (f : O ⟶ W), eqToHom e₁ ≫ ((eqToIso e₂ ≪≫ r).hom ≫ a ≫ (eqToIso e₂ ≪≫ r).inv) ≫
        eqToHom e₁.symm ≫ (eqToIso e₃ ≪≫ r).hom ≫ f = (eqToIso e₃ ≪≫ r).hom ≫ a ≫ f := by
    intros
    subst_vars
    simp
  have key : ∀ {R : FreeMonoidalCategory (C × Bool)} {L L' : List (C × Bool)} (eL : L = L')
      (hR : RibbonDiagramB.ends R = L) {A : Boundary C} (eP : A.pointList.map Boundary.ptObj =
        RibbonDiagramB.endObjs R) (eA : A.evalObj = rowObj L') {i : ℕ}
      {a : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R} {Z : C} (f : RibbonDiagramB.obj R ⟶ Z),
      rowTurn θ L i 1 = (rowObjIso R hR).hom ≫ a ≫ (rowObjIso R hR).inv →
        eqToHom eA ≫ rowTurn θ L' i 1 ≫ eqToHom eA.symm ≫ (rowComparison A R eP).hom ≫ f =
          (rowComparison A R eP).hom ≫ a ≫ f := by
    rintro R L _ rfl hR A eP eA i a Z f h
    rw [h]
    exact hgen eA _ (congrArg RibbonGraphB.tensorList eP) (RibbonDiagramB.rowIso R) a f
  exact (key hlist rfl eP eA _ hT).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

end FieldTheoryResults.DGGPR

end
