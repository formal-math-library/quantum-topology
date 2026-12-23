import Canon.CobordismGeneral.Values.Proofs.Reverse.Space
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction

/-!
# The second direction read backwards

Reading the second direction of a bisimplicial space backwards turns the 2-morphisms around and
leaves the 1-morphisms and their composition.  So a left adjoint becomes a right one, the unit of
an adjunction being the counit of the reversed one.

## Main definitions and results

* `CobordismGeneral.Values.revSecond`: the second direction read backwards.
* `CobordismGeneral.Values.coCell`: a cell of a pinned space, turned around.
* `CobordismGeneral.Values.exists_isTriangleData_coCell`: an adjunction of the homotopy
  bicategory gives one of the reversed space, with the counit as unit.
* `CobordismGeneral.Values.exists_isAdjunctionCell_revSecond`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DimensionTwo
  CobordismLow.DimensionTwo.DualPart

namespace CobordismGeneral.Values

/-- Bisimplicial spaces with the second direction read backwards. -/
abbrev revSecond :
    SimplicialObject (SimplicialObject SSet.{u}) ⥤ SimplicialObject (SimplicialObject SSet.{u}) :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj revSpace

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S}

/-- The marking of the reversed space. -/
abbrev revMark (σ : W _⦋0⦌ ⟶ discreteSpace S) : (revSecond.obj W) _⦋0⦌ ⟶ discreteSpace S :=
  revSpace.map σ

/-- A marked space with the second direction read backwards is marked. -/
theorem isMarked_revSecond (h : IsMarked σ) : IsMarked (revMark σ) :=
  ⟨fun a ↦ isSegalSpace_revSpace (h.row a), fun b ↦ h.column b, fun b ↦ h.mark b⟩

section Cell

variable (hW : IsPinned W) (hW' : IsPinned (revSecond.obj W)) {a c : ℕ}

/-- A cell, turned around. -/
noncomputable def coCell {x y : levelPoint W a} (f : hW.Cell x y) : hW'.Cell y x :=
  SSet.mapπ₀ (backHom (W _⦋a⦌) x y) f

/-- The arrow of a cell turned around. -/
theorem arrow_coCell {x y : levelPoint W a} (f : hW.Cell x y) :
    HoPoint.arrow (coCell hW hW' f) = backArrow (HoPoint.arrow f) :=
  rfl

/-- An identity turned around is an identity. -/
theorem coCell_id (x : levelPoint W a) :
    coCell hW hW' (x := x) (y := x) (𝟙 _) = 𝟙 _ :=
  HoPoint.arrow_injective (backArrow_id x)

/-- A composite turned around. -/
theorem coCell_comp {x y z : levelPoint W a} (f : hW.Cell x y) (g : hW.Cell y z) :
    coCell hW hW' (f ≫ g) = coCell hW hW' g ≫ coCell hW hW' f :=
  ((HoPoint.isComposite_arrow_iff _ _ _).1
    (isComposite_backArrow (HoPoint.isComposite_arrow f g))).symm

/-- An invertible cell turned around is invertible. -/
instance isIso_coCell {x y : levelPoint W a} (f : hW.Cell x y) [IsIso f] :
    IsIso (coCell hW hW' f) :=
  ⟨coCell hW hW' (inv f), by rw [← coCell_comp, IsIso.inv_hom_id, coCell_id],
    by rw [← coCell_comp, IsIso.hom_inv_id, coCell_id]⟩

/-- Turning around commutes with faces. -/
theorem coCell_face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') (f : hW.Cell x y) :
    coCell hW hW' (hW.face θ hx hy f) = hW'.face θ hy hx (coCell hW hW' f) := by
  apply HoPoint.arrow_injective
  rw [arrow_coCell, IsPinned.arrow_face, backArrow_map]
  exact (hW'.arrow_face θ hy hx (coCell hW hW' f)).symm

/-- Turning around commutes with horizontal composition. -/
theorem coCell_hcomp {N : ℕ} {ω : levelPoint W N} {i j k i' j' k' : Fin (N + 1)} {hij : i ≤ j}
    {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')) :
    coCell hW hW' (hW.hcomp hij hjk hij' hjk' α β) =
      hW'.hcomp (ω := ω) hij' hjk' hij hjk (coCell hW hW' α) (coCell hW hW' β) :=
  (coCell_face hW hW' _ _ _ _).trans
    (hW'.hcomp_eq_face (coCell hW hW' (hW.fillTriangle hij hjk hij' hjk' α β))
      ((coCell_face hW hW' _ _ _ _).symm.trans
        (congrArg (coCell hW hW') hW.face_fillTriangle.1))
      ((coCell_face hW hW' _ _ _ _).symm.trans
        (congrArg (coCell hW hW') hW.face_fillTriangle.2))).symm

/-- Turning around keeps whiskering on the left. -/
theorem coCell_hcomp_id_left {N : ℕ} {ω : levelPoint W N} {i j k k' : Fin (N + 1)} {hij : i ≤ j}
    {hjk : j ≤ k} {hjk' : j ≤ k'} (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j k')) :
    coCell hW hW' (hW.hcomp hij hjk hij hjk' (𝟙 _) β) =
      hW'.hcomp (ω := ω) hij hjk' hij hjk (𝟙 _) (coCell hW hW' β) :=
  (coCell_hcomp hW hW' (𝟙 _) β).trans
    (congrArg (fun u ↦ hW'.hcomp (ω := ω) hij hjk' hij hjk u (coCell hW hW' β))
      (coCell_id hW hW' (edgeOf W ω i j)))

/-- Turning around keeps whiskering on the right. -/
theorem coCell_hcomp_id_right {N : ℕ} {ω : levelPoint W N} {i i' j k : Fin (N + 1)} {hij : i ≤ j}
    {hjk : j ≤ k} {hij' : i' ≤ j} (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j)) :
    coCell hW hW' (hW.hcomp hij hjk hij' hjk α (𝟙 _)) =
      hW'.hcomp (ω := ω) hij' hjk hij hjk (coCell hW hW' α) (𝟙 _) :=
  (coCell_hcomp hW hW' α (𝟙 _)).trans
    (congrArg (fun u ↦ hW'.hcomp (ω := ω) hij' hjk hij hjk (coCell hW hW' α) u)
      (coCell_id hW hW' (edgeOf W ω j k)))

end Cell

section Adjunction

variable (h : IsMarked σ) {a b : MarkedBicat h} {f : MarkedArr h a b} {g : MarkedArr h b a}
  {ω : levelPoint W 4}

/-- A cell of a marked space, turned around. -/
noncomputable abbrev turnCell {c : ℕ} {x y : levelPoint W c} (α : h.isPinned.Cell x y) :
    (isMarked_revSecond h).isPinned.Cell y x :=
  coCell h.isPinned (isMarked_revSecond h).isPinned α

instance isIso_turnCell {c : ℕ} {x y : levelPoint W c} (α : h.isPinned.Cell x y) [IsIso α] :
    IsIso (turnCell h α) :=
  isIso_coCell _ _ α

variable (A₀ : (⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
  (B₁ : (⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
  (A₂ : (⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
  (B₃ : (⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)

/-- The unit of the reversed adjunction: the counit, read between the middle sides and turned
around. -/
noncomputable def revUnit (ε : (compArr g f).point ⟶ (idArr b).point) :
    (isMarked_revSecond h).isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3) :=
  turnCell h (bracket (i := 1) (j := 2) (k := 3) (by decide) (by decide) B₁.hom A₂.hom ≫ ε ≫
    inv (unitCell ω 1 (markAt_eq_of_cell (by decide) B₁.hom).1))

/-- The counit of the reversed adjunction: the unit, turned around. -/
noncomputable def revCounit (η : (idArr a).point ⟶ (compArr f g).point) :
    (isMarked_revSecond h).isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2) :=
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 5) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 5) ≤ 2)) A₀.hom B₁.hom
  turnCell h (unitCell ω 2 (markAt_eq_of_cell (by decide) B₁.hom).2 ≫ η ≫
    inv (bracket (i := 0) (j := 1) (k := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      A₀.hom B₁.hom))

/-- The identification of the copies of the new left adjoint. -/
noncomputable abbrev revLeftSide : (isMarked_revSecond h).isPinned.Cell
    (edgeOf (revSecond.obj W) ω 1 2) (edgeOf (revSecond.obj W) ω 3 4) :=
  turnCell h (x := edgeOf W ω 3 4) (y := edgeOf W ω 1 2) (B₃.hom ≫ B₁.inv)

instance : IsIso (revLeftSide h B₁ B₃) :=
  isIso_turnCell h (x := edgeOf W ω 3 4) (y := edgeOf W ω 1 2) (B₃.hom ≫ B₁.inv)

/-- The identification of the copies of the new right adjoint. -/
noncomputable abbrev revRightSide : (isMarked_revSecond h).isPinned.Cell
    (edgeOf (revSecond.obj W) ω 0 1) (edgeOf (revSecond.obj W) ω 2 3) :=
  turnCell h (x := edgeOf W ω 2 3) (y := edgeOf W ω 0 1) (A₂.hom ≫ A₀.inv)

instance : IsIso (revRightSide h A₀ A₂) :=
  isIso_turnCell h (x := edgeOf W ω 2 3) (y := edgeOf W ω 0 1) (A₂.hom ≫ A₀.inv)

/-- The inverse of the identification of the copies of the new left adjoint. -/
theorem inv_revLeftSide : inv (revLeftSide h B₁ B₃) =
    turnCell h (x := edgeOf W ω 1 2) (y := edgeOf W ω 3 4) (B₁.hom ≫ B₃.inv) :=
  IsIso.inv_eq_of_hom_inv_id ((coCell_comp h.isPinned _ _ _).symm.trans
    ((congrArg (turnCell h) (show (B₁.hom ≫ B₃.inv) ≫ B₃.hom ≫ B₁.inv = 𝟙 _ by simp)).trans
      (coCell_id h.isPinned _ (edgeOf W ω 1 2))))

/-- The inverse of the identification of the copies of the new right adjoint. -/
theorem inv_revRightSide : inv (revRightSide h A₀ A₂) =
    turnCell h (x := edgeOf W ω 0 1) (y := edgeOf W ω 2 3) (A₀.hom ≫ A₂.inv) :=
  IsIso.inv_eq_of_hom_inv_id ((coCell_comp h.isPinned _ _ _).symm.trans
    ((congrArg (turnCell h) (show (A₀.hom ≫ A₂.inv) ≫ A₂.hom ≫ A₀.inv = 𝟙 _ by simp)).trans
      (coCell_id h.isPinned _ (edgeOf W ω 0 1))))

variable (η : (idArr a).point ⟶ (compArr f g).point) (ε : (compArr g f).point ⟶ (idArr b).point)

/-- The right zigzag of the reversed adjunction is the left one, turned around. -/
theorem rightZigzag_rev :
    (isMarked_revSecond h).isPinned.rightZigzag (revUnit h B₁ A₂ ε) (revCounit h A₀ B₁ η) =
      turnCell h (A₂.hom ≫ zigLeft η ε ≫ A₀.inv) := by
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 5) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 5) ≤ 2)) A₀.hom B₁.hom
  have h₁ := (markAt_eq_of_cell (f := g) (by decide) B₁.hom).1
  have h₂ := (markAt_eq_of_cell (f := g) (by decide) B₁.hom).2
  have first : h.isPinned.hcomp (ω := ω) (i := 2) (j := 2) (k := 3) (i' := 0) (j' := 2) (k' := 3)
        (by decide) (by decide) (by decide) (by decide)
        (unitCell ω 2 h₂ ≫ η ≫
          inv (bracket (i := 0) (j := 1) (k := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      A₀.hom B₁.hom)) (𝟙 _) ≫
      bracket (i := 0) (j := 2) (k := 3) (by decide) (by decide)
        (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) A₀.hom B₁.hom) A₂.hom =
      A₂.hom ≫ (leftUnitorIso f).inv ≫ horCell η (𝟙 f.point) := by
    rw [← paste_self, paste_bracket]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    have := bracket_leftUnitor (i := (2 : Fin 5)) (l := 3) (f := f) (by decide) h₂ A₂.hom
    conv_rhs => rw [← this, Category.assoc, Iso.hom_inv_id_assoc, bracket_horCell,
      Category.comp_id]
  have second : h.isPinned.hcomp (ω := ω) (i := 0) (j := 1) (k := 3) (i' := 0) (j' := 1) (k' := 1)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _)
        (bracket (i := 1) (j := 2) (k := 3) (by decide) (by decide) B₁.hom A₂.hom ≫ ε ≫
          inv (unitCell ω 1 h₁)) ≫
      bracket (i := 0) (j := 1) (k := 1) (by decide) (by decide) A₀.hom (unitCell ω 1 h₁) =
      bracket (i := 0) (j := 2) (k := 3) (by decide) (by decide)
        (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) A₀.hom B₁.hom) A₂.hom ≫
        (assocIso f g f).hom ≫ horCell (𝟙 f.point) ε := by
    rw [← paste_self, paste_bracket, ← Category.assoc (bracket _ _ (bracket _ _ _ _) _),
      bracket_bracket_associator, bracket_horCell]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hρ := bracket_rightUnitor (i := (0 : Fin 5)) (l := 1) (f := f) (by decide) h₁ A₀.hom
  refine Eq.trans (congrArg₂ (· ≫ ·) (coCell_hcomp_id_left h.isPinned _ _).symm
    (coCell_hcomp_id_right h.isPinned _ _).symm)
    ((coCell_comp h.isPinned _ _ _).symm.trans (congrArg (turnCell h) ?_))
  rw [← cancel_mono A₀.hom]
  simp only [zigLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (congrArg (fun u ↦ _ ≫ _ ≫ u) hρ.symm).trans ?_
  rw [← Category.assoc (h.isPinned.hcomp _ _ _ _ (𝟙 _) _), second]
  simp only [← Category.assoc] at first ⊢
  rw [first]

/-- The left zigzag of the reversed adjunction is the right one, turned around. -/
theorem leftZigzag_rev :
    (isMarked_revSecond h).isPinned.leftZigzag (revLeftSide h B₁ B₃)
        (revRightSide h A₀ A₂)
        (revUnit h B₁ A₂ ε) (revCounit h A₀ B₁ η) =
      turnCell h (B₁.hom ≫ zigRight η ε ≫ B₃.inv) := by
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 5) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 5) ≤ 2)) A₀.hom B₁.hom
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (2 : Fin 5) ≤ 3))
    (hjk := (of_decide_eq_true rfl : (3 : Fin 5) ≤ 4)) A₂.hom B₃.hom
  have h₁ := (markAt_eq_of_cell (f := g) (by decide) B₁.hom).1
  have h₂ := (markAt_eq_of_cell (f := g) (by decide) B₁.hom).2
  have h₃ := (markAt_eq_of_cell (f := g) (by decide) B₃.hom).1
  have hcopy : (isMarked_revSecond h).isPinned.copyCounit (revLeftSide h B₁ B₃)
      (revRightSide h A₀ A₂) (revCounit h A₀ B₁ η) =
      turnCell h (unitCell ω 2 h₂ ≫ η ≫
        inv (bracket (i := 2) (j := 3) (k := 4) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
          A₂.hom B₃.hom)) := by
    refine Eq.trans (congrArg (· ≫ _) ((congrArg₂ _ (inv_revRightSide h A₀ A₂)
      (inv_revLeftSide h B₁ B₃)).trans (coCell_hcomp h.isPinned _ _ _).symm))
      ((coCell_comp h.isPinned _ _ _).symm.trans (congrArg (turnCell h) ?_))
    rw [← cancel_mono
      (bracket (i := 2) (j := 3) (k := 4) (by decide) (by decide) A₂.hom B₃.hom)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← paste_self, paste_bracket]
    simp
  have hsource : (isMarked_revSecond h).isPinned.sourceCell (ω := ω) (i := 3) (j := 4) (i' := 1)
        (j' := 2) (by decide) (by decide) (inv (revLeftSide h B₁ B₃)) ≫ revUnit h B₁ A₂ ε =
      turnCell h (bracket (i := 1) (j := 2) (k := 3) (by decide) (by decide) B₁.hom A₂.hom ≫ ε ≫
        inv (unitCell ω 3 h₃)) := by
    refine Eq.trans (congrArg (· ≫ _) ((congrArg (fun u ↦
      (isMarked_revSecond h).isPinned.sourceCell _ _ u) (inv_revLeftSide h B₁ B₃)).trans
      ((congrArg ((isMarked_revSecond h).isPinned.degenerateCell 3 1)
        (coCell_face h.isPinned _ _ _ _ _).symm).trans (coCell_face h.isPinned _ _ _ _ _).symm)))
      ((coCell_comp h.isPinned _ _ _).symm.trans (congrArg (turnCell h) ?_))
    refine (Category.assoc _ _ _).trans (congrArg (fun u ↦ _ ≫ u) ((Category.assoc _ _ _).trans
      (congrArg (fun u ↦ ε ≫ u) ?_)))
    change inv (unitCell ω 1 h₁) ≫ h.isPinned.degenerateCell 1 3
      (h.isPinned.face _ (IsPinned.levelMap_edge_vertex ω (by decide : (1 : Fin 5) ≤ 2)).1
        (IsPinned.levelMap_edge_vertex ω (by decide : (3 : Fin 5) ≤ 4)).1 (B₁.hom ≫ B₃.inv)) =
      inv (unitCell ω 3 h₃)
    rw [IsIso.inv_comp_eq, IsIso.eq_comp_inv]
    exact degenerateCell_comp_unitCell _ h₁ h₃
  have first : h.isPinned.hcomp (ω := ω) (i := 1) (j := 2) (k := 2) (i' := 1) (j' := 2) (k' := 4)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _)
        (unitCell ω 2 h₂ ≫ η ≫
          inv (bracket (i := 2) (j := 3) (k := 4) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
          A₂.hom B₃.hom)) ≫
      bracket (i := 1) (j := 2) (k := 4) (by decide) (by decide) B₁.hom
        (bracket (i := 2) (j := 3) (k := 4) (by decide) (by decide) A₂.hom B₃.hom) =
      B₁.hom ≫ (rightUnitorIso g).inv ≫ horCell (𝟙 g.point) η := by
    rw [← paste_self, paste_bracket]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    have := bracket_rightUnitor (i := (1 : Fin 5)) (l := 2) (f := g) (by decide) h₂ B₁.hom
    conv_rhs => rw [← this, Category.assoc, Iso.hom_inv_id_assoc, bracket_horCell,
      Category.comp_id]
  have second : h.isPinned.hcomp (ω := ω) (i := 1) (j := 3) (k := 4) (i' := 3) (j' := 3) (k' := 4)
        (by decide) (by decide) (by decide) (by decide)
        (bracket (i := 1) (j := 2) (k := 3) (by decide) (by decide) B₁.hom A₂.hom ≫ ε ≫
          inv (unitCell ω 3 h₃)) (𝟙 _) ≫
      bracket (i := 3) (j := 3) (k := 4) (by decide) (by decide) (unitCell ω 3 h₃) B₃.hom =
      bracket (i := 1) (j := 2) (k := 4) (by decide) (by decide) B₁.hom
        (bracket (i := 2) (j := 3) (k := 4) (by decide) (by decide) A₂.hom B₃.hom) ≫
        (assocIso g f g).inv ≫ horCell ε (𝟙 g.point) := by
    rw [← paste_self, paste_bracket,
      ← bracket_bracket_associator (by decide : (1 : Fin 5) ≤ 2) (by decide : (2 : Fin 5) ≤ 3)
        (by decide : (3 : Fin 5) ≤ 4)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, bracket_horCell, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  have hl := bracket_leftUnitor (i := (3 : Fin 5)) (l := 4) (f := g) (by decide) h₃ B₃.hom
  refine Eq.trans (congrArg₂ (fun x y ↦
      (isMarked_revSecond h).isPinned.hcomp _ _ _ _ x _ ≫
        (isMarked_revSecond h).isPinned.hcomp _ _ _ _ _ y) hsource hcopy)
    (Eq.trans (congrArg₂ (· ≫ ·) (coCell_hcomp_id_right h.isPinned _ _).symm
      (coCell_hcomp_id_left h.isPinned _ _).symm)
      ((coCell_comp h.isPinned _ _ _).symm.trans (congrArg (turnCell h) ?_)))
  rw [← cancel_mono B₃.hom]
  simp only [zigRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (congrArg (fun u ↦ _ ≫ _ ≫ u) hl.symm).trans ?_
  rw [← Category.assoc (h.isPinned.hcomp _ _ _ _ _ (𝟙 _)), second]
  simp only [← Category.assoc] at first ⊢
  rw [first]

include h in
/-- An adjunction `f ⊣ g` is an adjunction `g ⊣ f` of the reversed space, with the counit as unit
and the unit as counit. -/
theorem exists_isTriangleData_coCell (adj : Bicategory.Adjunction (a := a) (b := b) f g) :
    (isMarked_revSecond h).isPinned.IsTriangleData (revLeftSide h B₁ B₃)
      (revRightSide h A₀ A₂) (revUnit h B₁ A₂ adj.counit) (revCounit h A₀ B₁ adj.unit) := by
  obtain ⟨hl, hr⟩ :=
    (triangles_iff adj.unit adj.counit).1 ⟨adj.left_triangle, adj.right_triangle⟩
  constructor
  · rw [leftZigzag_rev, hr]
    refine (coCell_comp h.isPinned _ _ _).symm.trans (Eq.trans (congrArg (turnCell h) ?_)
      (coCell_id h.isPinned _ (edgeOf W ω 1 2)))
    simp
  · rw [rightZigzag_rev, hl, Category.id_comp]

include h in
/-- An adjunction of the homotopy bicategory is presented, with the two adjoints exchanged, in
the reversed space. -/
theorem exists_isAdjunctionCell_coCell (adj : Bicategory.Adjunction (a := a) (b := b) f g) :
    ∃ ω : levelPoint (revSecond.obj W) 4, AdmitsAdjoints.IsAdjunctionCell (revSecond.obj W) ω ∧
      SSet.π₀.mk (edgeOf W ω 1 2) = SSet.π₀.mk g.edge ∧
      SSet.π₀.mk (edgeOf W ω 2 3) = SSet.π₀.mk f.edge := by
  obtain ⟨ω, h₀, h₁, h₂, h₃⟩ := h.exists_four f.edge g.edge f.edge g.edge
    (f.end_eq.trans g.start_eq.symm) (g.end_eq.trans f.start_eq.symm)
    (f.end_eq.trans g.start_eq.symm)
  obtain ⟨A₀⟩ : Nonempty ((⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point f) := HoPoint.nonempty_iso_of_π₀_eq h₀
  obtain ⟨B₁⟩ : Nonempty ((⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point g) := HoPoint.nonempty_iso_of_π₀_eq h₁
  obtain ⟨A₂⟩ : Nonempty ((⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point f) := HoPoint.nonempty_iso_of_π₀_eq h₂
  obtain ⟨B₃⟩ : Nonempty ((⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point g) := HoPoint.nonempty_iso_of_π₀_eq h₃
  exact ⟨ω, (isMarked_revSecond h).isPinned.isAdjunctionCell_of_isTriangleData _ _ _ _
    (exists_isTriangleData_coCell h A₀ B₁ A₂ B₃ adj), h₁, h₂⟩

end Adjunction

/-- Edges in one component have images in one component, also in the reversed space. -/
theorem π₀_edgeOf_revSecond_map {P Y : SimplicialObject (SimplicialObject SSet.{u})} (φ : P ⟶ Y)
    {ω ω' : levelPoint P 4} {i j k l : Fin 5}
    (e : SSet.π₀.mk (edgeOf P ω' i j) = SSet.π₀.mk (edgeOf P ω k l)) :
    SSet.π₀.mk (edgeOf (revSecond.obj Y) (mapPoint (revSecond.map φ) ω') i j) =
      SSet.π₀.mk (edgeOf Y (mapPoint φ ω) k l) :=
  (π₀_mk_edgeOf_map φ ω' i j).trans ((congrArg _ e).trans (π₀_mk_edgeOf_map φ ω k l).symm)

/-- An adjunction cell gives one of the space with the second direction read backwards, with the
two adjoints exchanged up to paths. -/
theorem exists_isAdjunctionCell_revSecond {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    (hc : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 4}
    (hz : AdmitsAdjoints.IsAdjunctionCell Y z) :
    ∃ ω : levelPoint (revSecond.obj Y) 4,
      AdmitsAdjoints.IsAdjunctionCell (revSecond.obj Y) ω ∧
      SSet.π₀.mk (edgeOf (revSecond.obj Y) ω 1 2) = SSet.π₀.mk (edgeOf Y z 2 3) ∧
      SSet.π₀.mk (edgeOf (revSecond.obj Y) ω 2 3) = SSet.π₀.mk (edgeOf Y z 1 2) := by
  obtain ⟨c, hc', -⟩ := exists_pinned_point (edgeOf Y z 2 3)
    (fun v ↦ markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (edgeOf Y z 2 3)))
    (fun _ ↦ mapPoint_pinnedι_markedPoint _)
  obtain ⟨ω, α, β, _, _, η, ε, rfl, -, hd⟩ :=
    exists_pinned_adjunction hrows hcols hc hz c (congrArg SSet.π₀.mk hc')
  obtain ⟨_, _, f, g, hf, hg, ⟨adj⟩⟩ :=
    exists_adjunction (h := isMarked_pinned hrows hcols) hd
  obtain ⟨ω', hω', h₁, h₂⟩ := exists_isAdjunctionCell_coCell _ adj
  exact ⟨_, UnitCounitCell.map (revSecond.map (pinnedι Y)) hω',
    π₀_edgeOf_revSecond_map (pinnedι Y) (h₁.trans (congrArg SSet.π₀.mk hg)),
    π₀_edgeOf_revSecond_map (pinnedι Y) (h₂.trans (congrArg SSet.π₀.mk hf))⟩

end CobordismGeneral.Values
