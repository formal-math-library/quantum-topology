import Canon.CobordismGeneral.Values.Proofs.Forced.CounitSquares
import Canon.CobordismGeneral.Values.Proofs.Reverse.Second

/-!
# Counits are units of the second direction read backwards

Reading the second direction of a bisimplicial space backwards exchanges the squares carrying
the units of adjunctions with those carrying the counits.

## Main definitions and results

* `CobordismGeneral.Values.IsCounitSquare.map`
* `CobordismGeneral.Values.exists_adjunction_turn`: a reversed adjunction with unit and counit.
* `CobordismGeneral.Values.isUnitSquare_revSecond_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DimensionTwo
  CobordismLow.DimensionTwo.DualPart

namespace CobordismGeneral.Values

section Turn

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ) {a b c : MarkedBicat h}
  {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {i j k : Fin (N + 1)}
  {i' j' k' : Fin (M + 1)}

/-- A cell between sides of two simplices, turned around. -/
noncomputable abbrev turnEdge (α : h.isPinned.Cell (edgeOf W ω i j) (edgeOf W ω' i' j')) :
    (isMarked_revSecond h).isPinned.Cell (edgeOf (revSecond.obj W) ω' i' j')
      (edgeOf (revSecond.obj W) ω i j) :=
  turnCell h (x := edgeOf W ω i j) (y := edgeOf W ω' i' j') α

/-- The arrow of an edge cell turned around is the arrow of that edge. -/
theorem arrow_turnEdge {k : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (w : h.isPinned.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (hw : HoPoint.arrow w = HoArrow.ofEdge k) :
    HoPoint.arrow (turnEdge h w) = HoArrow.ofEdge (X := (revSecond.obj W) _⦋1⦌) k :=
  (arrow_coCell h.isPinned _ w).trans ((congrArg backArrow hw).trans (backArrow_ofEdge k))

/-- Turning around commutes with pasting. -/
theorem turnEdge_paste {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    (α : h.isPinned.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (β : h.isPinned.Cell (edgeOf W ω j k) (edgeOf W ω' j' k')) :
    turnEdge h (paste h.isPinned hij hjk hij' hjk' α β) =
      paste (W := revSecond.obj W) (isMarked_revSecond h).isPinned (ω := (ω' : levelPoint W M))
        (ω' := (ω : levelPoint W N)) hij' hjk' hij hjk (turnEdge h α) (turnEdge h β) := by
  obtain ⟨w, ⟨h₂, h₀⟩, -⟩ := h.isPinned.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
    (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω' i' j' k')
    (IsPinned.levelMap_δ_zero ω' hij' hjk') α β
  let w' : (isMarked_revSecond h).isPinned.Cell (triangleOf (revSecond.obj W) ω' i' j' k')
      (triangleOf (revSecond.obj W) ω i j k) :=
    turnCell h (x := triangleOf W ω i j k) (y := triangleOf W ω' i' j' k') w
  have k₂ : (isMarked_revSecond h).isPinned.face _
      (IsPinned.levelMap_δ_two (W := revSecond.obj W) ω' i' j' k')
      (IsPinned.levelMap_δ_two (W := revSecond.obj W) ω i j k) w' = turnEdge h α :=
    (coCell_face h.isPinned _ _ _ _ w).symm.trans (congrArg (turnCell h) h₂)
  have k₀ : (isMarked_revSecond h).isPinned.face _
      (IsPinned.levelMap_δ_zero (W := revSecond.obj W) ω' hij' hjk')
      (IsPinned.levelMap_δ_zero (W := revSecond.obj W) ω hij hjk) w' = turnEdge h β :=
    (coCell_face h.isPinned _ _ _ _ w).symm.trans (congrArg (turnCell h) h₀)
  rw [paste_eq_face h.isPinned w h₂ h₀,
    paste_eq_face (W := revSecond.obj W) (isMarked_revSecond h).isPinned w' k₂ k₀]
  exact coCell_face h.isPinned _ _ _ _ w

/-- An object in the reversed space. -/
abbrev turnObj (a : MarkedBicat h) : MarkedBicat (isMarked_revSecond h) := ⟨a.mark⟩

/-- An edge in the reversed space. -/
abbrev turnArr (f : MarkedArr h a b) :
    MarkedArr (isMarked_revSecond h) (turnObj h a) (turnObj h b) :=
  ⟨f.edge, f.start_eq, f.end_eq⟩

/-- An identification of a side with an edge, turned around. -/
noncomputable abbrev turnSide {f : MarkedArr h a b}
    (e : (⟨edgeOf W ω i j⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point) :
    (⟨edgeOf (revSecond.obj W) ω i j⟩ : HoPoint ((isMarked_revSecond h).isPinned.segal 1)) ≅
      (turnArr h f).point where
  hom := turnCell h (x := f.edge) (y := edgeOf W ω i j) e.inv
  inv := turnCell h (x := edgeOf W ω i j) (y := f.edge) e.hom
  hom_inv_id := (coCell_comp h.isPinned _ _ _).symm.trans
    ((congrArg (turnCell h) e.hom_inv_id).trans (coCell_id h.isPinned _ (edgeOf W ω i j)))
  inv_hom_id := (coCell_comp h.isPinned _ _ _).symm.trans
    ((congrArg (turnCell h) e.inv_hom_id).trans (coCell_id h.isPinned _ f.edge))

/-- A side turned around, between two identifications. -/
theorem turnSide_hom_inv {f : MarkedArr h a b}
    (A : (⟨edgeOf W ω i j⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B : (⟨edgeOf W ω' i' j'⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point) :
    turnEdge h (B.hom ≫ A.inv) = (turnSide h A).hom ≫ (turnSide h B).inv :=
  coCell_comp h.isPinned _ _ _

/-- The composite of two edges, compared with their composite in the reversed space. -/
noncomputable abbrev turnComp (f : MarkedArr h a b) (g : MarkedArr h b c) :
    (isMarked_revSecond h).isPinned.Cell
      (edgeOf (revSecond.obj W) (filler f g : levelPoint W 2) 0 2)
      (compArr (turnArr h f) (turnArr h g)).edge :=
  bracket (h := isMarked_revSecond h) (ω := (filler f g : levelPoint W 2)) (i := 0) (j := 1)
    (k := 2) (by decide) (by decide) (turnSide h (fillerFirst f g)).hom
    (turnSide h (fillerSecond f g)).hom

/-- A bracket turned around, as a cell of the reversed space. -/
noncomputable abbrev turnBracket {f : MarkedArr h a b} {g : MarkedArr h b c} (hij : i ≤ j)
    (hjk : j ≤ k) (A : (⟨edgeOf W ω i j⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B : (⟨edgeOf W ω j k⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point) :
    (isMarked_revSecond h).isPinned.Cell
      (edgeOf (revSecond.obj W) (filler f g : levelPoint W 2) 0 2)
      (edgeOf (revSecond.obj W) ω i k) :=
  turnEdge h (ω' := (filler f g : levelPoint W 2)) (i' := 0) (j' := 2)
    (bracket hij hjk A.hom B.hom)

/-- A bracket turned around, followed by the bracket of the turned sides. -/
theorem turnBracket_comp {f : MarkedArr h a b} {g : MarkedArr h b c} {hij : i ≤ j}
    {hjk : j ≤ k} (A : (⟨edgeOf W ω i j⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B : (⟨edgeOf W ω j k⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point) :
    turnBracket h hij hjk A B ≫
        bracket (h := isMarked_revSecond h) (ω := (ω : levelPoint W N)) hij hjk (turnSide h A).hom
          (turnSide h B).hom =
      turnComp h f g := by
  refine (congrArg (· ≫ _) (turnEdge_paste h (ω' := (filler f g : levelPoint W 2)) (i' := 0)
    (j' := 1) (k' := 2) _ _)).trans ((paste_bracket _ _ _ _).trans
      (congrArg₂ (bracket _ _) ?_ ?_))
  · exact ((coCell_comp h.isPinned _ _ _).symm.trans
      (congrArg (turnCell h) (A.inv_hom_id_assoc (fillerFirst f g).inv)))
  · exact ((coCell_comp h.isPinned _ _ _).symm.trans
      (congrArg (turnCell h) (B.inv_hom_id_assoc (fillerSecond f g).inv)))

/-- An adjunction `f ⊣ g` gives one `g ⊣ f` in the reversed space, whose unit and counit are the
turned counit and unit, up to the comparisons of identities and of composites. -/
theorem exists_adjunction_turn {f : MarkedArr h a b} {g : MarkedArr h b a}
    (adj : Bicategory.Adjunction (a := a) (b := b) f g) :
    ∃ (adj' : Bicategory.Adjunction (a := turnObj h b) (b := turnObj h a) (turnArr h g)
        (turnArr h f))
      (U : (isMarked_revSecond h).isPinned.Cell (idArr b).edge (idArr (turnObj h b)).edge)
      (V : (isMarked_revSecond h).isPinned.Cell (idArr a).edge (idArr (turnObj h a)).edge),
      IsIso U ∧ IsIso V ∧
        U ≫ adj'.unit =
          turnCell h (x := (compArr g f).edge) (y := (idArr b).edge) adj.counit ≫
            turnComp h g f ∧
        turnComp h f g ≫ adj'.counit =
          turnCell h (x := (idArr a).edge) (y := (compArr f g).edge) adj.unit ≫ V := by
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
  have m₁ := (markAt_eq_of_cell (f := g) (by decide) B₁.hom).1
  have m₂ := (markAt_eq_of_cell (f := g) (by decide) B₁.hom).2
  let unit' : (isMarked_revSecond h).isPinned.Cell (edgeOf (revSecond.obj W) ω 1 1)
      (idArr (turnObj h b)).edge :=
    unitCell (h := isMarked_revSecond h) (a := turnObj h b) (ω : levelPoint W 4) 1 m₁
  let counit' : (isMarked_revSecond h).isPinned.Cell (edgeOf (revSecond.obj W) ω 2 2)
      (idArr (turnObj h a)).edge :=
    unitCell (h := isMarked_revSecond h) (a := turnObj h a) (ω : levelPoint W 4) 2 m₂
  have hu' : IsIso unit' := inferInstanceAs (IsIso (unitCell _ _ _))
  have hv' : IsIso counit' := inferInstanceAs (IsIso (unitCell _ _ _))
  let mid := middleBracket (turnSide h B₁) (turnSide h A₂)
  let fst' := firstBracket (turnSide h A₀) (turnSide h B₁)
  let u : (idArr (turnObj h b)).point ⟶ (compArr (turnArr h g) (turnArr h f)).point :=
    inv unit' ≫ revUnit h B₁ A₂ adj.counit ≫ mid
  let v : (compArr (turnArr h f) (turnArr h g)).point ⟶ (idArr (turnObj h a)).point :=
    inv fst' ≫ revCounit h A₀ B₁ adj.unit ≫ counit'
  have congr : ∀ (α β) (_ : IsIso α) (_ : IsIso β) (η ε), α = revLeftSide h B₁ B₃ →
      β = revRightSide h A₀ A₂ → η = revUnit h B₁ A₂ adj.counit →
      ε = revCounit h A₀ B₁ adj.unit →
      (isMarked_revSecond h).isPinned.IsTriangleData (ω := (ω : levelPoint W 4)) α β η ε := by
    intro α β _ _ η ε e₁ e₂ e₃ e₄
    subst e₁ e₂ e₃ e₄
    exact exists_isTriangleData_coCell h A₀ B₁ A₂ B₃ adj
  have hη : unitOn (turnSide h B₁) (turnSide h A₂) u = revUnit h B₁ A₂ adj.counit :=
    (congrArg (unit' ≫ ·) (Category.assoc _ _ _)).trans
      ((IsIso.hom_inv_id_assoc unit' _).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.hom_inv_id mid)).trans (Category.comp_id _))))
  have hε : counitOn (turnSide h A₀) (turnSide h B₁) v = revCounit h A₀ B₁ adj.unit :=
    (congrArg (fst' ≫ ·) (Category.assoc _ _ _)).trans
      ((IsIso.hom_inv_id_assoc fst' _).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.hom_inv_id counit')).trans (Category.comp_id _))))
  obtain ⟨hl, hr⟩ := (triangles_iff (f := turnArr h g) (g := turnArr h f) u v).2
    ((isTriangleData_on_iff (turnSide h A₀) (turnSide h B₁) (turnSide h A₂) (turnSide h B₃) u v).1
      (congr _ _ (Iso.isIso_hom (turnSide h B₁ ≪≫ (turnSide h B₃).symm))
        (Iso.isIso_hom (turnSide h A₀ ≪≫ (turnSide h A₂).symm)) _ _
        (turnSide_hom_inv h B₁ B₃).symm (turnSide_hom_inv h A₀ A₂).symm hη hε))
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 5) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 5) ≤ 2)) A₀.hom B₁.hom
  let U := turnCell h (x := edgeOf W ω 1 1) (y := (idArr b).edge) (unitCell ω 1 m₁) ≫ unit'
  let V := turnCell h (x := edgeOf W ω 2 2) (y := (idArr a).edge) (unitCell ω 2 m₂) ≫ counit'
  refine ⟨⟨u, v, hl, hr⟩, U, V, @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_turnCell h _) hu',
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_turnCell h _) hv', ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IsIso.hom_inv_id_assoc unit' _)).trans ((Category.assoc _ _ _).symm.trans
        (Eq.trans (congrArg (· ≫ mid) ?_) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (turnBracket_comp h (hij := (by decide : (1 : Fin 5) ≤ 2))
            (hjk := (by decide : (2 : Fin 5) ≤ 3)) B₁ A₂))))))
    refine (coCell_comp h.isPinned _ _ _).symm.trans (Eq.trans (congrArg (turnCell h) ?_)
      (coCell_comp h.isPinned _ _ _))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))))
  · rw [← turnBracket_comp h (hij := (by decide : (0 : Fin 5) ≤ 1))
      (hjk := (by decide : (1 : Fin 5) ≤ 2)) A₀ B₁]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IsIso.hom_inv_id_assoc fst' _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ counit') ?_).trans (Category.assoc _ _ _))))
    refine (coCell_comp h.isPinned _ _ _).symm.trans (Eq.trans (congrArg (turnCell h) ?_)
      (coCell_comp h.isPinned _ _ _))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))))

/-- A cell to an identity out of a long side, turned around. -/
theorem turn_counit_eq {f : MarkedArr h a b} {g : MarkedArr h b a}
    {L : levelPoint W N} {P : levelPoint W M} {hij : i ≤ j} {hjk : j ≤ k}
    (A : (⟨edgeOf W L i j⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B : (⟨edgeOf W L j k⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
    (Φ : (⟨edgeOf W P i' j'⟩ : HoPoint (h.isPinned.segal 1)) ≅ (idArr a).point)
    (w : h.isPinned.Cell (edgeOf W L i k) (edgeOf W P i' j'))
    (ε : (compArr f g).point ⟶ (idArr a).point)
    (hw : w ≫ Φ.hom = bracket hij hjk A.hom B.hom ≫ ε) :
    turnEdge h w ≫
        bracket (h := isMarked_revSecond h) (ω := (L : levelPoint W N)) hij hjk (turnSide h A).hom
          (turnSide h B).hom =
      (turnSide h Φ).hom ≫
        turnCell h (x := (compArr f g).edge) (y := (idArr a).edge) ε ≫ turnComp h f g := by
  have e : w = (bracket hij hjk A.hom B.hom ≫ ε) ≫ Φ.inv := (Iso.eq_comp_inv Φ).2 hw
  subst e
  have e₁ : turnEdge h ((bracket hij hjk A.hom B.hom ≫ ε) ≫ Φ.inv) =
      (turnSide h Φ).hom ≫ turnCell h (x := (compArr f g).edge) (y := (idArr a).edge) ε ≫
        turnBracket h hij hjk A B :=
    (coCell_comp h.isPinned _ (x := edgeOf W L i k) (y := (idArr a).edge) (z := edgeOf W P i' j')
      (bracket hij hjk A.hom B.hom ≫ ε) Φ.inv).trans
      (congrArg ((turnSide h Φ).hom ≫ ·) (coCell_comp h.isPinned _ (x := edgeOf W L i k)
        (y := (compArr f g).edge) (z := (idArr a).edge) (bracket hij hjk A.hom B.hom) ε))
  rw [e₁]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (turnBracket_comp h A B))))

/-- A cell from an identity onto a long side, turned around. -/
theorem turn_unit_eq {f : MarkedArr h a b} {g : MarkedArr h b a}
    {L : levelPoint W N} {P : levelPoint W M} {hij : i ≤ j} {hjk : j ≤ k}
    (A : (⟨edgeOf W L i j⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B : (⟨edgeOf W L j k⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
    (Φ : (⟨edgeOf W P i' j'⟩ : HoPoint (h.isPinned.segal 1)) ≅ (idArr a).point)
    (w : h.isPinned.Cell (edgeOf W P i' j') (edgeOf W L i k))
    (η : (idArr a).point ⟶ (compArr f g).point)
    (hw : w ≫ bracket hij hjk A.hom B.hom = Φ.hom ≫ η) :
    turnBracket h hij hjk A B ≫ turnEdge h w ≫ (turnSide h Φ).hom =
      turnCell h (x := (idArr a).edge) (y := (compArr f g).edge) η := by
  refine (congrArg (_ ≫ ·) (coCell_comp h.isPinned _ _ _).symm).trans
    ((coCell_comp h.isPinned _ _ _).symm.trans (congrArg (turnCell h) ?_))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans (Φ.inv_hom_id_assoc η))

/-- A counit on a simplex gives a unit on it in the reversed space. -/
theorem exists_unit_turn {f : MarkedArr h a b} {g : MarkedArr h b a}
    (adj : Bicategory.Adjunction (a := b) (b := a) g f)
    {L : levelPoint W N} {P : levelPoint W M} {hij : i ≤ j} {hjk : j ≤ k}
    (A : (⟨edgeOf W L i j⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B : (⟨edgeOf W L j k⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
    (Φ : (⟨edgeOf W P i' j'⟩ : HoPoint (h.isPinned.segal 1)) ≅ (idArr a).point)
    (w : h.isPinned.Cell (edgeOf W L i k) (edgeOf W P i' j'))
    (hw : w ≫ Φ.hom = bracket hij hjk A.hom B.hom ≫ adj.counit) :
    ∃ (φ' : (isMarked_revSecond h).isPinned.Cell (edgeOf (revSecond.obj W) P i' j')
        (idArr (turnObj h a)).edge)
      (adj' : Bicategory.Adjunction (a := turnObj h a) (b := turnObj h b) (turnArr h f)
        (turnArr h g)),
      IsIso φ' ∧ turnEdge h w ≫ bracket (h := isMarked_revSecond h) (ω := (L : levelPoint W N))
          hij hjk (turnSide h A).hom (turnSide h B).hom = φ' ≫ adj'.unit := by
  obtain ⟨adj', U, -, hU, -, hu, -⟩ := exists_adjunction_turn h adj
  exact ⟨(turnSide h Φ).hom ≫ U, adj',
    @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) hU,
    (turn_counit_eq h A B Φ w adj.counit hw).trans
      ((congrArg (_ ≫ ·) hu.symm).trans (Category.assoc _ _ _).symm)⟩

/-- A unit on a simplex gives a counit on it in the reversed space. -/
theorem exists_counit_turn {f : MarkedArr h a b} {g : MarkedArr h b a}
    (adj : Bicategory.Adjunction (a := a) (b := b) f g)
    {L : levelPoint W N} {P : levelPoint W M} {hij : i ≤ j} {hjk : j ≤ k}
    (A : (⟨edgeOf W L i j⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B : (⟨edgeOf W L j k⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
    (Φ : (⟨edgeOf W P i' j'⟩ : HoPoint (h.isPinned.segal 1)) ≅ (idArr a).point)
    (w : h.isPinned.Cell (edgeOf W P i' j') (edgeOf W L i k))
    (hw : w ≫ bracket hij hjk A.hom B.hom = Φ.hom ≫ adj.unit) :
    ∃ (φ' : (isMarked_revSecond h).isPinned.Cell (edgeOf (revSecond.obj W) P i' j')
        (idArr (turnObj h a)).edge)
      (adj' : Bicategory.Adjunction (a := turnObj h b) (b := turnObj h a) (turnArr h g)
        (turnArr h f)),
      IsIso φ' ∧ turnEdge h w ≫ φ' = bracket (h := isMarked_revSecond h) (ω := (L : levelPoint W N))
          hij hjk (turnSide h A).hom (turnSide h B).hom ≫ adj'.counit := by
  obtain ⟨adj', -, V, -, hV, -, hv⟩ := exists_adjunction_turn h adj
  have hb : IsIso (turnBracket h hij hjk A B) :=
    @isIso_turnCell _ _ _ h _ _ _ _ (isIso_bracket A.hom B.hom)
  refine ⟨(turnSide h Φ).hom ≫ V, adj',
    @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) hV, ?_⟩
  let B' : (⟨edgeOf (revSecond.obj W) L i k⟩ : HoPoint ((isMarked_revSecond h).isPinned.segal 1)) ⟶
      (compArr (turnArr h f) (turnArr h g)).point :=
    bracket (h := isMarked_revSecond h) (ω := (L : levelPoint W N)) hij hjk (turnSide h A).hom
      (turnSide h B).hom
  let T := turnBracket h hij hjk A B
  have e₁ : (T ≫ turnEdge h w ≫ (turnSide h Φ).hom) ≫ V =
      turnComp h f g ≫ adj'.counit :=
    (congrArg (· ≫ V) (turn_unit_eq h A B Φ w adj.unit hw)).trans hv.symm
  have e₂ : T ≫ B' = turnComp h f g := turnBracket_comp h A B
  change turnEdge h w ≫ (turnSide h Φ).hom ≫ V = B' ≫ adj'.counit
  rw [← cancel_epi T, ← Category.assoc T B', e₂, ← e₁, Category.assoc, Category.assoc]

end Turn

section Square

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
  (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

variable {W : SimplicialObject (SimplicialObject SSet.{0})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (levelPoint Y 0)} {h : IsMarked σ} {ι : W ⟶ Y}

/-- A unit at the pins of a marked space identified with the pinned space carries over. -/
theorem isUnitSquare_of_marked (eW : pinned Y = W) (eσ : HEq (pinnedMark Y) σ)
    (eι : HEq (pinnedι Y) ι) {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (L : levelPoint W 2) (P : levelPoint W 1) (k : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (w : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 2)) {a b : MarkedBicat h} (f : a ⟶ b)
    (g : b ⟶ a) (i₀₁ : h.isPinned.Cell (edgeOf W L 0 1) f.edge)
    (i₁₂ : h.isPinned.Cell (edgeOf W L 1 2) g.edge)
    (φ : h.isPinned.Cell (edgeOf W P 0 1) (idArr a).edge) (adj : Bicategory.Adjunction f g)
    (hL : mapPoint ι L = z) (hk : ((ι.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U)
    (hw : HoPoint.arrow w = HoArrow.ofEdge k) (hi : IsIso i₀₁) (hj : IsIso i₁₂) (hφ : IsIso φ)
    (hη : w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide)
      i₀₁ i₁₂ = φ ≫ adj.unit) :
    IsUnitSquare hrows hcols U z := by
  subst eW
  obtain rfl := eq_of_heq eσ
  obtain rfl := eq_of_heq eι
  exact ⟨L, P, k, w, a, b, f, g, i₀₁, i₁₂, φ, adj, hL, hk, hw, hi, hj, hφ, hη⟩

/-- A counit at the pins of a marked space identified with the pinned space carries over. -/
theorem isCounitSquare_of_marked (eW : pinned Y = W) (eσ : HEq (pinnedMark Y) σ)
    (eι : HEq (pinnedι Y) ι) {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (L : levelPoint W 2) (P : levelPoint W 1) (k : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (w : h.isPinned.Cell (edgeOf W L 0 2) (edgeOf W P 0 1)) {a b : MarkedBicat h} (f : a ⟶ b)
    (g : b ⟶ a) (i₀₁ : h.isPinned.Cell (edgeOf W L 0 1) f.edge)
    (i₁₂ : h.isPinned.Cell (edgeOf W L 1 2) g.edge)
    (φ : h.isPinned.Cell (edgeOf W P 0 1) (idArr a).edge) (adj : Bicategory.Adjunction g f)
    (hL : mapPoint ι L = z) (hk : ((ι.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U)
    (hw : HoPoint.arrow w = HoArrow.ofEdge k) (hi : IsIso i₀₁) (hj : IsIso i₁₂) (hφ : IsIso φ)
    (hε : w ≫ φ = bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide)
      i₀₁ i₁₂ ≫ adj.counit) :
    IsCounitSquare hrows hcols U z := by
  subst eW
  obtain rfl := eq_of_heq eσ
  obtain rfl := eq_of_heq eι
  exact ⟨L, P, k, w, b, a, g, f, i₀₁, i₁₂, φ, adj, hL, hk, hw, hi, hj, hφ, hε.symm⟩

variable {hrows hcols}

/-- Maps of bisimplicial spaces keep squares carrying counits. -/
theorem IsCounitSquare.map {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsCounitSquare hrows hcols U z) (φ : Y ⟶ Y') (hrows' : ∀ a, IsSegalSpace (Y'.obj a))
    (hcols' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)) :
    IsCounitSquare hrows' hcols' (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (mapPoint φ z) := by
  obtain ⟨L, P, k, w, b, a, g, f, i₀₁, i₁₂, ψ, adj, rfl, rfl, hw, hi, hj, hψ, hε⟩ := hU
  let h := isMarked_pinned hrows hcols
  let h' := isMarked_pinned hrows' hcols'
  let F : MarkMap h h' := pinnedMarkMap φ hrows hcols hrows' hcols'
  have := F.isIso_toArr i₀₁
  have := F.isIso_toArr i₁₂
  have := F.isIso_toArr ψ
  let w' := h.isPinned.mapCell h'.isPinned F.space (IsPinned.mapPoint_edgeOf F.space L 0 2)
    (IsPinned.mapPoint_edgeOf F.space P 0 1) w
  refine ⟨mapPoint F.space L, mapPoint F.space P,
    ((F.space.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k, w', F.obj b, F.obj a, F.mapHom g,
    F.mapHom f, F.toArr i₀₁, F.toArr i₁₂, F.toArr ψ ≫ F.idCell a,
    F.pseudofunctor.mapAdjunction adj, mapPoint_pinnedMap φ L, ?_, ?_, inferInstance,
    inferInstance, inferInstance, ?_⟩
  · exact congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k)
      (pinnedMap_comp_pinnedι φ)
  · refine (h.isPinned.arrow_mapCell h'.isPinned F.space w).trans ?_
    rw [hw, HoArrow.map_ofEdge]
  · have e : w' ≫ F.toArr ψ = F.toArr (bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g)
        (by decide) (by decide) i₀₁ i₁₂) ≫ F.cell (f := compArr f g) (g := idArr a) adj.counit :=
      (h.isPinned.mapCell_comp h'.isPinned F.space _ _).symm.trans
        ((congrArg F.toArr hε.symm).trans (F.toArr_comp _ _))
    refine Eq.symm ?_
    rw [← Category.assoc, e, ← F.toArr_bracket, Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [Pseudofunctor.mapAdjunction]
    exact (IsIso.hom_inv_id_assoc (F.compCell f g) _).symm

/-- A counit in a space gives a unit of the second direction read backwards. -/
theorem IsCounitSquare.isUnitSquare_revSecond {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsCounitSquare hrows hcols U z)
    (hrows' : ∀ a, IsSegalSpace ((revSecond.obj Y).obj a))
    (hcols' : ∀ b, IsSegalSpace (revSecond.obj Y ⋙ (evaluation _ _).obj b)) :
    IsUnitSquare (Y := revSecond.obj Y) hrows' hcols' U z := by
  obtain ⟨L, P, k, w, b, a, g, f, i₀₁, i₁₂, φ, adj, hz, hk, hw, hi, hj, hφ, hε⟩ := hU
  let h := isMarked_pinned hrows hcols
  obtain ⟨φ', adj', hφ', e⟩ := exists_unit_turn h adj (@asIso _ _ _ _ i₀₁ hi)
    (@asIso _ _ _ _ i₁₂ hj) (@asIso _ _ _ _ φ hφ) w hε.symm
  exact isUnitSquare_of_marked (Y := revSecond.obj Y) (hrows := hrows') (hcols := hcols')
    (h := isMarked_revSecond h) (ι := revSecond.map (pinnedι Y)) rfl HEq.rfl HEq.rfl L P k
    (turnEdge h w) (turnArr h f) (turnArr h g) (turnSide h (@asIso _ _ _ _ i₀₁ hi)).hom
    (turnSide h (@asIso _ _ _ _ i₁₂ hj)).hom φ' adj' hz hk
    (arrow_turnEdge h w hw)
    (Iso.isIso_hom _) (Iso.isIso_hom _) hφ' e

/-- A unit in a space gives a counit of the second direction read backwards. -/
theorem isCounitSquare_revSecond_of_isUnitSquare {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsUnitSquare hrows hcols U z)
    (hrows' : ∀ a, IsSegalSpace ((revSecond.obj Y).obj a))
    (hcols' : ∀ b, IsSegalSpace (revSecond.obj Y ⋙ (evaluation _ _).obj b)) :
    IsCounitSquare (Y := revSecond.obj Y) hrows' hcols' U z := by
  obtain ⟨L, P, k, w, a, b, f, g, i₀₁, i₁₂, φ, adj, hz, hk, hw, hi, hj, hφ, hη⟩ := hU
  let h := isMarked_pinned hrows hcols
  obtain ⟨φ', adj', hφ', e⟩ := exists_counit_turn h adj (@asIso _ _ _ _ i₀₁ hi)
    (@asIso _ _ _ _ i₁₂ hj) (@asIso _ _ _ _ φ hφ) w hη
  exact isCounitSquare_of_marked (Y := revSecond.obj Y) (hrows := hrows') (hcols := hcols')
    (h := isMarked_revSecond h) (ι := revSecond.map (pinnedι Y)) rfl HEq.rfl HEq.rfl L P k
    (turnEdge h w) (turnArr h f) (turnArr h g) (turnSide h (@asIso _ _ _ _ i₀₁ hi)).hom
    (turnSide h (@asIso _ _ _ _ i₁₂ hj)).hom φ' adj' hz hk
    (arrow_turnEdge h w hw)
    (Iso.isIso_hom _) (Iso.isIso_hom _) hφ' e

/-- Reading backwards twice changes nothing. -/
noncomputable abbrev revSecondTwice (Y : SimplicialObject (SimplicialObject SSet.{0})) :
    revSecond.obj (revSecond.obj Y) ⟶ Y where
  app a := revRev (Y.obj a)
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The squares carrying units in the second direction read backwards are those carrying
counits.** -/
theorem isUnitSquare_revSecond_iff
    (hrows' : ∀ a, IsSegalSpace ((revSecond.obj Y).obj a))
    (hcols' : ∀ b, IsSegalSpace (revSecond.obj Y ⋙ (evaluation _ _).obj b))
    {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2} :
    IsUnitSquare (Y := revSecond.obj Y) hrows' hcols' U z ↔ IsCounitSquare hrows hcols U z :=
  ⟨fun hU ↦ (isCounitSquare_revSecond_of_isUnitSquare hU
      (fun a ↦ isSegalSpace_revSpace (hrows' a)) fun b ↦ hcols' b).map (revSecondTwice Y)
      hrows hcols,
    fun hU ↦ hU.isUnitSquare_revSecond hrows' hcols'⟩

end Square

end CobordismGeneral.Values
