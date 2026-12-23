import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Paste

/-!
# The homotopy bicategory of a marked space

The marks, the edges between them and the cells between edges of a marked bisimplicial space form
a bicategory: the composite of two edges is the long side of a chosen triangle over them, and the
associator and the unitors are the comparisons of pastings in one simplex.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.MarkedBicat`: the bicategory, with its instance.
* `CobordismLow.DimensionTwo.DualPart.bracket`: the cell from the long side of a triangle to a
  composite given cells from its short sides.
* `bracket_bracket_associator`, `bracket_leftUnitor`, `bracket_rightUnitor`: the structure cells,
  read in any simplex.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ)

/-- The objects of the homotopy bicategory: the marks. -/
structure MarkedBicat (h : IsMarked σ) : Type u where
  /-- The mark. -/
  mark : S

variable (σ) in
/-- The mark of a vertex of a simplex. -/
abbrev markAt {N : ℕ} (ω : levelPoint W N) (i : Fin (N + 1)) : S :=
  markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)

/-- The edges from a mark to another. -/
structure MarkedArr (a b : MarkedBicat h) : Type u where
  /-- The edge. -/
  edge : levelPoint W 1
  start_eq : markOf σ (startOf edge) = a.mark
  end_eq : markOf σ (endOf edge) = b.mark

variable {h} {a b c d e : MarkedBicat h}

/-- The cells between two edges. -/
noncomputable instance : Category.{u} (MarkedArr h a b) where
  Hom f g := h.isPinned.Cell f.edge g.edge
  id f := 𝟙 (⟨f.edge⟩ : HoPoint (h.isPinned.segal 1))
  comp φ ψ := CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) φ ψ
  id_comp φ := Category.id_comp (obj := HoPoint (h.isPinned.segal 1)) φ
  comp_id φ := Category.comp_id (obj := HoPoint (h.isPinned.segal 1)) φ
  assoc φ ψ χ := Category.assoc (obj := HoPoint (h.isPinned.segal 1)) φ ψ χ

/-- An edge as a point of the homotopy category of edges. -/
abbrev MarkedArr.point (f : MarkedArr h a b) : HoPoint (h.isPinned.segal 1) :=
  ⟨f.edge⟩

/-- Invertible cells are isomorphisms of edges. -/
noncomputable def isoOfCell {f g : MarkedArr h a b} (φ : f.point ≅ g.point) : f ≅ g where
  hom := φ.hom
  inv := φ.inv
  hom_inv_id := φ.hom_inv_id
  inv_hom_id := φ.inv_hom_id

/-- An edge is the edge between the two vertices of itself. -/
theorem edgeOf_self (f : levelPoint W 1) : edgeOf W f 0 1 = f := by
  refine Eq.trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => levelMap θ f)
    (show _ = 𝟙 (⦋1⦌ : SimplexCategory) by decide)) ?_
  show ((W.map (𝟙 _ : ⦋1⦌ ⟶ ⦋1⦌).op).app (op ⦋0⦌)).app (op ⦋0⦌) f = f
  rw [op_id, W.map_id]
  rfl

/-- A vertex of a point of level `0` is the point. -/
theorem levelMap_const_self (x : levelPoint W 0) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) x = x := by
  show ((W.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) x = x
  rw [SimplexCategory.const_eq_id, op_id, W.map_id]
  rfl

/-- Cells between edges join edges with the same marks. -/
theorem markOf_eq_of_cell {f g : levelPoint W 1} (φ : h.isPinned.Cell f g) :
    markOf σ (startOf f) = markOf σ (startOf g) ∧ markOf σ (endOf f) = markOf σ (endOf g) :=
  ⟨IsMarked.mark_eq_of_π₀_eq σ (h.π₀_eq_of_cell (h.isPinned.face _ rfl rfl φ)),
    IsMarked.mark_eq_of_π₀_eq σ (h.π₀_eq_of_cell (h.isPinned.face _ rfl rfl φ))⟩

/-- The marks of the ends of an edge of a simplex with a cell to an arrow. -/
theorem markAt_eq_of_cell {N : ℕ} {ω : levelPoint W N} {i j : Fin (N + 1)} (hij : i ≤ j)
    {f : MarkedArr h a b} (φ : h.isPinned.Cell (edgeOf W ω i j) f.edge) :
    markAt σ ω i = a.mark ∧ markAt σ ω j = b.mark := by
  obtain ⟨h₁, h₂⟩ := markOf_eq_of_cell (h := h) φ
  obtain ⟨e₁, e₂⟩ := IsPinned.levelMap_edge_vertex ω hij
  exact ⟨(congrArg (markOf σ) e₁).symm.trans (h₁.trans f.start_eq),
    (congrArg (markOf σ) e₂).symm.trans (h₂.trans f.end_eq)⟩

/-- Two composable edges have a triangle over them up to invertible cells. -/
theorem exists_filler (f : MarkedArr h a b) (g : MarkedArr h b c) :
    ∃ t : levelPoint W 2,
      Nonempty ((⟨edgeOf W t 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ ⟨f.edge⟩) ∧
      Nonempty ((⟨edgeOf W t 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ ⟨g.edge⟩) := by
  obtain ⟨t, h₁, h₂⟩ := h.exists_two f.edge g.edge (f.end_eq.trans g.start_eq.symm)
  exact ⟨t, HoPoint.nonempty_iso_of_π₀_eq h₁, HoPoint.nonempty_iso_of_π₀_eq h₂⟩

/-- The chosen triangle over two composable edges. -/
noncomputable def filler (f : MarkedArr h a b) (g : MarkedArr h b c) : levelPoint W 2 :=
  (exists_filler f g).choose

/-- Its first side. -/
noncomputable def fillerFirst (f : MarkedArr h a b) (g : MarkedArr h b c) :
    (⟨edgeOf W (filler f g) 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ ⟨f.edge⟩ :=
  (exists_filler f g).choose_spec.1.some

/-- Its second side. -/
noncomputable def fillerSecond (f : MarkedArr h a b) (g : MarkedArr h b c) :
    (⟨edgeOf W (filler f g) 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ ⟨g.edge⟩ :=
  (exists_filler f g).choose_spec.2.some

/-- The composite of two edges: the long side of the chosen triangle. -/
noncomputable def compArr (f : MarkedArr h a b) (g : MarkedArr h b c) : MarkedArr h a c where
  edge := edgeOf W (filler f g) 0 2
  start_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).1).trans
    (markAt_eq_of_cell (by decide) (fillerFirst f g).hom).1
  end_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).2).trans
    (markAt_eq_of_cell (by decide) (fillerSecond f g).hom).2

/-- Every mark is the mark of a point. -/
theorem exists_markOf_eq (a : MarkedBicat h) : ∃ x : levelPoint W 0, markOf σ x = a.mark := by
  obtain ⟨c, hc⟩ := (h.mark (op ⦋0⦌)).bijective_mapπ₀.2
    (SSet.π₀.mk (X := (discreteSpace S).obj (op ⦋0⦌)) a.mark)
  obtain ⟨x, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have : SSet.KanComplex ((discreteSpace S).obj (op ⦋0⦌)) := discrete_kanComplex S
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  exact ⟨x, γ.src_eq.symm.trans γ.tgt_eq⟩

/-- The chosen point with a given mark. -/
noncomputable def basePoint (a : MarkedBicat h) : levelPoint W 0 :=
  (exists_markOf_eq a).choose

/-- The mark of the base point of a marked object is its mark. -/
theorem markAt_basePoint (a : MarkedBicat h) : markAt σ (basePoint a) 0 = a.mark :=
  (congrArg (markOf σ) (levelMap_const_self _)).trans (exists_markOf_eq a).choose_spec

/-- The identity edge of a mark: the degenerate edge on the chosen point. -/
noncomputable def idArr (a : MarkedBicat h) : MarkedArr h a a where
  edge := edgeOf W (basePoint a) 0 0
  start_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ le_rfl).1).trans
    (markAt_basePoint a)
  end_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ le_rfl).2).trans
    (markAt_basePoint a)

section Bracket

variable {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M}

/-- The cell from a degenerate edge over a mark to the identity edge of the mark. -/
noncomputable def unitCell (ω : levelPoint W N) (i : Fin (N + 1)) (hi : markAt σ ω i = a.mark) :
    h.isPinned.Cell (edgeOf W ω i i) (idArr a).edge :=
  vertexCell h.isPinned i 0
    (h.nonempty_iso_of_mark_eq (hi.trans (markAt_basePoint a).symm)).some.hom

instance (i : Fin (N + 1)) (hi : markAt σ ω i = a.mark) : IsIso (unitCell ω i hi) :=
  IsPinned.isIso_face _ _ _ _ _

variable {i j k l : Fin (N + 1)} {f f' : MarkedArr h a b} {g g' : MarkedArr h b c}
  {k' : MarkedArr h c d}

/-- The cell from the long side of a triangle to the composite of two edges, for cells from its
short sides to them. -/
noncomputable def bracket (hij : i ≤ j) (hjk : j ≤ k)
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) (β : h.isPinned.Cell (edgeOf W ω j k) g.edge) :
    h.isPinned.Cell (edgeOf W ω i k) (compArr f g).edge :=
  paste h.isPinned hij hjk (by decide) (by decide) (α ≫ (fillerFirst f g).inv)
    (β ≫ (fillerSecond f g).inv)

variable {hij : i ≤ j} {hjk : j ≤ k}

/-- The bracket of two invertible cells is invertible. -/
theorem isIso_bracket (α : h.isPinned.Cell (edgeOf W ω i j) f.edge)
    (β : h.isPinned.Cell (edgeOf W ω j k) g.edge) [IsIso α] [IsIso β] :
    IsIso (bracket hij hjk α β) :=
  isIso_paste _

/-- The horizontal composite of two cells. -/
noncomputable def horCell (φ : f.point ⟶ f'.point) (ψ : g.point ⟶ g'.point) :
    (compArr f g).point ⟶ (compArr f' g').point :=
  bracket (by decide) (by decide) ((fillerFirst f g).hom ≫ φ) ((fillerSecond f g).hom ≫ ψ)

/-- Brackets absorb cells after them. -/
theorem bracket_horCell (α : h.isPinned.Cell (edgeOf W ω i j) f.edge)
    (β : h.isPinned.Cell (edgeOf W ω j k) g.edge) (φ : f.point ⟶ f'.point)
    (ψ : g.point ⟶ g'.point) :
    bracket hij hjk α β ≫ horCell φ ψ = bracket hij hjk (α ≫ φ) (β ≫ ψ) :=
  (paste_comp h.isPinned).trans (congrArg₂ (paste _ _ _ _ _) (by simp) (by simp))

/-- Brackets absorb pastings before them. -/
theorem paste_bracket {i' j' k' : Fin (M + 1)} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    (α : h.isPinned.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (β : h.isPinned.Cell (edgeOf W ω j k) (edgeOf W ω' j' k'))
    (α' : h.isPinned.Cell (edgeOf W ω' i' j') f.edge)
    (β' : h.isPinned.Cell (edgeOf W ω' j' k') g.edge) :
    paste h.isPinned hij hjk hij' hjk' α β ≫ bracket hij' hjk' α' β' =
      bracket hij hjk (α ≫ α') (β ≫ β') :=
  (paste_comp h.isPinned).trans (congrArg₂ (paste _ _ _ _ _) (Category.assoc _ _ _).symm
    (Category.assoc _ _ _).symm)

/-- The bracket of the chosen triangle is the identity. -/
theorem bracket_filler (f : MarkedArr h a b) (g : MarkedArr h b c) :
    bracket (ω := filler f g) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (fillerFirst f g).hom (fillerSecond f g).hom = 𝟙 (compArr f g).point := by
  rw [bracket, Iso.hom_inv_id, Iso.hom_inv_id, paste_id]
  rfl

/-- The horizontal composite of two identities is the identity. -/
theorem horCell_id (f : MarkedArr h a b) (g : MarkedArr h b c) :
    horCell (𝟙 f.point) (𝟙 g.point) = 𝟙 (compArr f g).point := by
  rw [horCell, Category.comp_id, Category.comp_id, bracket_filler]

/-- Horizontal composition commutes with vertical composition. -/
theorem horCell_comp {f'' : MarkedArr h a b} {g'' : MarkedArr h b c} (φ : f.point ⟶ f'.point)
    (φ' : f'.point ⟶ f''.point) (ψ : g.point ⟶ g'.point) (ψ' : g'.point ⟶ g''.point) :
    horCell φ ψ ≫ horCell φ' ψ' = horCell (φ ≫ φ') (ψ ≫ ψ') := by
  refine (bracket_horCell ((fillerFirst f g).hom ≫ φ) ((fillerSecond f g).hom ≫ ψ) φ' ψ').trans
    (congrArg₂ (bracket _ _) ?_ ?_) <;> exact Category.assoc _ _ _

end Bracket

section Associator

/-- Three composable edges have a 4-simplex over them up to invertible cells. -/
theorem exists_threeFiller (f : MarkedArr h a b) (g : MarkedArr h b c) (k : MarkedArr h c d) :
    ∃ t : levelPoint W 4,
      Nonempty ((⟨edgeOf W t 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ ⟨f.edge⟩) ∧
      Nonempty ((⟨edgeOf W t 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ ⟨g.edge⟩) ∧
      Nonempty ((⟨edgeOf W t 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ ⟨k.edge⟩) := by
  obtain ⟨t, h₁, h₂, h₃, -⟩ := h.exists_four f.edge g.edge k.edge (idArr d).edge
    (f.end_eq.trans g.start_eq.symm) (g.end_eq.trans k.start_eq.symm)
    (k.end_eq.trans (idArr d).start_eq.symm)
  exact ⟨t, HoPoint.nonempty_iso_of_π₀_eq h₁, HoPoint.nonempty_iso_of_π₀_eq h₂,
    HoPoint.nonempty_iso_of_π₀_eq h₃⟩

variable (f : MarkedArr h a b) (g : MarkedArr h b c) (k : MarkedArr h c d)

/-- The bracketing to the left, in the chosen 4-simplex. -/
noncomputable def leftBracketing :
    h.isPinned.Cell (edgeOf W (exists_threeFiller f g k).choose 0 3)
      (compArr (compArr f g) k).edge :=
  bracket (i := 0) (j := 2) (k := 3) (by decide) (by decide)
    (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (exists_threeFiller f g k).choose_spec.1.some.hom
      (exists_threeFiller f g k).choose_spec.2.1.some.hom)
    (exists_threeFiller f g k).choose_spec.2.2.some.hom

/-- The bracketing to the right, in the chosen 4-simplex. -/
noncomputable def rightBracketing :
    h.isPinned.Cell (edgeOf W (exists_threeFiller f g k).choose 0 3)
      (compArr f (compArr g k)).edge :=
  bracket (i := 0) (j := 1) (k := 3) (by decide) (by decide)
    (exists_threeFiller f g k).choose_spec.1.some.hom
    (bracket (i := 1) (j := 2) (k := 3) (by decide) (by decide)
      (exists_threeFiller f g k).choose_spec.2.1.some.hom
      (exists_threeFiller f g k).choose_spec.2.2.some.hom)

instance : IsIso (leftBracketing f g k) :=
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 5) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 5) ≤ 2))
    (exists_threeFiller f g k).choose_spec.1.some.hom
    (exists_threeFiller f g k).choose_spec.2.1.some.hom
  isIso_bracket _ _

instance : IsIso (rightBracketing f g k) :=
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (1 : Fin 5) ≤ 2))
    (hjk := (of_decide_eq_true rfl : (2 : Fin 5) ≤ 3))
    (exists_threeFiller f g k).choose_spec.2.1.some.hom
    (exists_threeFiller f g k).choose_spec.2.2.some.hom
  isIso_bracket _ _

/-- The associator. -/
noncomputable def assocIso :
    (compArr (compArr f g) k).point ≅ (compArr f (compArr g k)).point :=
  (asIso (leftBracketing f g k)).symm ≪≫ asIso (rightBracketing f g k)

variable {f g k} {N : ℕ} {ω : levelPoint W N} {i j l m : Fin (N + 1)}

/-- The associator compares the two bracketings in every simplex. -/
theorem bracket_bracket_associator (hij : i ≤ j) (hjl : j ≤ l) (hlm : l ≤ m)
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) (β : h.isPinned.Cell (edgeOf W ω j l) g.edge)
    (γ : h.isPinned.Cell (edgeOf W ω l m) k.edge) :
    bracket (hij.trans hjl) hlm (bracket hij hjl α β) γ ≫ (assocIso f g k).hom =
      bracket hij (hjl.trans hlm) α (bracket hjl hlm β γ) := by
  obtain ⟨A, hA⟩ : ∃ A, A ≫ (exists_threeFiller f g k).choose_spec.1.some.hom = α :=
    ⟨α ≫ (exists_threeFiller f g k).choose_spec.1.some.inv, by simp⟩
  obtain ⟨B, hB⟩ : ∃ B, B ≫ (exists_threeFiller f g k).choose_spec.2.1.some.hom = β :=
    ⟨β ≫ (exists_threeFiller f g k).choose_spec.2.1.some.inv, by simp⟩
  obtain ⟨C, hC⟩ : ∃ C, C ≫ (exists_threeFiller f g k).choose_spec.2.2.some.hom = γ :=
    ⟨γ ≫ (exists_threeFiller f g k).choose_spec.2.2.some.inv, by simp⟩
  subst hA hB hC
  rw [← paste_bracket (hij' := (by decide : (0 : Fin 5) ≤ 1))
      (hjk' := (by decide : (1 : Fin 5) ≤ 2)) A B,
    ← paste_bracket (hij' := (by decide : (0 : Fin 5) ≤ 2))
      (hjk' := (by decide : (2 : Fin 5) ≤ 3)), paste_assoc _ hij hjl hlm,
    ← paste_bracket (hij' := (by decide : (1 : Fin 5) ≤ 2))
      (hjk' := (by decide : (2 : Fin 5) ≤ 3)) B C,
    ← paste_bracket (hij' := (by decide : (0 : Fin 5) ≤ 1))
      (hjk' := (by decide : (1 : Fin 5) ≤ 3))]
  simp only [assocIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom]
  rw [Category.assoc]
  exact congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc (leftBracketing f g k) _)

/-- The associator is natural. -/
theorem assocIso_naturality {f' : MarkedArr h a b} {g' : MarkedArr h b c} {k' : MarkedArr h c d}
    (φ : f.point ⟶ f'.point) (ψ : g.point ⟶ g'.point) (χ : k.point ⟶ k'.point) :
    horCell (horCell φ ψ) χ ≫ (assocIso f' g' k').hom =
      (assocIso f g k).hom ≫ horCell φ (horCell ψ χ) := by
  refine (cancel_epi (leftBracketing f g k)).1 ?_
  conv_rhs => rw [assocIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    IsIso.hom_inv_id_assoc]
  rw [ ← Category.assoc, leftBracketing, bracket_horCell,
    bracket_horCell, bracket_bracket_associator, rightBracketing, bracket_horCell, bracket_horCell]

end Associator

section Unitor

variable (f : MarkedArr h a b)

/-- The marks of an arrow are the marks of its source and target. -/
theorem markAt_self : markAt σ f.edge 0 = a.mark ∧ markAt σ f.edge 1 = b.mark :=
  markAt_eq_of_cell (by decide) (eqToHom (congrArg HoPoint.mk (edgeOf_self f.edge)))

/-- The cell from an edge, read as a simplex, to itself. -/
noncomputable abbrev selfCell : h.isPinned.Cell (edgeOf W f.edge 0 1) f.edge :=
  eqToHom (congrArg HoPoint.mk (edgeOf_self f.edge))

/-- The bracket of an edge with the identity before it. -/
noncomputable def leftUnitBracket :
    h.isPinned.Cell (edgeOf W f.edge 0 1) (compArr (idArr a) f).edge :=
  bracket (i := 0) (j := 0) (k := 1) le_rfl (by decide)
    (unitCell f.edge 0 (markAt_self f).1) (selfCell f)

/-- The bracket of an edge with the identity after it. -/
noncomputable def rightUnitBracket :
    h.isPinned.Cell (edgeOf W f.edge 0 1) (compArr f (idArr b)).edge :=
  bracket (i := 0) (j := 1) (k := 1) (by decide) le_rfl (selfCell f)
    (unitCell f.edge 1 (markAt_self f).2)

instance : IsIso (leftUnitBracket f) := isIso_bracket _ _
instance : IsIso (rightUnitBracket f) := isIso_bracket _ _

/-- The left unitor. -/
noncomputable def leftUnitorIso : (compArr (idArr a) f).point ≅ f.point :=
  (asIso (leftUnitBracket f)).symm ≪≫ asIso (selfCell f)

/-- The right unitor. -/
noncomputable def rightUnitorIso : (compArr f (idArr b)).point ≅ f.point :=
  (asIso (rightUnitBracket f)).symm ≪≫ asIso (selfCell f)

variable {f} {N : ℕ} {ω : levelPoint W N} {i l : Fin (N + 1)}

/-- Cells between degenerate edges to identity edges differ by degenerate cells. -/
theorem exists_vertexCell_comp_unitCell {M : ℕ} {ω' : levelPoint W M} {i' : Fin (M + 1)}
    (hi : markAt σ ω i = a.mark) (hi' : markAt σ ω' i' = a.mark) :
    ∃ κ, vertexCell h.isPinned i i' κ ≫ unitCell ω' i' hi' = unitCell ω i hi := by
  refine ⟨(h.nonempty_iso_of_mark_eq (hi.trans hi'.symm)).some.hom, ?_⟩
  refine (h.isPinned.face_comp _ _ _ _ _ _).symm.trans (congrArg (h.isPinned.face _ _ _) ?_)
  exact h.isPinned.cell_zero_eq _ _

/-- The left unitor removes a degenerate side in every simplex. -/
theorem bracket_leftUnitor (hil : i ≤ l) (hi : markAt σ ω i = a.mark)
    (β : h.isPinned.Cell (edgeOf W ω i l) f.edge) :
    bracket le_rfl hil (unitCell ω i hi) β ≫ (leftUnitorIso f).hom = β := by
  obtain ⟨κ, hκ⟩ := exists_vertexCell_comp_unitCell hi (markAt_self f).1
  obtain ⟨B, rfl⟩ : ∃ B, B ≫ selfCell f = β := ⟨β ≫ inv (selfCell f), by simp⟩
  rw [← hκ, ← paste_bracket (hij' := le_rfl) (hjk' := (by decide : (0 : Fin 2) ≤ 1)),
    paste_degenerate_left]
  show (B ≫ leftUnitBracket f) ≫ inv (leftUnitBracket f) ≫ selfCell f = _
  rw [Category.assoc, IsIso.hom_inv_id_assoc]

/-- The right unitor removes a degenerate side in every simplex. -/
theorem bracket_rightUnitor (hil : i ≤ l) (hl : markAt σ ω l = b.mark)
    (α : h.isPinned.Cell (edgeOf W ω i l) f.edge) :
    bracket hil le_rfl α (unitCell ω l hl) ≫ (rightUnitorIso f).hom = α := by
  obtain ⟨κ, hκ⟩ := exists_vertexCell_comp_unitCell hl (markAt_self f).2
  obtain ⟨A, rfl⟩ : ∃ A, A ≫ selfCell f = α := ⟨α ≫ inv (selfCell f), by simp⟩
  rw [← hκ, ← paste_bracket (hij' := (by decide : (0 : Fin 2) ≤ 1)) (hjk' := le_rfl),
    paste_degenerate_right]
  show (A ≫ rightUnitBracket f) ≫ inv (rightUnitBracket f) ≫ selfCell f = _
  rw [Category.assoc, IsIso.hom_inv_id_assoc]

/-- The left unitor is natural. -/
theorem leftUnitorIso_naturality {f' : MarkedArr h a b} (ψ : f.point ⟶ f'.point) :
    horCell (𝟙 (idArr a).point) ψ ≫ (leftUnitorIso f').hom = (leftUnitorIso f).hom ≫ ψ := by
  refine (cancel_epi (leftUnitBracket f)).1 ?_
  conv_rhs => rw [leftUnitorIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, leftUnitBracket, bracket_horCell]
  exact (congrArg (fun u => bracket _ _ u _ ≫ _) (Category.comp_id _)).trans
    (bracket_leftUnitor _ _ _)

/-- The right unitor is natural. -/
theorem rightUnitorIso_naturality {f' : MarkedArr h a b} (φ : f.point ⟶ f'.point) :
    horCell φ (𝟙 (idArr b).point) ≫ (rightUnitorIso f').hom = (rightUnitorIso f).hom ≫ φ := by
  refine (cancel_epi (rightUnitBracket f)).1 ?_
  conv_rhs => rw [rightUnitorIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, rightUnitBracket, bracket_horCell]
  exact (congrArg (fun u => bracket _ _ _ u ≫ _) (Category.comp_id _)).trans
    (bracket_rightUnitor _ _ _)

end Unitor

/-- The triangle identity of marked arrows. -/
theorem markedTriangle (f : MarkedArr h a b) (g : MarkedArr h b c) :
    (assocIso f (idArr b) g).hom ≫ horCell (𝟙 f.point) (leftUnitorIso g).hom =
      horCell (rightUnitorIso f).hom (𝟙 g.point) := by
  have hb : markAt σ (filler f g) 1 = b.mark :=
    (markAt_eq_of_cell (by decide) (fillerFirst f g).hom).2
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1)) (hjk := le_rfl (a := (1 : Fin 3)))
    (fillerFirst f g).hom (unitCell (filler f g) 1 hb)
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2))
    (bracket (of_decide_eq_true rfl) le_rfl (fillerFirst f g).hom (unitCell (filler f g) 1 hb))
    (fillerSecond f g).hom
  refine (cancel_epi (bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
    (bracket (by decide) le_rfl (fillerFirst f g).hom (unitCell (filler f g) 1 hb))
    (fillerSecond f g).hom)).1 ?_
  rw [← Category.assoc, bracket_bracket_associator, bracket_horCell, bracket_horCell,
    bracket_leftUnitor, bracket_rightUnitor]
  exact congrArg₂ (bracket _ _) (Category.comp_id _) (Category.comp_id _).symm

/-- The pentagon identity of marked arrows. -/
theorem markedPentagon (f : MarkedArr h a b) (g : MarkedArr h b c) (k : MarkedArr h c d)
    (m : MarkedArr h d e) :
    horCell (assocIso f g k).hom (𝟙 m.point) ≫
        (assocIso f (compArr g k) m).hom ≫ horCell (𝟙 f.point) (assocIso g k m).hom =
      (assocIso (compArr f g) k m).hom ≫ (assocIso f g (compArr k m)).hom := by
  obtain ⟨ω, h₀, h₁, h₂, h₃⟩ := h.exists_four f.edge g.edge k.edge m.edge
    (f.end_eq.trans g.start_eq.symm) (g.end_eq.trans k.start_eq.symm)
    (k.end_eq.trans m.start_eq.symm)
  obtain ⟨A⟩ : Nonempty ((⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point) :=
    HoPoint.nonempty_iso_of_π₀_eq h₀
  obtain ⟨B⟩ : Nonempty ((⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point) :=
    HoPoint.nonempty_iso_of_π₀_eq h₁
  obtain ⟨C⟩ : Nonempty ((⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ k.point) :=
    HoPoint.nonempty_iso_of_π₀_eq h₂
  obtain ⟨D⟩ : Nonempty ((⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅ m.point) :=
    HoPoint.nonempty_iso_of_π₀_eq h₃
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 5) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 5) ≤ 2)) A.hom B.hom
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 5) ≤ 2))
    (hjk := (of_decide_eq_true rfl : (2 : Fin 5) ≤ 3))
    (bracket (of_decide_eq_true rfl) (of_decide_eq_true rfl) A.hom B.hom) C.hom
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 5) ≤ 3))
    (hjk := (of_decide_eq_true rfl : (3 : Fin 5) ≤ 4))
    (bracket (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (bracket (of_decide_eq_true rfl) (of_decide_eq_true rfl) A.hom B.hom) C.hom) D.hom
  refine (cancel_epi (bracket (by decide : (0 : Fin 5) ≤ 3) (by decide : (3 : Fin 5) ≤ 4)
    (bracket (by decide : (0 : Fin 5) ≤ 2) (by decide)
      (bracket (by decide : (0 : Fin 5) ≤ 1) (by decide) A.hom B.hom) C.hom) D.hom)).1 ?_
  rw [← Category.assoc, bracket_horCell, bracket_bracket_associator, ← Category.assoc,
    bracket_bracket_associator, bracket_horCell, bracket_bracket_associator, ← Category.assoc,
    bracket_bracket_associator, bracket_bracket_associator]
  refine congrArg₂ (bracket _ _) (Category.comp_id _) ?_
  exact congrArg (bracket _ _ _) (congrArg (bracket _ _ _) (Category.comp_id _))

section Whiskering

/-! The laws of whiskering, for cells between edges. -/

variable (f : MarkedArr h a b) (g : MarkedArr h b c) (k : MarkedArr h c d)

/-- Whiskering on the left respects composition. -/
theorem horCell_id_comp {g' g'' : MarkedArr h b c} (ψ : g.point ⟶ g'.point)
    (ψ' : g'.point ⟶ g''.point) :
    horCell (𝟙 f.point) (ψ ≫ ψ') = horCell (𝟙 f.point) ψ ≫ horCell (𝟙 f.point) ψ' := by
  rw [horCell_comp, Category.comp_id]

/-- Whiskering on the right respects composition. -/
theorem horCell_comp_id {f' f'' : MarkedArr h a b} (φ : f.point ⟶ f'.point)
    (φ' : f'.point ⟶ f''.point) :
    horCell (φ ≫ φ') (𝟙 g.point) = horCell φ (𝟙 g.point) ≫ horCell φ' (𝟙 g.point) := by
  rw [horCell_comp, Category.comp_id]

/-- Whiskering on the left by a unit is conjugation by the left unitors. -/
theorem horCell_idArr_left {f' : MarkedArr h a b} (ψ : f.point ⟶ f'.point) :
    horCell (𝟙 (idArr a).point) ψ = (leftUnitorIso f).hom ≫ ψ ≫ (leftUnitorIso f').inv := by
  rw [← Category.assoc, ← leftUnitorIso_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Whiskering on the right by a unit is conjugation by the right unitors. -/
theorem horCell_idArr_right {f' : MarkedArr h a b} (φ : f.point ⟶ f'.point) :
    horCell φ (𝟙 (idArr b).point) = (rightUnitorIso f).hom ≫ φ ≫ (rightUnitorIso f').inv := by
  rw [← Category.assoc, ← rightUnitorIso_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Whiskering on the left by a composite is whiskering twice, up to associators. -/
theorem horCell_compArr_left {k' : MarkedArr h c d} (χ : k.point ⟶ k'.point) :
    horCell (𝟙 (compArr f g).point) χ = (assocIso f g k).hom ≫
      horCell (𝟙 f.point) (horCell (𝟙 g.point) χ) ≫ (assocIso f g k').inv := by
  rw [← Category.assoc, ← assocIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    horCell_id]

/-- Whiskering on the right by a composite is whiskering twice, up to associators. -/
theorem horCell_compArr_right {f' : MarkedArr h a b} (φ : f.point ⟶ f'.point) :
    horCell φ (𝟙 (compArr g k).point) = (assocIso f g k).inv ≫
      horCell (horCell φ (𝟙 g.point)) (𝟙 k.point) ≫ (assocIso f' g k).hom := by
  rw [← horCell_id g k, assocIso_naturality, Iso.inv_hom_id_assoc]

/-- Whiskering on both sides is associative. -/
theorem horCell_middle {g' : MarkedArr h b c} (ψ : g.point ⟶ g'.point) :
    horCell (horCell (𝟙 f.point) ψ) (𝟙 k.point) = (assocIso f g k).hom ≫
      horCell (𝟙 f.point) (horCell ψ (𝟙 k.point)) ≫ (assocIso f g' k).inv := by
  rw [← Category.assoc, ← assocIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The two orders of whiskering two cells agree. -/
theorem horCell_exchange {f' : MarkedArr h a b} {g' : MarkedArr h b c} (φ : f.point ⟶ f'.point)
    (ψ : g.point ⟶ g'.point) :
    horCell (𝟙 f.point) ψ ≫ horCell φ (𝟙 g'.point) =
      horCell φ (𝟙 g.point) ≫ horCell (𝟙 f'.point) ψ := by
  rw [horCell_comp, horCell_comp, Category.comp_id, Category.id_comp, Category.comp_id,
    Category.id_comp]

end Whiskering

noncomputable instance : CategoryStruct (MarkedBicat h) where
  Hom a b := MarkedArr h a b
  id := idArr
  comp := compArr

noncomputable instance : Bicategory (MarkedBicat h) where
  homCategory a b := inferInstanceAs (Category (MarkedArr h a b))
  whiskerLeft f _ _ ψ := horCell (𝟙 f.point) ψ
  whiskerRight φ g := horCell φ (𝟙 g.point)
  associator f g k := isoOfCell (assocIso f g k)
  leftUnitor f := isoOfCell (leftUnitorIso f)
  rightUnitor f := isoOfCell (rightUnitorIso f)
  whiskerLeft_id f g := horCell_id f g
  whiskerLeft_comp f _ _ _ ψ ψ' := horCell_id_comp f _ ψ ψ'
  id_whiskerLeft ψ := horCell_idArr_left _ ψ
  comp_whiskerLeft f g _ _ χ := horCell_compArr_left f g _ χ
  id_whiskerRight f g := horCell_id f g
  comp_whiskerRight φ φ' g := horCell_comp_id _ g φ φ'
  whiskerRight_id φ := horCell_idArr_right _ φ
  whiskerRight_comp φ g k := horCell_compArr_right _ g k φ
  whisker_assoc f _ _ ψ k := horCell_middle f _ k ψ
  whisker_exchange φ ψ := horCell_exchange _ _ φ ψ
  pentagon := markedPentagon
  triangle := markedTriangle

end CobordismLow.DimensionTwo.DualPart
