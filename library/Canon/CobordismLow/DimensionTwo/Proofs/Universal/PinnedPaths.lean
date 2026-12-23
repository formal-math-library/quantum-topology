import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares

/-!
# Paths of pinned columns

In a pinned space each simplex of columns has one mark, kept by maps of the space and by faces.  A
path of columns with a pinned end lifts to one of pinned columns, and simplices of squares with
pinned columns are natural in maps of spaces and of indices.

## Main definitions

* `CobordismLow.DimensionTwo.DualPart.imageAt`, `columnAt`, `rowAt`, `faceAt`: images, columns,
  rows and faces.
* `CobordismLow.DimensionTwo.DualPart.columnMark`: the mark of a simplex of pinned columns.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_path_lift`: paths with a pinned end lift.
* `CobordismLow.DimensionTwo.DualPart.columnAt_imageAt`, `rowAt_imageAt`, `faceAt_imageAt`,
  `columnAt_rowAt`: naturality.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {a a' b b' n : ℕ}

/-- The image of a simplex of a level. -/
abbrev imageAt (φ : W ⟶ W') (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) : ((W' _⦋a⦌) _⦋b⦌) _⦋n⦌ :=
  ((φ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋n⦌) z

/-- The column at a vertex of a simplex of a level. -/
abbrev columnAt (v : Fin (a + 1)) (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) : ((W _⦋0⦌) _⦋b⦌) _⦋n⦌ :=
  (vertexApp W (op ⦋a⦌) (op ⦋b⦌) v).app (op ⦋n⦌) z

/-- The image of a simplex of a level under an operator of the second direction. -/
abbrev rowAt (β : ⦋b'⦌ ⟶ ⦋b⦌) (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) : ((W _⦋a⦌) _⦋b'⦌) _⦋n⦌ :=
  ((W _⦋a⦌).map β.op).app (op ⦋n⦌) z

/-- The image of a simplex of a level under an operator of the first direction. -/
abbrev faceAt (α : ⦋a'⦌ ⟶ ⦋a⦌) (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) : ((W _⦋a'⦌) _⦋b⦌) _⦋n⦌ :=
  ((W.map α.op).app (op ⦋b⦌)).app (op ⦋n⦌) z

/-- The columns of an image are the images of the columns. -/
theorem columnAt_imageAt (φ : W ⟶ W') (v : Fin (a + 1)) (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    columnAt v (imageAt φ z) = imageAt φ (columnAt v z) :=
  (congrArg (fun t => (t.app (op ⦋b⦌)).app (op ⦋n⦌) z)
    (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op)).symm

/-- The rows of an image are the images of the rows. -/
theorem rowAt_imageAt (φ : W ⟶ W') (β : ⦋b'⦌ ⟶ ⦋b⦌) (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    rowAt β (imageAt φ z) = imageAt φ (rowAt β z) :=
  (congrArg (fun t => t.app (op ⦋n⦌) z) ((φ.app (op ⦋a⦌)).naturality β.op)).symm

/-- The faces of an image are the images of the faces. -/
theorem faceAt_imageAt (φ : W ⟶ W') (α : ⦋a'⦌ ⟶ ⦋a⦌) (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    faceAt α (imageAt φ z) = imageAt φ (faceAt α z) :=
  (congrArg (fun t => (t.app (op ⦋b⦌)).app (op ⦋n⦌) z) (φ.naturality α.op)).symm

/-- The columns of a row are the rows of the columns. -/
theorem columnAt_rowAt (β : ⦋b'⦌ ⟶ ⦋b⦌) (v : Fin (a + 1)) (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    columnAt v (rowAt β z) = rowAt β (columnAt v z) :=
  congrArg (fun t => t.app (op ⦋n⦌) z)
    ((W.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).naturality β.op)

/-- The columns of a face are columns. -/
theorem columnAt_faceAt (α : ⦋a'⦌ ⟶ ⦋a⦌) (v : Fin (a' + 1)) (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    columnAt v (faceAt α z) = columnAt (α.toOrderHom v) z :=
  congrArg (fun t => t.app (op ⦋n⦌) z) (face_vertexApp (op ⦋a⦌) (op ⦋b⦌) (a' := op ⦋a'⦌) α W v)

/-- The column of a simplex of columns is itself. -/
theorem columnAt_self (v : Fin 1) (z : ((W _⦋0⦌) _⦋b⦌) _⦋n⦌) : columnAt v z = z := by
  obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
  show ((W.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋b⦌)).app (op ⦋n⦌) z = z
  rw [SimplexCategory.const_eq_id, op_id, W.map_id]
  rfl

/-- The image under a composite map. -/
theorem imageAt_comp (φ : W ⟶ W') (ψ : W' ⟶ W'') (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    imageAt (φ ≫ ψ) z = imageAt ψ (imageAt φ z) :=
  rfl

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The mark of a simplex of pinned columns. -/
abbrev columnMark (c : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋n⦌) : levelPoint Y 0 :=
  ((pinnedMark Y).app (op ⦋b⦌)).app (op ⦋n⦌) c

/-- A row of pinned columns has their mark. -/
theorem columnMark_rowAt (β : ⦋b'⦌ ⟶ ⦋b⦌) (c : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋n⦌) :
    columnMark (rowAt β c) = columnMark c :=
  congrArg (fun t => t.app (op ⦋n⦌) c) ((pinnedMark Y).naturality β.op)

/-- The faces of a path of pinned columns have its mark. -/
theorem columnMark_map {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (c : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋n⦌) :
    columnMark (((pinned Y _⦋0⦌) _⦋b⦌).map θ.op c) = columnMark c :=
  ConcreteCategory.congr_hom (((pinnedMark Y).app (op ⦋b⦌)).naturality θ.op) c

/-- The mark of an image is the image of the mark. -/
theorem columnMark_imageAt (φ : Y ⟶ Y') (c : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋n⦌) :
    columnMark (imageAt (pinnedMap φ) c) =
      ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (columnMark c) :=
  congrArg (fun t => t.app (op ⦋n⦌) c) (show (((pinnedMap φ).app (op ⦋0⦌)).app (op ⦋b⦌)) ≫
      (pinnedMark Y').app (op ⦋b⦌) =
      (pinnedMark Y).app (op ⦋b⦌) ≫ (pointsSpaceMap (φ.app (op ⦋0⦌))).app (op ⦋b⦌) from
    (hoPullback.map_snd_assoc _ _ _
      (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋b⦌)) (vertexLeg_naturality φ))
      (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋b⦌)) (markLeg_naturality φ)) _).trans rfl)

/-- An edge of the pinned space runs between the marks of its columns. -/
theorem markOf_edgeRow {z : ((pinned Y _⦋1⦌) _⦋b⦌) _⦋0⦌} (i : Fin (b + 1)) (v : Fin 2)
    {c : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋0⦌} (hc : columnAt v z = c) :
    markOf (pinnedMark Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
      (rowAt (SimplexCategory.const ⦋0⦌ ⦋b⦌ i) z)) = columnMark c := by
  refine (congrArg (columnMark (Y := Y)) (columnAt_rowAt _ v z)).trans ?_
  rw [hc, columnMark_rowAt]

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))

include hrows in
/-- A path of columns lifts to one of pinned columns with a given pinned end and the same mark. -/
theorem exists_path_lift (i : Fin 2) (γ : ((Y _⦋0⦌) _⦋b⦌) _⦋1⦌)
    (x : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋0⦌)
    (hx : ((Y _⦋0⦌) _⦋b⦌).δ i γ = imageAt (pinnedι Y) x) :
    ∃ γ' : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋1⦌, imageAt (pinnedι Y) γ' = γ ∧
      ((pinned Y _⦋0⦌) _⦋b⦌).δ i γ' = x ∧ columnMark γ' = columnMark x ∧
      ∀ k, columnMark (((pinned Y _⦋0⦌) _⦋b⦌).δ k γ') = columnMark x := by
  have : HomotopicalAlgebra.Fibration (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋b⦌)) :=
    fibration_pinnedι_app hrows _ _
  obtain ⟨γ', h₁, h₂⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋b⦌)) x i γ hx
  have hm : columnMark γ' = columnMark x := by
    rw [← h₁]
    exact (columnMark_map _ γ').symm
  exact ⟨γ', h₂, h₁, hm, fun k => (columnMark_map _ γ').trans hm⟩

end CobordismLow.DimensionTwo.DualPart
