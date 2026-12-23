/-
Triangles of squares whose columns stand still at their pins.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactFillers
import Canon.FusionFieldTheory.Proofs.Extension.RowPins
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PinnedSquareRows
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Exact columns

In an injectively fibrant complete diagram of dimension two let three pinned squares have as
columns pins standing still and let the third be the composite of the first two. A triangle of
squares over their images need not have columns standing still, as a column with fixed boundary
carries a class of spheres of objects. It can be moved to one which does: the edge at the vertex
of a column determines the column, and a loop of pinned columns with fixed ends is null.

## Main results

* `FusionFieldTheory.BicatCoslice.loopsConnected_columnLoops`: loops of pinned columns.
* `FusionFieldTheory.BicatCoslice.exists_exactColumns`: **exact columns.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat.Bridge HomotopicalAlgebra
open HigherCat hiding cellIndex
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Algebras
open FusionFieldTheory.Converse (LoopsConnected)
open FusionFieldTheory.Extension
open MonoidalCategory CartesianMonoidalCategory SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.BicatCoslice

/-- A side of a triangle in the second direction, as a map of indices. -/
abbrev triangleHom (a : ℕ) (j : Fin 3) :
    Local.Index.mk 1 (cellIndex a 2) ⟶ Local.Index.mk 1 (cellIndex a 1) :=
  cellHom (𝟙 ⦋a⦌) (SimplexCategory.δ j)

/-- A degeneration of that side. -/
abbrev triangleDeg (a : ℕ) (j : Fin 3) :
    Local.Index.mk 1 (cellIndex a 1) ⟶ Local.Index.mk 1 (cellIndex a 2) :=
  cellHom (𝟙 ⦋a⦌) (SimplexCategory.σ (![0, 0, 1] j : Fin 2))

/-- A side of its degeneration is the side. -/
theorem triangleDeg_triangleHom (a : ℕ) (j : Fin 3) :
    triangleDeg a j ≫ triangleHom a j = 𝟙 _ := by
  rw [cellHom_comp, Category.id_comp]
  refine Eq.trans (congrArg (cellHom (𝟙 ⦋a⦌) ·) (?_ : _ = 𝟙 ⦋1⦌)) (cellHom_id a 1)
  fin_cases j <;> decide

/-- An end of an edge in the second direction, as a map of indices. -/
abbrev rowHom (a : ℕ) (u : Fin 2) :
    Local.Index.mk 1 (cellIndex a 1) ⟶ Local.Index.mk 1 (cellIndex a 0) :=
  cellHom (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ u)

/-- The degenerate simplices in the second direction, as a map of indices. -/
abbrev rowDeg (a b : ℕ) :
    Local.Index.mk 1 (cellIndex a 0) ⟶ Local.Index.mk 1 (cellIndex a b) :=
  cellHom (𝟙 ⦋a⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)

/-- A column, as a map of indices. -/
abbrev columnHom (b : ℕ) (i : Fin 2) :
    Local.Index.mk 1 (cellIndex 1 b) ⟶ Local.Index.mk 1 (cellIndex 0 b) :=
  cellHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋b⦌)

/-- The degenerate cells in the first direction, as a map of indices. -/
abbrev columnDeg (b : ℕ) :
    Local.Index.mk 1 (cellIndex 0 b) ⟶ Local.Index.mk 1 (cellIndex 1 b) :=
  cellHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋b⦌)

/-- The start of a column, as a map of indices. -/
abbrev startHom (b : ℕ) :
    Local.Index.mk 1 (cellIndex 0 b) ⟶ Local.Index.mk 1 (cellIndex 0 0) :=
  cellHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)

/-- A map out of two sides of a triangle factors through their common vertex. -/
theorem exists_const_comp {a : ℕ} {e : Local.Index 2}
    (g : Local.Index.mk 1 (cellIndex a 2) ⟶ e) {i j : Fin 3} (hij : i ≠ j)
    (hi : (triangleHom a i ≫ triangleDeg a i) ≫ g = g)
    (hj : (triangleHom a j ≫ triangleDeg a j) ≫ g = g) :
    ∃ v : Fin 3, cellHom (𝟙 ⦋a⦌) (SimplexCategory.const ⦋2⦌ ⦋2⦌ v) ≫ g = g ∧
      (SimplexCategory.δ i).toOrderHom
          ((SimplexCategory.σ (![0, 0, 1] i : Fin 2)).toOrderHom v) = v ∧
      (SimplexCategory.δ j).toOrderHom
          ((SimplexCategory.σ (![0, 0, 1] j : Fin 2)).toOrderHom v) = v := by
  let E (k : Fin 3) (y : Fin 3) : Fin 3 :=
    (SimplexCategory.δ k).toOrderHom ((SimplexCategory.σ (![0, 0, 1] k : Fin 2)).toOrderHom y)
  have hE : ∀ i j y y' : Fin 3, i ≠ j → E i y = y → E j y = y → E i y' = y' → E j y' = y' →
      y' = y := by decide
  have fix₁ : ∀ k, (triangleHom a k ≫ triangleDeg a k) ≫ g = g →
      ∀ x, E k (Local.vertexMap g 1 x) = Local.vertexMap g 1 x := fun k hk x =>
    congrArg (fun q => Local.vertexMap q 1 x) hk
  let y : Fin 3 := Local.vertexMap g 1 0
  refine ⟨y, Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun m =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_)))), fix₁ i hi 0, fix₁ j hj 0⟩
  fin_cases m
  · rfl
  · exact (hE i j y (Local.vertexMap g 1 x) hij (fix₁ i hi 0) (fix₁ j hj 0) (fix₁ i hi x)
      (fix₁ j hj x)).symm

variable {Z : Local.Diagram 2}

/-- Families on two sides of a triangle with the same common vertices agree on the part of
both. -/
theorem comp_triangleDeg_eq {a : ℕ} {T : SSet.{0}} {e : Local.Index 2} {i j : Fin 3} (hij : i ≠ j)
    (π π' : T ⟶ Z.obj (Local.Index.mk 1 (cellIndex a 1)))
    (h : ∀ u w, (SimplexCategory.δ i).toOrderHom u = (SimplexCategory.δ j).toOrderHom w →
      π ≫ Z.map (rowHom a u) = π' ≫ Z.map (rowHom a w))
    {g : Local.Index.mk 1 (cellIndex a 2) ⟶ e}
    (hi : (triangleHom a i ≫ triangleDeg a i) ≫ g = g)
    (hj : (triangleHom a j ≫ triangleDeg a j) ≫ g = g) :
    π ≫ Z.map (triangleDeg a i ≫ g) = π' ≫ Z.map (triangleDeg a j ≫ g) := by
  obtain ⟨v, hv, hvi, hvj⟩ := exists_const_comp g hij hi hj
  let q : Local.Index.mk 1 (cellIndex a 0) ⟶ e := rowDeg a 2 ≫ g
  have hfac : ∀ k : Fin 3, triangleDeg a k ≫ g =
      rowHom a ((SimplexCategory.σ (![0, 0, 1] k : Fin 2)).toOrderHom v) ≫ q := fun k => by
    conv_lhs => rw [← hv]
    simp only [q, ← Category.assoc, cellHom_comp, Category.id_comp]
    rfl
  rw [hfac i, hfac j]
  exact (congrArg (π ≫ ·) (Z.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (h _ _ (hvi.trans hvj.symm))).trans ((Category.assoc _ _ _).trans
      (congrArg (π' ≫ ·) (Z.map_comp _ _).symm))))

/-- The pieces of the rim of a square: its rows and its columns. -/
abbrev rimPiece : Fin 2 ⊕ Fin 2 → Local.Index 2 :=
  Sum.elim (fun _ => Local.Index.mk 1 (cellIndex 1 0)) fun _ => Local.Index.mk 1 (cellIndex 0 1)

/-- The pieces as faces. -/
abbrev rimFace : ∀ i, Local.Index.mk 1 (cellIndex 1 1) ⟶ rimPiece i := fun i ↦
  match i with
  | .inl l => rowHom 1 l
  | .inr i => columnHom 1 i

/-- Their degenerations. -/
abbrev rimDeg : ∀ i, rimPiece i ⟶ Local.Index.mk 1 (cellIndex 1 1) := fun i ↦
  match i with
  | .inl _ => rowDeg 1 1
  | .inr _ => columnDeg 1

/-- A face of its degeneration is the face. -/
theorem rimDeg_rimFace : ∀ i, rimDeg i ≫ rimFace i = 𝟙 (rimPiece i) := by
  rintro (l | i)
  · change rowDeg 1 1 ≫ rowHom 1 l = 𝟙 (Local.Index.mk 1 (cellIndex 1 0))
    rw [cellHom_comp, Category.id_comp, Subsingleton.elim
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ l ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), cellHom_id]
  · change columnDeg 1 ≫ columnHom 1 i = 𝟙 (Local.Index.mk 1 (cellIndex 0 1))
    rw [cellHom_comp, Category.id_comp, Subsingleton.elim
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), cellHom_id]

/-- Families on the rim of a square which agree at the corners agree on the parts of two. -/
theorem comp_rimDeg_eq {T : SSet.{0}} (y : ∀ i, T ⟶ Z.obj (rimPiece i))
    (h : ∀ l i, (show T ⟶ Z.obj (Local.Index.mk 1 (cellIndex 1 0)) from y (.inl l)) ≫
        Z.map (columnHom 0 i) =
      (show T ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 1)) from y (.inr i)) ≫ Z.map (rowHom 0 l))
    {e : Local.Index 2} (g : Local.Index.mk 1 (cellIndex 1 1) ⟶ e) (i j : Fin 2 ⊕ Fin 2)
    (hi : (rimFace i ≫ rimDeg i) ≫ g = g) (hj : (rimFace j ≫ rimDeg j) ≫ g = g) :
    y i ≫ Z.map (rimDeg i ≫ g) = y j ≫ Z.map (rimDeg j ≫ g) := by
  have key : ∀ l i, (show T ⟶ Z.obj (Local.Index.mk 1 (cellIndex 1 0)) from y (.inl l)) ≫
        Z.map (rowDeg 1 1 ≫ columnHom 1 i ≫ columnDeg 1) =
      (show T ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 1)) from y (.inr i)) ≫
        Z.map (columnDeg 1 ≫ rowHom 1 l ≫ rowDeg 1 1) := fun l i => by
    let q := cellHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    rw [show rowDeg 1 1 ≫ columnHom 1 i ≫ columnDeg 1 = columnHom 0 i ≫ q by
        simp only [q, cellHom_comp, Category.id_comp, Category.comp_id],
      show columnDeg 1 ≫ rowHom 1 l ≫ rowDeg 1 1 = rowHom 0 l ≫ q by
        simp only [q, cellHom_comp, Category.id_comp, Category.comp_id],
      Z.map_comp, Z.map_comp, ← Category.assoc, ← Category.assoc, h l i]
  rcases i with l | i <;> rcases j with l' | i'
  · obtain rfl : l = l' :=
      ((congrArg (fun f => Local.vertexMap f 1 0) hi).trans
        (congrArg (fun f => Local.vertexMap f 1 0) hj).symm)
    rfl
  · exact comp_map_eq_of_swap hi hj (key l i')
  · exact comp_map_eq_of_swap hi hj (key l' i).symm
  · obtain rfl : i = i' :=
      ((congrArg (fun f => Local.vertexMap f 0 0) hi).trans
        (congrArg (fun f => Local.vertexMap f 0 0) hj).symm)
    rfl

/-- The pieces of the boundary of a triangle of squares: its sides and its columns. -/
abbrev boxPiece : Fin 3 ⊕ Fin 2 → Local.Index 2 :=
  Sum.elim (fun _ => Local.Index.mk 1 (cellIndex 1 1)) fun _ => Local.Index.mk 1 (cellIndex 0 2)

/-- The pieces as faces. -/
abbrev boxFace : ∀ i, Local.Index.mk 1 (cellIndex 1 2) ⟶ boxPiece i := fun i ↦
  match i with
  | .inl j => triangleHom 1 j
  | .inr i => columnHom 2 i

/-- Their degenerations. -/
abbrev boxDeg : ∀ i, boxPiece i ⟶ Local.Index.mk 1 (cellIndex 1 2) := fun i ↦
  match i with
  | .inl j => triangleDeg 1 j
  | .inr _ => columnDeg 2

/-- **Triangles of squares with given boundaries.** Paths of the sides which fix the rows and
paths of the columns which meet them move a triangle of squares. -/
theorem exists_triangle_of_paths (hF : Canon.IsInjectivelyFibrant Z)
    (z : (Z.obj (Local.Index.mk 1 (cellIndex 1 2))) _⦋0⦌)
    (π : Fin 3 → (Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 1 1))))
    (δ : Fin 2 → (Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 2))))
    (hπ : ∀ j, intervalVertex 0 ≫ π j = SSet.const z ≫ Z.map (triangleHom 1 j))
    (hδ : ∀ i, intervalVertex 0 ≫ δ i = SSet.const z ≫ Z.map (columnHom 2 i))
    (hv : ∀ j u, π j ≫ Z.map (rowHom 1 u) = SSet.const ((Z.map (cellHom (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ ((SimplexCategory.δ j).toOrderHom u)))).app (op ⦋0⦌) z))
    (hc : ∀ j i, π j ≫ Z.map (columnHom 1 i) = δ i ≫ Z.map (triangleHom 0 j)) :
    ∃ z' : (Z.obj (Local.Index.mk 1 (cellIndex 1 2))) _⦋0⦌,
      (∀ j, SSet.const ((Z.map (triangleHom 1 j)).app (op ⦋0⦌) z') = intervalVertex 1 ≫ π j) ∧
      ∀ i, SSet.const ((Z.map (columnHom 2 i)).app (op ⦋0⦌) z') = intervalVertex 1 ≫ δ i := by
  let y : ∀ i, Δ[1] ⟶ Z.obj (boxPiece i) := fun i ↦
    match i with
    | .inl j => π j
    | .inr i => δ i
  have hp : ∀ i, boxDeg i ≫ boxFace i = 𝟙 (boxPiece i) := by
    rintro (j | i)
    · exact triangleDeg_triangleHom 1 j
    · change columnDeg 2 ≫ columnHom 2 i = 𝟙 (Local.Index.mk 1 (cellIndex 0 2))
      rw [cellHom_comp, Category.id_comp, Subsingleton.elim
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), cellHom_id]
  have key : ∀ j i, π j ≫ Z.map (triangleDeg 1 j ≫ columnHom 2 i ≫ columnDeg 2) =
      δ i ≫ Z.map (columnDeg 2 ≫ triangleHom 1 j ≫ triangleDeg 1 j) := fun j i => by
    let q := cellHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ (![0, 0, 1] j : Fin 2))
    rw [show triangleDeg 1 j ≫ columnHom 2 i ≫ columnDeg 2 = columnHom 1 i ≫ q by
        simp only [q, cellHom_comp, Category.id_comp, Category.comp_id],
      show columnDeg 2 ≫ triangleHom 1 j ≫ triangleDeg 1 j = triangleHom 0 j ≫ q by
        simp only [q, cellHom_comp, Category.id_comp, Category.comp_id],
      Z.map_comp, Z.map_comp, ← Category.assoc, ← Category.assoc, hc j i]
  obtain ⟨w, -, hw⟩ := exists_path_of_faces hF boxFace boxDeg hp y (by
      rintro e g (j | i) (j' | i') hi hj
      · rcases eq_or_ne j j' with rfl | hne
        · rfl
        exact comp_triangleDeg_eq hne _ _ (fun u w he => by rw [hv j u, hv j' w, he]) hi hj
      · exact comp_map_eq_of_swap hi hj (key j i')
      · exact comp_map_eq_of_swap hi hj (key j' i).symm
      · obtain rfl : i = i' :=
          ((congrArg (fun f => Local.vertexMap f 0 0) hi).trans
            (congrArg (fun f => Local.vertexMap f 0 0) hj).symm)
        rfl) z (by
      rintro (j | i)
      exacts [hπ j, hδ i])
  have hend : ∀ i, SSet.const ((Z.map (boxFace i)).app (op ⦋0⦌)
      (SSet.yonedaEquiv (intervalVertex 1 ≫ w))) = intervalVertex 1 ≫ y i := fun i => by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hw, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  exact ⟨SSet.yonedaEquiv (intervalVertex 1 ≫ w), fun j => hend (.inl j), fun i => hend (.inr i)⟩

section Columns

variable (hF : Canon.IsInjectivelyFibrant Z)
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

include hF in
/-- The starts of columns form Kan fibrations. -/
theorem fibration_startHom (b : ℕ) : Fibration (Z.map (startHom b)) := by
  have : IsSplitMono (Local.corepMap (startHom b)) :=
    ⟨⟨⟨Local.corepMap (rowDeg 0 b), by
      rw [Local.corepMap_comp, cellHom_comp, Category.id_comp, Subsingleton.elim
        (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0 ≫ SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), cellHom_id]
      exact DimensionTwo.DualPart.corepMap_id _⟩⟩⟩
  have := Canon.mapSpace.fibration_precomp (Local.corepMap (startHom b)) hF
  have h : Fibration ((valueAt Z (Local.Index.mk 1 (cellIndex 0 b))).inv ≫
      Canon.mapSpace.precomp (Local.corepMap (startHom b)) Z ≫
        (valueAt Z (Local.Index.mk 1 (cellIndex 0 0))).hom) := inferInstance
  have e : Z.map (startHom b) = (valueAt Z _).inv ≫
      Canon.mapSpace.precomp (Local.corepMap (startHom b)) Z ≫ (valueAt Z _).hom := by
    rw [precomp_valueAt, Iso.inv_hom_id_assoc]
  exact e ▸ h

include hZ in
/-- In a complete diagram a column is determined by its start. -/
theorem isWeakEquivalence_startHom (b : ℕ) :
    HigherCat.IsWeakEquivalence (Z.map (startHom b)) := by
  let X := (Functor.curry.obj Z).obj (1 : ℕ)
  let a : cellIndex 0 0 ⟶ cellIndex 0 b := (cellIndexFunctor 1 2).map
    ((𝟙 ⦋0⦌, SimplexCategory.const ⦋0⦌ ⦋b⦌ 0) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋b⦌))
  let G := freezeFunctor (0 : Fin 2) (cellIndex 0 b)
  have ey : G.obj (zeroIndex 2) = zeroIndex 2 := funext fun i => by fin_cases i <;> rfl
  have ez : G.obj (cellIndex 0 b) = cellIndex 0 b := funext fun i => by fin_cases i <;> rfl
  have h : HigherCat.IsWeakEquivalence (X.map (toZero (cellIndex 0 b)).op) := by
    rw [show toZero (cellIndex 0 b) = eqToHom ez.symm ≫
        G.map (toZero (cellIndex 0 b)) ≫ eqToHom ey from
      hom_zeroIndex_ext _ _, op_comp, op_comp, X.map_comp, X.map_comp]
    exact ((isWeakEquivalence_of_isIso _).comp
      ((hZ.2 (1 : ℕ)).1.2 (0 : Fin 2) (cellIndex 0 b) (cellIndex 0 b))).comp
        (isWeakEquivalence_of_isIso _)
  refine h.of_comp_left ?_
  have h₀₀ : cellIndex 0 0 = zeroIndex 2 := funext fun i => by fin_cases i <;> rfl
  have e : (toZero (cellIndex 0 b)).op ≫ a.op = (eqToHom h₀₀).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (hom_zeroIndex_ext _ _)
  refine (congrArg HigherCat.IsWeakEquivalence ((X.map_comp _ _).symm.trans (congrArg X.map e))).mpr
    (isWeakEquivalence_of_isIso _)

include hF hZ in
/-- The starts of columns are trivial fibrations. -/
theorem rlp_startHom (b : ℕ) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (Z.map (startHom b)) :=
  have := fibration_startHom hF b
  have : ∀ c, SSet.KanComplex (Z.obj (Local.Index.mk 1 (cellIndex 0 c))) := fun _ =>
    hF.kanComplex_obj _
  ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_startHom hZ b)).rlp_of_fibration

include hF hZ in
/-- A column whose short edges stand still at a point is joined to the column standing still
there by a path which fixes both. -/
theorem exists_columnPath (c : (Z.obj (Local.Index.mk 1 (cellIndex 0 2))) _⦋0⦌)
    (y : (Z.obj (Local.Index.mk 1 (cellIndex 0 0))) _⦋0⦌)
    (hc : ∀ j : Fin 3, j = 2 ∨ j = 0 →
      (Z.map (triangleHom 0 j)).app (op ⦋0⦌) c = (Z.map (rowDeg 0 1)).app (op ⦋0⦌) y) :
    ∃ δ : Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 2)),
      intervalVertex 0 ≫ δ = SSet.const c ∧
      intervalVertex 1 ≫ δ = SSet.const ((Z.map (rowDeg 0 2)).app (op ⦋0⦌) y) ∧
      ∀ j : Fin 3, j = 2 ∨ j = 0 →
        δ ≫ Z.map (triangleHom 0 j) = SSet.const ((Z.map (rowDeg 0 1)).app (op ⦋0⦌) y) := by
  let e₁ := (Z.map (rowDeg 0 1)).app (op ⦋0⦌) y
  let e₂ := (Z.map (rowDeg 0 2)).app (op ⦋0⦌) y
  have happ : ∀ {p q r : Local.Index 2} (α : p ⟶ q) (β : q ⟶ r) (z : (Z.obj p) _⦋0⦌),
      (Z.map β).app (op ⦋0⦌) ((Z.map α).app (op ⦋0⦌) z) = (Z.map (α ≫ β)).app (op ⦋0⦌) z :=
    fun α β z => (congrArg (fun t => t.app (op ⦋0⦌) z) (Z.map_comp α β)).symm
  have hid : ∀ b, (Z.map (startHom b)).app (op ⦋0⦌) ((Z.map (rowDeg 0 b)).app (op ⦋0⦌) y) = y :=
    fun b => by
    rw [happ, cellHom_comp, Category.id_comp, Subsingleton.elim
      (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0 ≫ SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), cellHom_id,
      Z.map_id]
    rfl
  have hdeg : ∀ j, (Z.map (triangleHom 0 j)).app (op ⦋0⦌) e₂ = e₁ := fun j => by
    rw [happ, cellHom_comp, Category.id_comp, Subsingleton.elim
      (SimplexCategory.δ j ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  have hstart : triangleHom 0 2 ≫ startHom 1 = startHom 2 := by
    rw [cellHom_comp, Category.id_comp]
    exact congrArg (cellHom _) (by decide)
  have hcy : (Z.map (startHom 2)).app (op ⦋0⦌) c = y := by
    rw [← hstart, ← happ, hc 2 (.inl rfl), hid]
  -- some path over the vertex
  obtain ⟨R, hR, hRs⟩ := SSet.exists_lift_of_family (rlp_startHom hF hZ 2)
    (fun i : Fin 2 => intervalVertex i) (fun i => (SSet.const (![c, e₂] i) : Δ[0] ⟶ _))
    (SSet.const y) (fun i => by
      rw [SSet.const_comp, SSet.comp_const]
      refine congrArg SSet.const ?_
      fin_cases i
      exacts [hcy, hid 2]) fun i j m z z' h => by
      obtain rfl : i = j := congrArg (fun r : (Δ[1] : SSet.{0}).obj m =>
        SSet.stdSimplex.asOrderHom r 0) h
      obtain rfl : z = z' := SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      rfl
  -- the contractible space of edges out of the point
  let s := Z.map (startHom 1)
  let C : SSet.{0} := pullback s (SSet.const y : Δ[0] ⟶ _)
  have := fibration_startHom hF 1
  have hpb := IsPullback.of_hasPullback s (SSet.const y : Δ[0] ⟶ _)
  have : Fibration (pullback.snd s (SSet.const y : Δ[0] ⟶ _)) := fibration_of_isPullback hpb
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex C := isFibrant_of_fibration (pullback.snd s (SSet.const y : Δ[0] ⟶ _))
  have hC : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from C) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from C)
      (pullback.snd s (SSet.const y : Δ[0] ⟶ _))]
    exact isWeakEquivalence_of_rlp_monomorphisms
      (MorphismProperty.of_isPullback hpb (rlp_startHom hF hZ 1))
  have hins : ∀ γ : Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 1)), γ ≫ s = SSet.const y →
      intervalVertex 0 ≫ γ = SSet.const e₁ → intervalVertex 1 ≫ γ = SSet.const e₁ →
      ∃ (S : Δ[1] ⟶ C) (τ : C _⦋0⦌), LoopsConnected C τ ∧ S ≫ pullback.fst _ _ = γ ∧
        intervalVertex 0 ≫ S = SSet.const τ ∧ intervalVertex 1 ≫ S = SSet.const τ := by
    intro γ hγ h₀ h₁
    let S : Δ[1] ⟶ C := pullback.lift γ (SSet.stdSimplex.isTerminalObj₀.from _)
      (hγ.trans (SSet.comp_const _ _).symm)
    obtain ⟨τ, hτ⟩ : ∃ τ, intervalVertex 0 ≫ S = SSet.const τ := ⟨_, eq_const_yonedaEquiv _⟩
    refine ⟨S, τ, loopsConnected_of_isWeakEquivalence_from τ hC, pullback.lift_fst _ _ _, hτ, ?_⟩
    rw [← hτ]
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [S, Category.assoc, pullback.lift_fst, h₀, h₁]
  have hRe : ∀ j i, j = 2 ∨ j = 0 →
      (intervalVertex i ≫ R) ≫ Z.map (triangleHom 0 j) = SSet.const e₁ := fun j i hj => by
    rw [hR i, SSet.const_comp]
    refine congrArg SSet.const ?_
    fin_cases i
    exacts [hc j hj, hdeg j]
  -- the first edge is fixed
  obtain ⟨S, τ, hτ, hS, hS₀, hS₁⟩ := hins (R ≫ Z.map (triangleHom 0 2))
    (by rw [Category.assoc, ← Z.map_comp, hstart, hRs])
    (by rw [← Category.assoc, hRe 2 0 (.inl rfl)]) (by rw [← Category.assoc, hRe 2 1 (.inl rfl)])
  obtain ⟨R₁, hR₁c, hR₁e, hR₁⟩ := exists_path_fixing_faces hF (ι := Unit)
    (fun _ => triangleHom 0 2) (fun _ => triangleDeg 0 2) (fun _ => triangleDeg_triangleHom 0 2)
    (fun _ => pullback.fst s (SSet.const y : Δ[0] ⟶ _)) (fun _ _ _ _ _ => rfl) hτ R S
    (fun _ => hS.symm) (hR 0) (hR 1) hS₀ hS₁
  have hR₁' : R₁ ≫ Z.map (triangleHom 0 2) = SSet.const e₁ :=
    (hR₁ ()).trans (congrArg SSet.const (hc 2 (.inl rfl)))
  -- and then the second
  have hR₁ends : ∀ i, (intervalVertex i ≫ R₁) ≫ Z.map (triangleHom 0 0) = SSet.const e₁ :=
    fun i => by
    refine Eq.trans ?_ (hRe 0 i (.inr rfl))
    fin_cases i
    · exact congrArg (· ≫ _) (hR₁c.trans (hR 0).symm)
    · exact congrArg (· ≫ _) (hR₁e.trans (hR 1).symm)
  have hmid : triangleHom 0 0 ≫ startHom 1 = triangleHom 0 2 ≫ rowHom 0 1 := by
    rw [cellHom_comp, cellHom_comp, Category.id_comp]
    exact congrArg (cellHom _) (by decide)
  have hend₁ : (Z.map (rowHom 0 1)).app (op ⦋0⦌) e₁ = y := by
    rw [happ, cellHom_comp, Category.id_comp, Subsingleton.elim
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), cellHom_id,
      Z.map_id]
    rfl
  obtain ⟨S', τ', hτ', hS', hS'₀, hS'₁⟩ := hins (R₁ ≫ Z.map (triangleHom 0 0))
    (by rw [Category.assoc, ← Z.map_comp, hmid, Z.map_comp, ← Category.assoc, hR₁',
      SSet.const_comp, hend₁])
    (by rw [← Category.assoc, hR₁ends 0]) (by rw [← Category.assoc, hR₁ends 1])
  let fam : Fin 2 → (C ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 1))) :=
    ![SSet.const e₁, pullback.fst s (SSet.const y : Δ[0] ⟶ _)]
  obtain ⟨δ, hδc, hδe, hδ⟩ := exists_path_fixing_faces hF (ι := Fin 2)
    (fun i => triangleHom 0 (![2, 0] i)) (fun i => triangleDeg 0 (![2, 0] i))
    (fun i => triangleDeg_triangleHom 0 _) fam (fun {e} g i j hi hj => by
      have hrow : ∀ i u, (SimplexCategory.δ (![2, 0] i : Fin 3)).toOrderHom u = 1 →
          fam i ≫ Z.map (rowHom 0 u) = SSet.const y := by
        intro i u hu
        fin_cases i
        · obtain rfl : u = 1 := by revert u; decide
          exact (SSet.const_comp _ _).trans (congrArg SSet.const hend₁)
        · obtain rfl : u = 0 := by revert u; decide
          exact pullback.condition.trans (SSet.comp_const _ _)
      rcases eq_or_ne i j with rfl | hne
      · rfl
      have hne' : ∀ a b : Fin 2, a ≠ b → (![2, 0] a : Fin 3) ≠ ![2, 0] b := by decide
      have hu' : ∀ a b u w : Fin 2, a ≠ b → (SimplexCategory.δ (![2, 0] a : Fin 3)).toOrderHom u =
          (SimplexCategory.δ (![2, 0] b : Fin 3)).toOrderHom w →
          (SimplexCategory.δ (![2, 0] a : Fin 3)).toOrderHom u = 1 := by decide
      refine comp_triangleDeg_eq (hne' i j hne) _ _ (fun u w he => ?_) hi hj
      have hu := hu' i j u w hne he
      rw [hrow i u hu, hrow j w (he.symm.trans hu)])
    hτ' R₁ S' (fun i => by
      fin_cases i
      · exact hR₁'.trans (SSet.comp_const _ _).symm
      · exact hS'.symm) hR₁c hR₁e hS'₀ hS'₁
  refine ⟨δ, hδc, hδe, fun j hj => ?_⟩
  rcases hj with rfl | rfl
  exacts [(hδ 0).trans (congrArg SSet.const (hc 2 (.inl rfl))),
    (hδ 1).trans (congrArg SSet.const (hc 0 (.inr rfl)))]

end Columns

section Pins

/-- The pinned edges of a column whose ends stand still at a pin. -/
abbrev columnLoops (x : levelPoint (pinned (diagramCells Z)) 0) : SSet.{0} :=
  pullback (arrowEndsMap (pinned (diagramCells Z) _⦋0⦌))
    (lift (SSet.const x) (SSet.const x) : Δ[0] ⟶ _)

/-- The ends of pinned columns form a fibration. -/
theorem fibration_arrowEndsMap_pinned_zero (hF : Canon.IsInjectivelyFibrant Z) :
    Fibration (arrowEndsMap (pinned (diagramCells Z) _⦋0⦌)) := by
  have := fibration_arrowEndsMap_cells hF 0
  have : Fibration (arrowEndsMap ((vertexRows (diagramCells Z _⦋0⦌)) _⦋0⦌)) :=
    CobordismGeneral.Values.fibration_lift_vertexPower_map (op ⦋0⦌)
      ((diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op)
      ((diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op)
  have : Fibration (lift (𝟙 ((Bridge.discreteSpace (levelPoint (diagramCells Z) 0)) _⦋1⦌))
      (𝟙 ((Bridge.discreteSpace (levelPoint (diagramCells Z) 0)) _⦋1⦌))) :=
    fibration_lift_id_id_discrete _
  have : Fibration (arrowEndsMap
      ((vertexRows (Bridge.discreteSpace (levelPoint (diagramCells Z) 0))) _⦋0⦌)) :=
    CobordismGeneral.Values.fibration_lift_vertexPower_map (op ⦋0⦌) (𝟙 _) (𝟙 _)
  exact fibration_arrowEndsMap_hoPullbackFunctor _ _

variable (hF : Canon.IsInjectivelyFibrant Z) (hrows : ∀ a, IsSegalSpace ((diagramCells Z).obj a))

include hF in
/-- The pinned edges of a column with fixed ends are a Kan complex. -/
theorem kanComplex_columnLoops (x : levelPoint (pinned (diagramCells Z)) 0) :
    SSet.KanComplex (columnLoops x) :=
  have := fibration_arrowEndsMap_pinned_zero hF
  have := kanComplex_stdSimplex_zero.{0}
  have := fibration_of_isPullback (IsPullback.of_hasPullback
    (arrowEndsMap (pinned (diagramCells Z) _⦋0⦌)) (lift (SSet.const x) (SSet.const x) : Δ[0] ⟶ _))
  isFibrant_of_fibration (pullback.snd (arrowEndsMap (pinned (diagramCells Z) _⦋0⦌))
    (lift (SSet.const x) (SSet.const x) : Δ[0] ⟶ _))

include hF hrows in
/-- The pinned edges of a column with fixed ends are contractible: their marks are discrete. -/
theorem isWeakEquivalence_columnLoops (x : levelPoint (pinned (diagramCells Z)) 0) :
    HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (columnLoops x)) := by
  let P := pinned (diagramCells Z) _⦋0⦌
  let σ := pinnedMark (diagramCells Z)
  let S := levelPoint (diagramCells Z) 0
  let D : SSet.{0} := discrete.obj S
  let q := arrowEndsMap P
  let c : Δ[0] ⟶ P _⦋0⦌ ⊗ P _⦋0⦌ := lift (SSet.const x) (SSet.const x)
  let d : D ⟶ D ⊗ D := lift (𝟙 D) (𝟙 D)
  let c' : Δ[0] ⟶ D ⊗ D := lift (SSet.const (markOf σ x)) (SSet.const (markOf σ x))
  have := fibration_arrowEndsMap_pinned_zero hF
  have := fibration_lift_id_id_discrete S
  have := kanComplex_columnLoops hF x
  have : ∀ b, SSet.KanComplex (P.obj b) := fun b =>
    (isSegalSpace_pinned_row hrows (op ⦋0⦌)).kanComplex_obj b
  have : SSet.KanComplex D := discrete_kanComplex _
  have : ∀ b, SSet.KanComplex ((Bridge.discreteSpace S).obj b) := fun _ => discrete_kanComplex _
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_tensor (P _⦋0⦌) (P _⦋0⦌)
  have := kanComplex_tensor D D
  have := kanComplex_tensor ((Bridge.discreteSpace S) _⦋0⦌) ((Bridge.discreteSpace S) _⦋0⦌)
  have := kanComplex_hoPullback q c
  have := kanComplex_hoPullback d c'
  let σ₀ : P _⦋0⦌ ⟶ D := σ.app (op ⦋0⦌)
  let σ₁ : P _⦋1⦌ ⟶ D := σ.app (op ⦋1⦌)
  have hσ : ∀ u : Fin 2, P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ u).op ≫ σ₀ = σ₁ :=
    fun u => (σ.naturality _).trans (Category.comp_id _)
  have hd : q ≫ (σ₀ ⊗ₘ σ₀) = σ₁ ≫ d := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [q, d, hσ]
  have hc' : c ≫ (σ₀ ⊗ₘ σ₀) = 𝟙 _ ≫ c' := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [c, c', σ₀, SSet.const_comp]
  let φ : hoPullback q c ⟶ hoPullback d c' := hoPullback.map σ₁ (𝟙 _) (σ₀ ⊗ₘ σ₀) hd hc'
  have hφ : HigherCat.IsWeakEquivalence φ :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_pinnedMark hrows _) (isWeakEquivalence_id _)
      (isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_pinnedMark hrows _)
        (isWeakEquivalence_pinnedMark hrows _)) hd hc'
  -- one point over a mark of the diagonal
  have hpb := IsPullback.of_hasPullback d c'
  have : Mono d := ⟨fun g h e => by simpa [d] using congrArg (· ≫ fst D D) e⟩
  have : IsSplitEpi (pullback.snd d c') := ⟨⟨⟨pullback.lift (SSet.const (markOf σ x)) (𝟙 _) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [d, c']), pullback.lift_snd _ _ _⟩⟩⟩
  have : IsIso (pullback.snd d c') := isIso_of_mono_of_isSplitEpi _
  have hpt : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (hoPullback d c')) :=
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst hpb).of_comp_left (by
      rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (pullback.snd d c')]
      exact isWeakEquivalence_of_isIso _)
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from (columnLoops x))
    (hoPullback.lift (IsPullback.of_hasPullback q c).w ≫ φ ≫
      SSet.stdSimplex.isTerminalObj₀.from _)]
  exact (isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback q c)).comp (hφ.comp hpt)

include hF hrows in
/-- **Loops of pinned columns.** Two columns with the same pins at the ends are joined in one
way: their marks are discrete. -/
theorem loopsConnected_columnLoops (x : levelPoint (pinned (diagramCells Z)) 0)
    (τ : (columnLoops x) _⦋0⦌) : LoopsConnected (columnLoops x) τ :=
  have := kanComplex_columnLoops hF x
  loopsConnected_of_isWeakEquivalence_from τ (isWeakEquivalence_columnLoops hF hrows x)

include hF hrows in
/-- Pinned squares with columns standing still and the same cell are joined by a path which fixes
the rim. -/
theorem exists_squarePath_of_edge (x : Fin 2 → levelPoint (pinned (diagramCells Z)) 0)
    {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : ∀ i, columnAt i k = degenerateColumn 1 (x i))
    (hk' : ∀ i, columnAt i k' = degenerateColumn 1 (x i))
    (γ : SSet.Edge k k') (hγ : FixesEnds (pinned (diagramCells Z) _⦋1⦌) γ) :
    ∃ w : Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 1 1)),
      intervalVertex 0 ≫ w = SSet.const (imageAt (pinnedι (diagramCells Z)) k) ∧
      intervalVertex 1 ≫ w = SSet.const (imageAt (pinnedι (diagramCells Z)) k') ∧
      ∀ i, w ≫ Z.map (rimFace i) = SSet.const
        ((Z.map (rimFace i)).app (op ⦋0⦌) (imageAt (pinnedι (diagramCells Z)) k)) := by
  let P := pinned (diagramCells Z)
  let ι := pinnedι (diagramCells Z)
  let G : Δ[1] ⟶ (P _⦋1⦌) _⦋1⦌ := SSet.yonedaEquiv.symm γ.edge
  have hG₀ : intervalVertex 0 ≫ G = SSet.const k := intervalVertex_zero_comp_edge γ
  have hG₁ : intervalVertex 1 ≫ G = SSet.const k' := intervalVertex_one_comp_edge γ
  have hGr : ∀ l : Fin 2, G ≫ (P _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op =
      SSet.const (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) k) := fun l => by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [show SSet.yonedaEquiv G = γ.edge from Equiv.apply_symm_apply _ _]
    fin_cases l
    exacts [hγ.1, hγ.2]
  let col : Fin 2 → ((P _⦋1⦌) _⦋1⦌ ⟶ (P _⦋0⦌) _⦋1⦌) := fun i =>
    (P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋1⦌)
  have hcv : ∀ i, G ≫ col i ≫ arrowEndsMap (P _⦋0⦌) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ lift (SSet.const (x i)) (SSet.const (x i)) := by
    intro i
    have h : ∀ l : Fin 2, G ≫ col i ≫ (P _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op =
        SSet.const (x i) := fun l => by
      rw [← (P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).naturality, reassoc_of% hGr l,
        SSet.const_comp]
      exact congrArg SSet.const ((columnAt_rowAt _ i k).trans ((congrArg (rowAt _) (hk i)).trans
        ((rowAt_degenerateColumn _ _).trans (degenerateColumn_zero _))))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [h]
    exacts [(lift_fst _ _).symm, (lift_snd _ _).symm]
  let S : ∀ i, Δ[1] ⟶ columnLoops (x i) := fun i =>
    pullback.lift (G ≫ col i) (SSet.stdSimplex.isTerminalObj₀.from _)
      ((Category.assoc _ _ _).trans (hcv i))
  have hS : ∀ i, ∃ τ, intervalVertex 0 ≫ S i = SSet.const τ ∧
      intervalVertex 1 ≫ S i = SSet.const τ := fun i => by
    obtain ⟨τ, hτ⟩ : ∃ τ, intervalVertex 0 ≫ S i = SSet.const τ := ⟨_, eq_const_yonedaEquiv _⟩
    refine ⟨τ, hτ, ?_⟩
    rw [← hτ]
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [S, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, ← Category.assoc, hG₀, hG₁, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const ((hk' i).trans (hk i).symm)
  choose τ hτ₀ hτ₁ using hS
  have := fun i => kanComplex_columnLoops hF (x i)
  let T : SSet.{0} := columnLoops (x 0) ⊗ columnLoops (x 1)
  have : SSet.KanComplex T := kanComplex_tensor _ _
  let pr : ∀ i, T ⟶ columnLoops (x i) := fun i ↦
    match i with
    | 0 => fst _ _
    | 1 => snd _ _
  let S₂ : Δ[1] ⟶ T := lift (S 0) (S 1)
  have hpr : ∀ i, S₂ ≫ pr i = S i := fun i => by
    fin_cases i
    exacts [lift_fst _ _, lift_snd _ _]
  let ι₀₁ := (ι.app (op ⦋0⦌)).app (op ⦋1⦌)
  let yy : ∀ i, T ⟶ Z.obj (rimPiece i) := fun i ↦
    match i with
    | .inl l => SSet.const (imageAt ι (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) k))
    | .inr i => pr i ≫ pullback.fst _ _ ≫ ι₀₁
  have hends : ∀ j : Fin 2, intervalVertex j ≫ S₂ =
      SSet.const ((τ 0, τ 1) : T _⦋0⦌) := fun j => by
    have hj : ∀ i, intervalVertex j ≫ S i = SSet.const (τ i) := fun i => by
      fin_cases j
      exacts [hτ₀ i, hτ₁ i]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).trans
        ((hj 0).trans (SSet.const_comp ((τ 0, τ 1) : T _⦋0⦌) (fst _ _)).symm)
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).trans
        ((hj 1).trans (SSet.const_comp ((τ 0, τ 1) : T _⦋0⦌) (snd _ _)).symm)
  obtain ⟨w, hw₀, hw₁, hw⟩ := exists_path_fixing_faces hF rimFace rimDeg rimDeg_rimFace yy
    (fun g i j hi hj => comp_rimDeg_eq yy (fun l i => by
      change SSet.const _ ≫ Z.map (columnHom 0 i) =
        (pr i ≫ pullback.fst _ _ ≫ ι₀₁) ≫ Z.map (rowHom 0 l)
      have hp : pullback.fst _ _ ≫ (P _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op =
          (SSet.const (x i) : columnLoops (x i) ⟶ _) := by
        have h := pullback.condition (f := arrowEndsMap (P _⦋0⦌))
          (g := (lift (SSet.const (x i)) (SSet.const (x i)) : Δ[0] ⟶ _))
        fin_cases l
        · exact (congrArg (pullback.fst _ _ ≫ ·) (lift_fst _ _)).symm.trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) h).trans
              ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
                (SSet.comp_const _ _)))))
        · exact (congrArg (pullback.fst _ _ ≫ ·) (lift_snd _ _)).symm.trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) h).trans
              ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
                (SSet.comp_const _ _)))))
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (((Category.assoc _ _ _).trans
        (congrArg (pr i ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((ι.app (op ⦋0⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op).symm).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans
              (SSet.const_comp _ _))))))).trans (SSet.comp_const _ _)).symm)
      refine congrArg SSet.const ((columnAt_imageAt ι i _).trans (congrArg (imageAt ι) ?_))
      exact (columnAt_rowAt _ i k).trans ((congrArg (rowAt _) (hk i)).trans
        ((rowAt_degenerateColumn _ _).trans (degenerateColumn_zero _)))) g i j hi hj)
    ((loopsConnected_columnLoops hF hrows (x 0) (τ 0)).prod
      (loopsConnected_columnLoops hF hrows (x 1) (τ 1)))
    (G ≫ (ι.app (op ⦋1⦌)).app (op ⦋1⦌)) S₂ (by
      rintro (l | i)
      · change (G ≫ _) ≫ Z.map (rowHom 1 l) = S₂ ≫ SSet.const _
        exact ((Category.assoc _ _ _).trans ((congrArg (G ≫ ·)
          ((ι.app (op ⦋1⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op).symm).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hGr l)).trans
              (SSet.const_comp _ _))))).trans (SSet.comp_const _ _).symm
      · change (G ≫ _) ≫ Z.map (columnHom 1 i) = S₂ ≫ pr i ≫ pullback.fst _ _ ≫ ι₀₁
        refine Eq.trans ?_ ((congrArg (· ≫ ι₀₁) (pullback.lift_fst (G ≫ col i)
          (SSet.stdSimplex.isTerminalObj₀.from _)
          ((Category.assoc _ _ _).trans (hcv i))).symm).trans
            ((Category.assoc _ _ _).trans ((congrArg (· ≫ pullback.fst _ _ ≫ ι₀₁)
              (hpr i).symm).trans (Category.assoc _ _ _))))
        exact (Category.assoc _ _ _).trans ((congrArg (G ≫ ·) (congrArg (fun t => t.app (op ⦋1⦌))
          (ι.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).symm).trans
            (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hG₀).trans (SSet.const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hG₁).trans (SSet.const_comp _ _)))
    (hends 0) (hends 1)
  exact ⟨w, hw₀, hw₁, hw⟩

include hF hrows in
/-- **Exact columns.** A triangle of squares over three pinned squares with columns standing
still, the last the composite of the others, can be chosen with columns standing still. -/
theorem exists_exactColumns (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (x : Fin 2 → levelPoint (pinned (diagramCells Z)) 0)
    (K : Fin 3 → ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hK : ∀ j i, columnAt i (K j) = degenerateColumn 1 (x i))
    (hc : HoArrow.IsComposite (HoArrow.ofEdge (X := pinned (diagramCells Z) _⦋1⦌) (K 2))
      (HoArrow.ofEdge (K 0)) (HoArrow.ofEdge (K 1)))
    (τ : ((diagramCells Z _⦋1⦌) _⦋2⦌) _⦋0⦌)
    (hτ : ∀ j, rowAt (SimplexCategory.δ j) τ = imageAt (pinnedι (diagramCells Z)) (K j)) :
    ∃ τ' : ((diagramCells Z _⦋1⦌) _⦋2⦌) _⦋0⦌,
      (∀ j, rowAt (SimplexCategory.δ j) τ' = imageAt (pinnedι (diagramCells Z)) (K j)) ∧
      ∀ i : Fin 2, columnAt i τ' =
        degenerateColumn 2 (imageAt (pinnedι (diagramCells Z)) (x i)) := by
  let P := pinned (diagramCells Z)
  let ι := pinnedι (diagramCells Z)
  have hKi : ∀ j i, columnAt i (imageAt ι (K j)) = degenerateColumn 1 (imageAt ι (x i)) :=
    fun j i => (columnAt_imageAt ι i _).trans
      ((congrArg (imageAt ι) (hK j i)).trans (rowAt_imageAt ι _ _).symm)
  have hτc : ∀ j i, rowAt (SimplexCategory.δ j) (columnAt i τ) =
      degenerateColumn 1 (imageAt ι (x i)) := fun j i =>
    (columnAt_rowAt _ i τ).symm.trans ((congrArg (columnAt i) (hτ j)).trans (hKi j i))
  -- the columns are moved first
  choose δ hδ₀ hδ₁ hδ using fun i : Fin 2 =>
    exists_columnPath hF hZ (columnAt i τ) (imageAt ι (x i)) fun j _ => hτc j i
  -- and the long side with them
  let rim : ∀ i, Δ[1] ⟶ Z.obj (rimPiece i) := fun i ↦
    match i with
    | .inl l => SSet.const ((Z.map (rowHom 1 l)).app (op ⦋0⦌) (imageAt ι (K 1)))
    | .inr i => δ i ≫ Z.map (triangleHom 0 1)
  obtain ⟨π, hπ₀, hπ⟩ := exists_path_of_faces hF rimFace rimDeg rimDeg_rimFace rim
    (fun g i j hi hj => comp_rimDeg_eq rim (fun l i => by
      change SSet.const _ ≫ Z.map (columnHom 0 i) =
        (δ i ≫ Z.map (triangleHom 0 1)) ≫ Z.map (rowHom 0 l)
      have hu : triangleHom 0 1 ≫ rowHom 0 l =
          triangleHom 0 (![2, 0] l) ≫ rowHom 0 l := by
        rw [cellHom_comp, cellHom_comp]
        refine congrArg (cellHom _) ?_
        fin_cases l <;> decide
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (δ i ≫ ·) (((Z.map_comp _ _).symm.trans (congrArg Z.map hu)).trans
          (Z.map_comp _ _))).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (hδ i _ (by fin_cases l <;> simp))).trans (SSet.const_comp _ _))))).symm)
      exact congrArg SSet.const ((columnAt_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) i
        (imageAt ι (K 1))).trans
          (congrArg (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l)) (hKi 1 i)))) g i j hi hj)
    (imageAt ι (K 1)) (by
      rintro (l | i)
      · exact (SSet.comp_const _ _).trans (SSet.const_comp _ _).symm
      · change intervalVertex 0 ≫ δ i ≫ Z.map (triangleHom 0 1) = _
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hδ₀ i)).trans
          ((SSet.const_comp _ _).trans ((congrArg SSet.const
            ((hτc 1 i).trans (hKi 1 i).symm)).trans (SSet.const_comp _ _).symm))))
  let side : Fin 3 → (Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 1 1))) :=
    ![SSet.const (imageAt ι (K 0)), π, SSet.const (imageAt ι (K 2))]
  have hrr : ∀ (t : (Z.obj (Local.Index.mk 1 (cellIndex 1 2))) _⦋0⦌) (j : Fin 3) (u : Fin 2),
      (Z.map (rowHom 1 u)).app (op ⦋0⦌) ((Z.map (triangleHom 1 j)).app (op ⦋0⦌) t) =
        (Z.map (cellHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌
          ((SimplexCategory.δ j).toOrderHom u)))).app (op ⦋0⦌) t := fun t j u => by
    refine (congrArg (fun q : Z.obj _ ⟶ Z.obj _ => q.app (op ⦋0⦌) t)
      (Z.map_comp (triangleHom 1 j) (rowHom 1 u))).symm.trans ?_
    refine congrArg (fun g => (Z.map g).app (op ⦋0⦌) t) ?_
    rw [cellHom_comp, Category.id_comp]
    exact congrArg (cellHom _) (SimplexCategory.const_comp _ _ _)
  have hrow : ∀ j u, (Z.map (rowHom 1 u)).app (op ⦋0⦌) (imageAt ι (K j)) =
      (Z.map (cellHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌
        ((SimplexCategory.δ j).toOrderHom u)))).app (op ⦋0⦌) τ := fun j u =>
    (congrArg ((Z.map (rowHom 1 u)).app (op ⦋0⦌)) (hτ j).symm).trans (hrr τ j u)
  obtain ⟨τ₀, hτ₀, hτ₀c⟩ := exists_triangle_of_paths hF τ side δ
    (fun j => by
      refine Eq.trans ?_ ((SSet.const_comp _ _).trans (congrArg SSet.const (hτ j))).symm
      fin_cases j
      exacts [SSet.comp_const _ _, hπ₀, SSet.comp_const _ _])
    (fun i => (hδ₀ i).trans (SSet.const_comp _ _).symm)
    (fun j u => by
      refine Eq.trans ?_ (congrArg SSet.const (hrow j u))
      fin_cases j
      exacts [SSet.const_comp _ _, hπ (.inl u), SSet.const_comp _ _])
    (fun j i => by
      fin_cases j
      · exact (SSet.const_comp _ _).trans ((congrArg SSet.const (hKi 0 i)).trans
          (hδ i 0 (.inr rfl)).symm)
      · exact hπ (.inr i)
      · exact (SSet.const_comp _ _).trans ((congrArg SSet.const (hKi 2 i)).trans
          (hδ i 2 (.inl rfl)).symm))
  have hside : ∀ j : Fin 3, j = 2 ∨ j = 0 → rowAt (SimplexCategory.δ j) τ₀ = imageAt ι (K j) :=
    fun j hj => eq_of_const_eq ((hτ₀ j).trans (by
      rcases hj with rfl | rfl <;> exact SSet.comp_const _ _))
  have hcol : ∀ i, columnAt i τ₀ = degenerateColumn 2 (imageAt ι (x i)) := fun i =>
    eq_of_const_eq ((hτ₀c i).trans (hδ₁ i))
  -- with pins its long side has the cell of the composite
  obtain ⟨T, hT, hTc⟩ := exists_pinned_gridFamily τ₀ (fun i => degenerateColumn 2 (x i))
    fun i => (rowAt_imageAt ι _ (x i)).symm.trans (hcol i).symm
  have hTi : ∀ j i, columnAt i (rowAt (SimplexCategory.δ j) T) = degenerateColumn 1 (x i) :=
    fun j i => (columnAt_rowAt _ i T).trans
      ((congrArg (rowAt _) (hTc i)).trans (rowAt_degenerateColumn _ _))
  have hTimage : ∀ j, imageAt ι (rowAt (SimplexCategory.δ j) T) = rowAt (SimplexCategory.δ j) τ₀ :=
    fun j => (rowAt_imageAt ι _ T).symm.trans (congrArg (rowAt _) hT)
  have hTj : ∀ j : Fin 3, j = 2 ∨ j = 0 → rowAt (SimplexCategory.δ j) T = K j := fun j hj =>
    pinned_gridFamily_ext ((hTimage j).trans (hside j hj)) fun i =>
      (hTi j i).trans (hK j i).symm
  have hcT := HoArrow.isComposite_of_triangle (X := P _⦋1⦌) T
  have hPs : IsSegalSpace (P _⦋1⦌) := isSegalSpace_pinned_row hrows _
  have he : HoArrow.ofEdge (X := P _⦋1⦌) (rowAt (SimplexCategory.δ (1 : Fin 3)) T) =
      HoArrow.ofEdge (K 1) := by
    refine HoArrow.IsComposite.unique hPs hcT ?_
    have e₂ := congrArg (HoArrow.ofEdge (X := P _⦋1⦌)) (hTj 2 (.inl rfl))
    have e₀ := congrArg (HoArrow.ofEdge (X := P _⦋1⦌)) (hTj 0 (.inr rfl))
    exact e₂ ▸ e₀ ▸ hc
  have := fibration_arrowEndsMap_pinned hF
  obtain ⟨γ, hγ⟩ := ofEdge_eq_ofEdge_iff.1 he
  obtain ⟨w, hw₀, hw₁, hw⟩ := exists_squarePath_of_edge hF hrows x (hTi 1) (hK 1) γ hγ
  -- and is moved along it to the given one
  let side' : Fin 3 → (Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 1 1))) :=
    ![SSet.const (imageAt ι (K 0)), w, SSet.const (imageAt ι (K 2))]
  let δ' : Fin 2 → (Δ[1] ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 2))) :=
    fun i => SSet.const ((Z.map (columnHom 2 i)).app (op ⦋0⦌) τ₀)
  have hpath : ∀ j i, (intervalVertex 0 ≫ side' j =
      SSet.const (imageAt ι (rowAt (SimplexCategory.δ j) T))) ∧
      side' j ≫ Z.map (rimFace i) = SSet.const
        ((Z.map (rimFace i)).app (op ⦋0⦌) (imageAt ι (rowAt (SimplexCategory.δ j) T))) := by
    intro j i
    obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
    · rw [hTj _ (.inr rfl)]
      exact ⟨SSet.comp_const _ _, SSet.const_comp _ _⟩
    · exact ⟨hw₀, hw i⟩
    · rw [hTj _ (.inl rfl)]
      exact ⟨SSet.comp_const _ _, SSet.const_comp _ _⟩
  obtain ⟨τ', hτ', hτ'c⟩ := exists_triangle_of_paths hF τ₀ side' δ'
    (fun j => (hpath j (.inl 0)).1.trans ((congrArg SSet.const (hTimage j)).trans
      (SSet.const_comp τ₀ (Z.map (triangleHom 1 j))).symm))
    (fun i => (SSet.comp_const _ _).trans (SSet.const_comp τ₀ (Z.map (columnHom 2 i))).symm)
    (fun j u => (hpath j (.inl u)).2.trans (congrArg SSet.const
      ((congrArg ((Z.map (rowHom 1 u)).app (op ⦋0⦌)) (hTimage j)).trans (hrr τ₀ j u))))
    (fun j i => (hpath j (.inr i)).2.trans (Eq.trans (congrArg SSet.const
      ((congrArg ((Z.map (columnHom 1 i)).app (op ⦋0⦌)) (hTimage j)).trans
        (columnAt_rowAt (SimplexCategory.δ j) i
          (show ((diagramCells Z _⦋1⦌) _⦋2⦌) _⦋0⦌ from τ₀))))
      (SSet.const_comp ((Z.map (columnHom 2 i)).app (op ⦋0⦌) τ₀) (Z.map (triangleHom 0 j))).symm))
  refine ⟨τ', fun j => eq_of_const_eq ((hτ' j).trans ?_),
    fun i => (eq_of_const_eq ((hτ'c i).trans (SSet.comp_const _ _))).trans (hcol i)⟩
  fin_cases j
  exacts [SSet.comp_const _ _, hw₁, SSet.comp_const _ _]

end Pins

end FusionFieldTheory.BicatCoslice

end
