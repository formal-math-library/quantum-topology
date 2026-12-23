/-
States as things put into a cell.
-/
import Canon.Lemmas.CircleCore.Insertion.Placed

/-!
# States as things put into a cell

A cell with one column looks like another one off a place if it does so on a few faces. So the
states on a closed chain of surfaces are the things that can be put into the first row of a cell
with these surfaces in its other rows.

## Main definitions and results

* `AdditionalLemmas.CircleCore.LooksLike.of_column`, `AdditionalLemmas.CircleCore.AgreeOff.of_column`
* `AdditionalLemmas.CircleCore.HasPlaceBelow`, `AdditionalLemmas.CircleCore.HasPlaceBelow.toPlaced`: the
  states on a closed chain of surfaces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Faces

/-- Faces of faces of an object. -/
theorem objMap_map_eq {n : ℕ} {J : Type*} [Category* J] {Z : J ⥤ NUpleSimplicialSpace.{u} n}
    {c d d' e : J} (p : (Z.obj c).Obj) {s : c ⟶ d} {t : d ⟶ e} {s' : c ⟶ d'} {t' : d' ⟶ e}
    (h : s ≫ t = s' ≫ t') :
    objMap (Z.map t) (objMap (Z.map s) p) = objMap (Z.map t') (objMap (Z.map s') p) :=
  (congrArg (objMap · p) (Z.map_comp s t)).symm.trans
    ((congrArg (fun f => objMap (Z.map f) p) h).trans (congrArg (objMap · p) (Z.map_comp s' t')))

/-- The faces that do not cross the first step are faces of the first vertex or of the face opposite
to it. -/
theorem exists_of_not_crosses_zero {b : ℕ} {x : SimplexCategoryᵒᵖ} {β : op ⦋b + 1⦌ ⟶ x}
    (h : ¬ Crosses 0 β) : (∃ g, vertices (b + 1) 0 ≫ g = β) ∨
      ∃ g, (SimplexCategory.δ (0 : Fin (b + 2))).op ≫ g = β := by
  obtain h | h := not_crosses_iff.1 h
  · exact .inl ⟨(SimplexCategory.const x.unop ⦋0⦌ 0).op, Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j => Fin.ext (Nat.le_zero.1 (h j)).symm)))⟩
  · exact .inr ⟨_, Quiver.Hom.unop_inj (SimplexCategory.factor_δ_spec β.unop 0 fun j e =>
      absurd (e ▸ h j) (Nat.not_succ_le_zero _))⟩

/-- The faces that do not cross the last step are faces of the last vertex or of the face opposite
to it. -/
theorem exists_of_not_crosses_last {b : ℕ} {x : SimplexCategoryᵒᵖ} {β : op ⦋b + 1⦌ ⟶ x}
    (h : ¬ Crosses (Fin.last b) β) : (∃ g, (SimplexCategory.δ (Fin.last (b + 1))).op ≫ g = β) ∨
      ∃ g, vertices (b + 1) (Fin.last _) ≫ g = β := by
  obtain h | h := not_crosses_iff.1 h
  · exact .inl ⟨_, Quiver.Hom.unop_inj (SimplexCategory.factor_δ_spec β.unop _ fun j e =>
      absurd (e ▸ h j) (Nat.not_succ_le_self _))⟩
  · exact .inr ⟨(SimplexCategory.const x.unop ⦋0⦌ 0).op, Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j => Fin.ext (le_antisymm (h j) (Fin.is_le _)))))⟩

theorem not_crosses_vertices {a : ℕ} (j : Fin a) (i : Fin (a + 1)) : ¬ Crosses j (vertices a i) :=
  fun h => (h.2.trans h.1).not_gt Fin.castSucc_lt_succ

theorem not_crosses_zero {b : ℕ} : ¬ Crosses 0 (SimplexCategory.δ (0 : Fin (b + 2))).op :=
  fun h => Fin.succAbove_ne 0 0 (Fin.le_zero_iff.1 h.1)

/-- The face that changes the labels. -/
abbrev labelFace {m m' : ℕ} (γ : @Quiver.Hom SegalGamma _ m m') (a b : ℕ) :
    gridObj m a b ⟶ gridObj m' a b :=
  γ ×ₘ 𝟙 _ ×ₘ 𝟙 _

/-- The face with fewer rows. -/
abbrev rowFace (m a : ℕ) {b : ℕ} {e : SimplexCategoryᵒᵖ} (t : op ⦋b⦌ ⟶ e) :
    gridObj m a b ⟶ (m, op ⦋a⦌, e) :=
  𝟙 _ ×ₘ 𝟙 _ ×ₘ t

/-- The two sides of a cell with one column. -/
abbrev sideFace (m b : ℕ) (i : Fin 2) : gridObj m 1 b ⟶ gridObj m 0 b :=
  𝟙 _ ×ₘ vertices 1 i ×ₘ 𝟙 _

variable {m b : ℕ} {π : Fin (m + 1) × Fin 1 × Fin b} {e₁ e₂ : SimplexCategoryᵒᵖ} {t₁ : op ⦋b⦌ ⟶ e₁}
  {t₂ : op ⦋b⦌ ⟶ e₂}

/-- **The faces that do not see a place** of a cell with one column are faces of those that forget
the label, of the two sides, and of the rows below and above. -/
theorem forall_of_not_sees (P : ∀ {d}, (gridObj (m + 1) 1 b ⟶ d) → Prop)
    (hP : ∀ {d d'} {t : gridObj (m + 1) 1 b ⟶ d} (s : d ⟶ d'), P t → P (t ≫ s))
    (ht : ∀ {x} {β : op ⦋b⦌ ⟶ x}, ¬ Crosses π.2.2 β → (∃ g, t₁ ≫ g = β) ∨ ∃ g, t₂ ≫ g = β)
    (label : P (labelFace (others π.1) 1 b)) (side : ∀ i, P (sideFace (m + 1) b i))
    (row₁ : P (rowFace (m + 1) 1 t₁)) (row₂ : P (rowFace (m + 1) 1 t₂)) {d}
    (t : gridObj (m + 1) 1 b ⟶ d) (h : ¬ Sees π t) : P t := by
  obtain ⟨m', a', b'⟩ := d
  obtain ⟨γ, α, β⟩ := t
  rw [Sees, not_and_or, not_and_or, not_not] at h
  obtain h | h | h := h
  · obtain ⟨γ', rfl⟩ := exists_others_comp_iff.2 h
    have := hP (γ' ×ₘ α ×ₘ β) label
    rwa [show _ ≫ _ = others π.1 ≫ γ' ×ₘ α ×ₘ β from
      Prod.ext rfl (Prod.ext (Category.id_comp _) (Category.id_comp _))] at this
  · have key {i : Fin 2} (h : ∃ g, vertices 1 i ≫ g = α) : P (γ ×ₘ α ×ₘ β) := by
      obtain ⟨g, rfl⟩ := h
      have := hP (γ ×ₘ g ×ₘ β) (side i)
      rwa [show _ ≫ _ = γ ×ₘ vertices 1 i ≫ g ×ₘ β from
        Prod.ext (Category.id_comp _) (Prod.ext rfl (Category.id_comp _))] at this
    rw [Fin.fin_one_eq_zero π.2.1] at h
    exact (exists_of_not_crosses_zero h).elim key fun h => key (i := 1) (by
      rwa [SimplexCategory.δ_zero_eq_const] at h)
  · have key {e : SimplexCategoryᵒᵖ} {t : op ⦋b⦌ ⟶ e} (row : P (𝟙 _ ×ₘ 𝟙 _ ×ₘ t))
        (h : ∃ g, t ≫ g = β) : P (γ ×ₘ α ×ₘ β) := by
      obtain ⟨g, rfl⟩ := h
      have := hP (γ ×ₘ α ×ₘ g) row
      rwa [show _ ≫ _ = γ ×ₘ α ×ₘ t ≫ g from
        Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) rfl)] at this
    exact (ht h).elim (key row₁) (key row₂)

section Cells

variable {n : ℕ}
  {Z : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} n}
  {p q : (Z.obj (gridObj (m + 1) 1 b)).Obj} {W : NUpleSimplicialSpace.{u} n}

/-- Cells look like `p` off a place if they do so on these faces. -/
theorem LooksLike.of_column {y : W ⟶ Z.obj (gridObj (m + 1) 1 b)}
    (ht : ∀ {x} {β : op ⦋b⦌ ⟶ x}, ¬ Crosses π.2.2 β → (∃ g, t₁ ≫ g = β) ∨ ∃ g, t₂ ≫ g = β)
    (label : y ≫ Z.map (labelFace (others π.1) 1 b) =
      constHom (objMap (Z.map (labelFace (others π.1) 1 b)) p) W)
    (side : ∀ i, y ≫ Z.map (sideFace (m + 1) b i) =
      constHom (objMap (Z.map (sideFace (m + 1) b i)) p) W)
    (row₁ : y ≫ Z.map (rowFace (m + 1) 1 t₁) =
      constHom (objMap (Z.map (rowFace (m + 1) 1 t₁)) p) W)
    (row₂ : y ≫ Z.map (rowFace (m + 1) 1 t₂) =
      constHom (objMap (Z.map (rowFace (m + 1) 1 t₂)) p) W) :
    LooksLike π p y :=
  fun _ t h => forall_of_not_sees (fun t => y ≫ Z.map t = constHom (objMap (Z.map t) p) W)
    (fun {d d' t} s h => by
      rw [Functor.map_comp, reassoc_of% h, constHom_comp]
      rfl) ht label side row₁ row₂ t h

/-- Two cells agree off a place if they do so on these faces. -/
theorem AgreeOff.of_column
    (ht : ∀ {x} {β : op ⦋b⦌ ⟶ x}, ¬ Crosses π.2.2 β → (∃ g, t₁ ≫ g = β) ∨ ∃ g, t₂ ≫ g = β)
    (label : objMap (Z.map (labelFace (others π.1) 1 b)) p =
      objMap (Z.map (labelFace (others π.1) 1 b)) q)
    (side : ∀ i, objMap (Z.map (sideFace (m + 1) b i)) p = objMap (Z.map (sideFace (m + 1) b i)) q)
    (row₁ : objMap (Z.map (rowFace (m + 1) 1 t₁)) p = objMap (Z.map (rowFace (m + 1) 1 t₁)) q)
    (row₂ : objMap (Z.map (rowFace (m + 1) 1 t₂)) p = objMap (Z.map (rowFace (m + 1) 1 t₂)) q) :
    AgreeOff π p q :=
  fun _ t h => forall_of_not_sees (fun t => objMap (Z.map t) p = objMap (Z.map t) q)
    (fun {d d' t} s h => by
      rw [Functor.map_comp]
      exact congrArg (objMap (Z.map s)) h) ht label side row₁ row₂ t h

end Cells

end Faces

section Fillings

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {W : NUpleSimplicialSpace.{u} n}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

include h₀ in
/-- There is only one map to the cells over `⟨0⟩`. -/
theorem hom_grids_zero_ext {b : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (f g : W ⟶ (grids R).obj ((0 : ℕ), b)) : f = g := by
  ext k l w
  exact grids_zero_ext h₀ _ _

variable {a : ℕ} {p p' : ((grids R).obj (gridObj 1 1 (a + 1))).Obj}
  {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋a⦌)).Obj}

/-- **The cell `p` has a place below the surfaces `s`**: its upper rows are `s`, and it begins with
the unit and has the unit as its sides. -/
structure HasPlaceBelow (p : ((grids R).obj (gridObj 1 1 (a + 1))).Obj)
    (s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋a⦌)).Obj) : Prop where
  upper : objMap ((grids R).map (rowFace 1 1 (SimplexCategory.δ (0 : Fin (a + 2))).op)) p = s
  low : objMap ((grids R).map (rowFace 1 1 (vertices (a + 1) 0))) p = unitObj h₀ _
  side (i : Fin 2) : objMap ((grids R).map (sideFace 1 (a + 1) i)) p = unitObj h₀ _

namespace HasPlaceBelow

variable {h₀} (h : HasPlaceBelow h₀ p s)

include h in
/-- Cells with the same surfaces agree, except at the first row. -/
theorem agreeOff (h' : HasPlaceBelow h₀ p' s) : AgreeOff (0, 0, 0) p p' :=
  AgreeOff.of_column exists_of_not_crosses_zero (grids_zero_ext h₀ _ _)
    (fun i => (h.side i).trans (h'.side i).symm) (h.low.trans h'.low.symm)
    (h.upper.trans h'.upper.symm)

include h in
/-- States on `s` look like `p`, except at the first row. -/
theorem looksLike : LooksLike (0, 0, 0) p (fillingsι s) :=
  LooksLike.of_column exists_of_not_crosses_zero (hom_grids_zero_ext h₀ _ _)
    (fun i => (fillingsι_side h₀ s i).trans (congrArg (constHom · _) (h.side i).symm))
    ((fillingsι_row h₀ s).trans (congrArg (constHom · _) h.low.symm))
    ((fillingsι_face s).trans (congrArg (constHom · _) h.upper.symm))

/-- States on `s` as things put into `p`. -/
def toPlaced : Fillings s ⟶ placed (0, 0, 0) p :=
  placed.lift (fillingsι s) h.looksLike

theorem toPlaced_ι : h.toPlaced ≫ placed.ι _ _ = fillingsι s :=
  placed.lift_ι _ _

instance : IsIso h.toPlaced := by
  have key {d} {t : gridObj 1 1 (a + 1) ⟶ d} (ht : ¬ Sees (0, 0, 0) t) {x}
      (hx : objMap ((grids R).map t) p = x) :
      placed.ι (0, 0, 0) p ≫ (grids R).map t = constHom x _ :=
    (placed.looksLike_ι t ht).trans (congrArg (constHom · _) hx)
  let g : placed (0, 0, 0) p ⟶ Fillings s := fillingsLift h₀ (placed.ι _ _)
    (key (fun h => not_crosses_zero h.2.2) h.upper)
    (key (fun h => not_crosses_vertices _ _ h.2.2) h.low)
    fun i => key (fun h => not_crosses_vertices _ _ h.2.1) (h.side i)
  exact ⟨g, (cancel_mono (fillingsι s)).1 (by
    rw [Category.assoc, fillingsLift_ι, toPlaced_ι, Category.id_comp]),
    (cancel_mono (placed.ι _ _)).1 (by
      rw [Category.assoc, toPlaced_ι, fillingsLift_ι, Category.id_comp])⟩

/-- One of the ends of a surface may be forgotten. -/
theorem face {p : ((grids R).obj (gridObj 1 1 2)).Obj}
    {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋1⦌)).Obj} (h : HasPlaceBelow h₀ p s) (i : Fin 2)
    {c : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj}
    (hc : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s = c)
    {t : gridObj 1 1 2 ⟶ gridObj 1 1 1}
    (e : t = rowFace 1 1 (SimplexCategory.δ i.succ).op := by exact gridObj_hom_ext) :
    HasPlaceBelow h₀ (objMap ((grids R).map t) p) c where
  upper := by
    rw [← hc, ← h.upper, e]
    exact objMap_map_eq p (by fin_cases i <;> exact gridObj_hom_ext)
  low := by
    rw [← objMap_unitObj h₀ (𝟙 _), ← h.low, e]
    exact objMap_map_eq p (by fin_cases i <;> exact gridObj_hom_ext)
  side j := by
    rw [← objMap_unitObj h₀ (rowFace 1 0 (SimplexCategory.δ i.succ).op), ← h.side j, e]
    exact objMap_map_eq p rfl

end HasPlaceBelow

end Fillings

end AdditionalLemmas.CircleCore

end
