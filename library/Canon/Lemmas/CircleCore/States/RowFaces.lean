/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.RowLabels
import Canon.Lemmas.CircleCore.States.SheetFaces

/-!
# States in a row without one of the levels

States in a row below a surface with levels are also states in a row below this surface without one
of its levels.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Colouring.faceSheet`, `AdditionalLemmas.CircleCore.RowStates.face`
* `AdditionalLemmas.CircleCore.RowStates.label_face`: the label of a sheet without one of the levels.
* `AdditionalLemmas.CircleCore.Colouring.IsFold.faceSheet_sheet`: parts of such a sheet.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b l m : ℕ} {Z : Stack (b + 1)}

namespace Colouring

/-- The lower part of a sheet without one of the levels of the surface. -/
theorem levelMap_comp_face (i : Fin (b + 2)) (j : Fin 3) :
    (levelMap a (δ (Fin.last (b + 2))) j).comp (levelMap a (δ i) j) =
      (levelMap a (δ i.castSucc) j).comp (levelMap a (δ (Fin.last (b + 1))) j) := by
  match j with
  | 0 => rfl
  | 1 => exact congrArg (·.toOrderHom) (SimplexCategory.δ_comp_δ (Fin.le_last i))
  | 2 => rfl

variable (Y : Colouring Z m) (i : Fin (b + 2)) {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {P : Y.Ground}

/-- Sheets without the level `i`. -/
def faceSheet (u : (Z.over (Y.site s P)).space.carrier) :
    ((Z.face i).over ((Y.face i).site s P)).space.carrier :=
  (Y.isPart_face i s P).isPart_over.map u

/-- The surfaces of the colours without the level `i`. -/
theorem reindex_members (u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier) :
    StableStrTuple.reindex (levelMap a (δ i)) (Y.members u).toTuple =
      ((Y.face i).members (Y.faceSheet i ∘ u)).toTuple := by
  have hI : ((Y.members u).reindex (levelMap a (δ i))).I =
      ((Y.face i).members (Y.faceSheet i ∘ u)).I :=
    congrArg Sheet.I ((congrArg (Pits.outer u) (funext (levelMap_comp_face i))).trans
      ((Y.isPart_face i s P).isPart_over.outer_map u _).symm)
  exact (PlanarFamily.toTuple_reindex _ _).trans
    (PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => and_congr Iff.rfl (by rw [hI]))

variable {Y} in
theorem faceSheet_val (u : (Z.over (Y.site s P)).space.carrier) :
    (Y.faceSheet i u).1 = (fun j k => u.1.1 j (levelMap a (δ i.castSucc) j k), u.1.2) :=
  Prod.ext rfl (funext fun _ => Pits.flatten_of_notMem fun h => h.2 h.1)

variable {Y} {a' m' : ℕ} {Z' : Stack (b + 1)} {Y' : Colouring Z' m'} {γ : Fin m → Fin (m' + 1)}
  (h : Y.IsFold Y' γ)

include h in
/-- Unions of colours without the level `i`. -/
theorem IsFold.face : (Y.face i).IsFold (Y'.face i) γ where
  c_eq := congrArg (· ∘ i.succAbove) h.c_eq
  part := h.part
  graph j q t ht :=
    h.graph j q t ⟨(Z.mono (Fin.zero_le _)).trans_lt ht.1, ht.2.trans_le (Z.face_le i)⟩

variable {s' : Fin m' → (⦋a'⦌ ⟶ ⦋1⦌)} {P' : Y'.Ground} (hP : P'.1 ⊆ P.1) (φ : ⦋a'⦌ ⟶ ⦋a⦌)
  (hs : ∀ β j, γ β = j.succ → s' j = φ ≫ s β)
  (hs₀ : ∀ β, γ β = 0 → (φ ≫ s β).toOrderHom 0 = 1 ∨ (φ ≫ s β).toOrderHom (Fin.last _) = 0)

/-- **Parts of a sheet without the level `i`.** -/
theorem IsFold.faceSheet_sheet (u : (Z.over (Y.site s P)).space.carrier) :
    Y'.faceSheet i (h.sheet hP φ hs hs₀ u) =
      IsFold.sheet (Y := Y.face i) (Y' := Y'.face i) (P := P) (P' := P') (h.face i) hP φ hs hs₀
        (Y.faceSheet i u) := by
  refine Subtype.ext ((faceSheet_val i _).trans (Prod.ext ?_ ?_))
  · funext j k
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  · exact congrArg (Pits.flatten (Z.over (Y.site s P)) _)
      (congrArg Prod.snd (faceSheet_val i u)).symm

end Colouring

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {D : NUpleSimplicialSpace.{0} 1}

theorem IsUnitMap.of_vertex {j : SegalGamma} {a : SimplexCategoryᵒᵖ}
    {y : D ⟶ (grids R).obj (j, a, op ⦋b + 2⦌)}
    (h : IsUnitMap (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 2) 0))) (i : Fin (b + 2)) :
    IsUnitMap ((y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (δ i.succ).op)) ≫
      (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)) := by
  have e : (δ i.succ).op ≫ vertices (b + 1) 0 = vertices (b + 2) 0 :=
    congrArg Quiver.Hom.op (by
      ext j
      rfl)
  rw [Category.assoc, ← Functor.map_comp]
  simp only [prod_comp, Category.comp_id, e]
  exact h

variable {Y : Colouring Z m} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {P : Y.Ground}
  {N : (Discs.Bord m (b + 1)).Obj} {N' : (Discs.Bord m b).Obj}
  {u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier} {p : D ⟶ (Functor.const _).obj Δ[l]}
  {q : D ⟶ Fill f N} (X : RowStates f u p q) (i : Fin (b + 2))
  (hN : objMap (gridsMap (𝟙 _) (𝟙 _) (δ i)) N = N')

/-- **States in a row without one of the levels.** -/
def RowStates.face : RowStates f (Y.faceSheet i ∘ u) p (q ≫ Fill.face f i hN) where
  cell := X.cell ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (δ i.succ).op)
  isRow := by
    have e : (q ≫ Fill.face f i hN) ≫ fillingsι _ =
        (q ≫ fillingsι _) ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (δ i.succ).op) :=
      (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsMap_ι _ _ _ _)).trans
        (Category.assoc _ _ _).symm)
    exact e.symm ▸ X.isRow.second (δ i.succ).op
  low := X.low.of_vertex i
  upper := by
    have e : (δ i.succ).op ≫ (δ (0 : Fin (b + 2))).op = (δ 0).op ≫ (δ i).op :=
      congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ (Fin.zero_le i))
    refine Eq.trans ?_ ((congrArg (· ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (δ i).op)) X.upper).trans
      ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((cellMap_right f _ (δ i)).trans
        (congrArg (cellMap f) (Y.reindex_members i u))))))
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (X.cell ≫ (grids R).map ·) (Prod.ext rfl (Prod.ext rfl e))

/-- **The label of a sheet with states in a row without one of the levels.** -/
theorem RowStates.label_face (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (hf : IsConstantOnSheets f x) :
    X.label h₀ hf ≫ labelledWells.face i = (X.face i hN).label h₀ hf := by
  have hP := Y.isPart_face i s P
  refine WellCell.label_face hf i
    (hP.reindex_floor Y.isInside_iUnion (Y.face i).isInside_iUnion u
      (Colouring.levelMap_comp_face i))
    (hP.reindex_sheet Y.isInside_iUnion (Y.face i).isInside_iUnion u) ?_
  change (X.cell ≫ _) ≫ _ = (X.cell ≫ _) ≫ _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (X.cell ≫ (grids R).map ·)
    (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl)

end AdditionalLemmas.CircleCore

end
