import Canon.CobordismLurie.RecursiveAdjoints.Proofs.HomStep
import Canon.HigherCat.Adjoints.Proofs.FibreCells

/-!
# Adjoints of single morphisms in spaces of arrows

For objects `a`, `b` of a complete (N+1)-fold Segal space `X` and `0 < k < N`, a `k`-morphism of
the space of arrows `X(a, b)` has a left, respectively right, adjoint there exactly when the
`(k + 1)`-morphism of `X` beneath it has one.

## Main definitions and results

* `HigherCat.AdmitsAdjoints.arrowCells`: the map from the cells of `X(a, b)` to those of `X`.
* `HigherCat.AdmitsAdjoints.exists_isAdjointPair_left_homSpace_iff`
* `HigherCat.AdmitsAdjoints.exists_isAdjointPair_right_homSpace_iff`
* `HigherCat.AdmitsAdjoints.exists_mapPoint_arrowCells_eq`: every `(k + 1)`-morphism of `X` lies
  beneath a `k`-morphism of some space of arrows.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat.Bridge CobordismGeneral
open CobordismLurie.RecursiveAdjoints

namespace HigherCat.AdmitsAdjoints

variable {N k : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)}

/-- The map from the cells of the space of arrows from `a` to `b` to the cells of `X` one
dimension up. It forgets the paths that join the source and the target of an arrow to `a` and
`b`. -/
noncomputable def arrowCells (X : NUpleSimplicialSpace.{u} (N + 1)) (a b : X.Obj) (hk : 0 < k) :
    (X.homSpace a b).cells k ⟶ X.cells (k + 1) :=
  cellsMap k (hoPullbackFunctor.fst _ _) ≫ eqToHom (cells_curry_one X hk)

/-- The cells of a space of arrows as the homotopy fibre of the ends over the pair of objects. -/
noncomputable def arrowCellsIso (k : ℕ) (X : NUpleSimplicialSpace.{u} (N + 1)) (a b : X.Obj) :
    (X.homSpace a b).cells k ≅ pairFibre (cellEnds k X) (cellPair k X a b) :=
  cellsHoPullback _ _ k ≪≫ hoPullbackRowsCongr (cellEnds k X)
    (terminalRows_hom_ext ((mapPoint_pointRows _).symm.trans rfl))

/-- Maps of homotopy fibre products, row by row, commute with the first projections. -/
theorem hoPullbackRows_map_comp_fst {A B C A' B' C' : SimplicialObject (SimplicialObject SSet.{u})}
    {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'} (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C')
    (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g') :
    hoPullbackRows.map α β γ h₁ h₂ ≫ hoPullbackRows.fst f' g' = hoPullbackRows.fst f g ≫ α :=
  NatTrans.ext (funext fun a => hoPullbackFunctor.map_fst _ _ _
    (congrArg (fun t => t.app a) h₁) (congrArg (fun t => t.app a) h₂))

/-- Isomorphisms between homotopy fibre products over equal maps commute with the first
projections. -/
theorem hoPullbackRowsCongr_hom_comp_fst {A B C : SimplicialObject (SimplicialObject SSet.{u})}
    (f : A ⟶ C) {g g' : B ⟶ C} (e : g = g') :
    (hoPullbackRowsCongr f e).hom ≫ hoPullbackRows.fst f g' = hoPullbackRows.fst f g := by
  subst e
  exact (hoPullbackRows_map_comp_fst (𝟙 A) (𝟙 B) (𝟙 C) (by simp) (by simp)).trans
    (Category.comp_id _)

/-- The homotopy fibre maps to the total space by forgetting the paths. -/
theorem arrowCellsIso_comp_pairFst (a b : X.Obj) :
    (arrowCellsIso k X a b).hom ≫ pairIncl (cellEnds k X) (cellPair k X a b) ≫
      pairFst (cellEnds k X) = cellsMap k (hoPullbackFunctor.fst _ _) := by
  have h₁ : pairIncl (cellEnds k X) (cellPair k X a b) ≫ pairFst (cellEnds k X) =
      hoPullbackRows.fst _ _ :=
    (hoPullbackRows_map_comp_fst _ _ _ _ _).trans (Category.comp_id _)
  refine (congrArg ((arrowCellsIso k X a b).hom ≫ ·) h₁).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (hoPullbackRowsCongr_hom_comp_fst _ _)).trans ?_
  exact NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => Category.id_comp _))

/-- An isomorphism of bisimplicial spaces keeps the 1-morphisms with a right adjoint. -/
theorem exists_isAdjointPair_right_iff_of_iso {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
    (e : Y ≅ Y') (f : levelPoint Y 1) :
    (∃ r, IsAdjointPair Y' (mapPoint e.hom f) r) ↔ ∃ r, IsAdjointPair Y f r := by
  refine ⟨fun ⟨r, h⟩ => ⟨mapPoint e.inv r, ?_⟩,
    fun ⟨r, h⟩ => ⟨_, CobordismLow.DualLink.isAdjointPair_map e.hom h⟩⟩
  have h' := CobordismLow.DualLink.isAdjointPair_map e.inv h
  exact (congrArg (fun t => IsAdjointPair Y t _)
    (congrArg (fun t => mapPoint t f) e.hom_inv_id)).mp h'

/-- An isomorphism of bisimplicial spaces keeps the 1-morphisms with a left adjoint. -/
theorem exists_isAdjointPair_left_iff_of_iso {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
    (e : Y ≅ Y') (f : levelPoint Y 1) :
    (∃ l, IsAdjointPair Y' l (mapPoint e.hom f)) ↔ ∃ l, IsAdjointPair Y l f := by
  refine ⟨fun ⟨l, h⟩ => ⟨mapPoint e.inv l, ?_⟩,
    fun ⟨l, h⟩ => ⟨_, CobordismLow.DualLink.isAdjointPair_map e.hom h⟩⟩
  have h' := CobordismLow.DualLink.isAdjointPair_map e.inv h
  exact (congrArg (fun t => IsAdjointPair Y _ t)
    (congrArg (fun t => mapPoint t f) e.hom_inv_id)).mp h'

/-- Forgetting the paths of a morphism of the homotopy fibre gives the morphism beneath it. -/
theorem mapPoint_pairFst_arrowCellsIso (a b : X.Obj)
    (f : levelPoint ((X.homSpace a b).cells k) 1) :
    mapPoint (pairFst (cellEnds k X)) (mapPoint (pairIncl (cellEnds k X) (cellPair k X a b))
      (mapPoint (arrowCellsIso k X a b).hom f)) =
        mapPoint (cellsMap k (hoPullbackFunctor.fst _ _)) f :=
  congrArg (fun t => mapPoint t f) (arrowCellsIso_comp_pairFst a b)

section Complete

variable (hX : IsCompleteNFoldSegal X) (hk : 0 < k) (hkN : k < N) (a b : X.Obj)
  (f : levelPoint ((X.homSpace a b).cells k) 1)

include hX hkN

/-- A `k`-morphism of a space of arrows has a right adjoint exactly when the `(k + 1)`-morphism
beneath it has one. -/
theorem exists_isAdjointPair_right_homSpace_iff :
    (∃ r, IsAdjointPair ((X.homSpace a b).cells k) f r) ↔
      ∃ r, IsAdjointPair (X.cells (k + 1)) (mapPoint (arrowCells X a b hk) f) r := by
  have hc : ∀ s : SimplexCategory, SatisfiesCSS (X.curry.obj (op s)) ⟨k, hkN⟩ :=
    fun s => (hX.2.2 (⟨k, hkN⟩ : Fin N).succ).curry_obj s
  refine (exists_isAdjointPair_right_iff_of_iso (arrowCellsIso k X a b) f).symm.trans ?_
  refine (exists_isAdjointPair_right_pairFibre_iff (cellPair k X a b)
    (DualPart.isCompleteSegalSpace_cells_row hkN ((hc _).tensor (hc _)))
    ((isNFoldSegal_tensor (hX.1.curry_obj _) (hX.1.curry_obj _)).1.isSegalSpace_cells_column
      hk hkN)
    (DualPart.isCompleteSegalSpace_cells_row hkN (hc _))
    ((hX.1.curry_obj _).1.isSegalSpace_cells_column hk hkN) _).trans ?_
  rw [mapPoint_pairFst_arrowCellsIso]
  exact (exists_isAdjointPair_right_iff_of_iso (eqToIso (cells_curry_one X hk)) _).symm

/-- A `k`-morphism of a space of arrows has a left adjoint exactly when the `(k + 1)`-morphism
beneath it has one. -/
theorem exists_isAdjointPair_left_homSpace_iff :
    (∃ l, IsAdjointPair ((X.homSpace a b).cells k) l f) ↔
      ∃ l, IsAdjointPair (X.cells (k + 1)) l (mapPoint (arrowCells X a b hk) f) := by
  have hc : ∀ s : SimplexCategory, SatisfiesCSS (X.curry.obj (op s)) ⟨k, hkN⟩ :=
    fun s => (hX.2.2 (⟨k, hkN⟩ : Fin N).succ).curry_obj s
  refine (exists_isAdjointPair_left_iff_of_iso (arrowCellsIso k X a b) f).symm.trans ?_
  refine (exists_isAdjointPair_left_pairFibre_iff (cellPair k X a b)
    (DualPart.isCompleteSegalSpace_cells_row hkN ((hc _).tensor (hc _)))
    ((isNFoldSegal_tensor (hX.1.curry_obj _) (hX.1.curry_obj _)).1.isSegalSpace_cells_column
      hk hkN)
    (DualPart.isCompleteSegalSpace_cells_row hkN (hc _))
    ((hX.1.curry_obj _).1.isSegalSpace_cells_column hk hkN) _).trans ?_
  rw [mapPoint_pairFst_arrowCellsIso]
  exact (exists_isAdjointPair_left_iff_of_iso (eqToIso (cells_curry_one X hk)) _).symm

omit hkN in
/-- Every `(k + 1)`-morphism of `X` lies beneath a `k`-morphism of some space of arrows. -/
theorem exists_mapPoint_arrowCells_eq (x : levelPoint (X.cells (k + 1)) 1) :
    ∃ (a b : X.Obj) (f : levelPoint ((X.homSpace a b).cells k) 1),
      mapPoint (arrowCells X a b hk) f = x := by
  let K := (cellIndexFunctor k N).obj (⦋1⦌, ⦋0⦌)
  let ends := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let x' : levelPoint (NUpleSimplicialSpace.cells k (X.curry _⦋1⦌)) 1 :=
    mapPoint (eqToHom (cells_curry_one X hk).symm) x
  have hx' : mapPoint (eqToHom (cells_curry_one X hk)) x' = x :=
    congrArg (fun t => mapPoint t x) (eqToHom_trans (cells_curry_one X hk).symm _)
  let p := (ends.app (op K)).app (op ⦋0⦌) x'
  obtain ⟨a, ha⟩ := exists_objPoint_π₀_eq hX.1 K p.1
  obtain ⟨b, hb⟩ := exists_objPoint_π₀_eq hX.1 K p.2
  have kan : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K)) :=
    hX.2.1 ((consFunctor N).obj (⦋0⦌, K))
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op K)) := kanComplex_tensor _ _
  have e : SSet.π₀.mk p = SSet.π₀.mk (((lift (X.objPoint a) (X.objPoint b)).app (op K)).app
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) :=
    π₀_mk_prod_eq ha.symm hb.symm
  obtain ⟨g, hg⟩ := exists_hoPullback_point _ _ e
  exact ⟨a, b, g, (congrArg (mapPoint (eqToHom (cells_curry_one X hk))) hg).trans hx'⟩

end Complete

end HigherCat.AdmitsAdjoints
