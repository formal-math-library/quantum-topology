/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Fillers.GridFillers
import Canon.Lemmas.CircleCore.Geometry.SheetSpace
import Canon.Lemmas.CircleCore.Geometry.Steps
import Canon.Lemmas.CircleCore.Labels.Points

/-!
# Values of families of bordisms

A strict functor on the framed bordisms sends a family of bordisms to a simplex of cells. If the
functor is constant on plain sheets, then their values are constant cells.

## Main definitions

* `AdditionalLemmas.CircleCore.cellMap`: the value of a family of bordisms.
* `AdditionalLemmas.CircleCore.IsConstantOnSheets`
* `AdditionalLemmas.CircleCore.IsPlain`: plain sheets among tuples of bordisms.

## Main results

* `AdditionalLemmas.CircleCore.IsPlain.cellMap_eq`: their values.
-/

universe u

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section

variable {n l : ℕ}

/-- A simplex of objects, as a map from a constant diagram. -/
def simplexMap (X : NUpleSimplicialSpace.{u} n) (s : (X.obj (op (zeroIndex n))) _⦋l⦌) :
    (Functor.const _).obj (Δ[l] : SSet.{u}) ⟶ X where
  app e := SSet.yonedaEquiv.symm s ≫ X.map (toZero e.unop).op
  naturality e e' φ := by
    have h : (toZero e.unop).op ≫ φ = (toZero e'.unop).op :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    rw [Category.assoc, ← X.map_comp, h]
    exact Category.id_comp _

theorem simplexMap_comp {X Y : NUpleSimplicialSpace.{u} n} (s : (X.obj (op (zeroIndex n))) _⦋l⦌)
    (g : X ⟶ Y) : simplexMap X s ≫ g = simplexMap Y ((g.app _).app _ s) := by
  ext e : 2
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (g.naturality _)).trans ?_)
  rw [← Category.assoc]
  refine congrArg (· ≫ _) (SSet.yonedaEquiv.eq_symm_apply.2 ?_)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Faces and degeneracies of a simplex of objects. -/
theorem map_comp_simplexMap (X : NUpleSimplicialSpace.{u} n) {l' : ℕ} (θ : ⦋l'⦌ ⟶ ⦋l⦌)
    (s : (X.obj (op (zeroIndex n))) _⦋l⦌) :
    (Functor.const _).map (SSet.stdSimplex.map θ) ≫ simplexMap X s =
      simplexMap X ((X.obj _).map θ.op s) := by
  ext e : 2
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ X.map (toZero e.unop).op) (SSet.yonedaEquiv_symm_naturality_left _ _))

/-- The map of a degenerate object. -/
theorem simplexMap_const_app {X : NUpleSimplicialSpace.{u} n} (x : X.Obj) {Y : SSet.{u}}
    (t : Y _⦋l⦌) (e) : (simplexMap X ((SSet.const x : Y ⟶ _).app _ t)).app e =
      SSet.const ((X.map (toZero e.unop).op).app _ x) :=
  (congrArg (· ≫ X.map (toZero e.unop).op) (SSet.yonedaEquiv.symm_apply_eq.2 rfl :
    SSet.yonedaEquiv.symm ((SSet.const x : Y ⟶ _).app _ t) = SSet.const x)).trans
      (SSet.const_comp _ _)

end

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : PBordFrGamma 3 3 ⟶ R) {l : ℕ}

/-- **The value of a family of bordisms**, as a map. -/
def cellMap {j} (T : (((grids (PBordFrGamma 3 3)).obj j).obj (op (zeroIndex 1))) _⦋l⦌) :
    (Functor.const _).obj Δ[l] ⟶ (grids R).obj j :=
  simplexMap _ ((((gridsHom f).app j).app _).app _ T)

theorem cellMap_comp {j j'} (T : (((grids (PBordFrGamma 3 3)).obj j).obj (op (zeroIndex 1))) _⦋l⦌)
    (φ : j ⟶ j') : cellMap f T ≫ (grids R).map φ =
      cellMap f (((((grids (PBordFrGamma 3 3)).map φ)).app _).app _ T) :=
  (simplexMap_comp _ _).trans (congrArg (simplexMap _)
    (congrArg (fun g => (g.app _).app _ T) ((gridsHom f).naturality φ)).symm)

/-- Families of framed bordisms with `a` steps in the first and `b` steps in the second direction.
-/
abbrev BordFamily (m a b l : ℕ) : Type _ :=
  (((grids (PBordFrGamma 3 3)).obj (m, op ⦋a⦌, op ⦋b⦌)).obj (op (zeroIndex 1))) _⦋l⦌

theorem cellMap_left {m a a' b : ℕ} (T : BordFamily m a b l) (α : ⦋a'⦌ ⟶ ⦋a⦌) :
    cellMap f T ≫ (grids R).map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 _) =
      cellMap f (j := (m, op ⦋a'⦌, op ⦋b⦌)) (StableStrTuple.reindex (columnMap α b) T) :=
  (cellMap_comp f T _).trans (congrArg (fun g => cellMap f ((g.app _).app _ T))
    (grids_map_first m α.op (op ⦋b⦌)))

theorem cellMap_right {m a b b' : ℕ} (T : BordFamily m a b l) (β : ⦋b'⦌ ⟶ ⦋b⦌) :
    cellMap f T ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ β.op) =
      cellMap f (j := (m, op ⦋a⦌, op ⦋b'⦌)) (StableStrTuple.reindex (levelMap a β) T) :=
  (cellMap_comp f T _).trans (congrArg (fun g => cellMap f ((g.app _).app _ T))
    (grids_map_second m (op ⦋a⦌) β.op))

theorem cellMap_gamma {m m' a b : ℕ} (T : BordFamily m a b l) (γ : @Quiver.Hom SegalGamma _ m m') :
    cellMap f T ≫ (grids R).map (γ ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
      cellMap f (j := (m', op ⦋a⦌, op ⦋b⦌)) (StableStrTuple.gamma γ.hom.toFun T) :=
  (cellMap_comp f T _).trans (congrArg (fun g => cellMap f ((g.app _).app _ T))
    (grids_map_label γ (op ⦋a⦌) (op ⦋b⦌)))

theorem map_comp_cellMap {m a b l' : ℕ} (T : BordFamily m a b l) (θ : ⦋l'⦌ ⟶ ⦋l⦌) :
    (Functor.const _).map (SSet.stdSimplex.map θ) ≫ cellMap f T =
      cellMap f (j := (m, op ⦋a⦌, op ⦋b⦌)) (StableStrTuple.spatial θ.toOrderHom T) :=
  (map_comp_simplexMap _ θ _).trans (congrArg (simplexMap _)
    (NatTrans.naturality_apply (((gridsHom f).app (m, op ⦋a⦌, op ⦋b⦌)).app _) θ.op T).symm)

variable {f} {x : (R.obj (1 : ℕ)).Obj}

/-- The functor `f` is constant on plain sheets. -/
def IsConstantOnSheets (f : PBordFrGamma 3 3 ⟶ R) (x : (R.obj (1 : ℕ)).Obj) : Prop :=
  ∀ K, sheetsMap.app K ≫ (f.app (1 : ℕ)).app K =
    SSet.const (((R.obj (1 : ℕ)).map (toZero K.unop).op).app _ x)

/-- The value of a plain sheet. -/
theorem IsConstantOnSheets.cellMap_toTuple (hf : IsConstantOnSheets f x) {a b : ℕ}
    (T : Sheet (steps a b) l) :
    cellMap f (j := ((1 : ℕ), op ⦋a⦌, op ⦋b⦌)) T.toFamily.toTuple = constAt x (𝟙 _) _ _ _ := by
  let K := (consFunctor 2).obj (⦋a⦌, (consFunctor 1).obj (⦋b⦌, zeroIndex 1))
  refine (congrArg (simplexMap ((grids R).obj ((1 : ℕ), op ⦋a⦌, op ⦋b⦌)))
    (congrArg (fun g => g.app (op ⦋l⦌) T) (hf (op K)))).trans (NatTrans.ext (funext fun e => ?_))
  refine (simplexMap_const_app (Y := sheets.obj (op K)) _ T e).trans ?_
  rw [constAt, NatTrans.comp_app, NatTrans.comp_app]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (SSet.const_comp _ _)).symm
  rw [SSet.comp_const]
  refine congrArg SSet.const ?_
  have h {K K' K₁ K₂ : (Fin 3 → SimplexCategory)ᵒᵖ} (φ : op (zeroIndex 3) ⟶ K) (ψ : K ⟶ K')
      (φ' : op (zeroIndex 3) ⟶ K₁) (ψ₁ : K₁ ⟶ K₂) (ψ₂ : K₂ ⟶ K') :
      ((R.obj (1 : ℕ)).map ψ).app (op ⦋0⦌) (((R.obj (1 : ℕ)).map φ).app _ x) =
        ((R.obj (1 : ℕ)).map ψ₂).app (op ⦋0⦌) (((R.obj (1 : ℕ)).map ψ₁).app (op ⦋0⦌)
          (((R.map (CategoryStruct.id (obj := SegalGamma) (1 : ℕ))).app K₁).app (op ⦋0⦌)
            (((R.obj (1 : ℕ)).map φ').app _ x))) := by
    have e : φ ≫ ψ = φ' ≫ ψ₁ ≫ ψ₂ := Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    have e' := congrArg (fun t => ((R.obj (1 : ℕ)).map t).app (op ⦋0⦌) x) e
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at e'
    rw [R.map_id]
    exact e'
  exact h _ _ (toZero ((consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋0⦌, e.unop)))).op
    ((consFunctor 2).map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0 ×ₘ
      𝟙 ((consFunctor 1).obj (⦋0⦌, e.unop)))).op
    ((consFunctor 2).map (𝟙 ⦋a⦌ ×ₘ
      (consFunctor 1).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0 ×ₘ 𝟙 e.unop))).op

/-- The tuple `T` has a plain sheet as its member `r` and is empty otherwise. -/
def IsPlain {m a b : ℕ} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m) (T : BordFamily m a b l) : Prop :=
  ∃ S : Sheet (steps a b) l, StableStrTuple.gamma r.hom.toFun S.toFamily.toTuple = T

theorem isPlain_toTuple {a b : ℕ} (S : Sheet (steps a b) l) :
    IsPlain (a := a) (b := b) (𝟙 _) S.toFamily.toTuple :=
  ⟨S, StableStrTuple.gamma_id _⟩

/-- The value of a plain sheet. -/
theorem IsPlain.cellMap_eq (hf : IsConstantOnSheets f x) {m a b : ℕ}
    {r : @Quiver.Hom SegalGamma _ (1 : ℕ) m} {T : BordFamily m a b l} (hT : IsPlain r T) :
    cellMap f T = constAt x r _ _ _ := by
  obtain ⟨S, rfl⟩ := hT
  exact (cellMap_gamma f (a := a) (b := b) S.toFamily.toTuple r).symm.trans
    ((congrArg (· ≫ (grids R).map _) (hf.cellMap_toTuple S)).trans
      (constAt_comp x _ (Category.id_comp _)))

end AdditionalLemmas.CircleCore

end
