/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Fillings.Isotopy
import Canon.Lemmas.CircleCore.Uniqueness.ColouredStates

/-!
# Moving states

A state below a surface moves along with the surface, and it can be put below several surfaces in a
row. The states at the ends do not change.

## Main results

* `AdditionalLemmas.CircleCore.exists_moved_state`
* `AdditionalLemmas.CircleCore.exists_raised_state`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : A ⟶ R) {m : SegalGamma}

/-- The ends of a degenerate edge are equal. -/
theorem eq_of_mem_degenerate {X : SSet.{0}} {x y : X _⦋0⦌} (e : SSet.Edge x y)
    (he : e.edge ∈ SSet.degenerate X 1) : x = y := by
  obtain ⟨n, hn, g, w, hw⟩ := he
  obtain rfl : n = 0 := by lia
  have h (i : Fin 2) : X.δ i e.edge = w := by
    rw [← hw]
    refine (Functor.map_comp_apply X g.op (SimplexCategory.δ i).op w).symm.trans ?_
    rw [← op_comp, show SimplexCategory.δ i ≫ g = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  exact e.src_eq.symm.trans ((h 1).trans ((h 0).symm.trans e.tgt_eq))

include h₀ hR in
/-- **A state moves along with the surface above it**, and the states at the ends do not change. -/
theorem exists_moved_state {z z' : ((grids A).obj (m, op ⦋1⦌, op ⦋1⦌)).Obj} (σ : SSet.Edge z z')
    (hσ : ∀ i : Fin 2,
      ((gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)).app _).app _ σ.edge ∈ SSet.degenerate _ 1 ∧
        ((gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ σ.edge ∈
          (unitCells A _ _).obj _) (T : (Fill f z).Obj) :
    ∃ (T' : (Fill f z').Obj) (t : SSet.Edge T.1 T'.1),
      (((gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ (0 : Fin 3))).app _).app _ t.edge =
          (((gridsHom f).app _).app _).app _ σ.edge ∧
        ∀ i : Fin 2,
          ((gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i.succ)).app _).app _ t.edge ∈
              SSet.degenerate _ 1 ∧
            ((gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ t.edge ∈
              (unitCells R _ _).obj _) ∧
      ∀ (i : Fin 2) {c} (h : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)) z = c)
        (h' : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)) z' = c),
          objMap (Fill.face f i h') T' = objMap (Fill.face f i h) T := by
  have key {j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
      (φ : (m, op ⦋1⦌, op ⦋1⦌) ⟶ j) :
      (((grids R).map φ).app _).app _ ((((gridsHom f).app _).app _).app _ σ.edge) =
        (((gridsHom f).app _).app _).app _ ((((grids A).map φ).app _).app _ σ.edge) :=
    (congrArg (fun t => (t.app (op (zeroIndex 1))).app _ σ.edge) ((gridsHom f).naturality φ)).symm
  obtain ⟨T', t, h₁, h₂⟩ := exists_isotopy h₀ hR (σ.map (((gridsHom f).app _).app _))
    (fun i => Set.mem_of_eq_of_mem (key _) (SSet.degenerate_app_apply (hσ i).1 _))
    (fun i => Set.mem_of_eq_of_mem (key _) (unitCells_le_gridsHom f _ _ _ (hσ i).2)) T
  exact ⟨T', t, ⟨h₁, h₂⟩, fun i c h h' => Subtype.ext (eq_of_mem_degenerate
    (t.map ((gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i.succ)).app _)) (h₂ i).1).symm⟩

/-- Maps of fillings around a commuting square agree. -/
theorem fillMap_comp_fillMap {m₁ m₂ m₃ m₄ : SegalGamma} {a b c d : ℕ}
    {z₁ : ((grids A).obj (m₁, op ⦋1⦌, op ⦋a⦌)).Obj} {z₂ : ((grids A).obj (m₂, op ⦋1⦌, op ⦋b⦌)).Obj}
    {z₃ : ((grids A).obj (m₃, op ⦋1⦌, op ⦋c⦌)).Obj} {z₄ : ((grids A).obj (m₄, op ⦋1⦌, op ⦋d⦌)).Obj}
    {γ₁ : m₁ ⟶ m₂} {γ₂ : m₂ ⟶ m₄} {γ₃ : m₁ ⟶ m₃} {γ₄ : m₃ ⟶ m₄} {β₁ : ⦋b + 1⦌ ⟶ ⦋a + 1⦌}
    {β₂ : ⦋d + 1⦌ ⟶ ⦋b + 1⦌} {β₃ : ⦋c + 1⦌ ⟶ ⦋a + 1⦌} {β₄ : ⦋d + 1⦌ ⟶ ⦋c + 1⦌} {β₁' : ⦋b⦌ ⟶ ⦋a⦌}
    {β₂' : ⦋d⦌ ⟶ ⦋b⦌} {β₃' : ⦋c⦌ ⟶ ⦋a⦌} {β₄' : ⦋d⦌ ⟶ ⦋c⦌} {h₁} {h₁'} {h₂} {h₂'} {h₃} {h₃'} {h₄}
    {h₄'} (hz₁ : objMap (gridsMap γ₁ (𝟙 _) β₁') z₁ = z₂)
    (hz₂ : objMap (gridsMap γ₂ (𝟙 _) β₂') z₂ = z₄) (hz₃ : objMap (gridsMap γ₃ (𝟙 _) β₃') z₁ = z₃)
    (hz₄ : objMap (gridsMap γ₄ (𝟙 _) β₄') z₃ = z₄) (hγ : γ₁ ≫ γ₂ = γ₃ ≫ γ₄)
    (hβ : β₂ ≫ β₁ = β₄ ≫ β₃) :
    Fill.map f γ₁ (β := β₁) h₁ h₁' hz₁ ≫ Fill.map f γ₂ (β := β₂) h₂ h₂' hz₂ =
      Fill.map f γ₃ (β := β₃) h₃ h₃' hz₃ ≫ Fill.map f γ₄ (β := β₄) h₄ h₄' hz₄ := by
  rw [← cancel_mono (fillingsι _)]
  change fillingsι _ ≫ gridsMap γ₁ (𝟙 _) β₁ ≫ gridsMap γ₂ (𝟙 _) β₂ =
    fillingsι _ ≫ gridsMap γ₃ (𝟙 _) β₃ ≫ gridsMap γ₄ (𝟙 _) β₄
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun t => fillingsι _ ≫ (grids R).map t)
    (Prod.ext hγ (Prod.ext rfl (congrArg Quiver.Hom.op hβ)))

/-- Faces and changes of labels commute. -/
theorem face_fold {m m' : SegalGamma} {a : ℕ} {u : ((grids A).obj (m, op ⦋1⦌, op ⦋a + 1⦌)).Obj}
    {g : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    {u' : ((grids A).obj (m', op ⦋1⦌, op ⦋a + 1⦌)).Obj}
    {g' : ((grids A).obj (m', op ⦋1⦌, op ⦋a⦌)).Obj} (γ : m ⟶ m') (i : Fin (a + 2))
    (hu : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)) u = g)
    (hg : objMap (gridsMap γ (𝟙 _) (𝟙 _)) g = g') (hu' : objMap (gridsMap γ (𝟙 _) (𝟙 _)) u = u')
    (hg' : objMap (gridsMap (𝟙 m') (𝟙 _) (SimplexCategory.δ i)) u' = g') (T : (Fill f u).Obj) :
    objMap (Fill.face f i hg') (objMap (Fill.fold f γ hu') T) =
      objMap (Fill.fold f γ hg) (objMap (Fill.face f i hu) T) :=
  have h : Fill.fold f γ hu' ≫ Fill.face f i hg' = Fill.face f i hu ≫ Fill.fold f γ hg :=
    fillMap_comp_fillMap f hu' hg' hu hg ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  congrArg (fun t => objMap t T) h

variable {k : ((grids A).obj (m, op ⦋1⦌, op ⦋2⦌)).Obj}
  {u z z' : ((grids A).obj (m, op ⦋1⦌, op ⦋1⦌)).Obj}
  {g g' c : ((grids A).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj}
  (h₂ : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 2)) k = u)
  (h₁ : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 1)) k = z)
  (h : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 0)) k = z')
  (hu₁ : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 1)) u = g)
  (hu₀ : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 0)) u = g')
  (hz₁ : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 1)) z = g)
  (hz₀ : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 0)) z = c)
  (hz₁' : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 1)) z' = g')
  (hz₀' : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 0)) z' = c)

include h₀ hR in
/-- **A state can be put below two surfaces in a row**: let `k` consist of `u` and `z'`, and of `z`
as a whole. If states below `u` and `z` are the same on the lower curves, there is one below `k`,
which gives one below `z'` with the same value as that below `z`. -/
theorem exists_raised_state (hR' : IsSymmetricMonoidal R) (hk : IsLoop k) (T : (Fill f u).Obj)
    (t : (Fill f z).Obj) (hT : objMap (Fill.face f 1 hz₁) t = objMap (Fill.face f 1 hu₁) T) :
    ∃ y : (Fill f k).Obj, objMap (Fill.face f 2 h₂) y = T ∧ objMap (Fill.face f 1 h₁) y = t ∧
      objMap (Fill.face f 1 hz₁') (objMap (Fill.face f 0 h) y) = objMap (Fill.face f 0 hu₀) T ∧
        objMap (Fill.face f 0 hz₀') (objMap (Fill.face f 0 h) y) =
          objMap (Fill.face f 0 hz₀) t := by
  obtain ⟨y, rfl, rfl⟩ := exists_filling_two h₀ hR (fun m => (hR'.1 m).1)
    (hasUnitSides_gridsHom h₀ f hk) ((objMap_gridsHom_comm f _ k).symm.trans (congrArg _ h₁))
      ((objMap_gridsHom_comm f _ k).symm.trans (congrArg _ h₂))
        ((objMap_gridsHom_comm f _ z).symm.trans (congrArg _ hz₁))
          ((objMap_gridsHom_comm f _ u).symm.trans (congrArg _ hu₁)) t T hT
  have e₁ : Fill.face f 0 h ≫ Fill.face f 1 hz₁' = Fill.face f 2 h₂ ≫ Fill.face f 0 hu₀ :=
    fillMap_comp_fillMap f h hz₁' h₂ hu₀ rfl (by decide)
  have e₀ : Fill.face f 0 h ≫ Fill.face f 0 hz₀' = Fill.face f 1 h₁ ≫ Fill.face f 0 hz₀ :=
    fillMap_comp_fillMap f h hz₀' h₁ hz₀ rfl (by decide)
  exact ⟨y, rfl, rfl, congrArg (fun t => objMap t y) e₁, congrArg (fun t => objMap t y) e₀⟩

end AdditionalLemmas.CircleCore

end
