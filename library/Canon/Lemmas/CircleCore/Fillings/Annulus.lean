/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Fillings.Lifts
import Canon.Lemmas.CircleCore.Fillings.LongFaces
import Canon.Lemmas.CircleCore.Fillings.TwoHom
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.FirstDirection

/-!
# States on both ends of an annulus

Let `s` be a 2-morphism between endomorphisms of the unit that a path joins to an identity. Then a
state on the source of `s` is as good as one on its target.

## Main results

* `AdditionalLemmas.CircleCore.isWeakEquivalence_fillingsFace_zero`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : SegalGamma}

/-- The grids of arrows with the unit at both ends are cells. -/
def loopGrid (b : SimplexCategoryᵒᵖ) :
    (loopCells R m).curry.obj b ⟶ (grids R).obj (m, op ⦋1⦌, b) where
  app _ := SSet.Subcomplex.ι _
  naturality _ _ _ := rfl

instance (b : SimplexCategoryᵒᵖ) : Mono (loopGrid (R := R) (m := m) b) :=
  have (k : (Fin n → SimplexCategory)ᵒᵖ) : Mono ((loopGrid (R := R) (m := m) b).app k) :=
    have (l : SimplexCategoryᵒᵖ) : Mono (((loopGrid (R := R) (m := m) b).app k).app l) :=
      (mono_iff_injective _).2 Subtype.val_injective
    NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

/-- The structure maps of the grids are those of the arrows. -/
theorem map_loopGrid {b b' : SimplexCategoryᵒᵖ} (β : b ⟶ b') :
    (loopCells R m).curry.map β ≫ loopGrid b' =
      loopGrid b ≫ (grids R).map (𝟙 m ×ₘ 𝟙 _ ×ₘ β) := by
  rw [grids_map_right]
  rfl

/-- Cells whose sides are the unit are arrows with the unit at both ends. -/
theorem hasUnitEnd_iff_mem {b : SimplexCategoryᵒᵖ} {k : (Fin n → SimplexCategory)ᵒᵖ} {l}
    (T : (((grids R).obj (m, op ⦋1⦌, b)).obj k).obj l) (i : Fin 2) :
    HasUnitEnd R m (k := op ((consFunctor n).obj (b.unop, k.unop))) T i ↔
      (((grids R).map (𝟙 m ×ₘ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ×ₘ 𝟙 b)).app k).app l T ∈
        (unitCells R _ k).obj l := by
  have h₁ (x) := congrArg (fun t => (t.app k).app l x)
    (grids_map_gamma R (SegalGamma.unitHom m) (op ⦋0⦌) b)
  have h₂ := congrArg (fun t => (t.app k).app l T)
    (grids_map_left R m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op b)
  exact exists_congr fun x => ⟨fun h => (h₁ x).trans (h.trans h₂.symm),
    fun h => (h₁ x).symm.trans (h.trans h₂)⟩

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

/-- A chain whose sides are the unit, as a chain of arrows with the unit at both ends. -/
def loopObj {a : ℕ} {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} (hs : HasUnitSides h₀ s) :
    ((loopCells R m).curry.obj (op ⦋a⦌)).Obj :=
  ⟨s, fun i => (hasUnitEnd_iff_mem s i).2 ⟨_, (hs i).symm⟩⟩

theorem hasUnitSides_unitObj (a : ℕ) : HasUnitSides h₀ (unitObj h₀ (m, op ⦋1⦌, op ⦋a⦌)) :=
  fun _ => objMap_unitObj h₀ _

/-- Fillings are chains of arrows with the unit at both ends. -/
def toLoopGrid {a : ℕ} (s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj) :
    Fillings s ⟶ (loopCells R m).curry.obj (op ⦋a + 1⦌) where
  app k := SSet.Subcomplex.lift (SSet.Subcomplex.ι _) (by
    rintro l _ ⟨T, rfl⟩
    exact fun i => (hasUnitEnd_iff_mem T.1 i).2 (T.2.2.2 i))
  naturality _ _ _ := by
    ext l T
    rfl

/-- The unit as an arrow with the unit at both ends. -/
abbrev loopUnit : ((loopCells R m).curry.obj (op ⦋0⦌)).Obj :=
  loopObj h₀ (hasUnitSides_unitObj h₀ 0)

theorem toLoopGrid_row {a : ℕ} (s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj) :
    toLoopGrid s ≫ (loopCells R m).curry.map (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0).op =
      constHom (loopUnit h₀) _ := by
  rw [← cancel_mono (loopGrid _), Category.assoc, map_loopGrid, constHom_comp]
  exact fillingsι_row h₀ s

theorem toLoopGrid_face {a : ℕ} {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (hs : HasUnitSides h₀ s) :
    toLoopGrid s ≫ (loopCells R m).curry.map (SimplexCategory.δ (0 : Fin (a + 2))).op =
      constHom (loopObj h₀ hs) _ := by
  rw [← cancel_mono (loopGrid _), Category.assoc, map_loopGrid, constHom_comp]
  exact fillingsι_face s

/-- The grids of arrows with the unit at both ends, in one level of the other directions. -/
abbrev loopLevel (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)) (m : SegalGamma)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : SimplicialObject SSet.{u} :=
  (loopCells R m).curry ⋙ (evaluation _ _).obj k

/-- The value of an object in a level. -/
abbrev levelPoint {X : NUpleSimplicialSpace.{u} n} (x : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Δ[0] ⟶ X.obj k :=
  (constHom x ((Functor.const _).obj Δ[0])).app k

/-- Fillings of a chain are the simplices with first vertex the unit and the chain as the opposite
face. -/
theorem isPullback_fillings {a : ℕ} {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (hs : HasUnitSides h₀ s) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback ((toLoopGrid s).app k) ((toPoint (Fillings s)).app k)
      (lift ((loopLevel R m k).map (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0).op)
        ((loopLevel R m k).δ (0 : Fin (a + 2))))
      (lift (levelPoint (loopUnit h₀) k) (levelPoint (loopObj h₀ hs) k)) := by
  have w₁ : (toLoopGrid s).app k ≫
      (loopLevel R m k).map (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0).op =
        (toPoint (Fillings s)).app k ≫ levelPoint (loopUnit h₀) k :=
    congrArg (fun t => t.app k) ((toLoopGrid_row h₀ s).trans (comp_constHom _ _).symm)
  have w₂ : (toLoopGrid s).app k ≫ (loopLevel R m k).δ (0 : Fin (a + 2)) =
        (toPoint (Fillings s)).app k ≫ levelPoint (loopObj h₀ hs) k :=
    congrArg (fun t => t.app k) ((toLoopGrid_face h₀ hs).trans (comp_constHom _ _).symm)
  refine isPullback_of_forall_app (by rw [comp_lift, comp_lift, w₁, w₂])
    (fun l T T' h _ => Subtype.ext (congrArg (fun t => t.1) h :)) fun l T t h => ?_
  have key {b : SimplexCategoryᵒᵖ} (β : op ⦋a + 1⦌ ⟶ b) (x : ((loopCells R m).curry.obj b).Obj)
      (e : ((loopLevel R m k).map β).app l T = (levelPoint x k).app l t) :
      (((grids R).map (𝟙 m ×ₘ 𝟙 (op ⦋1⦌) ×ₘ β)).app k).app l T.1 =
        ((constHom (objMap (loopGrid b) x) ((Functor.const _).obj Δ[0])).app k).app l t := by
    have e₁ := congrArg (((loopGrid b).app k).app l) e
    have e₂ := congrArg (fun t => (t.app k).app l T) (map_loopGrid (R := R) (m := m) β)
    rw [← constHom_comp]
    exact e₂.symm.trans e₁
  refine ⟨⟨T.1, ?_, ?_, fun i => ?_⟩, rfl,
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
  · exact Set.mem_of_eq_of_mem (key _ _ (congrArg Prod.snd h)) ((eq_constHom_iff s _).1 rfl k l t)
  · exact Set.mem_of_eq_of_mem (key _ _ (congrArg Prod.fst h))
      ((eq_constHom_unitObj_iff h₀ _).1 rfl k l t)
  · exact (hasUnitEnd_iff_mem T.1 i).1 (T.2 i)

/-- An edge is a homotopy between the constant maps to its ends. -/
def constHomotopy {X Y : SSet.{u}} {x y : Y _⦋0⦌} (e : SSet.Edge x y) :
    SSet.Homotopy (SSet.const x : X ⟶ Y) (SSet.const y) where
  h := snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
  h₀ := by
    refine Eq.trans ?_ (congrArg SSet.const e.src_eq)
    rw [SSet.ι₀, lift_snd_assoc, SSet.const_comp, SimplicialObject.δ,
      SimplexCategory.δ_one_eq_const]
    rfl
  h₁ := by
    refine Eq.trans ?_ (congrArg SSet.const e.tgt_eq)
    rw [SSet.ι₁, lift_snd_assoc, SSet.const_comp, SimplicialObject.δ,
      SimplexCategory.δ_zero_eq_const]
    rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

section Ring

variable (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))

include h₀ hR in
theorem isInjectivelyFibrant_loopLevel (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsInjectivelyFibrant (loopLevel R m k) :=
  isInjectivelyFibrant_flip_obj (isInjectivelyFibrant_curry (isInjectivelyFibrant_loopCells
    (fun K L => (h₀ K L).elim fun _ => inferInstance) (h₀ _ _).some.default hR)) k

include h₀ hR in
theorem isSegalSpace_loopLevel (hS : IsNFoldSegal (R.obj m)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsSegalSpace (loopLevel R m k) := by
  have hR₀ (K L) : Subsingleton (((R.obj (0 : ℕ)).obj K).obj L) :=
    (h₀ K L).elim fun _ => inferInstance
  let e : (R.obj (0 : ℕ)).Obj := (h₀ _ _).some.default
  exact IsNUpleSegal.isSegalSpace_curry_comp_evaluation
    ((FurtherTheory.FusionLoops.HigherCat.isNUpleSegal_iff_of_levelwise (loopCellsToHom hR₀ e)
      (kanComplex_obj (isInjectivelyFibrant_loopCells hR₀ e hR))
      (kanComplex_homSpace_obj (kanComplex_obj (isInjectivelyFibrant_obj hR m)) _ _)
      (isWeakEquivalence_loopCellsToHom hR₀ e hR)).2 (hS.homSpace _ _).1) k.unop

include hR in
/-- **A state on the source of a 2-morphism in the component of an identity is as good as one on its
target.** -/
theorem isWeakEquivalence_fillingsFace_zero (hS : IsNFoldSegal (R.obj m))
    {s : ((grids R).obj (m, op ⦋1⦌, op ⦋1⦌)).Obj} (hs : HasUnitSides h₀ s)
    {c s₁ : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} (hc : HasUnitSides h₀ c)
    (h : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 0)) s = s₁)
    (γ : SSet.Edge s (objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.σ 0)) c))
    (hγ : ∀ i : Fin 2, ((gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _
      γ.edge ∈ (unitCells R _ _).obj _) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((fillingsFace 0 h).app k) := by
  let E := loopCells R m
  let γ' : SSet.Edge (loopObj h₀ hs) (objMap (E.curry.map (SimplexCategory.σ (0 : Fin 1)).op)
      (loopObj h₀ hc)) := SSet.Edge.mk ⟨γ.edge, fun i => (hasUnitEnd_iff_mem γ.edge i).2 (hγ i)⟩
    (Subtype.ext γ.src_eq) (Subtype.ext (γ.tgt_eq.trans
      (congrArg (fun t => objMap t (loopObj h₀ hc))
        (map_loopGrid (SimplexCategory.σ (0 : Fin 1)).op)).symm))
  have hs₁ : HasUnitSides h₀ s₁ := h ▸ hs.map h₀ (𝟙 m) _
  have H : SSet.Homotopy (levelPoint (loopObj h₀ hs) k)
      (levelPoint (loopObj h₀ hc) k ≫ (loopLevel R m k).σ (0 : Fin 1)) := by
    have e : levelPoint (loopObj h₀ hc) k ≫ (loopLevel R m k).σ (0 : Fin 1) = levelPoint
        (objMap (E.curry.map (SimplexCategory.σ (0 : Fin 1)).op) (loopObj h₀ hc)) k :=
      congrArg (fun t => t.app k) (constHom_comp (W := (Functor.const _).obj Δ[0]) _
        (E.curry.map (SimplexCategory.σ (0 : Fin 1)).op))
    rw [e]
    exact constHomotopy (γ'.map ((E.curry.obj (op ⦋1⦌)).map (toZero k.unop).op))
  have e₁ : levelPoint (loopObj h₀ hs) k ≫ (loopLevel R m k).δ (0 : Fin 2) =
      levelPoint (loopObj h₀ hs₁) k := by
    refine (congrArg (fun t => t.app k) (constHom_comp (W := (Functor.const _).obj Δ[0]) _
      (E.curry.map (SimplexCategory.δ (0 : Fin 2)).op))).trans
        (congrArg (levelPoint · k) (Subtype.ext ?_))
    exact (congrArg (fun t => objMap t (loopObj h₀ hs))
      (map_loopGrid (SimplexCategory.δ (0 : Fin 2)).op)).trans h
  refine isWeakEquivalence_longEdge (isInjectivelyFibrant_loopLevel h₀ hR k)
    (isSegalSpace_loopLevel h₀ hR hS k) H (isPullback_fillings h₀ hs k)
    (l := (toLoopGrid s₁).app k) (t := (toPoint (Fillings s₁)).app k) ?_ ?_
  · rw [e₁]
    exact isPullback_fillings h₀ hs₁ k
  · have e₂ : fillingsFace 0 h ≫ toLoopGrid s₁ = toLoopGrid s ≫ E.curry.map
        (SimplexCategory.δ (1 : Fin 3)).op := by
      rw [← cancel_mono (loopGrid _), Category.assoc, Category.assoc, map_loopGrid]
      rfl
    exact congrArg (fun t => t.app k) e₂

end Ring

end AdditionalLemmas.CircleCore

end
