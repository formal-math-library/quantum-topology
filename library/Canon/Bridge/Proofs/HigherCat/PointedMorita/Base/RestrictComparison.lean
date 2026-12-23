import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.OnePlace
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.VertexPower
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomSquare
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.LastIndex
import Canon.Lemmas.InfinityCat.KanFibrewise

/-!
# The pinned space and the step in the first direction

Fix the indices after the second at `⦋0⦌`.  The step in the first direction then keeps, with the
points of a level, vertices in the space of objects of level `(0, …, 0)` and paths to them; the
pinned space keeps marks, which are the points of that space, and paths to them.  So the pinned
space maps to the step, compatibly with forgetting both, and every path component of a level
`(1, 0)` of the step is the image of a pinned edge with any start mark in the component of its
start.

## Main definitions and results

* `HigherCat.Bridge.pinnedRestrict`
* `HigherCat.Bridge.exists_pinnedRestrict_lift`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat.Bridge

/-- The zero multi-index at the zero simplex followed by zeros. -/
def zeroToPlace (n : ℕ) : zeroIndex (n + 1) ⟶ (onePlace n).obj ⦋0⦌ :=
  fun _ => SimplexCategory.const _ _ 0

/-- Multi-indices have one map to the zero simplex followed by zeros. -/
theorem onePlace_hom_ext {n : ℕ} {k : Fin (n + 1) → SimplexCategory}
    (f g : k ⟶ (onePlace n).obj ⦋0⦌) : f = g :=
  funext fun i => by
    induction i using Fin.cases <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

variable {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))

/-- The marks as points of level `(0, …, 0)`. -/
noncomputable def markToZero :
    discrete.obj (levelPoint ((onePlaceEach n).obj S) 0) ⟶
      (S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1))) :=
  discreteVertexMap id ≫ (S.obj (op ⦋0⦌)).map (zeroToPlace n).op

/-- The marks as points of level `(0, …, 0)` give the marks of the pinned space. -/
theorem markToZero_comp_toZero (b : SimplexCategoryᵒᵖ) :
    markToZero S ≫ (S.obj (op ⦋0⦌)).map (toZero ((onePlace n).obj b.unop)).op =
      (pointsMap (((onePlaceEach n).obj S) _⦋0⦌)).app b := by
  show (discreteVertexMap id ≫ _) ≫ _ = discreteVertexMap id ≫
    (S.obj (op ⦋0⦌)).map ((onePlace n).map (SimplexCategory.const b.unop ⦋0⦌ 0)).op
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp]
  exact congrArg (fun t : (onePlace n).obj b.unop ⟶ (onePlace n).obj ⦋0⦌ =>
    discreteVertexMap id ≫ (S.obj (op ⦋0⦌)).map t.op) (onePlace_hom_ext _ _)

/-- At a level, the map from the pinned space to the step. -/
noncomputable def pinnedRestrictLevel (a b : SimplexCategoryᵒᵖ) :
    ((pinned ((onePlaceEach n).obj S)).obj a).obj b ⟶
      (((onePlaceEach n).obj ((restrictObjects (n + 1)).obj S)).obj a).obj b :=
  hoPullback.map (f := (((vertexLeg ((onePlaceEach n).obj S)).app a).app b))
    (g := ((markLeg ((onePlaceEach n).obj S)).app a).app b)
    (f' := (((vertexMaps (n + 1)).app S).app a).app ((onePlace n).op.obj b))
    (g' := (vertexPower.obj a).map
      ((S.obj (op ⦋0⦌)).map (toZero ((onePlace n).obj b.unop)).op))
    (𝟙 _) ((vertexPower.obj a).map (markToZero S)) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans ((congrArg (vertexPower.obj a).map
      (markToZero_comp_toZero S b)).symm.trans ((vertexPower.obj a).map_comp _ _)))

/-- The map from the pinned space to the step. -/
noncomputable def pinnedRestrict :
    pinned ((onePlaceEach n).obj S) ⟶ (onePlaceEach n).obj ((restrictObjects (n + 1)).obj S) where
  app a :=
    { app := pinnedRestrictLevel S a
      naturality := fun b b' β => by
        unfold pinnedRestrictLevel
        obtain ⟨_, _, h⟩ := restrictObjects_obj_map_eq S a ((onePlace n).op.map β)
        exact hoPullback_map_square (hx := (((vertexLeg _).app a).naturality β).symm)
          (hy := (((markLeg _).app a).naturality β).symm) rfl h _ _ _ _
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          (((vertexPower.obj a).map_comp _ _).symm.trans ((congrArg (vertexPower.obj a).map
            ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
              ((vertexPower.obj a).map_comp _ _)))
          ((Category.comp_id _).trans (Category.id_comp _).symm) }
  naturality a a' α := NatTrans.ext (funext fun b => by
    simp only [NatTrans.comp_app, pinnedRestrictLevel]
    obtain ⟨_, _, h⟩ := restrictObjects_obj_map_app_eq S α ((onePlace n).op.obj b)
    exact hoPullback_map_square
      (hx := (congrArg (fun t => NatTrans.app t b)
        ((vertexLeg ((onePlaceEach n).obj S)).naturality α)).symm)
      (hy := (congrArg (fun t => NatTrans.app t b)
        ((markLeg ((onePlaceEach n).obj S)).naturality α)).symm) rfl h _ _ _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((vertexPower.map α).naturality _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- A point of a homotopy fibre product moves to one whose second component comes from a given
point in the component of its own. -/
theorem exists_hoPullback_point_of_π₀_eq {A B B' C : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex C] {f : A ⟶ C} {g : B ⟶ C} {g' : B' ⟶ C} (β : B' ⟶ B)
    (hβ : g' ≫ 𝟙 C = β ≫ g) (P : (hoPullback f g) _⦋0⦌) (b : B' _⦋0⦌)
    (e : SSet.π₀.mk ((hoPullback.snd f g).app (op ⦋0⦌) P) =
      SSet.π₀.mk (β.app (op ⦋0⦌) b)) :
    ∃ p : (hoPullback f g') _⦋0⦌, (hoPullback.snd f g').app (op ⦋0⦌) p = b ∧
      SSet.π₀.mk ((hoPullback.map (𝟙 A) β (𝟙 C) ((Category.comp_id f).trans
        (Category.id_comp f).symm) hβ).app (op ⦋0⦌) p) = SSet.π₀.mk P := by
  have : Fibration (hoPullback.snd f g) := fibration_hoPullback_snd f g
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq B e
  obtain ⟨Γ, hΓ₁, hΓ⟩ := InfinityCat.exists_edge_of_fibration (hoPullback.snd f g) P γ.edge
    γ.src_eq
  let P' : (hoPullback f g) _⦋0⦌ := (hoPullback f g).δ 0 Γ
  let φ : Δ[0] ⟶ hoPullback f g := SSet.yonedaEquiv.symm P'
  have hs : φ ≫ hoPullback.snd f g = SSet.const b ≫ β := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom ((hoPullback.snd f g).naturality
      (SimplexCategory.δ (0 : Fin 2)).op) Γ).trans ((congrArg (B.δ 0) hΓ).trans γ.tgt_eq)
  have hg : g' = β ≫ g := (Category.comp_id g').symm.trans hβ
  let T : Δ[0] ⟶ hoPullback f g' := hoPullback.mk (φ ≫ hoPullback.fst f g) (SSet.const b)
    (φ ≫ hoPullback.path f g) (by rw [Category.assoc, hoPullback.condition₀, Category.assoc])
    (by rw [hg, ← Category.assoc, ← hs, Category.assoc, hoPullback.condition₁, Category.assoc])
  refine ⟨SSet.yonedaEquiv T, (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (hoPullback.mk_snd _ _ _ _ _)).trans (SSet.yonedaEquiv_const _)), ?_⟩
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    (SSet.π₀.sound (SSet.Edge.mk (X := hoPullback f g) Γ hΓ₁ rfl)).symm
  refine ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)).trans
    (Equiv.apply_symm_apply SSet.yonedaEquiv P')
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [T, φ]
  · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc]
    exact hs.symm
  · simp [T, φ]

/-- The marks as points of level `(0, …, 0)`, undone. -/
theorem markToZero_app_map_toZero (x : ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) _⦋0⦌) :
    (markToZero S).app (op ⦋0⦌)
      (((S.obj (op ⦋0⦌)).map (toZero ((onePlace n).obj ⦋0⦌)).op).app (op ⦋0⦌) x) = x := by
  refine (congrArg (((S.obj (op ⦋0⦌)).map (zeroToPlace n).op).app (op ⦋0⦌))
    (discreteVertexMap_app_zero id _)).trans ?_
  show (((S.obj (op ⦋0⦌)).map _ ≫ (S.obj (op ⦋0⦌)).map _).app (op ⦋0⦌)) x = x
  rw [← CategoryTheory.Functor.map_comp, ← op_comp,
    show zeroToPlace n ≫ toZero ((onePlace n).obj ⦋0⦌) = 𝟙 _ from hom_zeroIndex_ext _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- A path component of a level `(1, 0)` of the step is the image of a pinned edge with any start
mark in the component of its start. -/
theorem exists_pinnedRestrict_lift (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (P : levelPoint ((onePlaceEach n).obj ((restrictObjects (n + 1)).obj S)) 1)
    (m : levelPoint ((onePlaceEach n).obj S) 0)
    (hm : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))
      (mapPoint ((onePlaceEach n).map ((restrictObjectsι (n + 1)).app S)) P)) = SSet.π₀.mk m) :
    ∃ p : levelPoint (pinned ((onePlaceEach n).obj S)) 1, marksOf p 0 = m ∧
      SSet.π₀.mk (mapPoint (pinnedRestrict S) p) = SSet.π₀.mk P := by
  let a₁ : SimplexCategoryᵒᵖ := op ⦋1⦌
  let K := (onePlace n).op.obj (op ⦋0⦌)
  have := hS a₁ K
  have := hS (op ⦋0⦌) K
  have := hS (op ⦋0⦌) (op (zeroIndex (n + 1)))
  have := kanComplex_vertexPower a₁ ((S.obj (op ⦋0⦌)).obj K)
  have := kanComplex_vertexPower a₁ ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1))))
  let f : (S.obj a₁).obj K ⟶ (vertexPower.obj a₁).obj ((S.obj (op ⦋0⦌)).obj K) :=
    (((vertexMaps (n + 1)).app S).app a₁).app K
  let g := (vertexPower.obj a₁).map ((S.obj (op ⦋0⦌)).map (toZero K.unop).op)
  let P₀ : (hoPullback f g) _⦋0⦌ := P
  let q := (hoPullback.snd f g).app (op ⦋0⦌) P₀
  let back : _ → levelPoint ((onePlaceEach n).obj S) 0 :=
    ((S.obj (op ⦋0⦌)).map (toZero K.unop).op).app (op ⦋0⦌)
  have forth : ∀ x : levelPoint ((onePlaceEach n).obj S) 0, (markToZero S).app (op ⦋0⦌) x =
      ((S.obj (op ⦋0⦌)).map (zeroToPlace n).op).app (op ⦋0⦌) x := fun x =>
    congrArg (((S.obj (op ⦋0⦌)).map (zeroToPlace n).op).app (op ⦋0⦌))
      (discreteVertexMap_app_zero id x)
  have e₀ : SSet.π₀.mk (q (0 : Fin 2)) = SSet.π₀.mk ((markToZero S).app (op ⦋0⦌) m) := by
    rw [← markToZero_app_map_toZero S (q (0 : Fin 2)), forth, forth]
    exact π₀_mk_app_eq ((S.obj (op ⦋0⦌)).map (zeroToPlace n).op)
      ((π₀_mk_app_eq (vertexPower.π a₁ _ (0 : Fin 2))
        (hoPullback.π₀_mk_app_fst_eq f g P₀)).symm.trans hm)
  obtain ⟨p, hp, he⟩ := exists_hoPullback_point_of_π₀_eq (f := f)
    (g' := (((markLeg ((onePlaceEach n).obj S)).app a₁).app (op ⦋0⦌)))
    ((vertexPower.obj a₁).map (markToZero S))
    ((Category.comp_id _).trans ((congrArg (vertexPower.obj a₁).map
      (markToZero_comp_toZero S (op ⦋0⦌))).symm.trans ((vertexPower.obj a₁).map_comp _ _)))
    P₀ ![m, back (q (1 : Fin 2))] (π₀_vertexPower_one_eq fun v => by
      fin_cases v
      · exact e₀
      · exact congrArg SSet.π₀.mk (markToZero_app_map_toZero S _).symm)
  exact ⟨p, congrFun hp 0, he⟩

end HigherCat.Bridge
