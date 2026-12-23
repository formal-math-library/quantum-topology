/-
The source of the disc is the unit.
-/
import Canon.HigherFusion.GappedBoundary.DiscLoop
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan

/-!
# The source of the disc

The disc is a 1-morphism from an empty 1-manifold.  An empty manifold comes from the bordisms with
no component: when its component is forgotten and an empty one is added nothing has changed.

## Main statements

* `FurtherProofs.TVRT.exists_isEquivalentObj_source_boundingDiscLoop`: the source of the disc is
  the image of an object over `⟨0⟩`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord HigherFusion
open FurtherTheory.FusionLoops.HigherCat

noncomputable section

namespace FurtherProofs.TVRT

universe u

/-- A vertex of a homotopy fibre product goes to the vertex of its images. -/
private theorem exists_map_app_mk {A B C A' B' C' : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'}
    {g' : B' ⟶ C'} {α : A ⟶ A'} {β : B ⟶ B'} {γ : C ⟶ C'} (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') {a : Δ[0] ⟶ A} {b : Δ[0] ⟶ B} {p : Δ[1] ⟶ C} {h₀ h₁} {a' : Δ[0] ⟶ A'}
    {b' : Δ[0] ⟶ B'} {p' : Δ[1] ⟶ C'} (ha : a ≫ α = a') (hb : b ≫ β = b') (hp : p ≫ γ = p') :
    ∃ h₀' h₁', (hoPullback.map α β γ hf hg).app (op ⦋0⦌)
        (SSet.yonedaEquiv (hoPullback.mk a b (pathSpace.ofHom p) h₀ h₁)) =
      SSet.yonedaEquiv (hoPullback.mk a' b' (pathSpace.ofHom p') h₀' h₁') := by
  subst ha hb hp
  rw [← pathSpace.ofHom_map]
  exact ⟨_, _, (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _))⟩

/-- An arrow with paths from its ends goes to its image with the images of the paths. -/
private theorem exists_homSpaceMapOfEq_app_mk {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    {K : (Fin n → SimplexCategory)ᵒᵖ} {a : ((X.curry _⦋1⦌).obj K) _⦋0⦌}
    {p q : Δ[1] ⟶ (X.curry _⦋0⦌).obj K} {h₀ h₁} {a' : ((Y.curry _⦋1⦌).obj K) _⦋0⦌}
    {p' q' : Δ[1] ⟶ (Y.curry _⦋0⦌).obj K}
    (ha : (((curryMap f).app (op ⦋1⦌)).app K).app (op ⦋0⦌) a = a')
    (hp : p ≫ ((curryMap f).app (op ⦋0⦌)).app K = p')
    (hq : q ≫ ((curryMap f).app (op ⦋0⦌)).app K = q') :
    ∃ h₀' h₁', ((homSpaceMapOfEq f hx hy).app K).app (op ⦋0⦌)
        (SSet.yonedaEquiv (hoPullback.mk (SSet.const a) (𝟙 Δ[0]) (pathSpace.ofHom (lift p q))
          h₀ h₁)) =
      SSet.yonedaEquiv (hoPullback.mk (SSet.const a') (𝟙 Δ[0]) (pathSpace.ofHom (lift p' q'))
        h₀' h₁') := by
  subst ha hp hq hx hy
  have h : lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
      (curryMap f).app (op ⦋1⦌) ≫ lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp
  have h' : lift (X.objPoint x) (X.objPoint y) ≫
        ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
      𝟙 _ ≫ lift (Y.objPoint (objMap f x)) (Y.objPoint (objMap f y)) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  exact exists_map_app_mk (NatTrans.congr_app h K) (NatTrans.congr_app h' K) (SSet.const_comp _ _)
    (Category.comp_id _) (lift_map _ _ _ _)

/-- The morphism from `⟨1⟩` to `⟨0⟩`, which forgets the component. -/
private def forgetHom : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) :=
  InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }

/-- The operator that selects the source of a 1-morphism. -/
private def sourceHom : zeroIndex 2 ⟶ loopArrowLevel :=
  Fin.cases (motive := fun i => zeroIndex 2 i ⟶ loopArrowLevel i)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Fin.cases (𝟙 ⦋0⦌) fun i => i.elim0)

/-- The disc has no points over the interval of its source. -/
private theorem source_discVertex_eq_empty :
    ((((PBordFrGamma 3 3).obj (1 : ℕ)).map ((consFunctor 2).map ((𝟙 ⦋1⦌, sourceHom) :
      (⦋1⦌, zeroIndex 2) ⟶ (⦋1⦌, loopArrowLevel))).op).app (op ⦋0⦌) discVertex).1.2 =
        fun _ => ∅ := by
  funext β
  obtain rfl : β = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨⟨hz, -⟩, hbox⟩
  obtain ⟨x, v, hx, -, rfl⟩ := (mem_graphInf_planarStrSimplex _ _ _ _ z).1 hz
  have h : x.2.1 1 < -1 := (hbox 1).2
  have h' : circleHeight (x.1 0, x.2.1 0) = x.2.1 1 := hx.1
  unfold circleHeight at h'
  nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.2.1 0 - 1 / 2)]

/-- **The source of the disc**, an empty 1-manifold, is the image of an object over `⟨0⟩`. -/
theorem exists_isEquivalentObj_source_boundingDiscLoop (s : zeroIndex 2 ⟶ loopArrowLevel)
    (hs : s 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
    ∃ e : ((framedBordLoop.{u}).obj (0 : ℕ)).Obj,
      IsEquivalentObj ((framedBordLoop.{u}).obj (1 : ℕ))
        (objMap ((framedBordLoop.{u}).map (SegalGamma.unitHom (1 : ℕ))) e)
        ((((framedBordLoop.{u}).obj (1 : ℕ)).map s.op).app (op ⦋0⦌) boundingDiscLoop.{u}) := by
  obtain rfl : s = sourceHom := by
    funext i
    fin_cases i
    · exact hs
    · exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) inferInstance _ _
  suffices ∃ e, objMap ((framedBordLoop.{u}).map (SegalGamma.unitHom (1 : ℕ))) e =
      (((framedBordLoop.{u}).obj (1 : ℕ)).map sourceHom.op).app (op ⦋0⦌) boundingDiscLoop.{u} by
    obtain ⟨e, he⟩ := this
    exact ⟨e, he ▸ IsEquivalentObj.refl _ _⟩
  let X := (framedBordThree.{u}).obj (1 : ℕ)
  let G := (framedBordThree.{u}).map forgetHom
  let U := (framedBordThree.{u}).map (SegalGamma.unitHom (1 : ℕ))
  -- the source is its cell with two paths
  let q := ((X.curry _⦋1⦌).map sourceHom.op).app (op ⦋0⦌) (ULift.up discVertex)
  let r : Fin 2 → (Δ[1] ⟶ (X.curry _⦋0⦌).obj (op (zeroIndex 2))) := fun j =>
    emptyFacePath.{u} (faceAt j discVertex).1.1 ≫ (X.curry _⦋0⦌).map sourceHom.op
  obtain ⟨h₀, h₁, h⟩ : ∃ h₀ h₁, (((framedBordLoop.{u}).obj (1 : ℕ)).map sourceHom.op).app (op ⦋0⦌)
      boundingDiscLoop.{u} = SSet.yonedaEquiv (hoPullback.mk (SSet.const q) (𝟙 Δ[0])
        (pathSpace.ofHom (lift (r 0) (r 1))) h₀ h₁) :=
    exists_map_app_mk (NatTrans.naturality _ _).symm (NatTrans.naturality _ _).symm
      (SSet.const_comp _ _) (Category.comp_id _) (lift_map _ _ _ _)
  -- none of them changes when an empty component is taken for theirs
  have hq : (((curryMap U).app (op ⦋1⦌)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      ((((curryMap G).app (op ⦋1⦌)).app (op (zeroIndex 2))).app (op ⦋0⦌) q) = q := by
    refine congrArg ULift.up (Subtype.ext (Prod.ext rfl (Eq.trans (funext fun β =>
      Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_) source_discVertex_eq_empty.symm)))
    exact (Set.mem_iUnion.1 hz).choose.elim0
  have hr : ∀ j, (r j ≫ ((curryMap G).app (op ⦋0⦌)).app (op (zeroIndex 2))) ≫
      ((curryMap U).app (op ⦋0⦌)).app (op (zeroIndex 2)) = r j := by
    intro j
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (SSet.yonedaEquiv_comp _ _)).trans ?_))
    rw [show SSet.yonedaEquiv (r j) = ((X.curry _⦋0⦌).map sourceHom.op).app (op ⦋1⦌)
      (emptyFaceEdge (faceAt j discVertex).1.1) from (SSet.yonedaEquiv_comp _ _).trans
        (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _))]
    refine congrArg ULift.up (Subtype.ext (Prod.ext rfl (funext fun β =>
      (Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_).trans (Set.empty_inter _).symm)))
    exact (Set.mem_iUnion.1 hz).choose.elim0
  obtain ⟨h₀', h₁', h'⟩ := exists_homSpaceMapOfEq_app_mk G
    (objMap_map_gammaBase framedBordThree.{u} emptyBordBase forgetHom)
    (objMap_map_gammaBase framedBordThree.{u} emptyBordBase forgetHom) (h₀ := h₀) (h₁ := h₁)
    rfl rfl rfl
  obtain ⟨_, _, h''⟩ := exists_homSpaceMapOfEq_app_mk U
    (objMap_map_gammaBase framedBordThree.{u} emptyBordBase (SegalGamma.unitHom (1 : ℕ)))
    (objMap_map_gammaBase framedBordThree.{u} emptyBordBase (SegalGamma.unitHom (1 : ℕ)))
    (h₀ := h₀') (h₁ := h₁') hq (hr 0) (hr 1)
  exact ⟨objMap ((framedBordLoop.{u}).map forgetHom) _, ((congrArg _ h').trans h'').trans h.symm⟩

end FurtherProofs.TVRT
