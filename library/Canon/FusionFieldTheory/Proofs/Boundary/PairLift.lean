/-
Pairs over given objects reached by given 1-morphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.FusionFieldTheory.Proofs.Boundary.ModelTriples
import Canon.FusionFieldTheory.Proofs.Boundary.PairEdges
import Canon.FusionFieldTheory.Proofs.Boundary.PathPairs
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent

/-!
# Pairs over given objects reached by given 1-morphisms

In the model of a target an object over two labels whose components and fold are named up to
invertible 1-morphisms, over one object over no labels, is equivalent to a tensor of exactly the
named objects, by an invertible 1-morphism lying over the given ones.

## Main results

* `FusionFieldTheory.Boundary.exists_pair_arrow`: arrows that move the fold alone.
* `FusionFieldTheory.Boundary.exists_pairLift`: tensors over named components.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open scoped Bicategory
open CobordismGeneral.Algebras (markObj markIndex_hom_ext markIndexHom)

universe u

noncomputable section

namespace FusionFieldTheory.Boundary

section Levels

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map of the levels in the first direction of a map. -/
abbrev sliceMap (F : X ⟶ Y) : X.zeroSlice ⟶ Y.zeroSlice :=
  Functor.whiskerRight (curryMap F) ((evaluation _ _).obj (op (zeroIndex n)))

/-- An object is determined by its point of the first level. -/
theorem injective_objZero : Function.Injective X.objZero := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  refine Function.LeftInverse.injective (g := (X.map g.op).app (op ⦋0⦌)) fun x => ?_
  change ((X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
    X.map g.op).app (op ⦋0⦌)) x = x
  rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, X.map_id]
  rfl

/-- The point of the image of an object is the image of its point. -/
theorem sliceMap_objZero (F : X ⟶ Y) (x : X.Obj) :
    ((sliceMap F).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) = Y.objZero (objMap F x) :=
  congrArg (fun g => g.app (op ⦋0⦌) x)
    (F.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)

/-- The image of the arrow of a degenerate edge with paths is that of the images. -/
theorem objMap_pointArrow_σ (F : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap F x = x')
    (hy : objMap F y = y') {v : (X.zeroSlice _⦋0⦌) _⦋0⦌} {v' : (Y.zeroSlice _⦋0⦌) _⦋0⦌}
    (hv : ((sliceMap F).app (op ⦋0⦌)).app (op ⦋0⦌) v = v') {p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    {p' q' : Δ[1] ⟶ Y.zeroSlice _⦋0⦌} (hp : p ≫ (sliceMap F).app (op ⦋0⦌) = p')
    (hq : q ≫ (sliceMap F).app (op ⦋0⦌) = q')
    (hp₀ : intervalVertex 0 ≫ p =
      SSet.const (edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq₀ : intervalVertex 0 ≫ q =
      SSet.const (edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (hp₀' : intervalVertex 0 ≫ p' =
      SSet.const (edgeSource Y.zeroSlice ((Y.zeroSlice.σ 0).app (op ⦋0⦌) v')))
    (hp₁' : intervalVertex 1 ≫ p' = SSet.const (Y.objZero x'))
    (hq₀' : intervalVertex 0 ≫ q' =
      SSet.const (edgeTarget Y.zeroSlice ((Y.zeroSlice.σ 0).app (op ⦋0⦌) v')))
    (hq₁' : intervalVertex 1 ≫ q' = SSet.const (Y.objZero y')) :
    objMap (homSpaceMapOfEq F hx hy)
        (pointArrow (mapSpace.pathPoint X.zeroSlice _ p q hp₀ hp₁ hq₀ hq₁)) =
      pointArrow (mapSpace.pathPoint Y.zeroSlice _ p' q' hp₀' hp₁' hq₀' hq₁') := by
  subst hx hy hv hp hq
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map, mapSpace.pathPoint]
  erw [hoPullback.mk_map]
  refine hoPullback.mk_congr _ _ ((SSet.const_comp _ _).trans (congrArg SSet.const
    (congrArg (fun g => g.app (op ⦋0⦌) v) ((sliceMap F).naturality (SimplexCategory.σ 0).op))))
    (Category.comp_id _) ?_
  refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
  exact lift_map _ _ _ _

/-- The image of the arrow of a degenerate edge with paths is the identity when the image paths
are two sides of a triangle over the constant path at the image object. -/
theorem homMk_objMap_pointArrow_eq_id (F : X ⟶ Y) {x y : X.Obj} {x' : Y.Obj}
    (hx : objMap F x = x') (hy : objMap F y = x') (v : (X.zeroSlice _⦋0⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p =
      SSet.const (edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq₀ : intervalVertex 0 ≫ q =
      SSet.const (edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (h : ∃ R : (Y.zeroSlice _⦋0⦌) _⦋2⦌,
      (Y.zeroSlice _⦋0⦌).δ 2 R = ((sliceMap F).app (op ⦋0⦌)).app _ (SSet.yonedaEquiv p) ∧
      (Y.zeroSlice _⦋0⦌).δ 1 R = ((sliceMap F).app (op ⦋0⦌)).app _ (SSet.yonedaEquiv q) ∧
      (Y.zeroSlice _⦋0⦌).δ 0 R = (Y.zeroSlice _⦋0⦌).σ 0
        (((sliceMap F).app (op ⦋0⦌)).app _ (X.objZero x))) :
    hoCat.homMk (objMap (homSpaceMapOfEq F hx hy)
        (pointArrow (mapSpace.pathPoint X.zeroSlice _ p q hp₀ hp₁ hq₀ hq₁))) =
      𝟙 (hoCat.mk x') := by
  obtain ⟨R, hR₂, hR₁, hR₀⟩ := h
  let f := (sliceMap F).app (op ⦋0⦌)
  have ends : ∀ {i : Fin 2} {r : Δ[1] ⟶ X.zeroSlice _⦋0⦌} {c : (X.zeroSlice _⦋0⦌) _⦋0⦌}
      {d : (Y.zeroSlice _⦋0⦌) _⦋0⦌}, intervalVertex i ≫ r = SSet.const c →
        f.app (op ⦋0⦌) c = d → intervalVertex i ≫ r ≫ f = SSet.const d := fun h e => by
    rw [reassoc_of% h, SSet.const_comp, e]
  have hs := (congrArg (fun a => f.app (op ⦋0⦌) a) (mapSpace.edgeSource_σ X.zeroSlice v)).trans
    (mapSpace.edgeSource_σ Y.zeroSlice (f.app (op ⦋0⦌) v)).symm
  have ht := (congrArg (fun a => f.app (op ⦋0⦌) a) (mapSpace.edgeTarget_σ X.zeroSlice v)).trans
    (mapSpace.edgeTarget_σ Y.zeroSlice (f.app (op ⦋0⦌) v)).symm
  have hx' := (sliceMap_objZero F x).trans (congrArg Y.objZero hx)
  rw [objMap_pointArrow_σ F hx hy rfl rfl rfl hp₀ hp₁ hq₀ hq₁ (ends hp₀ hs) (ends hp₁ hx')
    (ends hq₀ ht) (ends hq₁ ((sliceMap_objZero F y).trans (congrArg Y.objZero hy)))]
  refine homMk_pathPoint_eq_id (SSet.yonedaEquiv.symm R) _ _ ?_ ?_ ?_ _ _ _ _
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hR₂, ← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hR₀, hx']
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans ?_)
    rw [SimplicialObject.σ, SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]
    rfl
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hR₁, ← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply]

end Levels

section Model

open CobordismLow.Local (model Index IsTarget)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}

/-- The index of the first levels. -/
abbrev levelIndex : Fin 2 → SimplexCategory := (consFunctor 1).obj (⦋0⦌, zeroIndex 1)

/-- The values of the model in a number of labels. -/
abbrev modelSpace (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : SegalGamma) :
    NUpleSimplicialSpace.{0} 2 :=
  (Functor.curry.obj (model C)).obj m

/-- The map of the values of the model of a map of labels. -/
abbrev modelMap (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) {m m' : SegalGamma} (g : m ⟶ m') :
    modelSpace C m ⟶ modelSpace C m' :=
  (Functor.curry.obj (model C)).map g

include hM in
/-- **Arrows that move the fold alone.** An isomorphism from the fold of an object over two labels,
over its object over no labels, is the fold of an isomorphism out of it whose two components are
identities. -/
theorem exists_pair_arrow (hT : IsTarget C) {q : (modelSpace C twoLabel).Obj}
    {z : (modelSpace C oneLabel).Obj}
    (hz : objMap (modelMap C (gammaToZero 1)) z = objMap (modelMap C (gammaToZero 2)) q)
    (φ : hoCat.mk (objMap (modelMap C gammaFold) q) ⟶ hoCat.mk z) [IsIso φ] :
    ∃ (w : (modelSpace C twoLabel).Obj) (a : ((modelSpace C twoLabel).homSpace q w).Obj)
      (h₀ : objMap (modelMap C fstLabel) w = objMap (modelMap C fstLabel) q)
      (h₁ : objMap (modelMap C sndLabel) w = objMap (modelMap C sndLabel) q)
      (h₂ : objMap (modelMap C gammaFold) w = z),
      IsIso (hoCat.homMk a) ∧
        hoCat.homMk (objMap (homSpaceMapOfEq (modelMap C fstLabel) rfl h₀) a) = 𝟙 _ ∧
        hoCat.homMk (objMap (homSpaceMapOfEq (modelMap C sndLabel) rfl h₁) a) = 𝟙 _ ∧
        hoCat.homMk (objMap (homSpaceMapOfEq (modelMap C gammaFold) rfl h₂) a) = φ := by
  let X₁ := modelSpace C oneLabel
  let X₂ := modelSpace C twoLabel
  let Z₁ : SSet.{0} := (model C).obj (Index.mk 1 levelIndex)
  let Z₂ : SSet.{0} := (model C).obj (Index.mk 2 levelIndex)
  let π : Fin 3 → (Z₂ ⟶ Z₁) := fun i =>
    (model C).map ((pairLabels i, 𝟙 _) : Index.mk 2 levelIndex ⟶ Index.mk 1 levelIndex)
  have hS : arrowClass (hM.2 oneLabel) φ =
      SSet.π₀.mk ((X₁.zeroSlice.σ 0).app (op ⦋0⦌) (X₁.objZero z)) := by
    rw [← arrowClass_id (hM.2 oneLabel) z, ← IsIso.inv_hom_id φ, arrowClass_comp_left]
  obtain ⟨P, Q, hP₀, hP₁, hQ₀, hQ₁, hφ⟩ := exists_pathPoint_eq (hM.2 oneLabel) φ hS
  let v : Z₁ _⦋0⦌ := X₁.objZero z
  let q₀ : Z₂ _⦋0⦌ := X₂.objZero q
  let P' : Z₁ _⦋1⦌ := SSet.yonedaEquiv P
  let Q' : Z₁ _⦋1⦌ := SSet.yonedaEquiv Q
  have hP'₁ : Z₁.δ 1 P' = v := ((edgeOfEndpoints P hP₀ hP₁).src_eq).trans
    ((SSet.yonedaEquiv_const _).trans (mapSpace.edgeSource_σ X₁.zeroSlice v))
  have hP'₀ : Z₁.δ 0 P' = (π 2).app _ q₀ := ((edgeOfEndpoints P hP₀ hP₁).tgt_eq).trans
    ((SSet.yonedaEquiv_const _).trans (sliceMap_objZero (modelMap C gammaFold) q).symm)
  have hQ'₁ : Z₁.δ 1 Q' = v := ((edgeOfEndpoints Q hQ₀ hQ₁).src_eq).trans
    ((SSet.yonedaEquiv_const _).trans (mapSpace.edgeTarget_σ X₁.zeroSlice v))
  have hQ'₀ : Z₁.δ 0 Q' = v := ((edgeOfEndpoints Q hQ₀ hQ₁).tgt_eq).trans
    (SSet.yonedaEquiv_const _)
  obtain ⟨Γp, Γq, hΓp₀, hΓq₁, hΓp, hΓq, hR⟩ := exists_pair_paths (K := levelIndex) hT q₀ P' Q'
    hP'₀ (hQ'₁.trans hP'₁.symm)
    ((congrArg _ hQ'₀).trans ((sliceMap_objZero (modelMap C (gammaToZero 1)) z).trans
      ((congrArg _ hz).trans (sliceMap_objZero (modelMap C (gammaToZero 2)) q).symm)))
  obtain ⟨w, hw⟩ := objZero_surjective X₂ (Z₂.δ 0 Γq)
  let u : Z₂ _⦋0⦌ := Z₂.δ 1 Γp
  have hw' : ∀ i, (π i).app _ (X₂.objZero w) = Z₁.δ 0 ((π i).app _ Γq) := fun i =>
    (congrArg ((π i).app (op ⦋0⦌)) hw).trans (SSet.δ_naturality_apply (π i) 0 Γq)
  have hend : ∀ j : Fin 3, j ≠ 2 → (π j).app _ (X₂.objZero w) = (π j).app _ q₀ := by
    intro j hj
    obtain ⟨R, -, hR₁, hR₀⟩ := hR j hj
    refine (hw' j).trans ((congrArg (Z₁.δ 0) hR₁.symm).trans ?_)
    exact (SSet.δ_comp_δ_self_apply (S := Z₁) (i := (0 : Fin 2)) R).symm.trans
      ((congrArg (Z₁.δ 0) hR₀).trans (SSet.δ_comp_σ_self_apply (S := Z₁) 0 _))
  have h₀ : objMap (modelMap C fstLabel) w = objMap (modelMap C fstLabel) q :=
    injective_objZero ((sliceMap_objZero (modelMap C fstLabel) w).symm.trans
      ((hend 0 (by decide)).trans (sliceMap_objZero (modelMap C fstLabel) q)))
  have h₁ : objMap (modelMap C sndLabel) w = objMap (modelMap C sndLabel) q :=
    injective_objZero ((sliceMap_objZero (modelMap C sndLabel) w).symm.trans
      ((hend 1 (by decide)).trans (sliceMap_objZero (modelMap C sndLabel) q)))
  have h₂ : objMap (modelMap C gammaFold) w = z :=
    injective_objZero ((sliceMap_objZero (modelMap C gammaFold) w).symm.trans
      ((hw' 2).trans ((congrArg (Z₁.δ 0) hΓq).trans hQ'₀)))
  let p : Δ[1] ⟶ X₂.zeroSlice _⦋0⦌ := SSet.yonedaEquiv.symm Γp
  let p' : Δ[1] ⟶ X₂.zeroSlice _⦋0⦌ := SSet.yonedaEquiv.symm Γq
  have hp₀ : intervalVertex 0 ≫ p =
      SSet.const (edgeSource X₂.zeroSlice ((X₂.zeroSlice.σ 0).app (op ⦋0⦌) u)) :=
    (intervalVertex_zero_comp_edge (SSet.Edge.mk (X := Z₂) Γp rfl hΓp₀)).trans
      (congrArg SSet.const (mapSpace.edgeSource_σ X₂.zeroSlice u).symm)
  have hp₁ : intervalVertex 1 ≫ p = SSet.const (X₂.objZero q) :=
    intervalVertex_one_comp_edge (SSet.Edge.mk (X := Z₂) Γp rfl hΓp₀)
  have hq₀ : intervalVertex 0 ≫ p' =
      SSet.const (edgeTarget X₂.zeroSlice ((X₂.zeroSlice.σ 0).app (op ⦋0⦌) u)) :=
    (intervalVertex_zero_comp_edge (SSet.Edge.mk (X := Z₂) Γq hΓq₁ hw.symm)).trans
      (congrArg SSet.const (mapSpace.edgeTarget_σ X₂.zeroSlice u).symm)
  have hq₁ : intervalVertex 1 ≫ p' = SSet.const (X₂.objZero w) :=
    intervalVertex_one_comp_edge (SSet.Edge.mk (X := Z₂) Γq hΓq₁ hw.symm)
  refine ⟨w, pointArrow (mapSpace.pathPoint X₂.zeroSlice _ p p' hp₀ hp₁ hq₀ hq₁), h₀, h₁, h₂,
    isIso_homMk_pathPoint_σ (X := X₂) u p p' hp₀ hp₁ hq₀ hq₁, ?_, ?_, ?_⟩
  · exact homMk_objMap_pointArrow_eq_id (modelMap C fstLabel) rfl h₀ u p p' hp₀ hp₁ hq₀ hq₁
      (let ⟨R, e₂, e₁, e₀⟩ := hR 0 (by decide)
      ⟨R, e₂.trans (congrArg ((π 0).app (op ⦋1⦌)) (SSet.yonedaEquiv.apply_symm_apply Γp).symm),
        e₁.trans (congrArg ((π 0).app (op ⦋1⦌)) (SSet.yonedaEquiv.apply_symm_apply Γq).symm),
        e₀⟩)
  · exact homMk_objMap_pointArrow_eq_id (modelMap C sndLabel) rfl h₁ u p p' hp₀ hp₁ hq₀ hq₁
      (let ⟨R, e₂, e₁, e₀⟩ := hR 1 (by decide)
      ⟨R, e₂.trans (congrArg ((π 1).app (op ⦋1⦌)) (SSet.yonedaEquiv.apply_symm_apply Γp).symm),
        e₁.trans (congrArg ((π 1).app (op ⦋1⦌)) (SSet.yonedaEquiv.apply_symm_apply Γq).symm),
        e₀⟩)
  · refine (congrArg hoCat.homMk (objMap_pointArrow_σ (modelMap C gammaFold) rfl h₂ ?_ ?_ ?_
      hp₀ hp₁ hq₀ hq₁ hP₀ hP₁ hQ₀ hQ₁)).trans hφ
    · exact (SSet.δ_naturality_apply (π 2) 1 Γp).trans ((congrArg (Z₁.δ 1) hΓp).trans hP'₁)
    · exact (SSet.yonedaEquiv_symm_comp Γp (π 2)).trans
        ((congrArg SSet.yonedaEquiv.symm hΓp).trans (SSet.yonedaEquiv.symm_apply_apply P))
    · exact (SSet.yonedaEquiv_symm_comp Γq (π 2)).trans
        ((congrArg SSet.yonedaEquiv.symm hΓq).trans (SSet.yonedaEquiv.symm_apply_apply Q))

end Model

section Labels

open CobordismLow.Local (model)

/-- An arrow whose 1-morphism is invertible has an isomorphism for its class. -/
theorem isIso_homMk_of_isInvertible {X : NUpleSimplicialSpace.{0} 2}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {f : (X.homSpace x y).Obj}
    (h : IsInvertible (arr hX f)) : IsIso (hoCat.homMk f) := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := h
  obtain ⟨b, rfl⟩ := exists_arrFunctor_obj_eq hX y x g
  have key : ∀ {p q : X.Obj} (u : (X.homSpace p q).Obj) (v : (X.homSpace q p).Obj),
      Nonempty (arr hX u ≫ arr hX v ≅ 𝟙 (pt hX p)) → hoCat.homMk u ≫ hoCat.homMk v = 𝟙 _ := by
    rintro p q u v ⟨k⟩
    obtain ⟨c, hc, ⟨l⟩⟩ := exists_comp_arr_iso hX u v
    have m : arr hX c ≅ arr hX (X.idHom p) := l.symm ≪≫ k ≪≫ (arrIdIso hX p).symm
    refine hc.symm.trans (Eq.trans ?_ (hoCat.homMk_idHom p))
    exact (homMk_eq_iff hX).2 (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace hX p p) ((arrFunctor hX p p).preimageIso m))
  exact ⟨hoCat.homMk b, key f b ⟨i.symm⟩, key b f ⟨j⟩⟩

/-- Every object of the homotopy bicategory of the cells is the mark of an object. -/
theorem pt_surjective {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}
    (hX : IsCompleteNFoldSegal X) : Function.Surjective (pt hX) := fun a => by
  refine ⟨markObj X a.mark, congrArg MarkedBicat.mk ?_⟩
  change (X.map (markIndexHom n).op ≫
    X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op).app (op ⦋0⦌) a.mark = a.mark
  rw [← X.map_comp, ← op_comp, markIndex_hom_ext (toZero _ ≫ markIndexHom n) (𝟙 _), op_id,
    X.map_id]
  rfl

section General

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete A}

/-- The image of the object of an object is that of its image. -/
theorem labelMap_pt {m m' : SegalGamma} (g : m ⟶ m') (x : (A.obj m).Obj) :
    (labelMap hA g).obj (pt (hA.2 m) x) = pt (hA.2 m') (objMap (A.map g) x) :=
  congrArg MarkedBicat.mk (FusionFieldTheory.Dualizable.mapPoint_objMark (A.map g) x)

/-- The image of the 1-morphism of an arrow is that of its image. -/
theorem labelHom_arr {m m' : SegalGamma} (g : m ⟶ m') {x y : (A.obj m).Obj}
    {x' y' : (A.obj m').Obj} (hx : objMap (A.map g) x = x') (hy : objMap (A.map g) y = y')
    (a : ((A.obj m).homSpace x y).Obj) :
    (labelHom hA g ((labelMap_pt g x).trans (congrArg (pt (hA.2 m')) hx))
        ((labelMap_pt g y).trans (congrArg (pt (hA.2 m')) hy))).obj (arr (hA.2 m) a) =
      arr (hA.2 m') (objMap (homSpaceMapOfEq (A.map g) hx hy) a) :=
  MarkedArr.ext' ((edge_labelHom hA g _ _ _).trans
    (mapPoint_edge_arrFunctor (n := 0) (A.map g) hx hy (hA.2 m) (hA.2 m') a))

/-- An arrow whose image has the class of an identity is sent to an identity. -/
theorem nonempty_labelHom_arr_iso_id {m m' : SegalGamma} (g : m ⟶ m') {x y : (A.obj m).Obj}
    (h : objMap (A.map g) y = objMap (A.map g) x) (a : ((A.obj m).homSpace x y).Obj)
    (ha : hoCat.homMk (objMap (homSpaceMapOfEq (A.map g) rfl h) a) = 𝟙 _) :
    Nonempty ((labelHom hA g (labelMap_pt g x)
        ((labelMap_pt g y).trans (congrArg (pt (hA.2 m')) h))).obj (arr (hA.2 m) a) ≅ 𝟙 _) :=
  (nonempty_arr_iso (hA.2 m') (ha.trans (hoCat.homMk_idHom _).symm)).map
    fun i => eqToIso (labelHom_arr g rfl h a) ≪≫ i ≪≫ arrIdIso (hA.2 m') _

/-- An arrow whose image has the class of another is sent to an arrow isomorphic to it. -/
theorem nonempty_labelHom_arr_iso {m m' : SegalGamma} (g : m ⟶ m') {x y : (A.obj m).Obj}
    {z : (A.obj m').Obj} (h : objMap (A.map g) y = z) (a : ((A.obj m).homSpace x y).Obj)
    (f : ((A.obj m').homSpace (objMap (A.map g) x) z).Obj)
    (ha : hoCat.homMk (objMap (homSpaceMapOfEq (A.map g) rfl h) a) = hoCat.homMk f) :
    Nonempty ((labelHom hA g (labelMap_pt g x)
        ((labelMap_pt g y).trans (congrArg (pt (hA.2 m')) h))).obj (arr (hA.2 m) a) ≅
      arr (hA.2 m') f) :=
  (nonempty_arr_iso (hA.2 m') ha).map fun i => eqToIso (labelHom_arr g rfl h a) ≪≫ i

/-- If isomorphisms out of folds lift to ones that move the fold alone, then so do invertible
1-morphisms out of folds. -/
theorem exists_pair_of_arrowLift
    (lift : ∀ (q : (A.obj twoLabel).Obj) (z : (A.obj oneLabel).Obj),
      objMap (A.map (gammaToZero 1)) z = objMap (A.map (gammaToZero 2)) q →
      ∀ (φ : hoCat.mk (objMap (A.map gammaFold) q) ⟶ hoCat.mk z) [IsIso φ],
      ∃ (w : (A.obj twoLabel).Obj) (a : ((A.obj twoLabel).homSpace q w).Obj)
        (h₀ : objMap (A.map fstLabel) w = objMap (A.map fstLabel) q)
        (h₁ : objMap (A.map sndLabel) w = objMap (A.map sndLabel) q)
        (h₂ : objMap (A.map gammaFold) w = z),
        IsIso (hoCat.homMk a) ∧
          hoCat.homMk (objMap (homSpaceMapOfEq (A.map fstLabel) rfl h₀) a) = 𝟙 _ ∧
          hoCat.homMk (objMap (homSpaceMapOfEq (A.map sndLabel) rfl h₁) a) = 𝟙 _ ∧
          hoCat.homMk (objMap (homSpaceMapOfEq (A.map gammaFold) rfl h₂) a) = φ)
    {q : LabelBicat hA twoLabel} {z : LabelBicat hA oneLabel}
    (hz : (labelMap hA (gammaToZero 1)).obj z = (labelMap hA (gammaToZero 2)).obj q)
    {φ : (labelMap hA gammaFold).obj q ⟶ z} (hφ : IsInvertible φ) :
    ∃ (w : LabelBicat hA twoLabel)
      (h₀ : (labelMap hA fstLabel).obj w = (labelMap hA fstLabel).obj q)
      (h₁ : (labelMap hA sndLabel).obj w = (labelMap hA sndLabel).obj q)
      (h₂ : (labelMap hA gammaFold).obj w = z) (Ψ : q ⟶ w),
      IsInvertible Ψ ∧ Nonempty ((labelHom hA fstLabel rfl h₀).obj Ψ ≅ 𝟙 _) ∧
        Nonempty ((labelHom hA sndLabel rfl h₁).obj Ψ ≅ 𝟙 _) ∧
        Nonempty ((labelHom hA gammaFold rfl h₂).obj Ψ ≅ φ) := by
  obtain ⟨q, rfl⟩ : ∃ q', pt (hA.2 twoLabel) q' = q :=
    pt_surjective (hA.2 twoLabel) q
  obtain ⟨z, rfl⟩ : ∃ z', pt (hA.2 oneLabel) z' = z :=
    pt_surjective (hA.2 oneLabel) z
  have unrename : ∀ {g : twoLabel ⟶ oneLabel} {a : LabelBicat hA oneLabel}
      {w : LabelBicat hA twoLabel} (Ψ : pt (hA.2 twoLabel) q ⟶ w)
      (e : (labelMap hA g).obj (pt (hA.2 twoLabel) q) = a) (e' : (labelMap hA g).obj w = a),
      Nonempty ((labelHom hA g e e').obj Ψ ≅ 𝟙 a) →
        Nonempty ((labelHom hA g rfl (e'.trans e.symm)).obj Ψ ≅ 𝟙 _) := by
    intro g a w Ψ e e' h
    subst e
    exact h
  suffices h : ∀ {a : LabelBicat hA oneLabel}
      (e : (labelMap hA gammaFold).obj (pt (hA.2 twoLabel) q) = a) (φ : a ⟶ pt (hA.2 oneLabel) z),
      IsInvertible φ → ∃ (w : LabelBicat hA twoLabel) (h₀ : _) (h₁ : _)
        (h₂ : (labelMap hA gammaFold).obj w = pt (hA.2 oneLabel) z)
        (Ψ : pt (hA.2 twoLabel) q ⟶ w),
        IsInvertible Ψ ∧ Nonempty ((labelHom hA fstLabel rfl h₀).obj Ψ ≅ 𝟙 _) ∧
          Nonempty ((labelHom hA sndLabel rfl h₁).obj Ψ ≅ 𝟙 _) ∧
          Nonempty ((labelHom hA gammaFold e h₂).obj Ψ ≅ φ) from h rfl φ hφ
  intro a e φ hφ
  obtain rfl : a = pt (hA.2 oneLabel) (objMap (A.map gammaFold) q) :=
    e.symm.trans (labelMap_pt gammaFold q)
  obtain ⟨f, rfl⟩ := exists_arrFunctor_obj_eq (hA.2 oneLabel) _ _ φ
  have := isIso_homMk_of_isInvertible (hA.2 oneLabel) hφ
  have hz' : objMap (A.map (gammaToZero 1)) z = objMap (A.map (gammaToZero 2)) q :=
    (markObj_objMark _ _).symm.trans ((congrArg
      (fun t : LabelBicat hA noLabel => markObj (A.obj noLabel) t.mark)
      ((labelMap_pt (gammaToZero 1) z).symm.trans (hz.trans (labelMap_pt (gammaToZero 2) q)))).trans
        (markObj_objMark _ _))
  obtain ⟨w, b, e₀, e₁, e₂, hb, k₀, k₁, k₂⟩ := lift q z hz' (hoCat.homMk f)
  exact ⟨pt (hA.2 twoLabel) w, _, _, _, arr (hA.2 twoLabel) b,
    isInvertible_arr (hA.2 twoLabel) (@asIso _ _ _ _ _ hb) rfl,
    unrename _ _ _ (nonempty_labelHom_arr_iso_id fstLabel e₀ b k₀),
    unrename _ _ _ (nonempty_labelHom_arr_iso_id sndLabel e₁ b k₁),
    nonempty_labelHom_arr_iso gammaFold e₂ b f k₂⟩

end General

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}

/-- **Pairs that move the fold alone.** An invertible 1-morphism from the fold of an object over
two labels, over its object over no labels, is the fold of an invertible 1-morphism out of it
whose two components are identities. -/
theorem exists_pair_of_fold (hC : IsSymmetricMonoidalComplete C)
    {q : LabelBicat hM twoLabel} {z : LabelBicat hM oneLabel}
    (hz : (labelMap hM (gammaToZero 1)).obj z = (labelMap hM (gammaToZero 2)).obj q)
    {φ : (labelMap hM gammaFold).obj q ⟶ z} (hφ : IsInvertible φ) :
    ∃ (w : LabelBicat hM twoLabel)
      (h₀ : (labelMap hM fstLabel).obj w = (labelMap hM fstLabel).obj q)
      (h₁ : (labelMap hM sndLabel).obj w = (labelMap hM sndLabel).obj q)
      (h₂ : (labelMap hM gammaFold).obj w = z) (Ψ : q ⟶ w),
      IsInvertible Ψ ∧ Nonempty ((labelHom hM fstLabel rfl h₀).obj Ψ ≅ 𝟙 _) ∧
        Nonempty ((labelHom hM sndLabel rfl h₁).obj Ψ ≅ 𝟙 _) ∧
        Nonempty ((labelHom hM gammaFold rfl h₂).obj Ψ ≅ φ) :=
  exists_pair_of_arrowLift (A := Functor.curry.obj (model C))
    (fun _ _ hz φ _ => exists_pair_arrow (hM := hM)
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC) hz φ) hz hφ

/-- Two invertible 1-morphisms are the components of an invertible 1-morphism of pairs. -/
theorem exists_pair_hom {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hA : IsSymmetricMonoidalComplete A} {a b c a' b' c' : LabelBicat hA oneLabel}
    (v : TensorObj hA a b c) (v' : TensorObj hA a' b' c') {f : a ⟶ a'} {g : b ⟶ b'}
    (hf : IsInvertible f) (hg : IsInvertible g) :
    ∃ Θ : v.pair ⟶ v'.pair, IsInvertible Θ ∧
      Nonempty ((labelHom hA fstLabel v.fst_eq v'.fst_eq).obj Θ ≅ f) ∧
      Nonempty ((labelHom hA sndLabel v.snd_eq v'.snd_eq).obj Θ ≅ g) := by
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := hf
  obtain ⟨g', ⟨k⟩, ⟨l⟩⟩ := hg
  let F := TensorObj.pairFun v v'
  let G := TensorObj.pairFun v' v
  let e₁ := (CategoryTheory.Prod.fst _ _).mapIso (F.objObjPreimageIso (f, g))
  let e₂ := (CategoryTheory.Prod.snd _ _).mapIso (F.objObjPreimageIso (f, g))
  let d₁ := (CategoryTheory.Prod.fst _ _).mapIso (G.objObjPreimageIso (f', g'))
  let d₂ := (CategoryTheory.Prod.snd _ _).mapIso (G.objObjPreimageIso (f', g'))
  refine ⟨F.objPreimage (f, g), ⟨G.objPreimage (f', g'), ⟨?_⟩, ⟨?_⟩⟩, ⟨e₁⟩, ⟨e₂⟩⟩
  · exact (TensorObj.pairFun v v).preimageIso (Iso.prod
      (labelHomId hA fstLabel v.fst_eq ≪≫ i ≪≫ Bicategory.whiskerRightIso e₁.symm _ ≪≫
        Bicategory.whiskerLeftIso _ d₁.symm ≪≫
        ((labelHomCompNat hA fstLabel v.fst_eq v'.fst_eq v.fst_eq).app (_, _)).symm)
      (labelHomId hA sndLabel v.snd_eq ≪≫ k ≪≫ Bicategory.whiskerRightIso e₂.symm _ ≪≫
        Bicategory.whiskerLeftIso _ d₂.symm ≪≫
        ((labelHomCompNat hA sndLabel v.snd_eq v'.snd_eq v.snd_eq).app (_, _)).symm))
  · exact (TensorObj.pairFun v' v').preimageIso (Iso.prod
      ((labelHomCompNat hA fstLabel v'.fst_eq v.fst_eq v'.fst_eq).app (_, _) ≪≫
        Bicategory.whiskerRightIso d₁ _ ≪≫ Bicategory.whiskerLeftIso _ e₁ ≪≫ j ≪≫
        (labelHomId hA fstLabel v'.fst_eq).symm)
      ((labelHomCompNat hA sndLabel v'.snd_eq v.snd_eq v'.snd_eq).app (_, _) ≪≫
        Bicategory.whiskerRightIso d₂ _ ≪≫ Bicategory.whiskerLeftIso _ e₂ ≪≫ l ≪≫
        (labelHomId hA sndLabel v'.snd_eq).symm))

/-- **Pairs over named components.** An object over two labels with invertible 1-morphisms from
its components and its fold to three objects over one object over no labels is joined by an
invertible 1-morphism over these to a tensor of exactly those objects. -/
theorem exists_pairLift (hC : IsSymmetricMonoidalComplete C) {p : LabelBicat hM twoLabel}
    {x y z : LabelBicat hM oneLabel}
    (hy : (labelMap hM (gammaToZero 1)).obj y = (labelMap hM (gammaToZero 1)).obj x)
    (hz : (labelMap hM (gammaToZero 1)).obj z = (labelMap hM (gammaToZero 1)).obj x)
    {a : (labelMap hM fstLabel).obj p ⟶ x} {b : (labelMap hM sndLabel).obj p ⟶ y}
    {c : (labelMap hM gammaFold).obj p ⟶ z} (ha : IsInvertible a) (hb : IsInvertible b)
    (hc : IsInvertible c) :
    ∃ (w : TensorObj hM x y z) (Θ : p ⟶ w.pair), IsInvertible Θ ∧
      Nonempty ((labelHom hM fstLabel rfl w.fst_eq).obj Θ ≅ a) ∧
      Nonempty ((labelHom hM sndLabel rfl w.snd_eq).obj Θ ≅ b) ∧
      Nonempty ((labelHom hM gammaFold rfl w.fold_eq).obj Θ ≅ c) := by
  obtain ⟨q, hq₀, hq₁⟩ := exists_pair_of_objects (hM := hM) hC hy.symm
  subst hq₀ hq₁
  obtain ⟨Θ, hΘ, ⟨iΘa⟩, ⟨iΘb⟩⟩ := exists_pair_hom (⟨p, rfl, rfl, rfl⟩ : TensorObj hM _ _ _)
    (⟨q, rfl, rfl, rfl⟩ : TensorObj hM _ _ _) ha hb
  obtain ⟨Φ, ⟨iu⟩, ⟨ic⟩⟩ := hΘ
  have hΦ : IsInvertible Φ := ⟨Θ, ⟨ic.symm⟩, ⟨iu.symm⟩⟩
  obtain ⟨w, h₀, h₁, h₂, Ψ, hΨ, ⟨j₀⟩, ⟨j₁⟩, ⟨j₂⟩⟩ := exists_pair_of_fold hC (q := q)
    (hz.trans (labelMap_obj_comp hM (SegalGamma.hom_ext (by decide +revert)) q).symm)
    (φ := (labelHom hM gammaFold rfl rfl).obj Φ ≫ c)
    ((isInvertible_map (labelMap hM gammaFold) hΦ).comp hc)
  refine ⟨⟨w, h₀, h₁, h₂⟩, Θ ≫ Ψ, IsInvertible.comp ⟨Φ, ⟨iu⟩, ⟨ic⟩⟩ hΨ,
    ⟨(labelHomCompNat hM fstLabel rfl rfl h₀).app (Θ, Ψ) ≪≫
      Bicategory.whiskerRightIso iΘa _ ≪≫ Bicategory.whiskerLeftIso _ j₀ ≪≫
      Bicategory.rightUnitor a⟩,
    ⟨(labelHomCompNat hM sndLabel rfl rfl h₁).app (Θ, Ψ) ≪≫
      Bicategory.whiskerRightIso iΘb _ ≪≫ Bicategory.whiskerLeftIso _ j₁ ≪≫
      Bicategory.rightUnitor b⟩,
    ⟨(labelHomCompNat hM gammaFold rfl rfl h₂).app (Θ, Ψ) ≪≫
      Bicategory.whiskerLeftIso _ j₂ ≪≫ (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (((labelHomCompNat hM gammaFold rfl rfl rfl).app (Θ, Φ)).symm ≪≫
        (labelHom hM gammaFold rfl rfl).mapIso iu.symm ≪≫ labelHomId hM gammaFold rfl) c ≪≫
      Bicategory.leftUnitor c⟩⟩

end Labels

end FusionFieldTheory.Boundary
