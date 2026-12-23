/-
3-morphisms over a cell of two composable 3-morphisms with zero middle 2-morphism.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.LiftOver
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.MiddleFactor
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.PartCells

/-!
# 3-morphisms through a zero middle 2-morphism

A 3-morphism between 2-morphisms, the source one of the fully dualizable part, that is up to
paths the long edge of two composable 3-morphisms whose middle 2-morphism is zero in the part,
absorbs the endomorphisms of its source.

## Main results

* `HigherFusion.exists_twoHom_over`: cells of two 3-morphisms lift to spaces of 2-morphisms.
* `HigherFusion.FusEmbedding.comp_eq_self_of_zero_middle`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open HigherCat.Bridge (π₀_mk_app_eq)
open FusionFieldTheory.Dualizable (arrowClass_homMk)
open FusionFieldTheory (isComponentInclusion_homSpaceMapOfEq)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The level of the 3-morphisms of a cell of `n` composable 3-morphisms. -/
abbrev threeLevel (k : SimplexCategory) : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (k, zeroIndex 0)))

/-- The map of levels in the last direction. -/
abbrev threeHom {k k' : SimplexCategory} (φ : k ⟶ k') : threeLevel k ⟶ threeLevel k' :=
  (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, (consFunctor 0).map ((φ, 𝟙 _) :
    ((k, zeroIndex 0) : SimplexCategory × _) ⟶ (k', zeroIndex 0))) :
      ((⦋1⦌, (consFunctor 0).obj (k, zeroIndex 0)) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 0).obj (k', zeroIndex 0)))) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (k, zeroIndex 0))) :
        SimplexCategory × _) ⟶
          (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (k', zeroIndex 0))))

/-- The selection of a vertex of two composable 3-morphisms. -/
abbrev threeVertex (j : Fin 3) :
    (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) ⟶ threeLevel ⦋2⦌ :=
  (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, twoVertex j) :
    ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) :
      ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0))))

/-- The cell under a point of a space of 2-morphisms. -/
abbrev cellUnder {x y : X.Obj} (f g : (oneHom X x y).Obj) {k : Fin 1 → SimplexCategory}
    (t : ((twoHom X f g).obj (op k)) _⦋0⦌) :
    (X.obj (op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, k))))) _⦋0⦌ :=
  (X.homSpaceFst x y _).app (op ⦋0⦌) (((oneHom X x y).homSpaceFst f g k).app (op ⦋0⦌) t)

/-- The cells under points commute with the maps between levels. -/
theorem cellUnder_map {x y : X.Obj} (f g : (oneHom X x y).Obj) {k k' : Fin 1 → SimplexCategory}
    (v : k' ⟶ k) (t : ((twoHom X f g).obj (op k)) _⦋0⦌) :
    cellUnder f g (((twoHom X f g).map v.op).app (op ⦋0⦌) t) =
      (X.map ((consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, v) :
        ((⦋1⦌, k') : SimplexCategory × _) ⟶ (⦋1⦌, k))) :
          ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, k')) : SimplexCategory × _) ⟶
            (⦋1⦌, (consFunctor 1).obj (⦋1⦌, k)))).op).app (op ⦋0⦌) (cellUnder f g t) := by
  dsimp only [cellUnder]
  rw [homSpaceFst_map, homSpaceFst_map]

/-- **A cell of two composable 3-morphisms lifts to the space of 2-morphisms of a lift of its long
edge.** -/
theorem exists_twoHom_over (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {f g : (oneHom X x y).Obj}
    (e : ((twoHom X f g).zeroSlice _⦋1⦌) _⦋0⦌) (c : (X.obj (op (threeLevel ⦋2⦌))) _⦋0⦌)
    (h : SSet.π₀.mk (cellUnder f g e) =
      SSet.π₀.mk ((X.map (threeHom (SimplexCategory.δ 1)).op).app (op ⦋0⦌) c)) :
    ∃ t : ((twoHom X f g).zeroSlice _⦋2⦌) _⦋0⦌,
      SSet.π₀.mk (cellUnder f g t) = SSet.π₀.mk c ∧
        SSet.π₀.mk (((twoHom X f g).zeroSlice.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk e := by
  let v : (consFunctor 0).obj (⦋1⦌, zeroIndex 0) ⟶ (consFunctor 0).obj (⦋2⦌, zeroIndex 0) :=
    (consFunctor 0).map ((SimplexCategory.δ 1, 𝟙 _) :
      ((⦋1⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))
  let v₁ : (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) ⟶
      (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)) :=
    (consFunctor 1).map ((𝟙 _, v) : ((⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) :
      SimplexCategory × _) ⟶ (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_homSpace_point_over hX (x := x) (y := y) v₁ c
    (((oneHom X x y).homSpaceFst f g _).app (op ⦋0⦌) e) h
  obtain ⟨t, ht, ht'⟩ := exists_homSpace_point_over (isCompleteNFoldSegal_homSpace hX x y)
    (x := f) (y := g) v t₁ e ht₁'.symm
  exact ⟨t, (π₀_mk_app_eq (X.homSpaceFst x y _) ht).trans ht₁, ht'⟩

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {a b : (E.part.obj (1 : ℕ)).Obj} {x y : (C.obj (1 : ℕ)).Obj}
  {ha : objMap (E.partι.app (1 : ℕ)) a = x} {hb : objMap (E.partι.app (1 : ℕ)) b = y}
  {f₀ g₀ : (oneHom (E.part.obj (1 : ℕ)) a b).Obj} {f g : (oneHom (C.obj (1 : ℕ)) x y).Obj}
  (hf : objMap (homSpaceMapOfEq (E.partι.app (1 : ℕ)) ha hb) f₀ = f)
  (hg : objMap (homSpaceMapOfEq (E.partι.app (1 : ℕ)) ha hb) g₀ = g)
include hf hg

/-- A 2-morphism in the component of one of the part lifts between given lifts of its ends. -/
theorem exists_lift_over_frame (θ : (twoHom (C.obj (1 : ℕ)) f g).Obj)
    (u : (((E.part.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hu : SSet.π₀.mk (objMap (doubleArrowMap (C.obj (1 : ℕ)) f g) θ) =
      SSet.π₀.mk (objMap ((curryMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))).app (op ⦋1⦌))
        u)) :
    ∃ θ₀ : (twoHom (E.part.obj (1 : ℕ)) f₀ g₀).Obj,
      objMap (HigherFusion.twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg) θ₀ = θ ∧
        SSet.π₀.mk (objMap (doubleArrowMap (E.part.obj (1 : ℕ)) f₀ g₀) θ₀) = SSet.π₀.mk u := by
  have hι := isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ)
  obtain ⟨a', b', ha', hb', f', g', hf', hg', θ', h⟩ := E.exists_twoHom_lift θ u hu
  obtain rfl : a' = a := (hι _).injective _ (ha'.trans ha.symm)
  obtain rfl : b' = b := (hι _).injective _ (hb'.trans hb.symm)
  have hψ := isComponentInclusion_homSpaceMapOfEq hι ha hb
  obtain rfl : f' = f₀ := (hψ _).injective _ (hf'.trans hf.symm)
  obtain rfl : g' = g₀ := (hψ _).injective _ (hg'.trans hg.symm)
  exact ⟨θ', h⟩

/-- **A 3-morphism through a zero middle 2-morphism absorbs the endomorphisms of its source.** -/
theorem comp_eq_self_of_zero_middle (θ₁ : (twoHom (E.part.obj (1 : ℕ)) f₀ g₀).Obj)
    {θ θ' : (twoHom (C.obj (1 : ℕ)) f g).Obj}
    (hθ : objMap (HigherFusion.twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg) θ₁ = θ)
    (v : ((twoHom (C.obj (1 : ℕ)) f g).homSpace θ θ').Obj)
    (c : ((C.obj (1 : ℕ)).obj (op (threeLevel ⦋2⦌))) _⦋0⦌)
    (hv : SSet.π₀.mk (cellUnder f g (k := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
        (objMap (homSpaceArrow (n := 0) (twoHom (C.obj (1 : ℕ)) f g) θ θ') v)) =
      SSet.π₀.mk (((C.obj (1 : ℕ)).map (threeHom (SimplexCategory.δ 1)).op).app (op ⦋0⦌) c))
    {a₀ b₀ : (E.part.obj (1 : ℕ)).Obj} {k l : (oneHom (E.part.obj (1 : ℕ)) a₀ b₀).Obj}
    {δ₀ : (twoHom (E.part.obj (1 : ℕ)) k l).Obj} (hzero : IsZeroCell δ₀)
    (hc : SSet.π₀.mk (((C.obj (1 : ℕ)).map (threeVertex 1).op).app (op ⦋0⦌) c) =
      SSet.π₀.mk (objMap ((curryMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))).app (op ⦋1⦌))
        (objMap (doubleArrowMap (E.part.obj (1 : ℕ)) k l) δ₀)))
    (s : hoCat.mk θ ⟶ hoCat.mk θ) : s ≫ hoCat.homMk v = hoCat.homMk v := by
  have hX : IsCompleteNFoldSegal (C.obj (1 : ℕ)) := E.isPart.1.2 (1 : ℕ)
  have hZ : IsCompleteNFoldSegal (twoHom (C.obj (1 : ℕ)) f g) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX x y) f g
  obtain ⟨t, ht, htv⟩ := exists_twoHom_over hX _ c hv
  let d : (twoHom (C.obj (1 : ℕ)) f g).Obj :=
    ((twoHom (C.obj (1 : ℕ)) f g).map (twoVertex 1).op).app (op ⦋0⦌) t
  have hd : SSet.π₀.mk (objMap (doubleArrowMap (C.obj (1 : ℕ)) f g) d) =
      SSet.π₀.mk (((C.obj (1 : ℕ)).map (threeVertex 1).op).app (op ⦋0⦌) c) :=
    (congrArg SSet.π₀.mk (cellUnder_map f g (twoVertex 1) t)).trans
      (π₀_mk_app_eq ((C.obj (1 : ℕ)).map (threeVertex 1).op) ht)
  obtain ⟨d₁, hd₁, hd₁'⟩ := E.exists_lift_over_frame hf hg d _ (hd.trans hc)
  have hz := hzero.twoHom_congr (E.part_complete.2 (1 : ℕ)) hd₁'.symm
  have := E.full_twoHomMap hf hg
  have : Subsingleton (hoCat.mk θ ⟶ hoCat.mk d) := by
    subst hθ
    rw [← hd₁]
    let T := hoCat.map (HigherFusion.twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg)
    refine ⟨fun p q => ?_⟩
    obtain ⟨p', rfl⟩ := T.map_surjective (X := hoCat.mk θ₁) (Y := hoCat.mk d₁) p
    obtain ⟨q', rfl⟩ := T.map_surjective (X := hoCat.mk θ₁) (Y := hoCat.mk d₁) q
    exact congrArg T.map (hz.eq_of_tgt p' q')
  exact comp_eq_self_of_longEdge hZ _ t ((arrowClass_homMk hZ v).trans htv.symm) s

end FusEmbedding

end HigherFusion

end
