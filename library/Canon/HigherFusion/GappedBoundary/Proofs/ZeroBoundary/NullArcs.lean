/-
A null first edge makes the long edge of a composite through an arc null.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.CompositeSides
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ZeroClass
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.ArcComposite
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.FrameChange
import Canon.Lemmas.HigherCat.HomSpaceFst

/-!
# Null long edges

Let `c` be two steps of 2-morphisms composed along a 1-morphism with source the identity of an
object `x`, and let that 1-morphism be the long edge of two steps `d` composed along an object
whose first edge is a null 1-morphism out of `x`.  Then the long edge of `c` is, between
1-morphisms from `x` to itself, a null 2-morphism out of the identity of `x`.

## Main results

* `HigherFusion.IsNullCell.exists_long_edge`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open HigherCat.Bridge (π₀_mk_app_eq)

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Mapping twice is mapping along the composite. -/
theorem map_map_eq {n : ℕ} (X : NUpleSimplicialSpace.{0} n) {K K' K'' : Fin n → SimplexCategory}
    (u : K ⟶ K') (v : K' ⟶ K'') {w : K ⟶ K''} (h : u ≫ v = w) (z : (X.obj (op K'')) _⦋0⦌) :
    (X.map u.op).app (op ⦋0⦌) ((X.map v.op).app (op ⦋0⦌) z) = (X.map w.op).app (op ⦋0⦌) z := by
  subst h
  exact (congrArg (fun t => t.app (op ⦋0⦌) z) (X.map_comp v.op u.op)).symm

/-- **Null long edges.** -/
theorem IsNullCell.exists_long_edge (hC : IsSymmetricMonoidalComplete C)
    {x y : (C.obj (1 : ℕ)).Obj} {f : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (H : IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f)))
    (c : (((C.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋2⦌).Obj) (d : ((C.obj (1 : ℕ)).curry _⦋2⦌).Obj)
    (hsrc : SSet.π₀.mk ((((C.obj (1 : ℕ)).curry _⦋1⦌).map (stepVertex 0).op).app (op ⦋0⦌) c) =
      SSet.π₀.mk (((C.obj (1 : ℕ)).map (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op).app
        (op ⦋0⦌) x))
    (hmid : SSet.π₀.mk ((((C.obj (1 : ℕ)).curry _⦋1⦌).map (stepVertex 1).op).app (op ⦋0⦌) c) =
      SSet.π₀.mk (objMap ((C.obj (1 : ℕ)).curry.δ 1) d))
    (hhalf : SSet.π₀.mk (objMap ((C.obj (1 : ℕ)).curry.δ 2) d) =
      SSet.π₀.mk (objMap (homSpaceArrow (C.obj (1 : ℕ)) x y) f)) :
    ∃ (g : (oneHom (C.obj (1 : ℕ)) x x).Obj)
      (θ : (twoHom (C.obj (1 : ℕ)) ((C.obj (1 : ℕ)).idHom x) g).Obj),
      SSet.π₀.mk (objMap (doubleArrowMap (C.obj (1 : ℕ)) ((C.obj (1 : ℕ)).idHom x) g) θ) =
          SSet.π₀.mk (objMap (((C.obj (1 : ℕ)).curry _⦋1⦌).curry.δ 1) c) ∧
        IsNullCell φ (hoCat.mk θ) := by
  have hX : IsCompleteNFoldSegal (C.obj (1 : ℕ)) := hC.2 (1 : ℕ)
  let Y := oneHom (C.obj (1 : ℕ)) x x
  have hY : IsCompleteNFoldSegal Y := isCompleteNFoldSegal_homSpace hX x x
  obtain ⟨t, ht, ht₀⟩ := exists_homSpace_point_over hX (x := x) (y := x) (stepVertex 0) c
    ((C.obj (1 : ℕ)).idHom x)
    ((congrArg SSet.π₀.mk (homSpaceFst_idHom_toZero (C.obj (1 : ℕ)) x)).trans hsrc.symm)
  let g : Fin 3 → Y.Obj := fun j => (Y.map (stepVertex j).op).app (op ⦋0⦌) t
  have hg : ∀ j, SSet.π₀.mk (objMap (homSpaceArrow (C.obj (1 : ℕ)) x x) (g j)) =
      SSet.π₀.mk ((((C.obj (1 : ℕ)).curry _⦋1⦌).map (stepVertex j).op).app (op ⦋0⦌) c) := fun j =>
    (congrArg SSet.π₀.mk (congrArg (fun s => s.app (op ⦋0⦌) t)
      ((homSpaceArrow (C.obj (1 : ℕ)) x x).naturality (stepVertex j).op))).trans
        (π₀_mk_app_eq (((C.obj (1 : ℕ)).curry _⦋1⦌).map (stepVertex j).op) ht)
  -- the middle 1-morphism is null
  have hg₁ : IsNullCell φ (hoCat.mk (Y.idHom (g 1))) := by
    have side : ∀ (i : Fin 3) (j : Fin 3) (l : Fin 2) {a b : (C.obj (1 : ℕ)).Obj}
        (k : ((C.obj (1 : ℕ)).homSpace a b).Obj),
        SimplexCategory.const ⦋0⦌ ⦋1⦌ l ≫ SimplexCategory.δ j =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ i →
        SSet.π₀.mk (objMap ((C.obj (1 : ℕ)).curry.δ j) d) =
          SSet.π₀.mk (objMap (homSpaceArrow (C.obj (1 : ℕ)) a b) k) →
        SSet.π₀.mk ((((C.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app
            (op (zeroIndex 2))).app (op ⦋0⦌) d) =
          SSet.π₀.mk (((C.obj (1 : ℕ)).map
            (toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))).op).app (op ⦋0⦌)
            (![a, b] l)) := by
      intro i j l a b k hij hk
      refine (congrArg SSet.π₀.mk (map_map_eq (C.obj (1 : ℕ))
        ((consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ l, 𝟙 _) :
          ((⦋0⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex 2)))
        ((consFunctor 2).map ((SimplexCategory.δ j, 𝟙 _) :
          ((⦋1⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 2)))
        ?_ d)).symm.trans ((π₀_mk_app_eq ((C.obj (1 : ℕ)).map ((consFunctor 2).map
          ((SimplexCategory.const ⦋0⦌ ⦋1⦌ l, 𝟙 _) :
            ((⦋0⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex 2))).op) hk).trans ?_)
      · rw [← Functor.map_comp]
        exact congrArg _ (Prod.ext hij (Category.comp_id _))
      · fin_cases l
        · exact π₀_mk_source_homSpaceFst (C.obj (1 : ℕ)) _ _ (zeroIndex 2) k
        · exact π₀_mk_target_homSpaceFst (C.obj (1 : ℕ)) _ _ (zeroIndex 2) k
    obtain ⟨W, hW⟩ := exists_compSpace_point hX (x := x) (y := y) (z := x) (K := zeroIndex 2) d
      fun i => by
        match i with
        | 0 => exact side 0 2 0 f (by decide) hhalf
        | 1 => exact side 1 2 1 f (by decide) hhalf
        | 2 => exact side 2 1 1 (g 1) (by decide) (hmid.symm.trans (hg 1).symm)
    have hfirst : objMap (homSpaceArrow (C.obj (1 : ℕ)) x y)
          (objMap ((C.obj (1 : ℕ)).compFirst x y x) W) =
        objMap ((C.obj (1 : ℕ)).curry.δ 2) d :=
      (congrArg (fun s => s.app (op ⦋0⦌) W) (compFirst_app_comp_fst (C.obj (1 : ℕ)) x y x _)).trans
        (congrArg ((((C.obj (1 : ℕ)).curry.δ 2).app _).app (op ⦋0⦌)) hW)
    have hcomp : objMap (homSpaceArrow (C.obj (1 : ℕ)) x x)
          (objMap ((C.obj (1 : ℕ)).compComposite x y x) W) =
        objMap ((C.obj (1 : ℕ)).curry.δ 1) d :=
      (congrArg (fun s => s.app (op ⦋0⦌) W)
        (compComposite_app_comp_fst (C.obj (1 : ℕ)) x y x _)).trans
        (congrArg ((((C.obj (1 : ℕ)).curry.δ 1).app _).app (op ⦋0⦌)) hW)
    exact IsNullCell.idHom_congr hC ((congrArg SSet.π₀.mk hcomp).trans
        (hmid.symm.trans (hg 1).symm))
      (IsNullCell.horizontal hC W rfl rfl
        (IsNullCell.idHom_congr hC (hhalf.symm.trans (congrArg SSet.π₀.mk hfirst.symm)) H))
  -- the composite along it
  obtain ⟨W, hW⟩ := exists_compSpace_point hY (x := (C.obj (1 : ℕ)).idHom x) (y := g 1) (z := g 2)
    (K := zeroIndex 1) t fun i => by
      have e : ∀ j : Fin 3,
          (Y.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app (op ⦋0⦌) (g j) =
            ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op (zeroIndex 1))).app
              (op ⦋0⦌) t := fun j => by
        refine map_map_eq Y _ _ ?_ t
        funext l
        fin_cases l
        · exact congrArg (· ≫ _) (Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ (𝟙 _))
        · exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
      rw [← e i]
      match i with
      | 0 => exact π₀_mk_app_eq (Y.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op) ht₀
      | 1 => rfl
      | 2 => rfl
  refine ⟨g 2, objMap (Y.compComposite ((C.obj (1 : ℕ)).idHom x) (g 1) (g 2)) W, ?_, ?_⟩
  · have hd : objMap (homSpaceArrow Y ((C.obj (1 : ℕ)).idHom x) (g 2))
        (objMap (Y.compComposite ((C.obj (1 : ℕ)).idHom x) (g 1) (g 2)) W) =
          objMap (Y.curry.δ 1) t :=
      (congrArg (fun s => s.app (op ⦋0⦌) W) (compComposite_app_comp_fst Y _ _ _ _)).trans
        (congrArg (((Y.curry.δ 1).app _).app (op ⦋0⦌)) hW)
    let v : (consFunctor 1).obj (⦋1⦌, zeroIndex 1) ⟶ (consFunctor 1).obj (⦋2⦌, zeroIndex 1) :=
      (consFunctor 1).map ((SimplexCategory.δ 1, 𝟙 _) :
        ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))
    refine (congrArg SSet.π₀.mk ((congrArg
      (objMap ((curryMap (homSpaceArrow (C.obj (1 : ℕ)) x x)).app (op ⦋1⦌))) hd).trans
        (congrArg (fun s => s.app (op ⦋0⦌) t)
          ((homSpaceArrow (C.obj (1 : ℕ)) x x).naturality v.op)))).trans ?_
    exact π₀_mk_app_eq (((C.obj (1 : ℕ)).curry _⦋1⦌).map v.op) ht
  · exact IsNullCell.compComposite_first hC (hoCat.mk W)
      (IsNullCell.of_target hC hg₁
        (hoCat.mk (objMap (Y.compFirst ((C.obj (1 : ℕ)).idHom x) (g 1) (g 2)) W)))

end HigherFusion

end
