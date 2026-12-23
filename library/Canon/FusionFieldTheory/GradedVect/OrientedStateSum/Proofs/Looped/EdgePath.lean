/-
Edges joined by a path of edges have conjugate classes.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathHom

/-!
# Paths of arrows in the homotopy category

Let a path of arrows join `e` to `e'`, its ends running along paths of objects `σ` and `τ`. Then
`e` followed by the morphism of `τ` is the morphism of `σ` followed by `e'`: both are the arrow
`e` with the path `τ` at its target, by the degenerate triangles on `e` and by sliding the arrow
with both paths along the path of arrows.

## Main results

* `FusionFieldTheory.homOfEdge_comp_pathHom`: the square.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {x y x' y' : X.Obj}

/-- The vertices of the two degenerate triangles on an arrow. -/
theorem triangleVertex_σ {Y : SimplicialObject SSet.{0}} (e : (Y _⦋1⦌) _⦋0⦌) (i : Fin 2)
    (j : Fin 3) :
    triangleVertex Y ((Y.σ i).app (op ⦋0⦌) e) j =
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (i.predAbove j)).op).app (op ⦋0⦌) e := by
  have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ i =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (i.predAbove j) := by
    ext k
    rfl
  simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
    ← op_comp, h]

/-- The faces of the two degenerate triangles on an arrow which are that arrow. -/
theorem δ_σ_eq_self {Y : SimplicialObject SSet.{0}} (e : (Y _⦋1⦌) _⦋0⦌) (i : Fin 2) (j : Fin 3)
    (h : j = i.castSucc ∨ j = i.succ) :
    (Y.δ j).app (op ⦋0⦌) ((Y.σ i).app (op ⦋0⦌) e) = e := by
  have h' : SimplexCategory.δ j ≫ SimplexCategory.σ i = 𝟙 ⦋1⦌ := by
    rcases h with rfl | rfl
    · exact SimplexCategory.δ_comp_σ_self
    · exact SimplexCategory.δ_comp_σ_succ
  simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
    ← op_comp, h', op_id, Y.map_id]
  rfl

/-- The outer faces of the two degenerate triangles on an arrow are degenerate. -/
theorem δ_σ_eq_σ {Y : SimplicialObject SSet.{0}} (e : (Y _⦋1⦌) _⦋0⦌) :
    (Y.δ 0).app (op ⦋0⦌) ((Y.σ 1).app (op ⦋0⦌) e) =
        (Y.σ 0).app (op ⦋0⦌) (edgeTarget Y e) ∧
      (Y.δ 2).app (op ⦋0⦌) ((Y.σ 0).app (op ⦋0⦌) e) =
        (Y.σ 0).app (op ⦋0⦌) (edgeSource Y e) := by
  have h₀ : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    ext k
    fin_cases k <;> rfl
  have h₂ : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
    ext k
    fin_cases k <;> rfl
  constructor <;>
    simp only [edgeTarget, edgeSource, SimplicialObject.δ, SimplicialObject.σ,
      ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, h₀, h₂]

/-- The constant path at a pair of vertices is the path along the constant maps. -/
theorem lift_const_comp_pathSpace_const {Z Z' : SSet.{0}} (a : Z _⦋0⦌) (b : Z' _⦋0⦌) :
    (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ Z ⊗ Z') ≫ pathSpace.const (Z ⊗ Z') =
      pathSpace.ofHom (lift (SSet.const a) (SSet.const b)) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry,
    pathSpace.ofHom, MonoidalClosed.uncurry_curry, whiskerLeft_snd]
  simp [comp_lift, SSet.comp_const]

/-- **A path of arrows gives a commuting square.** If the path `γ` of arrows joins `e` to `e'`
and its ends run along the paths of objects `σ` and `τ`, then `e` followed by the morphism of `τ`
is the morphism of `σ` followed by `e'`. -/
theorem homOfEdge_comp_pathHom {e e' : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (γ : Δ[1] ⟶ X.zeroSlice _⦋1⦌) (hγ₀ : intervalVertex 0 ≫ γ = SSet.const e)
    (hγ₁ : intervalVertex 1 ≫ γ = SSet.const e') (σ τ : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1))))
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const x) (hσ₁ : intervalVertex 1 ≫ σ = SSet.const x')
    (hτ₀ : intervalVertex 0 ≫ τ = SSet.const y) (hτ₁ : intervalVertex 1 ≫ τ = SSet.const y')
    (hσ : γ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      σ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
    (hτ : γ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      τ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y)
    (hs' : edgeSource X.zeroSlice e' = X.objZero x')
    (ht' : edgeTarget X.zeroSlice e' = X.objZero y') :
    hoCat.homOfEdge e hs ht ≫ pathHom τ hτ₀ hτ₁ =
      pathHom σ hσ₀ hσ₁ ≫ hoCat.homOfEdge e' hs' ht' := by
  let p : Δ[1] ⟶ X.zeroSlice _⦋0⦌ := σ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  let q : Δ[1] ⟶ X.zeroSlice _⦋0⦌ := τ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  have hp₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map _) hσ₀).trans (SSet.const_comp _ _))
  have hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x') :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map _) hσ₁).trans (SSet.const_comp _ _))
  have hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero y) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map _) hτ₀).trans (SSet.const_comp _ _))
  have hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y') :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map _) hτ₁).trans (SSet.const_comp _ _))
  -- the arrows with paths
  let cx := (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
  let cy := (SSet.const (X.objZero y) : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
  let eT : (X.homSpace x y').Obj := SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice
    (x := X.objZero x) (y := X.objZero y') e cx q
    ((SSet.comp_const _ _).trans (congrArg SSet.const hs.symm)) (SSet.comp_const _ _)
    (hq₀.trans (congrArg SSet.const ht.symm)) hq₁)
  let eB : (X.homSpace x' y').Obj := SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice
    (x := X.objZero x') (y := X.objZero y') e p q
    (hp₀.trans (congrArg SSet.const hs.symm)) hp₁ (hq₀.trans (congrArg SSet.const ht.symm)) hq₁)
  -- the arrow followed by the path
  have h₁ : hoCat.homOfEdge e hs ht ≫ pathHom τ hτ₀ hτ₁ = hoCat.homMk eT := by
    have hv : ∀ j, triangleVertex X.zeroSlice ((X.zeroSlice.σ 1).app (op ⦋0⦌) e) j =
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌
          ((1 : Fin 2).predAbove j)).op).app (op ⦋0⦌) e :=
      triangleVertex_σ e 1
    have k := hoCat.homMk_comp (pathWitness ((X.zeroSlice.σ 1).app (op ⦋0⦌) e) cx cy q
      ((SSet.comp_const _ _).trans (congrArg SSet.const ((hv 0).trans hs).symm))
      (SSet.comp_const _ _)
      ((SSet.comp_const _ _).trans (congrArg SSet.const ((hv 1).trans ht).symm))
      (SSet.comp_const _ _)
      (hq₀.trans (congrArg SSet.const ((hv 2).trans ht).symm)) hq₁)
    rw [compFirst_pathWitness, compSecond_pathWitness, compComposite_pathWitness] at k
    refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (k.trans ?_)
    · exact congrArg hoCat.homMk
        ((mapSpace.yonedaEquiv_pathPoint_const X.zeroSlice e hs ht).symm.trans
          (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_congr X.zeroSlice
            (δ_σ_eq_self e 1 2 (Or.inr rfl)).symm _ _ _ _ _ _ _ _)))
    · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_congr X.zeroSlice
        ((congrArg ((X.zeroSlice.σ 0).app (op ⦋0⦌)) ht.symm).trans (δ_σ_eq_σ e).1.symm)
          _ _ _ _ _ _ _ _))
    · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv
        (mapSpace.pathPoint_congr X.zeroSlice (δ_σ_eq_self e 1 1 (Or.inl rfl)) _ _ _ _ _ _ _ _))
  -- the path followed by the arrow with both paths
  have h₂ : pathHom σ hσ₀ hσ₁ ≫ hoCat.homMk eB = hoCat.homMk eT := by
    have hv : ∀ j, triangleVertex X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) e) j =
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌
          ((0 : Fin 2).predAbove j)).op).app (op ⦋0⦌) e :=
      triangleVertex_σ e 0
    have k := hoCat.homMk_comp (pathWitness ((X.zeroSlice.σ 0).app (op ⦋0⦌) e) cx p q
      ((SSet.comp_const _ _).trans (congrArg SSet.const ((hv 0).trans hs).symm))
      (SSet.comp_const _ _)
      (hp₀.trans (congrArg SSet.const ((hv 1).trans hs).symm)) hp₁
      (hq₀.trans (congrArg SSet.const ((hv 2).trans ht).symm)) hq₁)
    rw [compFirst_pathWitness, compSecond_pathWitness, compComposite_pathWitness] at k
    refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (k.trans ?_)
    · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_congr X.zeroSlice
        ((congrArg ((X.zeroSlice.σ 0).app (op ⦋0⦌)) hs.symm).trans (δ_σ_eq_σ e).2.symm)
          _ _ _ _ _ _ _ _))
    · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv
        (mapSpace.pathPoint_congr X.zeroSlice (δ_σ_eq_self e 0 0 (Or.inl rfl)).symm
          _ _ _ _ _ _ _ _))
    · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv
        (mapSpace.pathPoint_congr X.zeroSlice (δ_σ_eq_self e 0 1 (Or.inr rfl)) _ _ _ _ _ _ _ _))
  -- sliding along the path of arrows
  have h₃ : hoCat.homMk eB = hoCat.homOfEdge e' hs' ht' := by
    let E : Δ[1] ⟶ mapSpace X.zeroSlice (X.objZero x') (X.objZero y') :=
      hoPullback.mk γ (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (MonoidalClosed.curry (intervalMax ≫ lift p q))
        (by
          rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
            reassoc_of% lift_const_zero_id_intervalMax, comp_lift, hσ, hτ]
          rfl)
        (by
          have h : intervalVertex 1 ≫ lift p q =
              lift (SSet.const (X.objZero x')) (SSet.const (X.objZero y')) := by
            rw [comp_lift, hp₁, hq₁]
          rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
            reassoc_of% lift_const_one_id_intervalMax,
            ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
              (SSet.stdSimplex.obj₀Equiv.symm 1), Category.assoc, h])
    have hE₀ : intervalVertex 0 ≫ E = mapSpace.pathPoint X.zeroSlice e p q
        (hp₀.trans (congrArg SSet.const hs.symm)) hp₁
        (hq₀.trans (congrArg SSet.const ht.symm)) hq₁ := by
      refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ hγ₀ ?_ ?_)
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · exact pathSpace.vertex_zero_comp_curry_intervalMax _
    have hE₁ : intervalVertex 1 ≫ E = mapSpace.pathPoint X.zeroSlice e'
        (SSet.const (X.objZero x')) (SSet.const (X.objZero y'))
        ((SSet.comp_const _ _).trans (congrArg SSet.const hs'.symm)) (SSet.comp_const _ _)
        ((SSet.comp_const _ _).trans (congrArg SSet.const ht'.symm)) (SSet.comp_const _ _) := by
      refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ hγ₁ ?_ ?_)
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [pathSpace.vertex_one_comp_curry_intervalMax, comp_lift, hp₁, hq₁]
        exact lift_const_comp_pathSpace_const _ _
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)
    refine (SSet.π₀.sound (edgeOfEndpoints E hE₀ hE₁)).trans (congrArg SSet.π₀.mk ?_)
    exact mapSpace.yonedaEquiv_pathPoint_const X.zeroSlice e' hs' ht'
  rw [h₁, ← h₃, h₂]

end FusionFieldTheory
