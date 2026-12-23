/-
Witnesses that compose an arrow with the identity before it.
-/
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.LoopingBaseChange
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.RelativeWitness

/-!
# Degenerate witnesses of composition

An arrow from `x` to `z` has a degenerate witness of composition with the arrows before it. Its
second and composite arrows are the arrow, and its first arrow lies in the component of the
identity of `x`: it comes from the objects with a path to `x`, a contractible space.

* `HigherFusion.compDegenLeft`: the witness.
* `HigherFusion.π₀_mk_compFirst_compDegenLeft`: its first arrow.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The degenerate witness of an arrow and the identity before it. -/
def compDegenLeft (x z : X.Obj) : X.homSpace x z ⟶ X.compSpace x x z :=
  hoPullbackFunctor.map (X.curry.σ 0) (𝟙 _) (lift (fst _ _) (lift (fst _ _) (snd _ _)))
    (by
      ext : 1
      · simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
        rfl
      · ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)

/-- The second arrow of a degenerate witness is the arrow. -/
theorem compDegenLeft_second (x z : X.Obj) :
    compDegenLeft x z ≫ X.compSecond x x z = 𝟙 (X.homSpace x z) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans (hoPullbackFunctor.map_congr (a' := 𝟙 _) (b' := 𝟙 _) (c' := 𝟙 _) _ _ ?_ ?_ ?_) ?_
  · exact X.curry.δ_comp_σ_self (i := 0)
  · simp
  · ext : 1 <;> simp
  · ext k : 2
    dsimp only [hoPullbackFunctor.map]
    exact Eq.trans (by congr 1) (hoPullback.map_id _ _)

/-- The composite arrow of a degenerate witness is the arrow. -/
theorem compDegenLeft_composite (x z : X.Obj) :
    compDegenLeft x z ≫ X.compComposite x x z = 𝟙 (X.homSpace x z) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans (hoPullbackFunctor.map_congr (a' := 𝟙 _) (b' := 𝟙 _) (c' := 𝟙 _) _ _ ?_ ?_ ?_) ?_
  · exact X.curry.δ_comp_σ_succ (i := 0)
  · simp
  · ext : 1 <;> simp
  · ext k : 2
    dsimp only [hoPullbackFunctor.map]
    exact Eq.trans (by congr 1) (hoPullback.map_id _ _)

variable (X) in
/-- The objects with a path to `x`. -/
abbrev pathsTo (x : X.Obj) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (𝟙 (X.curry _⦋0⦌)) (X.objPoint x)

/-- The source of an arrow, with its path to `x`. -/
def sourcePath (x z : X.Obj) : X.homSpace x z ⟶ pathsTo X x :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (𝟙 _) (fst _ _)
    (by simp) (by simp)

/-- An object with a path to `x`, as an endomorphism of `x`. -/
def degenArrow (x : X.Obj) : pathsTo X x ⟶ X.homSpace x x :=
  hoPullbackFunctor.map (X.curry.σ 0) (𝟙 _) (lift (𝟙 _) (𝟙 _))
    (by
      ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> exact ((congrArg X.curry.map
          (congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 _)))).trans (X.curry.map_id _)).symm)
    (by ext : 1 <;> simp)

/-- The first arrow of a degenerate witness is degenerate at the source. -/
theorem compDegenLeft_first (x z : X.Obj) :
    compDegenLeft x z ≫ X.compFirst x x z = sourcePath x z ≫ degenArrow x := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans (hoPullbackFunctor.map_congr _ _ ?_ ?_ ?_)
      (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  · simp only [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp, ← op_comp]
    congr 2
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  · rfl
  · ext : 1 <;> simp

/-- The first arrow of a degenerate witness is in the component of the identity. -/
theorem π₀_mk_compFirst_compDegenLeft (kX : ∀ M, SSet.KanComplex (X.obj M)) {x z : X.Obj}
    (a : (X.homSpace x z).Obj) :
    SSet.π₀.mk (objMap (X.compFirst x x z) (objMap (compDegenLeft x z) a)) =
      SSet.π₀.mk (X.idHom x) := by
  let C := (pathsTo X x).obj (op (zeroIndex n))
  have hw : IsWeakEquivalence (hoPullback.snd (NatTrans.app (𝟙 (X.curry _⦋0⦌)) (op (zeroIndex n)))
      ((X.objPoint x).app (op (zeroIndex n)))) := by
    have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op (zeroIndex n))) := kX _
    have : IsIso (NatTrans.app (𝟙 (X.curry _⦋0⦌)) (op (zeroIndex n))) := inferInstance
    exact isWeakEquivalence_hoPullback_snd_of_isIso _ _
  have : Subsingleton (SSet.π₀ C) :=
    have : Subsingleton (SSet.π₀
        (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})).obj
          (op (zeroIndex n)))) := subsingleton_π₀_stdSimplex_zero
    hw.bijective_mapπ₀.1.subsingleton
  let c : C _⦋0⦌ := SSet.yonedaEquiv (hoPullback.lift
    (a := (X.objPoint x).app (op (zeroIndex n))) (b := 𝟙 Δ[0])
    (f := NatTrans.app (𝟙 (X.curry _⦋0⦌)) (op (zeroIndex n)))
        (g := (X.objPoint x).app (op (zeroIndex n)))
    (by simp))
  have hc : objMap (degenArrow x) c = X.idHom x := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    unfold idHom
    refine congrArg SSet.yonedaEquiv ?_
    dsimp only [degenArrow, hoPullbackFunctor.map]
    erw [hoPullback.lift_map]
    exact hoPullback.lift_congr _ rfl (Category.comp_id _)
  rw [← hc]
  refine Eq.trans (congrArg SSet.π₀.mk (congrArg (fun t => objMap t a)
    (compDegenLeft_first x z) :)) ?_
  refine (SSet.mapπ₀_mk ((degenArrow x).app (op (zeroIndex n))) _).symm.trans
    (Eq.trans ?_ (SSet.mapπ₀_mk ((degenArrow x).app (op (zeroIndex n))) c))
  exact congrArg _ (Subsingleton.elim _ _)

end HigherFusion

end
