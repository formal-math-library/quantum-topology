import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad

/-!
# The unit of the smash product of pointed finite sets

* `AdditionalLemmas.lift_const_one_finPointedSmash`: the smash product with `⟨1⟩` is the identity of
  `N(Fin∗)`, strictly.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace AdditionalLemmas

/-- The identification of equal pointed sets `⟨a⟩` and `⟨b⟩` on points. -/
theorem eqToHom_toFun {a b : ℕ} (h : a = b) (i : Fin a) :
    (eqToHom (congrArg FinPointed.of h)).hom.toFun (some i) = some (Fin.cast h i) := by
  subst h
  rfl

/-- The smash product of a pointed map with `⟨1⟩` on points. -/
theorem smash_one_toFun {a b : ℕ} (f : FinPointed.of a ⟶ FinPointed.of b) (i : Fin (a * 1)) :
    (f.hom.toFun (some (finProdFinEquiv.symm i).1)).bind (fun x =>
        (some (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)) =
      (eqToHom (congrArg FinPointed.of (Nat.mul_one b).symm)).hom.toFun
        (f.hom.toFun ((eqToHom (congrArg FinPointed.of (Nat.mul_one a))).hom.toFun (some i))) := by
  have hi : (finProdFinEquiv.symm i).1 = Fin.cast (Nat.mul_one a) i :=
    Fin.ext (by simp [finProdFinEquiv, Fin.divNat])
  have hj (x : Fin b) (y : Fin 1) : finProdFinEquiv (x, y) = Fin.cast (Nat.mul_one b).symm x :=
    Fin.ext (by simp [finProdFinEquiv])
  rw [hi, eqToHom_toFun (Nat.mul_one a)]
  rcases hf : f.hom.toFun (some (Fin.cast (Nat.mul_one a) i)) with _ | x
  · exact ((eqToHom (congrArg FinPointed.of (Nat.mul_one b).symm)).hom.map_point).symm
  · rw [eqToHom_toFun (Nat.mul_one b).symm, ← hj x (finProdFinEquiv.symm i).2]
    rfl

/-- The functor `- ∧ ⟨1⟩` is the identity. -/
theorem prod_const_one_smash :
    (𝟭 FinPointed).prod' ((Functor.const FinPointed).obj (FinPointed.of 1)) ⋙ FinPointed.smash =
      𝟭 FinPointed := by
  refine CategoryTheory.Functor.ext (fun a => congrArg FinPointed.of (Nat.mul_one a)) fun a b f =>
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  rcases o with _ | i
  · exact ((FinPointed.smash.map (X := (a, FinPointed.of 1)) (Y := (b, FinPointed.of 1))
      (f, 𝟙 _)).hom.map_point).trans (eqToHom _ ≫ f ≫ eqToHom _).hom.map_point.symm
  · exact smash_one_toFun f i

/-- The map `- ∧ ⟨1⟩` of `N(Fin∗)` is the identity. -/
theorem lift_const_one_finPointedSmash :
    lift (𝟙 finPointedNerve.{u}) (const (finStarVertex 1)) ≫ Preoperad.finPointedSmash = 𝟙 _ := by
  ext n x
  refine ULift.ext _ _ ?_
  exact congrArg (x.down ⋙ ·) prod_const_one_smash

end AdditionalLemmas
