import Canon.HigherCat.Morita.Witnesses.UnderlyingSegalTwoObjects
import Canon.Lemmas.HigherCat.PointedMoritaTruthValues

/-!
# Values of the pointed Morita category of the truth values

With one tensor product, an object at `⟨k⟩` of the pointed Morita category of the truth values
lies over a family of `k` truth values, every family occurs, two objects are equivalent exactly
when their families agree, and the map induced by a map of `Γ` takes disjunctions over its
fibres.

## Main definitions

* `InfinityCat.PropFam.familyValue`: the family of truth values under an object.

## Main results

* `HigherCat.exists_isPointedMoritaGamma_truthValues_one_values`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat

open NUpleSimplicialSpace

/-- On objects, the natural map from the underlying Segal space commutes with the map induced by
a map of uple simplicial spaces. -/
theorem objMap_underlyingSegalCounit_map {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (g : X ⟶ Y)
    (w : ((underlyingSegal n).obj X).Obj) :
    objMap ((underlyingSegalCounit n).app Y) (objMap ((underlyingSegal n).map g) w) =
      objMap g (objMap ((underlyingSegalCounit n).app X) w) :=
  congrArg (fun φ => objMap φ w) ((underlyingSegalCounit n).naturality g)

end HigherCat

namespace InfinityCat.PropFam

open HigherCat HigherCat.NUpleSimplicialSpace

variable (a : FinPtd.{u})

/-- The chains under an object of the 2-fold Segal space underlying a space of families of
chains. -/
noncomputable def familyChains
    (w : ((underlyingSegal 2).obj ((chainFamilies.{u} 1).obj a ⋙ discrete)).Obj) :
    Fin a.card → (chainType.{u} 1).obj (op (zeroIndex 2)) :=
  objMap ((underlyingSegalCounit 2).app ((chainFamilies.{u} 1).obj a ⋙ discrete)) w

/-- The family of truth values under an object of the 2-fold Segal space underlying a space of
families of chains. -/
noncomputable def familyValue
    (w : ((underlyingSegal 2).obj ((chainFamilies.{u} 1).obj a ⋙ discrete)).Obj)
    (j : Fin a.card) : Prop :=
  chainTypeZeroEquiv (familyChains a w j)

/-- Two families of chains at the lowest level with the same truth values are equal. -/
theorem familyValue_eq_iff (x y) :
    familyValue a x = familyValue a y ↔ familyChains a x = familyChains a y :=
  ⟨fun h => funext fun j => chainTypeZeroEquiv.injective (congrFun h j),
    fun h => funext fun j => congrArg (fun c => (chainTypeZeroEquiv (c j) : Prop)) h⟩

/-- Every family of truth values lies under an object, and two objects are equivalent exactly
when the same family lies under both. -/
theorem surjective_familyValue_and_isEquivalentObj_iff (m : SegalGamma) :
    Function.Surjective (familyValue.{u} (FinPtd.ofGamma.obj m)) ∧
      ∀ x y, IsEquivalentObj ((chainGamma.{u} 1 ⋙ underlyingSegal 2).obj m) x y ↔
        familyValue (FinPtd.ofGamma.obj m) x = familyValue (FinPtd.ofGamma.obj m) y := by
  obtain ⟨hs, he⟩ := surjective_objMap_and_isEquivalentObj_iff_underlyingSegal_two_comp_discrete
    ((chainFamilies.{u} 1).obj (FinPtd.ofGamma.{u}.obj m))
    (fun i K => (isCompleteSegalSpace_chainGamma_one_slice m i K).1)
    (fun i K => isCompleteSegalSpace_chainGamma_one_slice m i (zeroAfter i K))
  refine ⟨fun p => ?_, fun x y => (he x y).trans (familyValue_eq_iff _ x y).symm⟩
  obtain ⟨w, hw⟩ := hs fun j => chainTypeZeroEquiv.{u}.symm (p j)
  have hw' : familyChains (FinPtd.ofGamma.obj m) w = fun j => chainTypeZeroEquiv.{u}.symm (p j) :=
    hw
  refine ⟨w, funext fun j => ?_⟩
  rw [familyValue, hw']
  exact chainTypeZeroEquiv.{u}.apply_symm_apply (p j)

/-- The map induced by a map of `Γ` takes the disjunctions over its fibres of the families of
truth values under objects. -/
theorem familyValue_map_iff {m m' : SegalGamma} (f : m ⟶ m')
    (w : ((chainGamma.{u} 1 ⋙ underlyingSegal 2).obj m).Obj)
    (j : Fin (FinPtd.ofGamma.{u}.obj m').card) :
    familyValue (FinPtd.ofGamma.obj m')
        (objMap ((chainGamma.{u} 1 ⋙ underlyingSegal 2).map f) w) j ↔
      ∃ i, FinPtd.ofGamma.{u}.map f i = some j ∧ familyValue (FinPtd.ofGamma.obj m) w i := by
  have h : familyChains (FinPtd.ofGamma.obj m')
      (objMap ((underlyingSegal 2).map ((chainGamma.{u} 1).map f)) w) =
      ((chainFamilies 1).map (FinPtd.ofGamma.map f)).app (op (zeroIndex 2))
        (familyChains (FinPtd.ofGamma.obj m) w) := by
    unfold familyChains
    exact objMap_underlyingSegalCounit_map ((chainGamma 1).map f) w
  show chainTypeZeroEquiv (familyChains (FinPtd.ofGamma.obj m')
      (objMap ((underlyingSegal 2).map ((chainGamma.{u} 1).map f)) w) j) ↔ _
  rw [h]
  exact Iff.rfl

end InfinityCat.PropFam

namespace HigherCat

open NUpleSimplicialSpace

/-- A pointed Morita category with one tensor product of the truth values with disjunction,
with its values: its objects at `⟨k⟩` up to equivalence are the families of `k` truth values,
and the map induced by a map of `Γ` takes the disjunctions over its fibres. In particular it
has at `⟨1⟩` two objects that are not equivalent, and its fold map is disjunction. -/
theorem exists_isPointedMoritaGamma_truthValues_one_values :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1))
      (t : ∀ k : ℕ, (B.obj k).Obj → Fin k → Prop),
      IsPointedMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) 1 B ∧
        (∀ k, Function.Surjective (t k)) ∧
        (∀ k x y, IsEquivalentObj (B.obj k) x y ↔ t k x = t k y) ∧
        ∀ (k k' : ℕ) (f : @Quiver.Hom SegalGamma _ k k') (x : (B.obj k).Obj) (j : Fin k'),
          t k' (objMap (B.map f) x) j ↔
            ∃ i, FinPtd.ofGamma.{u}.map f i = some j ∧ t k x i :=
  ⟨PropFam.chainGamma.{u} 1 ⋙ underlyingSegal 2,
    fun k => PropFam.familyValue (FinPtd.ofGamma.{u}.obj k),
    isPointedMoritaGamma_chainGamma_one,
    fun k => (PropFam.surjective_familyValue_and_isEquivalentObj_iff k).1,
    fun k => (PropFam.surjective_familyValue_and_isEquivalentObj_iff k).2,
    fun _ _ f x j => PropFam.familyValue_map_iff f x j⟩

end HigherCat
