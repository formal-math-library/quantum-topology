import Canon.Export.Higher.RelativeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Simplicial sets with small sets of simplices

The functors between simplicial sets with small sets of simplices and the relative nerve of a
diagram of such simplicial sets on a small category have small sets of simplices.

## Main results

* `ComplementaryLemmas.SmallSimplicial.small_ihom`: simplicial sets of functors.
* `ComplementaryLemmas.SmallSimplicial.small_relativeNerve`: relative nerves.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open Export (relativeNerve RelativeNerveSimplex)

namespace ComplementaryLemmas.SmallSimplicial

/-- The functors from a small category to a small category form a small set. -/
theorem small_functor {J : Type} [SmallCategory J] {K : Type u} [Category.{v} K] [Small.{w} K]
    [LocallySmall.{w} K] : Small.{w} (J ⥤ K) := by
  refine small_of_injective (β := Σ o : J → K, ∀ a b : J, (a ⟶ b) → (o a ⟶ o b))
    (f := fun F => ⟨F.obj, fun a b f => F.map f⟩) fun F G h => ?_
  obtain ⟨o, m, _, _⟩ := F
  obtain ⟨o', m', _, _⟩ := G
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : @m = @m' := eq_of_heq h
  rfl

/-- The small form of a category of the lowest universe has a small set of objects. -/
theorem small_asSmall {C : Type} [SmallCategory C] : Small.{w} (AsSmall.{u} C) :=
  inferInstanceAs (Small.{w} (ULift.{u} C))

/-- The small form of a category of the lowest universe has small sets of arrows. -/
theorem locallySmall_asSmall {C : Type} [SmallCategory C] : LocallySmall.{w} (AsSmall.{u} C) :=
  ⟨fun a b => inferInstanceAs (Small.{w} (ULift.{u} (AsSmall.down.obj a ⟶ AsSmall.down.obj b)))⟩

variable {A X : SSet.{u}}

/-- The maps from a small simplicial set to a small simplicial set form a small set. -/
theorem small_hom (hA : ∀ n, Small.{w} (A.obj n)) (hX : ∀ n, Small.{w} (X.obj n)) :
    Small.{w} (A ⟶ X) :=
  small_of_injective (β := ∀ n, A.obj n → X.obj n) (f := fun f n => f.app n) fun _ _ h =>
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun a => congrFun (congrFun h n) a)

/-- The standard simplices are small. -/
theorem small_stdSimplex (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    Small.{w} ((stdSimplex.{u}.obj n).obj m) :=
  small_map (stdSimplex.objEquiv (n := n) (m := m))

/-- The functors from a small simplicial set to a small simplicial set form a small simplicial
set. -/
theorem small_ihom (hA : ∀ n, Small.{w} (A.obj n)) (hX : ∀ n, Small.{w} (X.obj n))
    (n : SimplexCategoryᵒᵖ) : Small.{w} (((ihom A).obj X).obj n) := by
  have : Small.{w} ((tensorLeft A).obj (stdSimplex.obj n.unop) ⟶ X) := small_hom (fun m => by
    have := hA m
    have := small_stdSimplex.{w, u} n.unop m
    exact small_prod (α := A.obj m) (β := (stdSimplex.{u}.obj n.unop).obj m)) hX
  exact small_map (yonedaEquiv.symm.trans ((ihom.adjunction A).homEquiv _ _).symm)

/-- The relative nerve of a small diagram of small simplicial sets is small. -/
theorem small_relativeNerve {I : Type u} [SmallCategory I] [Small.{w} I] [LocallySmall.{w} I]
    {F : I ⥤ SSet.{u}} (hF : ∀ i n, Small.{w} ((F.obj i).obj n)) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((relativeNerve F).obj n) := by
  have : Small.{w} (ComposableArrows I n.unop.len) := small_functor
  refine small_of_injective (β := Σ c : ComposableArrows I n.unop.len, ∀ (k : SimplexCategory)
    (θ : k ⟶ n.unop), (F.obj (c.obj (θ.toOrderHom (Fin.last k.len)))).obj (op k))
    (f := fun s : RelativeNerveSimplex F n.unop => ⟨s.chain, s.family⟩) fun s t h => ?_
  obtain ⟨c, f, _⟩ := s
  obtain ⟨c', f', _⟩ := t
  cases h
  rfl

end ComplementaryLemmas.SmallSimplicial
