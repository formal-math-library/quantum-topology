/-
Retracts of finite sums of compact projective objects, and equivalences of compact projective
objects.
-/
import Canon.CategoryTheory.Linear.CompactProjective
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Compact projective objects under retracts and equivalences

Over a commutative ring `k`, an object that is a retract of a finite sum of compact projective
objects is compact projective, and a linear equivalence restricts to an equivalence of the full
subcategories of compact projective objects. This is the version over a commutative ring of
`PrTensorLemmas.isCompactProjective_of_sum_comp_eq_id` and
`PrTensorLemmas.isCompactProjective_obj_of_isEquivalence`, which are stated over fields for the
compact projective objects of `PrTensor`.

## Main definitions and results

* `CategoryTheory.Linear.isCompactProjective_of_sum`
* `CategoryTheory.Linear.isCompactProjective_obj`
* `CategoryTheory.Linear.compactProjectiveRestrict`: the functor between the full subcategories,
  an equivalence.
-/

universe w v u u'

namespace CategoryTheory

open Limits Opposite

namespace Linear

variable {k : Type w} [CommRing k] {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]

/-- A retract of a finite sum of compact projective objects is compact projective. -/
theorem isCompactProjective_of_sum {x : X} {ι : Type*} [Fintype ι] (z : ι → X)
    (hz : ∀ i, IsCompactProjective k (z i)) (u : ∀ i, z i ⟶ x) (v : ∀ i, x ⟶ z i)
    (h : ∑ i, v i ≫ u i = 𝟙 x) : IsCompactProjective k x := by
  constructor
  intro J _
  constructor
  intro K
  constructor
  intro c hc
  have := hz
  let hi (i : ι) : IsColimit (((linearCoyoneda k X).obj (op (z i))).mapCocone c) :=
    (hz i).preservesColimitsOfShape.preservesColimit.preserves hc |>.some
  let push (i : ι) := (linearCoyoneda k X).map (u i).op
  let pull (i : ι) := (linearCoyoneda k X).map (v i).op
  have hsum (y : X) : ∑ i, (push i).app y ≫ (pull i).app y =
      𝟙 (((linearCoyoneda k X).obj (op x)).obj y) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
    rw [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply]
    have hg (g' : x ⟶ y) : ∑ i, v i ≫ u i ≫ g' = g' := by
      simp_rw [← Category.assoc, ← Preadditive.sum_comp, h, Category.id_comp]
    exact hg g
  let restr (s : Cocone (K ⋙ (linearCoyoneda k X).obj (op x))) (i : ι) :
      Cocone (K ⋙ (linearCoyoneda k X).obj (op (z i))) :=
    (Cocone.precompose (Functor.whiskerLeft K (pull i))).obj s
  refine ⟨{
    desc := fun s => ∑ i, (push i).app c.pt ≫ (hi i).desc (restr s i)
    fac := fun s j => ?_
    uniq := fun s m hm => ?_ }⟩
  · have e (i : ι) : (((linearCoyoneda k X).obj (op x)).mapCocone c).ι.app j ≫
          (push i).app c.pt ≫ (hi i).desc (restr s i) =
        ((push i).app (K.obj j) ≫ (pull i).app (K.obj j)) ≫ s.ι.app j := by
      rw [Functor.mapCocone_ι_app, (push i).naturality_assoc, Category.assoc]
      exact congrArg ((push i).app (K.obj j) ≫ ·) ((hi i).fac (restr s i) j)
    rw [Preadditive.comp_sum, Finset.sum_congr rfl fun i _ => e i, ← Preadditive.sum_comp, hsum]
    exact Category.id_comp _
  · have e (i : ι) : (pull i).app c.pt ≫ m = (hi i).desc (restr s i) := by
      refine (hi i).uniq (restr s i) _ fun j => ?_
      rw [Functor.mapCocone_ι_app, (pull i).naturality_assoc]
      exact congrArg ((pull i).app (K.obj j) ≫ ·) (hm j)
    simp_rw [← e, ← Category.assoc, ← Preadditive.sum_comp, hsum]
    exact (Category.id_comp m).symm

variable {Y : Type u'} [Category.{v} Y] [Preadditive Y] [Linear k Y]

/-- A linear equivalence sends compact projective objects to compact projective objects. -/
theorem isCompactProjective_obj (F : X ⥤ Y) [F.IsEquivalence] [F.Additive] [F.Linear k] {x : X}
    (hx : IsCompactProjective k x) : IsCompactProjective k (F.obj x) := by
  let i : (linearCoyoneda k X).obj (op x) ≅ F ⋙ (linearCoyoneda k Y).obj (op (F.obj x)) :=
    NatIso.ofComponents (fun y => LinearEquiv.toModuleIso
      (LinearEquiv.ofBijective (F.mapLinearMap k : (x ⟶ y) →ₗ[k] (F.obj x ⟶ F.obj y))
        ⟨F.map_injective, F.map_surjective⟩))
      (fun f => ModuleCat.hom_ext (LinearMap.ext fun g => F.map_comp g f))
  have := hx
  unfold IsCompactProjective at *
  exact preservesColimits_of_natIso (Functor.isoWhiskerLeft F.inv i ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)

variable (k) in
/-- A linear equivalence, restricted to the compact projective objects. -/
def compactProjectiveRestrict (F : X ⥤ Y) [F.IsEquivalence] [F.Additive] [F.Linear k] :
    (IsCompactProjective k (X := X)).FullSubcategory ⥤
      (IsCompactProjective k (X := Y)).FullSubcategory :=
  (IsCompactProjective k).lift ((IsCompactProjective k).ι ⋙ F) fun x =>
    isCompactProjective_obj F x.property

variable (F : X ⥤ Y) [F.IsEquivalence] [F.Additive] [F.Linear k]

instance : (compactProjectiveRestrict k F).Additive where
  map_add := ObjectProperty.hom_ext _ (F.map_add)

instance : (compactProjectiveRestrict k F).Linear k where
  map_smul _ _ := ObjectProperty.hom_ext _ (F.map_smul _ _)

instance : (compactProjectiveRestrict k F).IsEquivalence where
  faithful := ⟨fun h => ObjectProperty.hom_ext _
    (F.map_injective (congrArg (fun g => g.hom) h))⟩
  full := ⟨fun g => ⟨ObjectProperty.homMk (F.preimage g.hom),
    ObjectProperty.hom_ext _ (F.map_preimage g.hom)⟩⟩
  essSurj := ⟨fun y => by
    have : F.asEquivalence.functor.Additive := ‹F.Additive›
    have : F.asEquivalence.functor.Linear k := ‹F.Linear k›
    have : F.inv.Additive := inferInstanceAs F.asEquivalence.inverse.Additive
    have : F.inv.Linear k := F.asEquivalence.inverseLinear k
    exact ⟨⟨_, isCompactProjective_obj F.inv y.property⟩,
      ⟨(IsCompactProjective k (X := Y)).isoMk (F.asEquivalence.counitIso.app y.obj)⟩⟩⟩

end Linear

end CategoryTheory
