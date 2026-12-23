import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.Lax

/-!
# Factorization categories along a change of the families

A functor `l` between categories of finite families of finite sets that keeps the indices, the
families of empty sets and the projections to the members carries lax factorization categories back:
the new infinity-category of a set `S` is the old one of its image.

## Main definitions

* `ComplementaryLemmas.PointFamily.mapSets`: the functor of a map of finite sets.
* `ComplementaryLemmas.LaxFactorizationCategory.relabel`
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- A functor between categories of families *keeps members* if it keeps the indices, the families
of empty sets, and the morphisms that only forget members. -/
structure PointFamily.KeepsMembers {P P' : Type u} (l : PointFamily P ⥤ PointFamily P') : Prop where
  index : l ⋙ PointFamily.index P' = PointFamily.index P
  empty : PointFamily.empty P ⋙ l = PointFamily.empty P'
  isUnion {S T : PointFamily P} (f : S ⟶ T) : PointFamily.Hom.IsUnion f →
    FinPtd.IsInert ((PointFamily.index P).map f) → PointFamily.Hom.IsUnion (l.map f)

/-- The functor that replaces the members of a family, for a monotone map that preserves disjoint
sets. -/
def PointFamily.mapSets {P P' : Type u} (l : Finset P → Finset P') (hl : Monotone l)
    (hd : ∀ S T, Disjoint S T → Disjoint (l S) (l T)) : PointFamily P ⥤ PointFamily P' where
  obj S := ⟨S.card, fun i => l (S.set i)⟩
  map f := ⟨f.map, fun h => hl (f.subset h), fun h h' hne => hd _ _ (f.disjoint h h' hne)⟩

/-- It keeps members if it keeps the empty set. -/
theorem PointFamily.keepsMembers_mapSets {P P' : Type u} {l : Finset P → Finset P'}
    {hl : Monotone l} {hd : ∀ S T, Disjoint S T → Disjoint (l S) (l T)} (h : l ∅ = ∅) :
    PointFamily.KeepsMembers (PointFamily.mapSets l hl hd) where
  index := rfl
  empty := by
    have key : ∀ (E : Finset P') (hE : E = ∅), ({
        obj := fun n => ⟨n.card, fun _ => E⟩
        map := fun f => ⟨f, fun _ => Finset.Subset.refl E,
          fun _ _ _ => hE ▸ Finset.disjoint_empty_left E⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl } : FinPtd.{u} ⥤ PointFamily P') = PointFamily.empty P' := by
      rintro _ rfl
      rfl
    exact key (l ∅) h
  isUnion {S T} f hf hi j p hp := by
    obtain ⟨i, hij, hu⟩ := hi j
    have hST : S.set i = T.set j := (f.subset hij).antisymm fun p hp => by
      obtain ⟨i', hi', hp'⟩ := hf j p hp
      obtain rfl := hu i' hi'
      exact hp'
    exact ⟨i, hij, (congrArg (fun U => p ∈ l U) hST).mpr hp⟩

namespace LaxFactorizationCategory

variable {P P' : Type u} {V : PresentableBase.{w, u}} (C : LaxFactorizationCategory P' V)
  (l : PointFamily P ⥤ PointFamily P') (hl : PointFamily.KeepsMembers l)

/-- The lax factorization category along a functor that keeps members. -/
def relabel : LaxFactorizationCategory P V where
  toMap := SSet.uliftFunctor.{u + 1, u}.map (nerveMap l) ≫ C.toMap
  toMap_proj := by
    have h : nerveMap l ≫ PointFamily.toNFin P' = PointFamily.toNFin P :=
      congrArg (fun F : PointFamily P ⥤ FinPtd.{u} => nerveMap F) hl.index
    rw [Category.assoc, C.toMap_proj, ← Category.assoc, ← Functor.map_comp, h]
  isCoCartesianEdge_of_isInert e he hi := by
    have hi' := (congrArg (fun F : PointFamily P ⥤ FinPtd.{u} =>
      NFin.IsInertEdge ((nerveMap F).app _ e)) hl.index).mpr hi
    exact C.isCoCartesianEdge_of_isInert _ (hl.isUnion (ComposableArrows.hom e) he hi) hi'
  toMap_empty := by
    rw [← C.toMap_empty, ← Category.assoc, ← Functor.map_comp]
    exact congrArg (fun F : FinPtd.{u} ⥤ PointFamily P' =>
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap F) ≫ C.toMap) hl.empty

end LaxFactorizationCategory

end ComplementaryLemmas

end
