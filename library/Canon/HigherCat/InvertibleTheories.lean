import Canon.HigherCat.PicardSubgroupoid
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# The space of invertible theories

The invertible symmetric monoidal functors form a part of the space of all symmetric monoidal
functors, closed under the paths in it.  A map out of the source and a functor into the maximal
Picard subgroupoid of the target give such a functor.  Both spaces are functorial in the target.

## Main definitions

* `HigherCat.symmMonoidalFun.invertibleTheories A B`: the space of invertible theories.
* `HigherCat.symmMonoidalFun.picardComparison a B`: restriction along `a : A ⟶ R` followed by
  the inclusion of the maximal Picard subgroupoid.
* `HigherCat.symmMonoidalFun.postcomp A f`: composition of theories with a map of targets.
* `HigherCat.picardSubgroupoid.map f`: the restriction of `f` to maximal Picard subgroupoids.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The space of invertible theories: the simplicial subset of the space of objects of
`symmMonoidalFun A B` on the simplices whose vertices are all invertible theories. When `B` is
complete it is the `∞`-groupoid of invertible theories and their equivalences.

See more: schommer-pries-tori-detect-invertibility p.6
Convention: the full part of the space of all theories on the invertible ones; a path in it is an equivalence of theories. -/
def symmMonoidalFun.invertibleTheories (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun A B).core.Subcomplex where
  obj Δ := {s | ∀ v : ⦋0⦌ ⟶ Δ.unop,
    symmMonoidalFun.IsInvertibleTheory ((symmMonoidalFun A B).core.map v.op s)}
  map f s hs v := by
    have h := hs (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp] at h

/-- For a map `a : A ⟶ R` the map of spaces that sends a symmetric monoidal functor from `R` to
the maximal Picard subgroupoid of `B` to its restriction along `a` followed by the inclusion into
`B`; it is natural in `B`.

See more: schommer-pries-tori-detect-invertibility p.6
Convention: spaces of functors are the spaces of objects of `symmMonoidalFun`; the source's case is a groupoid completion a of a bordism category, and pic(B) is `picardSubgroupoid B`. -/
def symmMonoidalFun.picardComparison {A R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (a : A ⟶ R)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun R (picardSubgroupoid B)).core ⟶ (symmMonoidalFun A B).core :=
  coherentNat.precomp (Functor.uncurry.map a ▷ _) _ ≫
    coherentNat.postcomp _ (Functor.uncurry.map (picardSubgroupoid.inclusion B))

/-- Composition with a map `f : B ⟶ B'` of targets, as a map from the space of symmetric monoidal
functors `A → B` to that of the functors `A → B'`.

See more: schommer-pries-tori-detect-invertibility p.6
Convention: this is the functoriality in the target by which the classification of invertible theories is natural; spaces of functors are the spaces of objects of `symmMonoidalFun`. -/
def symmMonoidalFun.postcomp (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : B ⟶ B') :
    (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A B').core :=
  coherentNat.postcomp _ (Functor.uncurry.map f)

/-- A map of functors from `Γ` commutes with cutting points out of simplices. -/
theorem picardSubgroupoid.part_natTrans {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (f : B ⟶ B') {k : SegalGamma} {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (v : ⦋0⦌ ⟶ Δ.unop) (s : ((B.obj k).obj m).obj Δ) :
    picardSubgroupoid.part B' φ g v (((f.app k).app m).app Δ s) =
      ((f.app (1 : ℕ)).app (op i)).app (op ⦋0⦌) (picardSubgroupoid.part B φ g v s) := by
  unfold picardSubgroupoid.part
  rw [← NatTrans.naturality_apply ((f.app k).app m) v.op s]
  refine Eq.trans (congrArg _ (congrArg (fun α => (α.app m).app (op ⦋0⦌)
    (((B.obj k).obj m).map v.op s)) (f.naturality φ)).symm) ?_
  exact (congrArg (fun α => α.app (op ⦋0⦌) (((B.map φ).app m).app (op ⦋0⦌)
    (((B.obj k).obj m).map v.op s))) ((f.app (1 : ℕ)).naturality g.op)).symm

/-- A map of functors from `Γ` carries invertible objects to invertible objects. -/
theorem IsInvertibleObj.map {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : B ⟶ B')
    {x : (B.obj (1 : ℕ)).Obj} (hx : IsInvertibleObj B x) :
    IsInvertibleObj B' (objMap (f.app (1 : ℕ)) x) := by
  obtain ⟨y, p, e, h₁, h₂, h₃⟩ := hx
  have nat : ∀ {a b : SegalGamma} (φ : a ⟶ b) (z : (B.obj a).Obj),
      objMap (B'.map φ) (objMap (f.app a) z) = objMap (f.app b) (objMap (B.map φ) z) :=
    fun φ z => (congrArg (fun α => objMap α z) (f.naturality φ)).symm
  refine ⟨objMap (f.app (1 : ℕ)) y, objMap (f.app (2 : ℕ)) p, objMap (f.app (0 : ℕ)) e, ?_, ?_, ?_⟩
  · rw [nat]; exact isEquivalentObj_objMap _ h₁
  · rw [nat]; exact isEquivalentObj_objMap _ h₂
  · rw [nat, nat]; exact isEquivalentObj_objMap _ h₃

/-- A map of functors from `Γ` carries kept simplices to kept simplices. -/
theorem picardSubgroupoid.range_natTrans_le {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (f : B ⟶ B') (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range ((picardSubgroupoid.level B k m).ι ≫ (f.app k).app m) ≤
      picardSubgroupoid.level B' k m := by
  rintro Δ _ ⟨s, rfl⟩ φ v
  refine ⟨fun g => ?_, fun j hj hjn g => ?_⟩
  · exact (congrArg (IsInvertibleObj B') (picardSubgroupoid.part_natTrans f φ g v s.1)).mpr
      (((s.2 φ v).1 g).map f)
  · refine (congrArg (IsInvertible _) (picardSubgroupoid.part_natTrans f φ g v s.1)).mpr ?_
    exact IsInvertible.map
      (X := (B.obj (1 : ℕ)).cellLine j) (X' := (B'.obj (1 : ℕ)).cellLine j)
      { app := fun a => (f.app (1 : ℕ)).app (op ((cellIndexFunctor j n).obj (a.unop, ⦋0⦌)))
        naturality := fun _ _ _ => (f.app (1 : ℕ)).naturality _ }
      ((s.2 φ v).2 j hj hjn g)

/-- The map of maximal Picard subgroupoids induced by a map `f : B ⟶ B'`: the restriction of `f`,
which carries invertible objects and morphisms to invertible ones.

See more: schommer-pries-tori-detect-invertibility p.6
Convention: pic is `picardSubgroupoid`, functorial for the strict maps of functors from `Γ`. -/
def picardSubgroupoid.map {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : B ⟶ B') :
    picardSubgroupoid B ⟶ picardSubgroupoid B' where
  app k :=
    { app := fun m => SSet.Subcomplex.lift _ (picardSubgroupoid.range_natTrans_le f k m)
      naturality := fun m m' h => by
        ext Δ s
        apply Subtype.ext
        exact congrArg (fun α => α.app Δ s.1) ((f.app k).naturality h) }
  naturality k k' ψ := by
    ext m Δ s
    apply Subtype.ext
    exact congrArg (fun α => (α.app m).app Δ s.1) (f.naturality ψ)

end HigherCat
