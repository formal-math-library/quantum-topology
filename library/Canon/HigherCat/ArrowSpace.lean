import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.HomotopyPullback
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# The space of arrows between two objects of an n-uple simplicial space

For two objects `x`, `y` of an (n+1)-uple simplicial space `X` the arrows from `x` to `y` form an
n-uple simplicial space `X.homSpace x y`, computed level by level as a homotopy fibre of
`X_{1, •} ⟶ X_{0, •} × X_{0, •}`.

## Main definitions

* `HigherCat.hoPullbackFunctor f g`: the levelwise homotopy fibre product of diagrams.
* `HigherCat.NUpleSimplicialSpace.objPoint X x`: the degenerate images of an object in all
  levels `X_{0, k}`.
* `HigherCat.NUpleSimplicialSpace.homSpace X x y`: the n-uple simplicial space of arrows.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Levelwise

variable {J : Type*} [Category J] {F G H F' G' H' : J ⥤ SSet.{u}}

/-- The levelwise homotopy fibre product of two maps of diagrams of simplicial sets with the
same target: its value at `j` is the path-space homotopy fibre product of the components
at `j`. -/
noncomputable def hoPullbackFunctor (f : F ⟶ H) (g : G ⟶ H) : J ⥤ SSet.{u} where
  obj j := hoPullback (f.app j) (g.app j)
  map φ := hoPullback.map (F.map φ) (G.map φ) (H.map φ) (f.naturality φ).symm
    (g.naturality φ).symm
  map_id j := by
    have := hoPullback.map_id (f := f.app j) (g := g.app j)
    convert this <;> simp
  map_comp φ ψ := by
    rw [hoPullback.map_comp]
    congr 1 <;> simp

/-- The map of levelwise homotopy fibre products induced by a map of cospans of diagrams. -/
noncomputable def hoPullbackFunctor.map {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}
    (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') :
    hoPullbackFunctor f g ⟶ hoPullbackFunctor f' g' where
  app j := hoPullback.map (a.app j) (b.app j) (c.app j)
    (by rw [← NatTrans.comp_app, h₁, NatTrans.comp_app])
    (by rw [← NatTrans.comp_app, h₂, NatTrans.comp_app])
  naturality j j' φ := by
    dsimp only [hoPullbackFunctor]
    rw [hoPullback.map_comp, hoPullback.map_comp]
    congr 1 <;> simp

end Levelwise

/-- Any two morphisms from a multi-index to the zero multi-index are equal. -/
theorem hom_zeroIndex_ext {m : ℕ} {K : Fin m → SimplexCategory} (f g : K ⟶ zeroIndex m) :
    f = g :=
  funext fun _ => Subsingleton.elim _ _

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The degenerate images of an object `x` of `X` in all the levels `X_{0, k}`, as a map from
the constant diagram on a point to `X_{0, •}`. -/
noncomputable def objPoint (x : X.Obj) :
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ X.curry _⦋0⦌ where
  app k := SSet.const ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x)
  naturality k k' φ := by
    have h : toZero ((consFunctor n).obj (⦋0⦌, k'.unop)) =
        (consFunctor n).map ((𝟙 ⦋0⦌, φ.unop) :
          ((⦋0⦌, k'.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋0⦌, k.unop)) ≫
        toZero ((consFunctor n).obj (⦋0⦌, k.unop)) := hom_zeroIndex_ext _ _
    refine (Category.id_comp _).trans ?_
    rw [h, op_comp, X.map_comp]
    exact (SSet.const_comp
      ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x)
      ((X.curry _⦋0⦌).map φ)).symm

/-- The n-uple simplicial space of arrows from `x` to `y` in an (n+1)-fold Segal space `X`,
for two objects `x` and `y`: its level `k` is the homotopy fibre, over the degenerate images of
`x` and `y`, of the map `X_{1, k} ⟶ X_{0, k} × X_{0, k}` sending an arrow to its source and
target. The levels of an (n+1)-fold Segal space are Kan complexes, because `IsSegalSpace` asks
this of every slice, so there the path-space model `hoPullback` computes the homotopy fibre: it
is invariant under levelwise weak equivalences, and the result is again an n-fold Segal space.

See more: calaque-scheimbauer-infinity-n-cobordisms p.17
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: on an (n+1)-uple simplicial space outside the source's domain, the (n+1)-fold Segal spaces, the same formula is a default value, not claimed to be a homotopy fibre; inside it all levels are Kan, so it is one; paths run from the end points of the arrow to the images of `x` and `y`. -/
noncomputable def homSpace (x y : X.Obj) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (X.objPoint x) (X.objPoint y))

end NUpleSimplicialSpace

end HigherCat
