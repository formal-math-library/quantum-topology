/-
The homotopy category of a simplicial space with discrete levels is Mathlib's homotopy category
of the simplicial set of its levels, naturally in the simplicial set.
-/
import Canon.Lemmas.HigherCat.HoCatDiscrete
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# The homotopy category of a simplicial set

A simplicial set is a simplicial space with discrete levels. Its homotopy category in the sense of
Calaque and Scheimbauer, `HigherCat.hoCat`, is the homotopy category that Mathlib attaches to a
simplicial set, `SSet.hoFunctor`, and the functor `HigherCat.hoCat.map` that a map induces is the
one of Mathlib.

## Main definitions

* `Checks.HomotopyCategory.hoCatFunctor`: the homotopy category as a functor on simplicial sets.
* `Checks.HomotopyCategory.hoFunctorIso`: the natural isomorphism with Mathlib's functor.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace Checks.HomotopyCategory

/-- The homotopy category of the simplicial space with discrete levels, as a functor on simplicial
sets. -/
noncomputable def hoCatFunctor : SSet.{u} ⥤ Cat.{u, u} where
  obj N := Cat.of (hoCat (discreteSpace.obj N))
  map f := (hoCat.map (discreteSpace.map f)).toCatHom
  map_id N := by
    ext1
    rw [discreteSpace.map_id]
    exact hoCat.map_id _
  map_comp f g := by
    ext1
    rw [discreteSpace.map_comp]
    exact hoCat.map_comp _ _

variable (N : SSet.{u})

/-- An edge of a simplicial set gives a morphism between its end points in the homotopy category
of the simplicial space with discrete levels. -/
noncomputable def edgeHom {x y : N _⦋0⦌} (e : N.Edge x y) :
    hoCat.mk (X := discreteSpace.obj N) x ⟶ hoCat.mk (X := discreteSpace.obj N) y :=
  hoCat.homMk ((discreteSpace.homObjEquiv N x y).symm e)

/-- The class of an arrow is the morphism given by its edge. -/
theorem edgeHom_homObjEquiv {x y : N _⦋0⦌} (a : ((discreteSpace.obj N).homSpace x y).Obj) :
    edgeHom N (discreteSpace.homObjEquiv N x y a) = hoCat.homMk a := by
  rw [edgeHom, Equiv.symm_apply_apply]

/-- A degenerate edge gives the identity. -/
theorem edgeHom_id (x : N _⦋0⦌) :
    edgeHom N (SSet.Edge.id x) = 𝟙 (hoCat.mk (X := discreteSpace.obj N) x) := by
  rw [← discreteSpace.homObjEquiv_idHom, edgeHom_homObjEquiv]
  exact hoCat.homMk_idHom (X := discreteSpace.obj N) x

/-- The short edges of a triangle compose to its long edge. -/
theorem edgeHom_comp {x y z : N _⦋0⦌} {e₀₁ : N.Edge x y} {e₁₂ : N.Edge y z} {e₀₂ : N.Edge x z}
    (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) : edgeHom N e₀₁ ≫ edgeHom N e₁₂ = edgeHom N e₀₂ :=
  discreteSpace.homMk_symm_comp_of_compStruct N h

/-- The functor from Mathlib's homotopy category of a simplicial set that sends a vertex to itself
and the class of an edge to the class of that edge. -/
noncomputable def toHoCat :
    ((SSet.truncation 2).obj N).HomotopyCategory ⥤ hoCat (discreteSpace.obj N) :=
  SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj N)
    (fun x => hoCat.mk (X := discreteSpace.obj N) x)
    (fun e => edgeHom N (.ofTruncated e)) (fun x => edgeHom_id N x)
    (fun h => edgeHom_comp N (.ofTruncated h))

/-- The functor to Mathlib's homotopy category of a simplicial set that sends a vertex to itself
and the class of an edge to the class of that edge. -/
noncomputable def ofHoCat :
    hoCat (discreteSpace.obj N) ⥤ ((SSet.truncation 2).obj N).HomotopyCategory :=
  discreteSpace.hoCatLift N (fun x => .mk (V := (SSet.truncation 2).obj N) x)
    (fun _ _ e => SSet.Truncated.HomotopyCategory.homMk e.toTruncated)
    (fun x => SSet.Truncated.HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj N) x)
    (fun _ _ _ _ _ _ h => SSet.Truncated.HomotopyCategory.homMk_comp_homMk h.toTruncated)

/-- The functor from Mathlib's homotopy category sends the class of an edge to its class. -/
theorem toHoCat_map_homMk {x y : N _⦋0⦌} (e : N.Edge x y) :
    (toHoCat N).map (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) = edgeHom N e :=
  SSet.Truncated.HomotopyCategory.lift_map_homMk (V := (SSet.truncation 2).obj N)
    (fun x => hoCat.mk (X := discreteSpace.obj N) x) (fun e => edgeHom N (.ofTruncated e))
    (fun x => edgeHom_id N x) (fun h => edgeHom_comp N (.ofTruncated h)) e.toTruncated

/-- The functor to Mathlib's homotopy category sends the class of an edge to its class. -/
theorem ofHoCat_map_edgeHom {x y : N _⦋0⦌} (e : N.Edge x y) :
    (ofHoCat N).map (edgeHom N e) = SSet.Truncated.HomotopyCategory.homMk e.toTruncated := by
  refine (discreteSpace.hoCatLift_map_homMk N _ _ _ _ _).trans ?_
  rw [Equiv.apply_symm_apply]

/-- The two functors are inverse to each other. -/
theorem toHoCat_comp_ofHoCat : toHoCat N ⋙ ofHoCat N = 𝟭 _ := by
  refine SSet.Truncated.HomotopyCategory.functor_ext (V := (SSet.truncation 2).obj N)
    (fun _ => rfl) fun x y e => ?_
  have h := (congrArg (ofHoCat N).map (toHoCat_map_homMk N (.ofTruncated e))).trans
    (ofHoCat_map_edgeHom N (.ofTruncated e))
  simpa using! h

/-- The two functors are inverse to each other. -/
theorem ofHoCat_comp_toHoCat : ofHoCat N ⋙ toHoCat N = 𝟭 _ := by
  refine hoCat.functor_ext (X := discreteSpace.obj N) (fun _ => rfl) fun x y a => ?_
  have h := (congrArg (toHoCat N).map (ofHoCat_map_edgeHom N
    (discreteSpace.homObjEquiv N x y a))).trans (toHoCat_map_homMk N _)
  have ha := edgeHom_homObjEquiv N a
  exact heq_of_eq ((congrArg (fun φ => (toHoCat N).map ((ofHoCat N).map φ)) ha.symm).trans
    (h.trans ha))

/-- Mathlib's homotopy category of a simplicial set is isomorphic to the homotopy category of the
simplicial space with discrete levels. -/
noncomputable def hoFunctorObjIso : SSet.hoFunctor.obj N ≅ hoCatFunctor.obj N where
  hom := (toHoCat N).toCatHom
  inv := (ofHoCat N).toCatHom
  hom_inv_id := by
    ext1
    exact toHoCat_comp_ofHoCat N
  inv_hom_id := by
    ext1
    exact ofHoCat_comp_toHoCat N

/-- A map of simplicial sets sends the class of an edge to the class of its image. -/
theorem map_edgeHom {N M : SSet.{u}} (f : N ⟶ M) {x y : N _⦋0⦌} (e : N.Edge x y) :
    (hoCat.map (discreteSpace.map f)).map (edgeHom N e) = edgeHom M (e.map f) := by
  refine (hoCat.map_map_homMk (discreteSpace.map f) _).trans
    ((edgeHom_homObjEquiv M _).symm.trans (congrArg (edgeHom M)
      ((discreteSpace.homObjEquiv_homSpaceMap x y f _).trans ?_)))
  rw [Equiv.apply_symm_apply]

/-- **The homotopy category of a simplicial set.** Mathlib's homotopy category of a simplicial set
is naturally isomorphic to that of the simplicial space with discrete levels. -/
noncomputable def hoFunctorIso : SSet.hoFunctor.{u} ≅ hoCatFunctor.{u} :=
  NatIso.ofComponents hoFunctorObjIso fun {N M} f => by
    ext1
    refine SSet.Truncated.HomotopyCategory.functor_ext (V := (SSet.truncation 2).obj N)
      (fun _ => rfl) fun x y e => ?_
    have h₁ : ((SSet.hoFunctor.map f ≫ (hoFunctorObjIso M).hom).toFunctor).map
        (SSet.Truncated.HomotopyCategory.homMk e) = edgeHom M ((SSet.Edge.ofTruncated e).map f) :=
      toHoCat_map_homMk M ((SSet.Edge.ofTruncated e).map f)
    have h₂ : (((hoFunctorObjIso N).hom ≫ hoCatFunctor.map f).toFunctor).map
        (SSet.Truncated.HomotopyCategory.homMk e) = edgeHom M ((SSet.Edge.ofTruncated e).map f) :=
      (congrArg (hoCat.map (discreteSpace.map f)).map
        (toHoCat_map_homMk N (.ofTruncated e))).trans (map_edgeHom f _)
    exact (h₁.trans h₂.symm).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end Checks.HomotopyCategory
