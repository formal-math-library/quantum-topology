import Canon.LanglandsStatement.HeckeActionOperad.HeckeObject
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject

/-!
# The Hecke map and the projection

From one Hecke colour with `n + 1` labels in one cluster and the module without labels there are
two maps to the module with these labels: the colour acts, or it is forgotten.

The objects and maps here are only indices, and the geometry lies over them. A chain of
modifications (`GlobalChain`) over `heckeMap n` is a point of the Hecke stack at `n + 1` points of
the curve, so this map indexes the Hecke functors. A chain over `projectionMap n` is a bundle with
`n + 1` points of the curve, so this map indexes pullback along the projection that forgets the
points.

## Main definitions

* `LanglandsStatement.HeckeActionOperad.heckeMap n`: the colour acts.
* `LanglandsStatement.HeckeActionOperad.projectionMap n`: the colour is forgotten.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement.HeckeActionOperad

/-- The map of factorisation parts that forgets the colour. -/
def forgetColour (n : ℕ) :
    (heckeObject.{w} n).points ⟶ (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{w}) where
  index _ := none
  label _ _ h := nomatch h
  reflects _ _ h := nomatch h
  isHecke_eq_false _ _ h := nomatch h
  exists_eq_label b := Fin.elim0 b
  before b := Fin.elim0 b
  before_congr b := Fin.elim0 b
  meets_of_before b := Fin.elim0 b
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
  before_trans b := Fin.elim0 b
  before_total b := Fin.elim0 b

/-- The colour acts on the module, and its label `i` becomes the label `i` of the module. This
operation indexes the Hecke functors: the chains over it (`GlobalChain`) are the points of the Hecke
stack at `n + 1` points of the curve, from the bundle before the modification to the modified one.

See more: gaitsgory-outline-gl2 p.34
Convention: an index for the source's action diagram, not a map of stacks; on colours it is the action map `a`. The Hecke colour stands for `Hecke(G)` at `n + 1` points, the module for `Bun_G`; the diagram itself, the Hecke stack at these points with its two maps to `Bun_G`, is the stack of chains over it. -/
def heckeMap (n : ℕ) : heckeObject.{w} n ⟶ moduleObject (n + 1) where
  points := forgetColour n
  scalars := fun i => Fin.elim0 i
  act _ := some fun i => i
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- The colour is forgotten, and the module gets `n + 1` new labels. This operation indexes pullback
along the projection that forgets `n + 1` points of the curve: a chain over it (`GlobalChain`) is a
bundle with a tuple of points, without a modification. A unit colour acts in this way.

See more: gaitsgory-outline-gl2 p.34
Convention: an index for pullback to `Bun_G` with `n + 1` points of the curve, not a map of stacks; this stack, with its projection to `Bun_G`, is the stack of chains over this operation. The source's action over `Ran(X)` has no unit; at given points the unit acts by this pullback. -/
def projectionMap (n : ℕ) : heckeObject.{w} n ⟶ moduleObject (n + 1) where
  points := forgetColour n
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ _ := rfl
  cluster_of_act _ h := nomatch h
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

end LanglandsStatement.HeckeActionOperad
