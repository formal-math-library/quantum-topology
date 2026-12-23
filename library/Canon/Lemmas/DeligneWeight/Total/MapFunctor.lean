/-
Functors from continuous maps to complexes with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Total.LocalLevels
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Functors from continuous maps to complexes with local conditions

The inclusions `j_p : U_p → X_p` of the levels of a hypercovering in their compactifications form a
semi-simplicial continuous map.  A functor that gives for each continuous map `j : U → X` a complex
with local conditions on `X`, say a complex that computes `R j_* ℚ`, gives complexes on all levels.

## Main definitions

* `FurtherNotions.DeligneWeight.MapLevels r`: the semi-simplicial continuous maps with `r` levels.
* `FurtherNotions.DeligneWeight.MapFunctor`: the functors from continuous maps to complexes with local
  conditions on their targets, with their natural transformations
  `FurtherNotions.DeligneWeight.MapFunctor.Hom`.
* `FurtherNotions.DeligneWeight.MapFunctor.levels F j`: the complexes on the levels.
-/

open CategoryTheory

namespace FurtherNotions.DeligneWeight

universe v w

/-- A **semi-simplicial continuous map** with `r` levels. -/
structure MapLevels (r : ℕ) where
  /-- The maps of the levels. -/
  obj : Fin r → Arrow TopCat.{0}
  /-- The faces. -/
  face : ∀ (p : ℕ) (hp : p + 1 < r), Fin (p + 2) → (obj ⟨p + 1, hp⟩ ⟶ obj ⟨p, Nat.lt_of_succ_lt hp⟩)
  face_face : ∀ (p : ℕ) (hp : p + 1 + 1 < r) (i j : Fin (p + 2)), i ≤ j →
    face (p + 1) hp j.succ ≫ face p (Nat.lt_of_succ_lt hp) i =
      face (p + 1) hp i.castSucc ≫ face p (Nat.lt_of_succ_lt hp) j

/-- The targets of a semi-simplicial continuous map. -/
abbrev MapLevels.target {r : ℕ} (j : MapLevels r) : SpaceLevels.{0} r where
  obj p := (j.obj p).right
  face p hp i := (j.face p hp i).right.hom
  face_face p hp i k h x := congrArg (fun f => f.right x) (j.face_face p hp i k h)

/-- A **functor from continuous maps to complexes with local conditions** on their targets.  The law
for identities is left out: semi-simplicial maps have no degeneracies, and nothing here needs it. -/
structure MapFunctor where
  /-- The complexes. -/
  obj : ∀ j : Arrow TopCat.{0}, LocalComplex.{0, v} j.right
  /-- The pull-backs. -/
  map : ∀ {j' j : Arrow TopCat.{0}} (f : j' ⟶ j), LocalComplex.PullBack f.right (obj j) (obj j')
  map_comp : ∀ {j'' j' j : Arrow TopCat.{0}} (g : j'' ⟶ j') (f : j' ⟶ j) (a),
    (map (g ≫ f)).f a = (map g).f ((map f).f a)

namespace MapFunctor

variable {r : ℕ} {F : MapFunctor.{v}} {G : MapFunctor.{w}}

variable (F) in
/-- The complexes on the levels of a semi-simplicial continuous map. -/
abbrev levels (j : MapLevels r) : LocalLevels.{0, v} j.target where
  obj p := F.obj (j.obj p)
  face p hp i := F.map (j.face p hp i)
  face_face p hp i k h a := by
    rw [← F.map_comp, ← F.map_comp, j.face_face p hp i k h]

variable (F G) in
/-- A **natural transformation** of functors from continuous maps to complexes with local
conditions. -/
structure Hom where
  /-- The maps of the complexes. -/
  app : ∀ j, (F.obj j).Hom (G.obj j)
  app_map : ∀ {j' j : Arrow TopCat.{0}} (f : j' ⟶ j) (a),
    (app j').f ((F.map f).f a) = (G.map f).f ((app j).f a)

/-- The maps of the complexes on the levels. -/
def Hom.levels (φ : F.Hom G) (j : MapLevels r) : (F.levels j).Hom (G.levels j) where
  app p := φ.app (j.obj p)
  app_face p hp i a := φ.app_map (j.face p hp i) a

end MapFunctor

end FurtherNotions.DeligneWeight
