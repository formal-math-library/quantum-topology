/-
Functors from smooth projective varieties with normal crossings divisors to complexes with local
conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.PullBack
import Canon.Lemmas.DeligneWeight.Refinement
import Canon.Lemmas.DeligneWeight.Total.Levels

/-!
# Functors on log pairs

A log pair is a smooth projective variety with a normal crossings divisor.  The levels of a
compactified hypercovering are log pairs, and so a functor from log pairs to complexes with local
conditions gives a semi-cosimplicial complex for each hypercovering, and a map of these for each map
of hypercoverings.

## Main definitions

* `FurtherNotions.DeligneWeight.LogPair`: the log pairs, with their maps `LogPair.Hom`.
* `FurtherNotions.DeligneWeight.PairFunctor`: the functors from log pairs to complexes with local
  conditions, with their natural transformations `PairFunctor.Hom`.
* `FurtherNotions.DeligneWeight.PairFunctor.levels F H`: the semi-cosimplicial complex of Čech complexes
  of the levels of a hypercovering `H`.
* `FurtherNotions.DeligneWeight.PairFunctor.levelsMap F f`: its map along the map `f` of hypercoverings.
-/

open FurtherTheory Module Module.Grassmannian FurtherNotions.WeightFiltration Topology

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v w

attribute [local instance] Grassmannian.classicalTopology

/-- A **log pair**: a smooth projective variety with a normal crossings divisor. -/
structure LogPair : Type where
  /-- The variety. -/
  variety : SmoothProjectiveVariety
  /-- The points of the divisor. -/
  divisor : Set variety.points
  isNormalCrossing : IsNormalCrossing divisor

namespace LogPair

/-- A **map of log pairs**: a regular map for which the preimage of the divisor is the divisor. -/
@[ext] structure Hom (P Q : LogPair) where
  /-- The map of the points. -/
  toFun : P.variety.points → Q.variety.points
  isRegular : IsRegularPairMap _ _ toFun
  preimage_divisor : toFun ⁻¹' Q.divisor = P.divisor

variable {P Q R : LogPair}

theorem Hom.continuous (g : P.Hom Q) : Continuous g.toFun :=
  continuous_of_isRegularPairMap g.isRegular

/-- The composite of two maps of log pairs. -/
def Hom.comp (h : Q.Hom R) (g : P.Hom Q) : P.Hom R where
  toFun x := h.toFun (g.toFun x)
  isRegular := isRegularPairMap_comp h.isRegular g.isRegular
  preimage_divisor := by
    rw [← g.preimage_divisor, ← h.preimage_divisor]
    rfl

end LogPair

/-- A **functor from log pairs to complexes with local conditions**.  The law for identities is left
out, as in `MapFunctor`: hypercoverings have no degeneracies here, and nothing needs it. -/
structure PairFunctor where
  /-- The complexes. -/
  obj : ∀ P : LogPair, LocalComplex.{0, u} P.variety.points
  /-- The pull-backs. -/
  map : ∀ {P Q : LogPair} (g : P.Hom Q), LocalComplex.PullBack g.toFun (obj Q) (obj P)
  map_comp : ∀ {P Q R : LogPair} (h : Q.Hom R) (g : P.Hom Q) (a),
    (map (h.comp g)).f a = (map g).f ((map h).f a)

namespace PairFunctor

/-- A **natural transformation** of functors from log pairs to complexes with local conditions. -/
structure Hom (F : PairFunctor.{u}) (G : PairFunctor.{v}) where
  /-- The maps of the complexes. -/
  app : ∀ P, (F.obj P).Hom (G.obj P)
  app_map : ∀ {P Q : LogPair} (g : P.Hom Q) (a),
    (app P).f ((F.map g).f a) = (G.map g).f ((app Q).f a)

variable (F : PairFunctor.{u}) {P Q R : LogPair}

/-- The pull-back of Čech cochains. -/
def cechMap (g : P.Hom Q) : FilteredComplex.Hom (F.obj Q).cechComplex (F.obj P).cechComplex :=
  (F.map g).cechHom g.continuous

theorem cechMap_comp (h : Q.Hom R) (g : P.Hom Q) (w : (F.obj R).Cech) :
    F.cechMap (h.comp g) w = F.cechMap g (F.cechMap h w) :=
  funext fun _ => funext fun _ => F.map_comp h g _

end PairFunctor

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}

/-- The levels of a compactified hypercovering are log pairs. -/
abbrev level (H : CompactifiedHypercovering X r) (p : Fin (r + 1)) : LogPair where
  variety := H.levels.obj p
  divisor := H.toBase p ⁻¹' {OnePoint.infty}
  isNormalCrossing := H.isNormalCrossing p

/-- The face maps of a compactified hypercovering are maps of log pairs. -/
def levelFace (H : CompactifiedHypercovering X r) (p : ℕ) (hp : p + 1 < r + 1) (i : Fin (p + 2)) :
    (level H ⟨p + 1, hp⟩).Hom (level H ⟨p, Nat.lt_of_succ_lt hp⟩) where
  toFun := H.levels.face p hp i
  isRegular := H.levels.isRegular_face p hp i
  preimage_divisor := Set.ext fun x => Eq.congr_left (H.toBase_face p hp i x)

/-- The maps of the levels of hypercoverings are maps of log pairs. -/
def HypercoveringHom.level {E H : CompactifiedHypercovering X r} (f : HypercoveringHom E H)
    (p : Fin (r + 1)) : (DeligneWeight.level E p).Hom (DeligneWeight.level H p) where
  toFun := f.toFun p p.2
  isRegular := f.isRegular p p.2
  preimage_divisor := Set.ext fun x => Eq.congr_left (f.toBase_toFun p p.2 x)

namespace PairFunctor

variable (F : PairFunctor.{u})

/-- The Čech complexes of the levels of a hypercovering are a **semi-cosimplicial complex**. -/
abbrev levels (H : CompactifiedHypercovering X r) : FilteredLevels.{u} (r + 1) where
  obj p := (F.obj (level H p)).cechComplex
  face p hp i := F.cechMap (levelFace H p hp i)
  face_face p hp i j hij w := by
    rw [← cechMap_comp, ← cechMap_comp]
    congr 2
    exact LogPair.Hom.ext (funext (H.levels.face_face p hp i j hij))

/-- A map of hypercoverings gives a map of semi-cosimplicial complexes. -/
def levelsMap {E H : CompactifiedHypercovering X r} (f : HypercoveringHom E H) :
    (F.levels H).Hom (F.levels E) where
  app p := F.cechMap (f.level p)
  app_face p hp i w := by
    refine (F.cechMap_comp _ _ _).symm.trans (Eq.trans ?_ (F.cechMap_comp _ _ _))
    congr 2
    exact LogPair.Hom.ext (funext (f.face_toFun p hp i))

variable {F} {G : PairFunctor.{v}}

/-- A natural transformation gives a map of semi-cosimplicial complexes. -/
def Hom.levels (φ : F.Hom G) (H : CompactifiedHypercovering X r) :
    (F.levels H).Hom (G.levels H) where
  app p := (φ.app (level H p)).cechHom
  app_face p hp i _ := funext fun _ => funext fun _ => φ.app_map (levelFace H p hp i) _

end PairFunctor

end FurtherNotions.DeligneWeight

end
