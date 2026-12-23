/-
Semi-cosimplicial complexes with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Fine
import Canon.Lemmas.DeligneWeight.Comparison.PullBack
import Canon.Lemmas.DeligneWeight.Total.Levels

/-!
# Complexes with local conditions on the levels of a semi-simplicial space

Complexes with local conditions on the levels of a semi-simplicial space, with pull-backs along the
faces, have two semi-cosimplicial complexes with weight filtrations: their Čech complexes, and the
complexes of the elements with the conditions everywhere.

## Main definitions

* `FurtherNotions.DeligneWeight.SpaceLevels r`: the semi-simplicial spaces with `r` levels.
* `FurtherNotions.DeligneWeight.LocalLevels X`: the complexes with local conditions on the levels of
  `X`.
* `FurtherNotions.DeligneWeight.LocalLevels.cech F` and `FurtherNotions.DeligneWeight.LocalLevels.global F`:
  the semi-cosimplicial complexes with weight filtrations.

## Main results

* `FurtherNotions.DeligneWeight.FilteredLevels.Hom.isQuasiIso_total`: maps of semi-cosimplicial
  complexes that are quasi-isomorphisms on the levels are quasi-isomorphisms of the total complexes.
-/

open Topology

namespace FurtherNotions.DeligneWeight

universe u v w

/-- If the maps of the levels are quasi-isomorphisms, so is the map of the total complexes. -/
theorem FilteredLevels.Hom.isQuasiIso_total {r : ℕ} {K : FilteredLevels.{u} r}
    {L : FilteredLevels.{v} r} {f : K.Hom L} (h : ∀ p, (f.app p).IsQuasiIso) :
    f.total.IsQuasiIso :=
  K.twistedProduct.isQuasiIso L.twistedProduct f.total f.app (fun _ _ => rfl) h

/-- A **semi-simplicial space** with `r` levels. -/
structure SpaceLevels (r : ℕ) where
  /-- The levels. -/
  obj : Fin r → Type u
  [topology : ∀ p, TopologicalSpace (obj p)]
  /-- The faces. -/
  face : ∀ (p : ℕ) (hp : p + 1 < r), Fin (p + 2) → C(obj ⟨p + 1, hp⟩, obj ⟨p, Nat.lt_of_succ_lt hp⟩)
  face_face : ∀ (p : ℕ) (hp : p + 1 + 1 < r) (i j : Fin (p + 2)), i ≤ j → ∀ x,
    face p (Nat.lt_of_succ_lt hp) i (face (p + 1) hp j.succ x) =
      face p (Nat.lt_of_succ_lt hp) j (face (p + 1) hp i.castSucc x)

instance {r : ℕ} (X : SpaceLevels.{u} r) (p : Fin r) : TopologicalSpace (X.obj p) := X.topology p

/-- **Complexes with local conditions** on the levels of a semi-simplicial space, with pull-backs
along the faces. -/
structure LocalLevels {r : ℕ} (X : SpaceLevels.{u} r) where
  /-- The complexes of the levels. -/
  obj : ∀ p, LocalComplex.{u, v} (X.obj p)
  /-- The pull-backs. -/
  face : ∀ (p : ℕ) (hp : p + 1 < r) (i : Fin (p + 2)), LocalComplex.PullBack (X.face p hp i)
    (obj ⟨p, Nat.lt_of_succ_lt hp⟩) (obj ⟨p + 1, hp⟩)
  face_face : ∀ (p : ℕ) (hp : p + 1 + 1 < r) (i j : Fin (p + 2)), i ≤ j → ∀ a,
    (face (p + 1) hp j.succ).f ((face p (Nat.lt_of_succ_lt hp) i).f a) =
      (face (p + 1) hp i.castSucc).f ((face p (Nat.lt_of_succ_lt hp) j).f a)

namespace LocalLevels

variable {r : ℕ} {X : SpaceLevels.{u} r} (F : LocalLevels.{u, v} X)

/-- The **Čech complexes** of the levels. -/
abbrev cech : FilteredLevels.{max u v} r where
  obj p := (F.obj p).cechComplex
  face p hp i := (F.face p hp i).cechHom (X.face p hp i).continuous
  face_face p hp i j hij w := funext fun b => funext fun x => by
    refine (F.face_face p hp i j hij _).trans (congrArg (fun y => (F.face (p + 1) hp i.castSucc).f
      ((F.face p (Nat.lt_of_succ_lt hp) j).f (w b y))) ?_)
    exact funext fun k => X.face_face p hp i j hij (x k)

/-- The complexes of the elements with **the conditions everywhere** on the levels. -/
abbrev global : FilteredLevels.{v} r where
  obj p := (F.obj p).globalComplex
  face p hp i :=
    { toFun := (F.face p hp i).f
      map_d' := (F.face p hp i).f_d
      map_mem' := (F.face p hp i).f_mem }
  face_face := F.face_face

/-- The elements as **constant Čech cochains**. -/
def constHom : F.global.Hom F.cech where
  app p := (F.obj p).constHom
  app_face p hp i a := funext fun b => funext fun x => by
    rcases b with _ | b
    · rfl
    · exact (map_zero (F.face p hp i).f).symm

variable {F} {G : LocalLevels.{u, w} X}

variable (F G) in
/-- The **maps** of complexes with local conditions on the levels. -/
structure Hom where
  /-- The maps of the levels. -/
  app : ∀ p, (F.obj p).Hom (G.obj p)
  app_face : ∀ (p : ℕ) (hp : p + 1 < r) (i : Fin (p + 2)) (a),
    (app ⟨p + 1, hp⟩).f ((F.face p hp i).f a) = (G.face p hp i).f ((app _).f a)

/-- The map of the Čech complexes. -/
def Hom.cech (φ : F.Hom G) : F.cech.Hom G.cech where
  app p := (φ.app p).cechHom
  app_face p hp i _ := funext fun _ => funext fun _ => φ.app_face p hp i _

end LocalLevels

end FurtherNotions.DeligneWeight
