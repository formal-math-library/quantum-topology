import Canon.Lemmas.StableHomotopy.Fiber
import Canon.Lemmas.StableHomotopy.HomotopyRetract

/-!
# Strict fibres of maps of spectra with lifting of paths

A map of spectra `p : E → B` for which paths of `B` lift to `E`, continuously, naturally and with a
given starting point, has a strict fibre that is weakly equivalent to its homotopy fibre.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval Topology

noncomputable section

namespace ComplementaryLemmas.SequentialTower

variable {E B : SequentialSpectrum.{u}} (p : E ⟶ B)

/-- The strict fibre of a map of spectra: its `n`-th space is the space of points of `E_n` over the
base point of `B_n`. -/
def strictFiber : SequentialSpectrum.{u} where
  space n := {e : E.space n // Hom.app p n e = B.base n}
  base n := ⟨E.base n, p.app_base n⟩
  structMap n := ⟨fun q => ⟨E.structMap n (q.1, q.2.1), (p.app_structMap n q.1 q.2.1).trans
      ((congrArg (fun b => B.structMap n (q.1, b)) q.2.2).trans (B.structMap_base n q.1))⟩,
    Continuous.subtype_mk ((E.structMap n).continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) _⟩
  structMap_zero n e := Subtype.ext (E.structMap_zero n e.1)
  structMap_one n e := Subtype.ext (E.structMap_one n e.1)
  structMap_base n t := Subtype.ext (E.structMap_base n t)

/-- The strict fibre as a part of the homotopy fibre: the points with constant paths. -/
def strictFiberToFiber : strictFiber p ⟶ fiber p where
  app n := ⟨fun e => ⟨(e.1, ContinuousMap.const I (B.base n)), e.2.symm, rfl⟩,
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _⟩
  app_base _ := ContinuousMap.MappingFiber.ext rfl fun _ => rfl
  app_structMap n t _ := ContinuousMap.MappingFiber.ext rfl fun _ => (B.structMap_base n t).symm

/-- A lifting of paths for a map of spectra `p : E → B`: for a point `e` of `E_n` and a path in
`B_n` from `p e` to the base point, a path in `E_n` over it that starts at `e`, continuously in `e`
and the path, and compatibly with the base points and the structure maps. -/
structure PathLifting where
  /-- The point at time `t` of the lifted path. -/
  lift (n : ℕ) : C((fiber p).space n × I, E.space n)
  /-- The lifted path starts at the given point. -/
  lift_zero (n : ℕ) (q : (fiber p).space n) : lift n (q, 0) = q.1.1
  /-- The lifted path lies over the given path. -/
  app_lift (n : ℕ) (q : (fiber p).space n) (t : I) : Hom.app p n (lift n (q, t)) = q.1.2 t
  /-- The constant path at the base point lifts to the constant path at the base point. -/
  lift_base (n : ℕ) (t : I) : lift n ((fiber p).base n, t) = E.base n
  /-- The lifting commutes with the structure maps. -/
  lift_structMap (n : ℕ) (s : I) (q : (fiber p).space n) (t : I) :
    lift (n + 1) ((fiber p).structMap n (s, q), t) = E.structMap n (s, lift n (q, t))

namespace PathLifting

variable {p} (L : PathLifting p)

/-- The end points of the lifted paths, a map from the homotopy fibre to the strict fibre. -/
def toStrictFiber : fiber p ⟶ strictFiber p where
  app n := ⟨fun q => ⟨L.lift n (q, 1), (L.app_lift n q 1).trans q.2.2⟩,
    Continuous.subtype_mk ((L.lift n).continuous.comp (continuous_id.prodMk continuous_const)) _⟩
  app_base n := Subtype.ext (L.lift_base n 1)
  app_structMap n s q := Subtype.ext (L.lift_structMap n s q 1)

/-- A point of the strict fibre is moved inside the strict fibre along the lift of the constant
path. -/
def strictHomotopy : Homotopy (𝟙 _) (strictFiberToFiber p ≫ L.toStrictFiber) :=
  Homotopy.ofLevelwise
    (fun n => ⟨fun x => ⟨L.lift n (Hom.app (strictFiberToFiber p) n x.1, x.2),
        L.app_lift n (Hom.app (strictFiberToFiber p) n x.1) x.2⟩,
      Continuous.subtype_mk ((L.lift n).continuous.comp
        (((Hom.app (strictFiberToFiber p) n).continuous.comp continuous_fst).prodMk
          continuous_snd)) _⟩)
    (fun n t => Subtype.ext ((congrArg (fun q => L.lift n (q, t))
      ((strictFiberToFiber p).app_base n)).trans (L.lift_base n t)))
    (fun n s e t => Subtype.ext ((congrArg (fun q => L.lift (n + 1) (q, t))
      ((strictFiberToFiber p).app_structMap n s e)).trans (L.lift_structMap n s _ t)))
    (fun n _ => Subtype.ext (L.lift_zero n _)) fun _ _ => rfl

/-- The part of a path after the time `t`, preceded by a rest at the point at time `t`. -/
def restPath (n : ℕ) : C((fiber p).space n × I, C(I, B.space n)) :=
  ContinuousMap.curry ⟨fun x => (x.1.1.1.2 : C(I, B.space n)) (max x.1.2 x.2),
    continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst))).prodMk ((continuous_snd.comp continuous_fst).max
        continuous_snd))⟩

/-- A point of the homotopy fibre is moved into the strict fibre along the lifted path. -/
def fiberHomotopy : Homotopy (𝟙 _) (L.toStrictFiber ≫ strictFiberToFiber p) :=
  Homotopy.ofLevelwise
    (fun n => ⟨fun x => ⟨(L.lift n x, restPath n x),
        (congrArg (x.1.1.2 : C(I, B.space n)) (max_eq_left x.2.2.1)).trans
          (L.app_lift n x.1 x.2).symm,
        (congrArg (x.1.1.2 : C(I, B.space n)) (max_eq_right x.2.2.2)).trans x.1.2.2⟩,
      Continuous.subtype_mk ((L.lift n).continuous.prodMk (restPath n).continuous) _⟩)
    (fun n t => ContinuousMap.MappingFiber.ext (L.lift_base n t) fun _ => rfl)
    (fun n s q t => ContinuousMap.MappingFiber.ext (L.lift_structMap n s q t) fun _ => rfl)
    (fun n q => ContinuousMap.MappingFiber.ext (L.lift_zero n q) fun u =>
      congrArg (q.1.2 : C(I, B.space n)) (max_eq_right u.2.1))
    fun n q => ContinuousMap.MappingFiber.ext rfl fun u =>
      (congrArg (q.1.2 : C(I, B.space n)) (max_eq_left u.2.2)).trans q.2.2

include L in
/-- With a lifting of paths the strict fibre is weakly equivalent to the homotopy fibre. -/
theorem weakEquivalences_strictFiberToFiber : weakEquivalences (strictFiberToFiber p) := by
  refine (weakEquivalences_iff_isIso _).2 ⟨toHomotopyCategory.map L.toStrictFiber, ?_, ?_⟩
  · rw [← Functor.map_comp, ← L.strictHomotopy.eq_in_ho, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, ← L.fiberHomotopy.eq_in_ho, CategoryTheory.Functor.map_id]

end PathLifting

end ComplementaryLemmas.SequentialTower
