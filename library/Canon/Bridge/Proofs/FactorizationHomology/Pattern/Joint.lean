/-
The space of joints: a disc together with a map of the surface off it.
-/
import Canon.Other.Proofs.FactorizationHomology.MarkedInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscJoining
import Mathlib.Topology.CompactOpen

/-!
# Joints

A joint of an oriented surface is a disc and a positive open embedding of the surface in itself
which misses it.  The joints form a space, and joining is continuous in the joint and the family of
discs together, so a path of joints deforms one joining to another, naturally in configurations.

## Main definitions

* `FactorizationHomology.Bridge.Joint`: the joints of an oriented surface.
* `Joint.toDiscJoining`: the joining of a joint.
* `Joint.joinMap`: joining, continuous in both arguments.
* `Joint.ofMarked`: the joint of a marked interval.
-/

open Set Canon Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {M : Type u} [TopologicalSpace M] (o : SurfaceOrientation M)

/-- A disc and a positive open embedding of the surface in itself which misses it. -/
def Joint : Type u :=
  {q : DiscEmbeddings o 1 × C(M, M) //
    IsOpenEmbedding q.2 ∧
      (∀ {h : ℂ → M} {p : ℂ}, o.IsPositiveAt h p → o.IsPositiveAt (fun z => q.2 (h z)) p) ∧
      ∀ x z, q.2 x ≠ q.1.1 (0, z)}

instance : TopologicalSpace (Joint o) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

variable {o}

namespace Joint

/-- The disc of a joint. -/
abbrev disc (J : Joint o) : DiscEmbeddings o 1 := J.1.1

/-- The map of a joint. -/
abbrev map (J : Joint o) : C(M, M) := J.1.2

theorem continuous_disc : Continuous fun J : Joint o => J.disc :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_map : Continuous fun J : Joint o => J.map :=
  continuous_snd.comp continuous_subtype_val

@[ext]
theorem ext {J K : Joint o} (hd : ∀ z, J.disc.1 (0, z) = K.disc.1 (0, z))
    (hm : ∀ x, J.map x = K.map x) : J = K :=
  Subtype.ext (Prod.ext (DiscEmbeddings.ext fun i z => by obtain rfl := Fin.eq_zero i; exact hd z)
    (ContinuousMap.ext hm))

/-- The marked disc of a marked interval with its push. -/
def ofMarked (I₀ : MarkedInterval o) : Joint o :=
  ⟨(I₀.disc, I₀.push), I₀.isOpenEmbedding_pushBy 1,
    fun hh => I₀.isPositiveAt_pushBy_comp 1 hh, fun x z => I₀.pushBy_one_ne x z⟩

variable {r : ℕ}

/-- The discs of a family carried along the map, behind the disc. -/
def joinFun (J : Joint o) (e : DiscEmbeddings o r) (i : Fin (r + 1)) (z : PlaneDisc) : M :=
  Fin.cases (motive := fun _ => M) (J.disc.1 (0, z)) (fun j => J.map (e.1 (j, z))) i

theorem continuous_joinFun (J : Joint o) (e : DiscEmbeddings o r) :
    Continuous fun q : Fin (r + 1) × PlaneDisc => J.joinFun e q.1 q.2 :=
  continuous_prod_of_discrete_left.2 <| Fin.cases
    (J.disc.1.continuous.comp (Continuous.prodMk_right 0))
    fun j => J.map.continuous.comp (e.1.continuous.comp (Continuous.prodMk_right j))

theorem isPositiveEmbedding_joinFun (J : Joint o) (e : DiscEmbeddings o r) :
    IsPositiveEmbedding o ⟨_, J.continuous_joinFun e⟩ := by
  refine isPositiveEmbedding_of_slices
    (Fin.cases (isOpenEmbedding_slice J.disc 0)
      fun j => J.2.1.comp (isOpenEmbedding_slice e j))
    ?_ fun i z hz => Fin.cases (J.disc.2.2 0 z hz) (fun j => ?_) i
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact Prod.ext rfl ((isOpenEmbedding_slice J.disc 0).injective h)
      | succ j => exact absurd h.symm (J.2.2.2 _ z)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (J.2.2.2 _ w)
      | succ j =>
        have h' := e.2.1.injective (a₁ := (i, z)) (a₂ := (j, w)) (J.2.1.injective h)
        exact Prod.ext (congrArg Fin.succ (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2
  · refine (J.2.2.1 (e.2.2 j z hz)).congr ?_
    filter_upwards [Metric.isOpen_ball.eventually_mem hz] with v hv
    simp only [ContinuousMap.coe_mk]
    rw [discToPlane, dif_pos hv, discToPlane, dif_pos hv]
    rfl

/-- A family of discs carried along the map of a joint, behind its disc. -/
def joinEmbedding (J : Joint o) (e : DiscEmbeddings o r) : DiscEmbeddings o (r + 1) :=
  ⟨⟨_, J.continuous_joinFun e⟩, J.isPositiveEmbedding_joinFun e⟩

theorem joinEmbedding_zero (J : Joint o) (e : DiscEmbeddings o r) (z : PlaneDisc) :
    (J.joinEmbedding e).1 (0, z) = J.disc.1 (0, z) :=
  rfl

theorem joinEmbedding_succ (J : Joint o) (e : DiscEmbeddings o r) (i : Fin r) (z : PlaneDisc) :
    (J.joinEmbedding e).1 (i.succ, z) = J.map (e.1 (i, z)) :=
  rfl

variable [LocallyCompactSpace M]

/-- Joining, continuous in the joint and the family together. -/
def joinMap (r : ℕ) : C(Joint o × DiscEmbeddings o r, DiscEmbeddings o (r + 1)) where
  toFun q := q.1.joinEmbedding q.2
  continuous_toFun := by
    have : LocallyCompactSpace PlaneDisc := Metric.isOpen_ball.locallyCompactSpace
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    have hd : Continuous fun q : (Joint o × DiscEmbeddings o r) × PlaneDisc =>
        q.1.1.disc.1 (0, q.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_disc.comp (continuous_fst.comp continuous_fst))).prodMk
          (continuous_const.prodMk continuous_snd))
    have hm : ∀ j, Continuous fun q : (Joint o × DiscEmbeddings o r) × PlaneDisc =>
        q.1.1.map (q.1.2.1 (j, q.2)) := fun j =>
      continuous_eval.comp ((continuous_map.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_eval.comp ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst)).prodMk (continuous_const.prodMk continuous_snd))))
    have h : Continuous fun q : Fin (r + 1) × ((Joint o × DiscEmbeddings o r) × PlaneDisc) =>
        q.2.1.1.joinFun q.2.1.2 q.1 q.2.2 :=
      continuous_prod_of_discrete_left.2 (Fin.cases hd hm)
    exact h.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- The joining of a joint. -/
def toDiscJoining (J : Joint o) : DiscJoining o o where
  disc := J.disc
  map := J.map
  join r := (joinMap r).comp ((ContinuousMap.const _ J).prodMk (ContinuousMap.id _))
  join_zero _ _ := rfl
  join_succ _ _ _ := rfl

theorem joinMap_ofMarked (I₀ : MarkedInterval o) (e : DiscEmbeddings o r) :
    joinMap r (ofMarked I₀, e) = I₀.join r e :=
  DiscEmbeddings.ext fun i _ => Fin.cases rfl (fun _ => rfl) i

end Joint

end FactorizationHomology.Bridge

end
