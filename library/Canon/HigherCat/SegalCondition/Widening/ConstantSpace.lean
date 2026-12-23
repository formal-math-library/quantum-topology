import Canon.HigherCat.SegalCondition
import Canon.AlgebraicTopology.LoopSpace.Recognition.Sanity

/-!
# The spaces of chains of a constant simplicial space

Support for the tests of the Segal condition.  A chain of the constant simplicial space on a
space `T` is a chain of points of `T`, each joined to the next one by a path.  Cutting the last
path short and moving the last point along it deforms the space of chains of `m + 2` points
onto the chains that end with a constant path, a copy of the space of chains of `m + 1` points.
The Segal map of level `m + 2` is the Segal map of level `m + 1` followed by this inclusion,
so it is a weak homotopy equivalence as soon as the Segal map of level `m + 1` is one.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite
open scoped unitInterval

variable (T : Type u) [TopologicalSpace T]

/-- The constant simplicial space on a space `T`: every level is `T`, every structure map the
identity. -/
abbrev constSpace : SimplicialObject TopCat.{u} :=
  (SimplicialObject.const TopCat.{u}).obj (TopCat.of T)

variable {T}

/-- The path `u ↦ γ ((1 - s) u)`: the part of the path `γ` before the time `1 - s`, run at the
speed `1 - s`. -/
def shrinkPath (γ : C(I, T)) (s : I) : C(I, T) :=
  γ.comp ⟨fun u => unitInterval.symm s * u, by fun_prop⟩

theorem continuous_shrinkPath :
    Continuous fun p : C(I, T) × I => shrinkPath p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : (C(I, T) × I) × I => q.1.1 (unitInterval.symm q.1.2 * q.2)
  fun_prop

theorem constSpaceExtend_aux {m : ℕ} (c : SatisfiesSegalCondition.ChainSpace (constSpace T) m)
    (i : Fin (m + 1)) :
    (Fin.snoc (α := fun _ => C(I, T)) c.1.2 (ContinuousMap.const I (c.1.1 (Fin.last m))) :
        Fin (m + 1) → C(I, T)) i 0 =
      (Fin.snoc (α := fun _ => T) c.1.1 (c.1.1 (Fin.last m)) : Fin (m + 2) → T) i.castSucc ∧
    (Fin.snoc (α := fun _ => C(I, T)) c.1.2 (ContinuousMap.const I (c.1.1 (Fin.last m))) :
        Fin (m + 1) → C(I, T)) i 1 =
      (Fin.snoc (α := fun _ => T) c.1.1 (c.1.1 (Fin.last m)) : Fin (m + 2) → T) i.succ := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨rfl, rfl⟩
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    exact c.2 i

/-- A chain of the constant simplicial space on `T`, made longer by the last point repeated
and a constant path. -/
def constSpaceExtend (m : ℕ) :
    C(SatisfiesSegalCondition.ChainSpace (constSpace T) m,
      SatisfiesSegalCondition.ChainSpace (constSpace T) (m + 1)) where
  toFun c := ⟨(Fin.snoc (α := fun _ => T) c.1.1 (c.1.1 (Fin.last m)),
    Fin.snoc (α := fun _ => C(I, T)) c.1.2 (ContinuousMap.const I (c.1.1 (Fin.last m)))),
    constSpaceExtend_aux c⟩
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.prodMk
      (Continuous.finSnoc (A := fun _ => T) (continuous_fst.comp continuous_subtype_val)
        ((continuous_apply (Fin.last m)).comp (continuous_fst.comp continuous_subtype_val)))
      (Continuous.finSnoc (A := fun _ => C(I, T)) (continuous_snd.comp continuous_subtype_val)
        (ContinuousMap.continuous_const'.comp
          ((continuous_apply (Fin.last m)).comp (continuous_fst.comp continuous_subtype_val))))) _

/-- A chain of the constant simplicial space on `T` with its last arrow and its last path
dropped. -/
def constSpaceInit (m : ℕ) :
    C(SatisfiesSegalCondition.ChainSpace (constSpace T) (m + 1),
      SatisfiesSegalCondition.ChainSpace (constSpace T) m) where
  toFun c := ⟨(Fin.init (α := fun _ => T) c.1.1, Fin.init (α := fun _ => C(I, T)) c.1.2),
    fun i => ⟨(c.2 i.castSucc).1, (c.2 i.castSucc).2.trans
      (congrArg c.1.1 (Fin.succ_castSucc i))⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.prodMk
      (Continuous.finInit (A := fun _ => T) (continuous_fst.comp continuous_subtype_val))
      (Continuous.finInit (A := fun _ => C(I, T))
        (continuous_snd.comp continuous_subtype_val))) _

theorem constSpaceInit_extend (m : ℕ) (c : SatisfiesSegalCondition.ChainSpace (constSpace T) m) :
    constSpaceInit m (constSpaceExtend m c) = c :=
  Subtype.ext (Prod.ext (Fin.init_snoc (α := fun _ => T) _ _)
    (Fin.init_snoc (α := fun _ => C(I, T)) _ _))

theorem constSpaceShrink_aux {m : ℕ} (s : I)
    (c : SatisfiesSegalCondition.ChainSpace (constSpace T) (m + 1)) (i : Fin (m + 1)) :
    (Fin.snoc (α := fun _ => C(I, T)) (Fin.init (α := fun _ => C(I, T)) c.1.2)
        (shrinkPath (c.1.2 (Fin.last m)) s) : Fin (m + 1) → C(I, T)) i 0 =
      (Fin.snoc (α := fun _ => T) (Fin.init (α := fun _ => T) c.1.1)
        (c.1.2 (Fin.last m) (unitInterval.symm s)) : Fin (m + 2) → T) i.castSucc ∧
    (Fin.snoc (α := fun _ => C(I, T)) (Fin.init (α := fun _ => C(I, T)) c.1.2)
        (shrinkPath (c.1.2 (Fin.last m)) s) : Fin (m + 1) → C(I, T)) i 1 =
      (Fin.snoc (α := fun _ => T) (Fin.init (α := fun _ => T) c.1.1)
        (c.1.2 (Fin.last m) (unitInterval.symm s)) : Fin (m + 2) → T) i.succ := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨?_, ?_⟩
    · change c.1.2 (Fin.last m) (unitInterval.symm s * 0) = _
      rw [mul_zero]
      exact (c.2 (Fin.last m)).1
    · change c.1.2 (Fin.last m) (unitInterval.symm s * 1) = _
      rw [mul_one]
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    exact ⟨(c.2 i.castSucc).1, (c.2 i.castSucc).2.trans (congrArg c.1.1 (Fin.succ_castSucc i))⟩

/-- The deformation of the space of chains of `m + 2` arrows of the constant simplicial space
on `T` that, at the time `s`, cuts the last path at the time `1 - s` and moves the last arrow
to the new end of this path. -/
def constSpaceShrink (m : ℕ) :
    C(I × SatisfiesSegalCondition.ChainSpace (constSpace T) (m + 1),
      SatisfiesSegalCondition.ChainSpace (constSpace T) (m + 1)) where
  toFun p := ⟨(Fin.snoc (α := fun _ => T) (Fin.init (α := fun _ => T) p.2.1.1)
      (p.2.1.2 (Fin.last m) (unitInterval.symm p.1)),
    Fin.snoc (α := fun _ => C(I, T)) (Fin.init (α := fun _ => C(I, T)) p.2.1.2)
      (shrinkPath (p.2.1.2 (Fin.last m)) p.1)), constSpaceShrink_aux p.1 p.2⟩
  continuous_toFun := by
    have h1 : Continuous fun p : I × SatisfiesSegalCondition.ChainSpace (constSpace T) (m + 1) =>
        p.2.1.1 := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun p : I × SatisfiesSegalCondition.ChainSpace (constSpace T) (m + 1) =>
        p.2.1.2 := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    have h3 : Continuous fun p : I × SatisfiesSegalCondition.ChainSpace (constSpace T) (m + 1) =>
        p.2.1.2 (Fin.last m) := (continuous_apply (Fin.last m)).comp h2
    refine Continuous.subtype_mk (Continuous.prodMk
      (Continuous.finSnoc (A := fun _ => T) (Continuous.finInit (A := fun _ => T) h1) ?_)
      (Continuous.finSnoc (A := fun _ => C(I, T))
        (Continuous.finInit (A := fun _ => C(I, T)) h2) ?_)) _
    · exact h3.eval (unitInterval.continuous_symm.comp continuous_fst)
    · exact continuous_shrinkPath.comp (h3.prodMk continuous_fst)

/-- The chains of `m + 1` arrows of the constant simplicial space on `T`, made longer by a
constant path, are a deformation retract of the space of chains of `m + 2` arrows. -/
def constSpaceHomotopy (m : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.id (SatisfiesSegalCondition.ChainSpace (constSpace T) (m + 1)))
      ((constSpaceExtend m).comp (constSpaceInit m)) where
  toContinuousMap := constSpaceShrink m
  map_zero_left c := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change Fin.snoc (α := fun _ => T) (Fin.init (α := fun _ => T) c.1.1)
        (c.1.2 (Fin.last m) (unitInterval.symm 0)) = c.1.1
      rw [unitInterval.symm_zero, (c.2 (Fin.last m)).2]
      exact Fin.snoc_init_self (α := fun _ => T) c.1.1
    · change Fin.snoc (α := fun _ => C(I, T)) (Fin.init (α := fun _ => C(I, T)) c.1.2)
        (shrinkPath (c.1.2 (Fin.last m)) 0) = c.1.2
      have h : shrinkPath (c.1.2 (Fin.last m)) 0 = c.1.2 (Fin.last m) :=
        ContinuousMap.ext fun u => congrArg (c.1.2 (Fin.last m)) (by
          change unitInterval.symm 0 * u = u
          rw [unitInterval.symm_zero, one_mul])
      rw [h]
      exact Fin.snoc_init_self (α := fun _ => C(I, T)) c.1.2
  map_one_left c := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change Fin.snoc (α := fun _ => T) (Fin.init (α := fun _ => T) c.1.1)
        (c.1.2 (Fin.last m) (unitInterval.symm 1)) =
          Fin.snoc (α := fun _ => T) (Fin.init (α := fun _ => T) c.1.1)
            (Fin.init (α := fun _ => T) c.1.1 (Fin.last m))
      rw [unitInterval.symm_one, (c.2 (Fin.last m)).1]
      rfl
    · change Fin.snoc (α := fun _ => C(I, T)) (Fin.init (α := fun _ => C(I, T)) c.1.2)
        (shrinkPath (c.1.2 (Fin.last m)) 1) =
          Fin.snoc (α := fun _ => C(I, T)) (Fin.init (α := fun _ => C(I, T)) c.1.2)
            (ContinuousMap.const I (Fin.init (α := fun _ => T) c.1.1 (Fin.last m)))
      have h : shrinkPath (c.1.2 (Fin.last m)) 1 =
          ContinuousMap.const I (Fin.init (α := fun _ => T) c.1.1 (Fin.last m)) :=
        ContinuousMap.ext fun u => by
          change c.1.2 (Fin.last m) (unitInterval.symm 1 * u) = _
          rw [unitInterval.symm_one, zero_mul, (c.2 (Fin.last m)).1]
          rfl
      rw [h]

theorem constSpaceHomotopy_extend (m : ℕ) (s : I)
    (c : SatisfiesSegalCondition.ChainSpace (constSpace T) m) :
    constSpaceHomotopy m (s, constSpaceExtend m c) = constSpaceExtend m c := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change Fin.snoc (α := fun _ => T) (Fin.init (α := fun _ => T)
        (Fin.snoc (α := fun _ => T) c.1.1 (c.1.1 (Fin.last m))))
      ((Fin.snoc (α := fun _ => C(I, T)) c.1.2 (ContinuousMap.const I (c.1.1 (Fin.last m))) :
        Fin (m + 1) → C(I, T)) (Fin.last m) (unitInterval.symm s)) =
        Fin.snoc (α := fun _ => T) c.1.1 (c.1.1 (Fin.last m))
    rw [Fin.init_snoc, Fin.snoc_last]
    rfl
  · change Fin.snoc (α := fun _ => C(I, T)) (Fin.init (α := fun _ => C(I, T))
        (Fin.snoc (α := fun _ => C(I, T)) c.1.2 (ContinuousMap.const I (c.1.1 (Fin.last m)))))
      (shrinkPath ((Fin.snoc (α := fun _ => C(I, T)) c.1.2
        (ContinuousMap.const I (c.1.1 (Fin.last m))) : Fin (m + 1) → C(I, T)) (Fin.last m)) s) =
        Fin.snoc (α := fun _ => C(I, T)) c.1.2 (ContinuousMap.const I (c.1.1 (Fin.last m)))
    rw [Fin.init_snoc, Fin.snoc_last]
    rfl

/-- Making a chain of the constant simplicial space longer by a constant path is a weak
homotopy equivalence between the spaces of chains. -/
theorem isWeakHomotopyEquiv_constSpaceExtend (m : ℕ) :
    (constSpaceExtend (T := T) m).IsWeakHomotopyEquiv :=
  WeakHomotopyEquivSanity.of_deformationRetract (constSpaceExtend m) (constSpaceInit m)
    (constSpaceInit_extend m) (constSpaceHomotopy m) (constSpaceHomotopy_extend m)

/-- The Segal map of level `m + 2` of a constant simplicial space is the Segal map of level
`m + 1` followed by the extension of a chain by a constant path. -/
theorem segalMap_constSpace_succ (m : ℕ) :
    SatisfiesSegalCondition.segalMap (constSpace T) (m + 1) =
      (constSpaceExtend m).comp (SatisfiesSegalCondition.segalMap (constSpace T) m) := by
  refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext (funext fun i => ?_)
    (funext fun i => ?_))
  · change x = (Fin.snoc (α := fun _ => T) (fun _ => x) x : Fin (m + 2) → T) i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast i => rw [Fin.snoc_castSucc]
  · change ContinuousMap.const I x = (Fin.snoc (α := fun _ => C(I, T))
      (fun _ => ContinuousMap.const I x) (ContinuousMap.const I x) : Fin (m + 1) → C(I, T)) i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast i => rw [Fin.snoc_castSucc]

/-- For a constant simplicial space, the Segal map of level `m + 2` is a weak homotopy
equivalence as soon as the Segal map of level `m + 1` is one. -/
theorem isWeakHomotopyEquiv_segalMap_const_succ (m : ℕ)
    (h : (SatisfiesSegalCondition.segalMap (constSpace T) m).IsWeakHomotopyEquiv) :
    (SatisfiesSegalCondition.segalMap (constSpace T) (m + 1)).IsWeakHomotopyEquiv := by
  rw [segalMap_constSpace_succ]
  exact WeakHomotopyEquivSanity.comp (isWeakHomotopyEquiv_constSpaceExtend m) h

end HigherCat
