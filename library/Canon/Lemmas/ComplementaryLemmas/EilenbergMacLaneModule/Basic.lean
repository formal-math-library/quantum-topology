import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.HomotopyGroups

/-!
# Eilenberg–MacLane modules

Let `k` be a commutative ring and `M` a `k`-module. The loop spaces of the iterated deloopings of
the discrete module `M` form a homotopy module over the discrete ring space `k`, whose homotopy is
`M` in degree zero.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.loopSequence`: the infinite loop sequence.
* `ComplementaryLemmas.EilenbergMacLane.eilenbergMacLane`: the Eilenberg–MacLane module.

## Main results

* `ComplementaryLemmas.EilenbergMacLane.isDiscrete_eilenbergMacLane`
-/

universe u

open Set Function Filter Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

open LoopTower EInfinityRingSpace

theorem homotopic_of_forall_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ∀ x, f x = g x) : f.Homotopic g := ContinuousMap.ext h ▸ .refl f

/-- The time of the first of two loops in their concatenation, deformed to the identity. -/
def firstTime (q : I × I) : I :=
  projIcc 0 1 zero_le_one ((1 - (q.1 : ℝ)) * q.2 + q.1 * min (2 * (q.2 : ℝ)) 1)

/-- The time of the second of two loops in their concatenation, deformed to the identity. -/
def secondTime (q : I × I) : I :=
  projIcc 0 1 zero_le_one ((1 - (q.1 : ℝ)) * q.2 + q.1 * max (2 * (q.2 : ℝ) - 1) 0)

theorem continuous_firstTime : Continuous firstTime := continuous_projIcc.comp (by fun_prop)

theorem continuous_secondTime : Continuous secondTime := continuous_projIcc.comp (by fun_prop)

/-- The sum of two loops in a topological group is homotopic to their concatenation. -/
theorem homotopic_trans {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] [AddCommGroup X]
    [IsTopologicalAddGroup X] {x : X} (hx : x = 0) {a b c : C(Z, Path x x)}
    (h : ∀ z t, c z t = a z t + b z t) :
    c.Homotopic ⟨fun z => (a z).trans (b z), by fun_prop⟩ := by
  subst hx
  let F : I × Z → Path (0 : X) 0 := fun q =>
    { toFun := fun t => a q.2 (firstTime (q.1, t)) + b q.2 (secondTime (q.1, t))
      continuous_toFun := ((a q.2).continuous.comp (continuous_firstTime.comp (by fun_prop))).add
        ((b q.2).continuous.comp (continuous_secondTime.comp (by fun_prop)))
      source' := by
        have h1 : firstTime (q.1, 0) = 0 := by simp [firstTime]
        have h2 : secondTime (q.1, 0) = 0 := by simp [secondTime]
        rw [h1, h2, Path.source, Path.source, add_zero]
      target' := by
        have h1 : firstTime (q.1, 1) = 1 := by norm_num [firstTime]
        have h2 : secondTime (q.1, 1) = 1 := by norm_num [secondTime]
        rw [h1, h2, Path.target, Path.target, add_zero] }
  refine ⟨⟨⟨F, Path.continuous_uncurry_iff.1 ?_⟩, fun z => Path.ext (funext fun t => ?_),
    fun z => Path.ext (funext fun t => ?_)⟩⟩
  · refine Continuous.add ?_ ?_
    · exact continuous_eval.comp ((a.continuous.comp (by fun_prop)).prodMk
        (continuous_firstTime.comp (by fun_prop)))
    · exact continuous_eval.comp ((b.continuous.comp (by fun_prop)).prodMk
        (continuous_secondTime.comp (by fun_prop)))
  · have h1 : firstTime (0, t) = t := by simp [firstTime]
    have h2 : secondTime (0, t) = t := by simp [secondTime]
    change a z (firstTime (0, t)) + b z (secondTime (0, t)) = c z t
    rw [h1, h2, h]
  · change a z (firstTime (1, t)) + b z (secondTime (1, t)) = (a z).trans (b z) t
    rw [Path.trans_apply, firstTime, secondTime]
    simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    split_ifs with ht
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), projIcc_left,
        projIcc_of_mem _ ((unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩)]
      exact (congrArg _ (b z).source).trans (add_zero _)
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), projIcc_right,
        projIcc_of_mem _ (unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩)]
      exact (congrArg (· + _) (a z).target).trans (zero_add _)

variable (P : Operad.EInfinityPair.{u}) (k M : Type u) [CommRing k] [AddCommGroup M] [Module k M]

/-- The infinite loop sequence of a discrete module. -/
def loopSequence : InfiniteLoopSequence.{u} where
  space i := (tower k M).Space i
  base _ := 0
  toLoop i := toLoop (tower k M) i
  toLoop_base i := Path.ext (funext fun s => map_zero (evalAt (tower k M) i s))

/-- The action of the scalars on the union of the iterated loop spaces. -/
def scale (n : ℤ) : C((ofCommRing P k).carrier × (tower k M).Space n, (tower k M).Space n) :=
  ⟨fun q => (show DiscreteNorm k from q.1) • q.2, by
    have : DiscreteTopology (ofCommRing P k).carrier := ⟨rfl⟩
    exact continuous_prod_of_discrete_left.2 fun a =>
      continuous_const_smul (show DiscreteNorm k from a)⟩

variable {P k M} in
theorem one_scale {n : ℤ} (X : (tower k M).Space n) :
    scale P k M n ((ofCommRing P k).one, X) = X :=
  (congrArg (fun a : DiscreteNorm k => a • X) (Fin.prod_univ_zero Fin.elim0)).trans (one_smul _ X)

variable {P k M} in
theorem zero_scale {n : ℤ} (X : (tower k M).Space n) :
    scale P k M n ((ofCommRing P k).zero, X) = 0 :=
  (congrArg (fun a : DiscreteNorm k => a • X) (Fin.sum_univ_zero Fin.elim0)).trans (zero_smul _ X)

variable {P k M} in
theorem mul_scale {n : ℤ} (c : P.mul.ops 2) (a b : (ofCommRing P k).carrier)
    (X : (tower k M).Space n) : scale P k M n ((ofCommRing P k).mulMap c (a, b), X) =
      scale P k M n (a, scale P k M n (b, X)) :=
  (congrArg (fun a : DiscreteNorm k => a • X) (Fin.prod_univ_two _)).trans (mul_smul _ _ X)

variable {P k M} in
theorem add_scale {n : ℤ} (c : P.add.ops 2) (a b : (ofCommRing P k).carrier)
    (X : (tower k M).Space n) : scale P k M n ((ofCommRing P k).addMap c (a, b), X) =
      scale P k M n (a, X) + scale P k M n (b, X) :=
  (congrArg (fun a : DiscreteNorm k => a • X) (Fin.sum_univ_two _)).trans (add_smul _ _ X)

instance (i : ℕ) : AddCommGroup ((loopSequence k M).space i) :=
  inferInstanceAs (AddCommGroup ((tower k M).Space i))

instance (i : ℕ) : IsTopologicalAddGroup ((loopSequence k M).space i) :=
  inferInstanceAs (IsTopologicalAddGroup ((tower k M).Space i))

variable {k M} in
/-- The loop of a sum is homotopic to the concatenation of the loops. -/
theorem homotopic_toLoop_add {Z : Type*} [TopologicalSpace Z] (i : ℕ)
    {f g h : Z → (loopSequence k M).space i} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hfg : ∀ z, h z = f z + g z) :
    (⟨fun z => (loopSequence k M).toLoop i (h z), by fun_prop⟩ :
      C(Z, Path ((loopSequence k M).base (i + 1)) ((loopSequence k M).base (i + 1)))).Homotopic
      ⟨fun z => ((loopSequence k M).toLoop i (f z)).trans ((loopSequence k M).toLoop i (g z)),
        by fun_prop⟩ := by
  have h0 : (loopSequence k M).base (i + 1) = 0 := rfl
  refine homotopic_trans h0 (a := ⟨fun z => (loopSequence k M).toLoop i (f z), by fun_prop⟩)
    (b := ⟨fun z => (loopSequence k M).toLoop i (g z), by fun_prop⟩) fun z t => ?_
  change (loopSequence k M).toLoop i (h z) t = _
  rw [hfg]
  exact map_add (evalAt (tower k M) i t) (f z) (g z)

/-- **The Eilenberg–MacLane module of a module.** -/
def eilenbergMacLane : (ofCommRing P k).RingSpaceHomotopyModule where
  seq := loopSequence k M
  act i := scale P k M i
  act_base i a := smul_zero (A := (tower k M).Space i) (show DiscreteNorm k from a)
  toLoop_act i a y t := map_smul (evalAt (tower k M) i t) (show DiscreteNorm k from a)
    (show (tower k M).Space i from y)
  act_one i := homotopic_of_forall_eq one_scale
  act_zero i := homotopic_of_forall_eq zero_scale
  act_mul i c := homotopic_of_forall_eq fun q => mul_scale c q.1 q.2.1 q.2.2
  act_add i c := homotopic_toLoop_add i
    ((scale P k M i).continuous.comp (continuous_fst.prodMk continuous_snd.snd))
    ((scale P k M i).continuous.comp continuous_snd)
    (by fun_prop) fun q => add_scale c q.1 q.2.1 q.2.2

variable {P k M}

/-- The trivial homotopy groups of the spaces of an Eilenberg–MacLane module. -/
theorem subsingleton_eilenbergMacLane {m i : ℕ} (h : i ≠ m) :
    Subsingleton (π_ m ((eilenbergMacLane P k M).seq.space i)
      ((eilenbergMacLane P k M).seq.base i)) :=
  subsingleton_homotopyGroup (by exact_mod_cast h)

/-- **The homotopy of an Eilenberg–MacLane module is trivial outside degree zero.** -/
theorem isDiscrete_eilenbergMacLane : (eilenbergMacLane P k M).IsDiscrete := fun n hn =>
  subsingleton_eilenbergMacLane (by omega)

end ComplementaryLemmas.EilenbergMacLane
