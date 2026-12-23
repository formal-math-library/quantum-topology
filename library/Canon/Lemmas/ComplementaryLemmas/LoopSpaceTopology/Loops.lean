/-
The loop spaces of a topological algebra, with the compact-open topology, need not be compactly
generated.
-/
import Canon.Lemmas.ComplementaryLemmas.LoopSpaceTopology.TerminatingSequence
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# A loop space that is not compactly generated

The space of the loops of dimension `n + 1` at zero in `ComplementaryLemmas.TerminatingAlgebra`, with the
compact-open topology, is not compactly generated, although the algebra itself is.

The loops of this file have two terms: for natural numbers `j` and `k` the term in the place `0` is
at most `1 / (j + 1)` and grows quickly, with speed `k`, from zero on the boundary of the cube, and
the term in the place `j + 1` is at most `1 / (k + 1)`. The constant loop is a limit of these loops,
so they do not form a closed set. But a compact family of loops contains such loops for finitely
many `j` only, and for each `j` the loops form a closed set, because a limit of them would jump at
the boundary.

## Main definitions

* `ComplementaryLemmas.TerminatingAlgebra.loop n j k`: the loops.

## Main results

* `ComplementaryLemmas.TerminatingAlgebra.not_uCompactlyGeneratedSpace_genLoop`: the loop spaces are not
  compactly generated.
-/

open Topology Filter

namespace ComplementaryLemmas

namespace TerminatingAlgebra

open unitInterval Topology.Homotopy

variable {n : ℕ}

/-- The function on the cube that vanishes exactly on the boundary. -/
noncomputable def bump (s : Fin (n + 1) → I) : ℝ :=
  ∏ i, (s i : ℝ) * (1 - s i)

theorem continuous_bump : Continuous (bump (n := n)) := by
  unfold bump
  fun_prop

theorem bump_nonneg (s : Fin (n + 1) → I) : 0 ≤ bump s :=
  Finset.prod_nonneg fun i _ => mul_nonneg (s i).2.1 (sub_nonneg.2 (s i).2.2)

theorem bump_le_one (s : Fin (n + 1) → I) : bump s ≤ 1 :=
  Finset.prod_le_one (fun i _ => mul_nonneg (s i).2.1 (sub_nonneg.2 (s i).2.2)) fun i _ =>
    mul_le_one₀ (s i).2.2 (sub_nonneg.2 (s i).2.2) (sub_le_self _ (s i).2.1)

theorem bump_eq_zero {s : Fin (n + 1) → I} (hs : s ∈ Cube.boundary (Fin (n + 1))) :
    bump s = 0 := by
  obtain ⟨i, hi | hi⟩ := hs <;>
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Near the origin of the cube there are points in its interior. -/
theorem exists_bump_pos {O : Set (Fin (n + 1) → I)} (hO : O ∈ 𝓝 (fun _ => 0)) :
    ∃ s ∈ O, 0 < bump s := by
  have hg : Continuous fun (t : ℝ) (_ : Fin (n + 1)) => Set.projIcc (0 : ℝ) 1 zero_le_one t :=
    continuous_pi fun _ => continuous_projIcc
  have h0 : (fun _ : Fin (n + 1) => Set.projIcc (0 : ℝ) 1 zero_le_one 0) = fun _ => (0 : I) :=
    funext fun _ => Set.projIcc_of_le_left _ le_rfl
  have h := hg.tendsto 0
  rw [h0] at h
  obtain ⟨t, ht, ht'⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (h hO)) (Ioo_mem_nhdsGT (zero_lt_one' ℝ)))
  refine ⟨_, ht, Finset.prod_pos fun i _ => ?_⟩
  change 0 < (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) * (1 - Set.projIcc (0 : ℝ) 1 zero_le_one t)
  rw [Set.projIcc_of_mem _ ⟨ht'.1.le, ht'.2.le⟩]
  exact mul_pos ht'.1 (sub_pos.2 ht'.2)

/-- The loop whose value at `s` has the term `min (1, k b) / (j + 1)` in the place `0` and the term
`b / (k + 1)` in the place `j + 1`, where `b` is the value at `s` of the function that vanishes on
the boundary. -/
noncomputable def loop (n j k : ℕ) : Ω^ (Fin (n + 1)) TerminatingAlgebra 0 :=
  ⟨⟨fun s => TrivSqZeroExt.inr
      ((min 1 (k * bump s) / (j + 1)) • TerminatingSequence.basisVector 0 +
        (bump s / (k + 1)) • TerminatingSequence.basisVector (j + 1)), by
    have := continuous_bump (n := n)
    refine TrivSqZeroExt.continuous_inr.comp ?_
    fun_prop⟩, fun s hs => by
    simp [bump_eq_zero hs]⟩

/-- The terms of a loop, as functions of the parameters of the loop. -/
noncomputable def term (i : ℕ) (γ : Ω^ (Fin (n + 1)) TerminatingAlgebra 0)
    (s : Fin (n + 1) → I) : ℝ :=
  TerminatingSequence.coord i (γ s).snd

theorem continuous_term (i : ℕ) (s : Fin (n + 1) → I) : Continuous fun γ => term i γ s :=
  (TerminatingSequence.continuous_coord i).comp (TrivSqZeroExt.continuous_snd.comp
    ((continuous_eval_const (F := C(Fin (n + 1) → I, TerminatingAlgebra)) s).comp
      continuous_subtype_val))

theorem continuous_term_right (i : ℕ) (γ : Ω^ (Fin (n + 1)) TerminatingAlgebra 0) :
    Continuous (term i γ) :=
  (TerminatingSequence.continuous_coord i).comp (TrivSqZeroExt.continuous_snd.comp γ.1.continuous)

theorem term_zero_loop (j k : ℕ) (s : Fin (n + 1) → I) :
    term 0 (loop n j k) s = min 1 (k * bump s) / (j + 1) := by
  change TerminatingSequence.coord 0 (_ + _) = _
  rw [map_add, map_smul, map_smul, TerminatingSequence.coord_basisVector_self,
    TerminatingSequence.coord_basisVector_of_ne (Nat.succ_ne_zero j).symm, smul_zero, add_zero,
    smul_eq_mul, mul_one]

theorem term_succ_loop (j k : ℕ) (s : Fin (n + 1) → I) :
    term (j + 1) (loop n j k) s = bump s / (k + 1) := by
  change TerminatingSequence.coord (j + 1) (_ + _) = _
  rw [map_add, map_smul, map_smul, TerminatingSequence.coord_basisVector_self,
    TerminatingSequence.coord_basisVector_of_ne (Nat.succ_ne_zero j), smul_zero, zero_add,
    smul_eq_mul, mul_one]

/-- For fixed `j` the loops are a closed set. -/
theorem isClosed_range_loop (n j : ℕ) : IsClosed (Set.range (loop n j)) := by
  have h : LocallyFinite fun k => {loop n j k} := by
    intro γ
    have hj : (0 : ℝ) < 1 / (j + 1) := by positivity
    have h0 : term 0 γ (fun _ => 0) = 0 := by
      have := γ.2 (fun _ => 0) ⟨0, Or.inl rfl⟩
      change TerminatingSequence.coord 0 (γ.1 _).snd = 0
      rw [this, TrivSqZeroExt.snd_zero, map_zero]
    have hO : {s | term 0 γ s < 1 / (j + 1)} ∈ 𝓝 (fun _ : Fin (n + 1) => (0 : I)) :=
      (isOpen_lt (continuous_term_right 0 γ) continuous_const).mem_nhds (by
        change term 0 γ _ < _
        rwa [h0])
    obtain ⟨s, hs, hpos⟩ := exists_bump_pos hO
    refine ⟨{δ | term 0 δ s < 1 / (j + 1)},
      (isOpen_lt (continuous_term 0 s) continuous_const).mem_nhds hs,
      (Set.finite_le_nat ⌊(bump s)⁻¹⌋₊).subset ?_⟩
    rintro k ⟨δ, rfl, hδ⟩
    have hδ' : term 0 (loop n j k) s < 1 / (j + 1) := hδ
    rw [term_zero_loop, div_lt_div_iff_of_pos_right (by positivity), min_lt_iff] at hδ'
    have hk := hδ'.resolve_left (lt_irrefl _)
    refine Nat.le_floor ?_
    rw [← one_div, le_div_iff₀ hpos]
    exact hk.le
  have h' := h.isClosed_iUnion fun k => isClosed_singleton
  rwa [Set.iUnion_singleton_eq_range] at h'

/-- Small multiples of a fixed sequence lie in a given neighbourhood of the zero sequence. -/
theorem eventually_smul {P : TerminatingSequence → Prop} (hP : ∀ᶠ v in 𝓝 0, P v)
    (e : TerminatingSequence) : ∀ᶠ j : ℕ in atTop, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → P ((a / (j + 1)) • e) := by
  have h : Tendsto (fun t : ℝ => t • e) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun t : ℝ => t • e := by fun_prop
    have h' := h.tendsto 0
    rwa [zero_smul] at h'
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 (h.eventually hP)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hδ)] with j hj a ha ha'
  refine hP ?_
  have hj' : (0 : ℝ) < j + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ha hj'.le)]
  exact (div_le_div_of_nonneg_right ha' hj'.le).trans_lt hj

/-- The constant loop is a limit of the loops, when first `k` and then `j` tends to infinity. -/
theorem const_mem_closure (n : ℕ) :
    GenLoop.const ∈ closure (Set.range fun p : ℕ × ℕ => loop n p.1 p.2) := by
  have h : Tendsto (fun p : ℕ × ℕ => loop n p.1 p.2) (atTop.curry atTop) (𝓝 GenLoop.const) := by
    refine Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2
      (ContinuousMap.tendsto_nhds_compactOpen.2 fun K _ U hU hK => ?_)
    rcases K.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact .of_forall fun _ => Set.mapsTo_empty _ _
    have h0 : (0 : TerminatingAlgebra) ∈ U := hK hs
    have hadd : Tendsto (fun p : TerminatingSequence × TerminatingSequence =>
        (TrivSqZeroExt.inr (p.1 + p.2) : TerminatingAlgebra)) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
      have h : Continuous fun p : TerminatingSequence × TerminatingSequence =>
          (TrivSqZeroExt.inr (p.1 + p.2) : TerminatingAlgebra) :=
        TrivSqZeroExt.continuous_inr.comp (by fun_prop)
      have h' := h.tendsto (0, 0)
      rwa [nhds_prod_eq, add_zero, TrivSqZeroExt.inr_zero] at h'
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hadd.eventually (hU.mem_nhds h0))
    refine eventually_curry_iff.2 ?_
    filter_upwards [eventually_smul hP (TerminatingSequence.basisVector 0)] with j hj
    filter_upwards [eventually_smul hQ (TerminatingSequence.basisVector (j + 1))] with k hk s _
    exact hPQ (hj _ (le_min zero_le_one (mul_nonneg k.cast_nonneg (bump_nonneg s)))
      (min_le_left _ _)) (hk _ (bump_nonneg s) (bump_le_one s))
  have : (atTop.curry atTop : Filter (ℕ × ℕ)).NeBot := neBot_iff.2 fun h => by
    obtain ⟨_, hj⟩ := (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 h)).exists
    obtain ⟨_, hk⟩ := hj.exists
    exact hk
  exact mem_closure_of_tendsto h (.of_forall fun p => Set.mem_range_self p)

/-- **The loop spaces of the algebra are not compactly generated.** -/
theorem not_uCompactlyGeneratedSpace_genLoop (n : ℕ) :
    ¬ UCompactlyGeneratedSpace.{0} (Ω^ (Fin (n + 1)) TerminatingAlgebra 0) := by
  intro hcg
  obtain ⟨s, -, hs⟩ := exists_bump_pos (n := n) Filter.univ_mem
  have hpos : ∀ j k, 0 < term (j + 1) (loop n j k) s := fun j k => by
    rw [term_succ_loop]
    positivity
  have hclosed : IsClosed (Set.range fun p : ℕ × ℕ => loop n p.1 p.2) := by
    refine UCompactlyGeneratedSpace.isClosed fun K f => ?_
    have hev : Continuous fun q : K × (Fin (n + 1) → I) => (f q.1 q.2).snd :=
      TrivSqZeroExt.continuous_snd.comp ((continuous_eval
        (F := C(Fin (n + 1) → I, TerminatingAlgebra))).comp
          (((continuous_subtype_val.comp f.continuous).comp continuous_fst).prodMk continuous_snd))
    obtain ⟨m, hm⟩ := TerminatingSequence.exists_forall_coord_eq_zero (isCompact_range hev)
    have hU : f ⁻¹' (Set.range fun p : ℕ × ℕ => loop n p.1 p.2) =
        ⋃ j ∈ Set.Iio m, f ⁻¹' (Set.range (loop n j)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_range, Set.mem_iUnion, Prod.exists, Set.mem_Iio,
        exists_prop]
      refine ⟨fun ⟨j, k, h⟩ => ⟨j, ?_, k, h⟩, fun ⟨j, _, k, h⟩ => ⟨j, k, h⟩⟩
      by_contra hj
      refine (hpos j k).ne' ?_
      rw [h]
      exact hm _ ⟨(x, s), rfl⟩ _ (by omega)
    rw [hU]
    exact (Set.finite_Iio m).isClosed_biUnion fun j _ =>
      (isClosed_range_loop n j).preimage f.continuous
  have h := const_mem_closure n
  rw [hclosed.closure_eq] at h
  obtain ⟨⟨j, k⟩, h⟩ := h
  refine (hpos j k).ne' ?_
  rw [show loop n j k = GenLoop.const from h]
  exact (TerminatingSequence.coord (j + 1)).map_zero

end TerminatingAlgebra

end ComplementaryLemmas
