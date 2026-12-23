import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UnitInterval

/-!
# Lifting homotopies to locally trivial maps

A map which is trivial near every point of its base has the homotopy lifting property for compact
Hausdorff spaces: on a slice of times so short that the homotopy stays in one trivialising set
near every point, the lift is transported through the trivialisations one after another, by the
amounts of a finite partition of unity.

## Main results

* `CobordismLow.exists_homotopyLift`: the homotopy lifting property.
-/

open Set Filter Topology Bundle unitInterval

namespace CobordismLow

variable {B E F Z : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace Z] {p : E → B}

/-- A point of the total space moved to the point of another base point with the same fibre
coordinate in a trivialisation. -/
noncomputable def transportIn (c : Trivialization F p) (e : E) (b : B) : E :=
  c.toPartialHomeomorph.symm (b, (c e).2)

/-- The transported point lies over the new base point. -/
theorem proj_transportIn (c : Trivialization F p) (e : E) {b : B} (hb : b ∈ c.baseSet) :
    p (transportIn c e b) = b :=
  c.proj_symm_apply' hb

/-- Transport to the base point of a point does not move it. -/
theorem transportIn_self (c : Trivialization F p) {e : E} (he : p e ∈ c.baseSet) :
    transportIn c e (p e) = e :=
  c.symm_apply_mk_proj (c.mem_source.2 he)

/-- One step of a lift: over a closed set `K` of points where the homotopy stays in a
trivialising set between two continuously varying times, a lift at the first time is transported
to the second; off the interior of `K` the two times agree. -/
theorem exists_liftStep (H : C(Z × I, B)) (c : Trivialization F p) (K : Set Z) (hK : IsClosed K)
    (t t' : C(Z × I, I)) (hH : ∀ q : Z × I, q.1 ∈ K → H (q.1, t q) ∈ c.baseSet ∧
      H (q.1, t' q) ∈ c.baseSet)
    (Q : Set Z) (hQ : IsClosed Q) (hKQ : K ∪ Q = univ) (htt' : ∀ q : Z × I, q.1 ∈ Q → t q = t' q)
    (L : C(Z × I, E)) (hL : ∀ q, p (L q) = H (q.1, t q)) :
    ∃ L' : C(Z × I, E), (∀ q, p (L' q) = H (q.1, t' q)) ∧ ∀ q, t q = t' q → L' q = L q := by
  classical
  let L' : Z × I → E := fun q =>
    if q.1 ∈ K then transportIn c (L q) (H (q.1, t' q)) else L q
  have hself : ∀ q : Z × I, t q = t' q → L' q = L q := by
    intro q hq
    by_cases hk : q.1 ∈ K
    · simp only [L', if_pos hk, ← hq, ← hL q]
      exact transportIn_self c (by rw [hL q]; exact (hH q hk).1)
    · simp only [L', if_neg hk]
  have hKc : ContinuousOn L' (Prod.fst ⁻¹' K) := by
    refine ContinuousOn.congr ?_ fun q hq => if_pos hq
    refine c.toPartialHomeomorph.symm.continuousOn.comp
      ((H.continuous.comp (continuous_fst.prodMk t'.continuous)).continuousOn.prodMk
        (continuous_snd.comp_continuousOn
            (c.toPartialHomeomorph.continuousOn.comp L.continuous.continuousOn
          fun q hq => ?_))) fun q hq => c.mem_target.2 (hH q hq).2
    exact c.mem_source.2 (by rw [hL q]; exact (hH q hq).1)
  have hQc : ContinuousOn L' (Prod.fst ⁻¹' Q) :=
    L.continuous.continuousOn.congr fun q hq => hself q (htt' q hq)
  refine ⟨⟨L', continuousOn_univ.1 ?_⟩, fun q => ?_, hself⟩
  · rw [show (univ : Set (Z × I)) = Prod.fst ⁻¹' K ∪ Prod.fst ⁻¹' Q by
      rw [← preimage_union, hKQ, preimage_univ]]
    exact hKc.union_of_isClosed hQc (hK.preimage continuous_fst) (hQ.preimage continuous_fst)
  · change p (L' q) = _
    by_cases hk : q.1 ∈ K
    · simp only [L', if_pos hk]
      exact proj_transportIn c _ (hH q hk).2
    · have hq : q.1 ∈ Q := ((hKQ.symm ▸ mem_univ q.1 : q.1 ∈ K ∪ Q)).resolve_left hk
      rw [hself q (htt' q hq), hL, htt' q hq]

/-- A lift through one short slice of times: transported through finitely many trivialisations by
the amounts of a partition of unity. -/
theorem exists_slice_lift {ι : Type*} [Fintype ι] (H : C(Z × I, B)) (c : ι → Trivialization F p)
    (ρ : PartitionOfUnity ι Z) (a b : I) (hab : a ≤ b)
    (hc : ∀ j, ∀ z ∈ tsupport (ρ j), ∀ s ∈ Icc a b, H (z, s) ∈ (c j).baseSet)
    (L : C(Z × I, E)) (hL : ∀ q, p (L q) = H (q.1, min q.2 a)) :
    ∃ L' : C(Z × I, E), (∀ q, p (L' q) = H (q.1, min q.2 b)) ∧
      ∀ q : Z × I, q.2 ≤ a → L' q = L q := by
  classical
  let r : Finset ι → Z → ℝ := fun S z => (a : ℝ) + (∑ j ∈ S, ρ j z) * ((b : ℝ) - a)
  have hsum : ∀ (S : Finset ι) z, 0 ≤ ∑ j ∈ S, ρ j z ∧ ∑ j ∈ S, ρ j z ≤ 1 := fun S z => by
    refine ⟨Finset.sum_nonneg fun j _ => ρ.nonneg j z, ?_⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun j _ _ => ρ.nonneg j z).trans ?_
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_le_one z
  have hr : ∀ S z, r S z ∈ Icc (a : ℝ) b := fun S z => by
    have := hsum S z
    have hab' : (a : ℝ) ≤ b := hab
    constructor <;> simp only [r] <;> nlinarith
  let T : Finset ι → C(Z × I, I) := fun S =>
    ⟨fun q => min q.2 ⟨r S q.1, ⟨a.2.1.trans (hr S q.1).1, (hr S q.1).2.trans b.2.2⟩⟩, by
      refine continuous_snd.min (Continuous.subtype_mk ?_ _)
      fun_prop⟩
  suffices ∀ S : Finset ι, ∃ L' : C(Z × I, E), (∀ q, p (L' q) = H (q.1, T S q)) ∧
      ∀ q : Z × I, q.2 ≤ a → L' q = L q by
    obtain ⟨L', h, h'⟩ := this Finset.univ
    refine ⟨L', fun q => (h q).trans ?_, h'⟩
    have h1 : r Finset.univ q.1 = b := by
      have := ρ.sum_eq_one (mem_univ q.1)
      rw [finsum_eq_sum_of_fintype] at this
      simp [r, this]
    exact congrArg (fun s => H (q.1, s)) (congrArg (min q.2) (Subtype.ext h1))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨L, fun q => (hL q).trans ?_, fun _ _ => rfl⟩
    exact congrArg (fun s => H (q.1, s))
      (congrArg (min q.2) (Subtype.ext (by simp [r])))
  | @insert j S hj ih =>
    obtain ⟨L₁, h₁, h₁'⟩ := ih
    have hz : ∀ q : Z × I, q.1 ∈ tsupport (ρ j) → ∀ S', H (q.1, T S' q) ∈ (c j).baseSet ∨
        q.2 < a := by
      intro q hq S'
      rcases lt_or_ge q.2 a with h | h
      · exact Or.inr h
      · refine Or.inl (hc j _ hq _ ⟨le_min h (hr S' q.1).1, (min_le_right _ _).trans ?_⟩)
        exact (hr S' q.1).2
    -- before the slice nothing moves, so only the times in the slice matter
    let U : Finset ι → C(Z × I, I) := fun S' => ⟨fun q => max (T S' q) a, (T S').continuous.max
      continuous_const⟩
    let M : C(Z × I, E) := ⟨fun q => L₁ (q.1, max q.2 a), L₁.continuous.comp
      (continuous_fst.prodMk (continuous_snd.max continuous_const))⟩
    have hT : ∀ S' q, T S' (q.1, max q.2 a) = U S' q := fun S' q => by
      refine Subtype.ext ?_
      change min (max (q.2 : ℝ) a) (r S' q.1) = max (min (q.2 : ℝ) (r S' q.1)) a
      rw [min_comm, max_comm (q.2 : ℝ), min_max_distrib_left, min_eq_right (hr S' q.1).1,
        max_comm, min_comm]
    have hU : ∀ S' (q : Z × I), U S' q ∈ Icc a b := fun S' q =>
      ⟨le_max_right _ _, max_le ((min_le_right _ _).trans (hr S' q.1).2) hab⟩
    obtain ⟨M', hM, hM'⟩ := exists_liftStep H (c j) (tsupport (ρ j)) (isClosed_tsupport _)
      (U S) (U (insert j S))
      (fun q hq => ⟨hc j _ hq _ (hU S q), hc j _ hq _ (hU _ q)⟩)
      {z | ρ j z = 0} (isClosed_eq (ρ j).continuous continuous_const)
      (eq_univ_of_forall fun z => (em (ρ j z = 0)).elim Or.inr fun h => Or.inl
        (subset_tsupport _ h))
      (fun q hq => by
        change max (T S q) a = max (T (insert j S) q) a
        refine congrArg (max · a) (congrArg (min q.2) (Subtype.ext ?_))
        simp [r, Finset.sum_insert hj, show ρ j q.1 = 0 from hq])
      M fun q => (h₁ _).trans (congrArg (fun s => H (q.1, s)) (hT S q))
    have hlow : ∀ q : Z × I, q.2 = a → M' q = L₁ q := fun q hq => by
      have ha : ∀ S', U S' q = a := fun S' =>
        max_eq_right ((min_le_left _ _).trans (le_of_eq hq))
      rw [hM' q (by rw [ha, ha])]
      exact congrArg L₁ (Prod.ext rfl (by simp [hq]))
    refine ⟨⟨fun q => if q.2 ≤ a then L₁ q else M' q, Continuous.if_le L₁.continuous M'.continuous
      continuous_snd continuous_const fun q hq => (hlow q hq).symm⟩, fun q => ?_, fun q hq => ?_⟩
    · change p (if q.2 ≤ a then L₁ q else M' q) = _
      split_ifs with h
      · refine (h₁ q).trans (congrArg (fun s => H (q.1, s)) ?_)
        exact (min_eq_left (h.trans (hr S q.1).1)).trans
          (min_eq_left (h.trans (hr (insert j S) q.1).1)).symm
      · refine (hM q).trans (congrArg (fun s => H (q.1, s)) ?_)
        exact max_eq_left (le_min (le_of_lt (not_le.1 h)) (hr _ q.1).1)
    · exact (if_pos hq).trans (h₁' q hq)

/-- **Homotopy lifting.** A map with local trivialisations near every point lifts every homotopy
out of a compact Hausdorff space, from every lift of its start. -/
theorem exists_homotopyLift [CompactSpace Z] [T2Space Z] {κ : Type*} (c : κ → Trivialization F p)
    (hcov : ∀ b, ∃ i, b ∈ (c i).baseSet) (H : C(Z × I, B)) (g : C(Z, E))
    (hg : ∀ z, p (g z) = H (z, 0)) :
    ∃ L : C(Z × I, E), (∀ q, p (L q) = H q) ∧ ∀ z, L (z, 0) = g z := by
  classical
  let := uniformSpaceOfCompactR1 (γ := Z)
  obtain ⟨V, hV, hV'⟩ := lebesgue_number_lemma (K := (univ : Set (Z × I))) isCompact_univ
    (U := fun i => H ⁻¹' (c i).baseSet) (fun i => (c i).open_baseSet.preimage H.continuous)
    fun q _ => mem_iUnion.2 (hcov (H q))
  rw [uniformity_prod_eq_prod, mem_map, Filter.mem_prod_iff] at hV
  obtain ⟨A, hA, D, hD, hAD⟩ := hV
  obtain ⟨δ, hδ, hD'⟩ := Metric.mem_uniformity_dist.1 hD
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 1 / δ).trans hN
  let t : ℕ → I := fun k => projIcc 0 1 zero_le_one (k / N)
  have ht : Monotone t := fun k k' h => monotone_projIcc _ (by gcongr)
  have hlen : ∀ k, ∀ s ∈ Icc (t k) (t (k + 1)), dist (t k) s < δ := by
    intro k s hs
    have h1 : (t (k + 1) : ℝ) - t k ≤ 1 / N := by
      have := abs_projIcc_sub_projIcc (zero_le_one (α := ℝ)) (c := ((k + 1 : ℕ) : ℝ) / N)
        (d := (k : ℝ) / N)
      refine ((le_abs_self _).trans this).trans (le_of_eq ?_)
      push_cast
      rw [add_div, add_sub_cancel_left, abs_of_pos (by positivity)]
    have h2 : (1 : ℝ) / N < δ := by
      rw [div_lt_iff₀ hN0]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    have h3 : (t k : ℝ) ≤ s := hs.1
    have h4 : (s : ℝ) ≤ t (k + 1) := hs.2
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  suffices ∀ k : ℕ, ∃ L : C(Z × I, E), (∀ q, p (L q) = H (q.1, min q.2 (t k))) ∧
      ∀ z, L (z, 0) = g z by
    obtain ⟨L, h, h'⟩ := this N
    refine ⟨L, fun q => (h q).trans (congrArg (fun s => H (q.1, s)) (min_eq_left ?_)), h'⟩
    refine q.2.2.2.trans (le_of_eq ?_)
    simp [t, div_self hN0.ne', projIcc]
  intro k
  induction k with
  | zero =>
    refine ⟨g.comp ⟨Prod.fst, continuous_fst⟩, fun q => (hg q.1).trans ?_, fun _ => rfl⟩
    have h0 : t 0 = 0 := Subtype.ext (by simp [t, projIcc])
    exact congrArg (fun s => H (q.1, s))
        (by rw [h0]; exact (min_eq_right (show (0 : I) ≤ q.2 from q.2.2.1)).symm)
  | succ k ih =>
    obtain ⟨L, h, h'⟩ := ih
    let W : Z → Set Z := fun z => interior (UniformSpace.ball z A)
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover W (fun _ => isOpen_interior)
      fun z _ => mem_iUnion.2 ⟨z, mem_interior_iff_mem_nhds.2 (UniformSpace.ball_mem_nhds z hA)⟩
    obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun j : S => W j.1)
      (fun _ => isOpen_interior) (fun z hz => by
        obtain ⟨j, hj, hz'⟩ := mem_iUnion₂.1 (hS hz)
        exact mem_iUnion.2 ⟨⟨j, hj⟩, hz'⟩)
    choose i hi using fun j : S => hV' (j.1, t k) (mem_univ _)
    obtain ⟨L', h₁, h₂⟩ := exists_slice_lift H (fun j => c (i j)) ρ (t k) (t (k + 1))
      (ht (Nat.le_succ k)) (fun j z hz s hs => hi j (hAD (show ((j.1, z), (t k, s)) ∈ A ×ˢ D from
        ⟨(interior_subset (hρ j hz) : z ∈ UniformSpace.ball j.1 A), hD' (hlen k s hs)⟩))) L h
    exact ⟨L', h₁, fun z => (h₂ (z, 0) (t k).2.1).trans (h' z)⟩

end CobordismLow
