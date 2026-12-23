/-
A commutative topological algebra over the real numbers that is compactly generated but not first
countable.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.TrivSqZeroExt

/-!
# Terminating sequences of real numbers as a topological algebra

The real vector space of the sequences with finitely many nonzero terms has a finest topology for
which its addition and the multiplication by real numbers are continuous. With this topology it is
a Hausdorff and compactly generated space, and every compact subset lies in the space of the
sequences of some fixed length. Together with the real numbers, and with the product zero for two
sequences, it is a commutative topological algebra with the same properties.

## Main definitions

* `ComplementaryLemmas.TerminatingSequence`: the topological vector space of these sequences.
* `ComplementaryLemmas.TerminatingAlgebra`: the algebra of pairs of a real number and such a
  sequence.

## Main results

* `ComplementaryLemmas.TerminatingSequence.exists_forall_coord_eq_zero`: the compact subsets.
* `ComplementaryLemmas.TerminatingSequence.mem_nhds_zero`: a set whose preimages in compact spaces are open
  is a neighbourhood of the zero sequence if it contains it.
-/

open Topology Filter

namespace ComplementaryLemmas

/-- The real vector space of the sequences with finitely many nonzero terms. -/
def TerminatingSequence : Type :=
  ℕ →₀ ℝ

namespace TerminatingSequence

noncomputable instance : AddCommGroup TerminatingSequence :=
  inferInstanceAs (AddCommGroup (ℕ →₀ ℝ))

noncomputable instance : Module ℝ TerminatingSequence :=
  inferInstanceAs (Module ℝ (ℕ →₀ ℝ))

/-- The finest topology for which the addition and the multiplication by real numbers are
continuous. -/
noncomputable instance : TopologicalSpace TerminatingSequence :=
  moduleTopology ℝ TerminatingSequence

instance : IsModuleTopology ℝ TerminatingSequence :=
  ⟨rfl⟩

instance : IsTopologicalAddGroup TerminatingSequence :=
  IsModuleTopology.topologicalAddGroup ℝ _

/-- The coordinates, as linear maps. -/
noncomputable def coord (i : ℕ) : TerminatingSequence →ₗ[ℝ] ℝ :=
  Finsupp.lapply i

/-- The sequences with one nonzero term. -/
noncomputable def basisVector (i : ℕ) : TerminatingSequence :=
  Finsupp.single i 1

theorem coord_basisVector_self (i : ℕ) : coord i (basisVector i) = 1 :=
  Finsupp.single_eq_same

theorem coord_basisVector_of_ne {i j : ℕ} (h : i ≠ j) : coord i (basisVector j) = 0 :=
  Finsupp.single_eq_of_ne h

theorem ext {v w : TerminatingSequence} (h : ∀ i, coord i v = coord i w) : v = w :=
  Finsupp.ext h

/-- Every terminating sequence is the sum of its terms. -/
theorem exists_sum_eq (v : TerminatingSequence) :
    ∃ m : ℕ, ∑ i ∈ Finset.range m, coord i v • basisVector i = v := by
  obtain ⟨m, hm⟩ := (Finsupp.support v).exists_nat_subset_range
  refine ⟨m, TerminatingSequence.ext fun j => ?_⟩
  rw [map_sum]
  by_cases hj : j ∈ Finset.range m
  · rw [Finset.sum_eq_single_of_mem j hj fun i _ hi => by
      rw [map_smul, coord_basisVector_of_ne hi.symm, smul_zero], map_smul,
      coord_basisVector_self, smul_eq_mul, mul_one]
  · rw [Finset.sum_eq_zero fun i hi => by
      rw [map_smul, coord_basisVector_of_ne (by rintro rfl; exact hj hi), smul_zero]]
    exact (Finsupp.notMem_support_iff.1 fun h => hj (hm h)).symm

theorem continuous_coord (i : ℕ) : Continuous (coord i) :=
  IsModuleTopology.continuous_of_linearMap _

instance : T2Space TerminatingSequence :=
  .of_injective_continuous (f := fun v i => coord i v)
    (fun _ _ h => TerminatingSequence.ext fun i => congrFun h i) (continuous_pi continuous_coord)

/-- The sequences multiplied term by term with `c`, as bounded sequences. -/
noncomputable def scaled (c : ℕ → ℝ) : TerminatingSequence →ₗ[ℝ] BoundedContinuousFunction ℕ ℝ :=
  Finsupp.linearCombination ℝ fun i => c i •
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (Pi.single i (1 : ℝ)) 1 fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h]

theorem scaled_apply (c : ℕ → ℝ) (v : TerminatingSequence) (j : ℕ) :
    scaled c v j = c j * coord j v := by
  have h : (BoundedContinuousFunction.evalCLM ℝ j).toLinearMap ∘ₗ scaled c = c j • coord j := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    have h : scaled c (Finsupp.single i 1) = c i • _ :=
      (Finsupp.linearCombination_single ℝ (1 : ℝ) i).trans (one_smul _ _)
    refine (DFunLike.congr_fun h j).trans ?_
    change _ = c j * Finsupp.single i (1 : ℝ) j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Ne.symm hij]
  exact LinearMap.congr_fun h v

/-- For positive bounds, the sequences whose terms are bounded by them are a neighbourhood of the
zero sequence. -/
theorem eventually_abs_coord_le (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) :
    ∀ᶠ v in 𝓝 (0 : TerminatingSequence), ∀ i, |coord i v| ≤ ε i := by
  have h : Continuous fun v => ‖scaled (fun i => (ε i)⁻¹) v‖ :=
    (IsModuleTopology.continuous_of_linearMap _).norm
  have h' := h.tendsto 0
  rw [map_zero, norm_zero] at h'
  filter_upwards [h'.eventually (gt_mem_nhds zero_lt_one)] with v hv i
  have := (BoundedContinuousFunction.norm_coe_le_norm _ i).trans hv.le
  rw [scaled_apply, norm_mul, norm_inv, Real.norm_of_nonneg (hε i).le, inv_mul_le_iff₀ (hε i),
    mul_one] at this
  exact this

/-- All the sequences of a compact set vanish from some term on. -/
theorem exists_forall_coord_eq_zero {K : Set TerminatingSequence} (hK : IsCompact K) :
    ∃ m : ℕ, ∀ v ∈ K, ∀ i, m ≤ i → coord i v = 0 := by
  have hc : ∀ i : ℕ, ∃ c : ℝ, (∃ v ∈ K, coord i v ≠ 0) → ∃ v ∈ K, (i : ℝ) ≤ ‖c * coord i v‖ := by
    intro i
    by_cases h : ∃ v ∈ K, coord i v ≠ 0
    · obtain ⟨v, hv, hne⟩ := h
      exact ⟨i / coord i v, fun _ => ⟨v, hv, by rw [div_mul_cancel₀ _ hne]; simp⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  obtain ⟨C, hC⟩ := (hK.image (IsModuleTopology.continuous_of_linearMap (scaled c)).norm).bddAbove
  refine ⟨⌊C⌋₊ + 1, fun v hv i hi => ?_⟩
  by_contra hne
  obtain ⟨w, hw, hle⟩ := hc i ⟨v, hv, hne⟩
  rw [← scaled_apply] at hle
  have h := (hle.trans ((scaled c w).norm_coe_le_norm i)).trans (hC ⟨w, hw, rfl⟩)
  exact absurd (Nat.le_floor h) (by omega)

/-- If a set meets every compact space in an open set, a compact subset of it can be enlarged in
any direction without leaving it. -/
theorem exists_pos_forall_add_smul_mem {U : Set TerminatingSequence}
    (hU : ∀ (S : CompHaus.{0}) (f : C(S, TerminatingSequence)), IsOpen (f ⁻¹' U))
    {K : Set TerminatingSequence} (hK : IsCompact K) (hKU : K ⊆ U) (e : TerminatingSequence) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ K, ∀ t : ℝ, |t| ≤ δ → v + t • e ∈ U := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let S : CompHaus.{0} := CompHaus.of (Set.Icc (-1 : ℝ) 1 × K)
  let f : C(S, TerminatingSequence) := ⟨fun p : Set.Icc (-1 : ℝ) 1 × K => p.2 + (p.1 : ℝ) • e, by
    fun_prop⟩
  have hf : IsOpen {p : Set.Icc (-1 : ℝ) 1 × K | (p.2 : TerminatingSequence) + (p.1 : ℝ) • e ∈ U} :=
    hU S f
  let z : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have h := (isCompact_univ (X := K)).eventually_forall_of_forall_eventually (x₀ := z)
    (P := fun t v => (v : TerminatingSequence) + (t : ℝ) • e ∈ U) fun v _ =>
      hf.mem_nhds (by simpa [z] using hKU v.2)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, fun v hv t ht => ?_⟩
  have ht' := abs_le.1 (ht.trans (min_le_right _ _))
  refine h (y := ⟨t, ht'⟩) ?_ ⟨v, hv⟩ (Set.mem_univ _)
  rw [Subtype.dist_eq]
  simp only [z, Real.dist_eq, sub_zero]
  exact (ht.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)

/-- A set that meets every compact space in an open set and contains the zero sequence is a
neighbourhood of it. -/
theorem mem_nhds_zero {U : Set TerminatingSequence}
    (hU : ∀ (S : CompHaus.{0}) (f : C(S, TerminatingSequence)), IsOpen (f ⁻¹' U)) (h0 : 0 ∈ U) :
    U ∈ 𝓝 (0 : TerminatingSequence) := by
  have step : ∀ (n : ℕ) (K : {K : Set TerminatingSequence // IsCompact K ∧ K ⊆ U}),
      ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ K.1, ∀ t : ℝ, |t| ≤ δ → v + t • basisVector n ∈ U :=
    fun n K => exists_pos_forall_add_smul_mem hU K.2.1 K.2.2 _
  choose δ hδ hδU using step
  let K : ℕ → {K : Set TerminatingSequence // IsCompact K ∧ K ⊆ U} := fun n =>
    Nat.rec ⟨{0}, isCompact_singleton, Set.singleton_subset_iff.2 h0⟩ (fun n K =>
      ⟨(fun p : TerminatingSequence × ℝ => p.1 + p.2 • basisVector n) ''
          (K.1 ×ˢ Set.Icc (-δ n K) (δ n K)),
        (K.2.1.prod isCompact_Icc).image (by fun_prop), by
          rintro _ ⟨p, hp, rfl⟩
          exact hδU n K _ hp.1 _ (abs_le.2 hp.2)⟩) n
  filter_upwards [eventually_abs_coord_le (fun n => δ n (K n)) fun n => hδ n (K n)] with v hv
  have hsum : ∀ n, ∑ i ∈ Finset.range n, coord i v • basisVector i ∈ (K n).1 := by
    intro n
    induction n with
    | zero => exact Set.mem_singleton 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact ⟨(_, coord n v), ⟨ih, abs_le.1 (hv n)⟩, rfl⟩
  obtain ⟨m, hm⟩ := exists_sum_eq v
  rw [← hm]
  exact (K m).2.2 (hsum m)

instance : UCompactlyGeneratedSpace.{0} TerminatingSequence := by
  refine uCompactlyGeneratedSpace_of_isOpen fun U hU => isOpen_iff_mem_nhds.2 fun v hv => ?_
  have h := mem_nhds_zero (U := (v + ·) ⁻¹' U)
    (fun S f => hU S ⟨fun s => v + f s, by fun_prop⟩) (by simpa using hv)
  have h' := (Homeomorph.addLeft (-v)).continuous.tendsto v
  simp only [Homeomorph.coe_addLeft, neg_add_cancel] at h'
  filter_upwards [h' h] with w hw
  simpa using hw

noncomputable instance : Module ℝᵐᵒᵖ TerminatingSequence :=
  inferInstanceAs (Module ℝᵐᵒᵖ (ℕ →₀ ℝ))

instance : IsCentralScalar ℝ TerminatingSequence :=
  inferInstanceAs (IsCentralScalar ℝ (ℕ →₀ ℝ))

/-- The space of terminating sequences has countable dimension. -/
theorem rank_eq : Module.rank ℝ TerminatingSequence = Cardinal.aleph0 := by
  have h : Module.rank ℝ (ℕ →₀ ℝ) = Cardinal.aleph0 := by simp
  exact h

instance : UCompactlyGeneratedSpace.{0} (ℝ × TerminatingSequence) := by
  have h : Module.rank ℝ TerminatingSequence = Module.rank ℝ (ℝ × TerminatingSequence) := by
    rw [rank_prod', rank_eq, Module.rank_self]
    exact (Cardinal.nat_add_aleph0 1).symm.trans (by rw [Nat.cast_one])
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq h
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  let E : TerminatingSequence ≃ₜ ℝ × TerminatingSequence := ⟨e.toEquiv, he, he'⟩
  exact uCompactlyGeneratedSpace_of_coinduced he E.isQuotientMap.eq_coinduced

end TerminatingSequence

/-- The real numbers with the terminating sequences as an ideal of square zero: a commutative
topological algebra. -/
abbrev TerminatingAlgebra : Type :=
  TrivSqZeroExt ℝ TerminatingSequence

instance : UCompactlyGeneratedSpace.{0} TerminatingAlgebra :=
  inferInstanceAs (UCompactlyGeneratedSpace.{0} (ℝ × TerminatingSequence))

end ComplementaryLemmas
