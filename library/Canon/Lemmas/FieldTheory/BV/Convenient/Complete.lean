/-
The observables on an open set form a convenient vector space with bounded differential.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.CommonSupport
import Canon.Lemmas.FieldTheory.BV.Convenient.Limit
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets

/-!
# The convenient space of observables

The observables of one degree on an open `U`, with their values on sections, form a convenient
vector space, on which the Chevalley–Eilenberg differential and the extension to a larger open are
bounded.  So is the action of any insertions with support at a point.

## Main results

* `BVTheory.isConvenientOn_observableValue`: the convenient vector space.
* `BVTheory.isScalarlyBoundedMap_coderivation`: the action of insertions is bounded.
* `BVTheory.LInfinityTheory.isScalarlyBoundedMap_ceDifferential`: the differential is bounded.
* `BVTheory.isScalarlyBoundedMap_id`: extension is bounded.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {U : Set M} {d : ℤ} {B : Set (Jet E)}

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The extension of observables to a larger set is bounded. -/
theorem isScalarlyBoundedMap_id {V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    IsScalarlyBoundedMap (observableValue U) (observableValue V)
      {O : Jet E | IsClassicalObservable U d O} id := fun B hBS hB a => by
  obtain ⟨c, hc⟩ := hB ⟨a.degree, a.kernel, a.contMDiffOn.mono (pi_mono fun _ _ => hUV)⟩
  refine ⟨c, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  exact (observableValue_restrict hU hV hUV (hBS hO) a).symm ▸ hc O hO

/-- Coefficients with support in the power of a compact `C` are coefficients on `C`. -/
theorem IsClassicalObservable.coeff_of_subset {O : Jet E} (hO : IsClassicalObservable U d O)
    {C : Set M} (hC : IsCompact C) {k : ℕ} (hs : distSupport (O k) ⊆ univ.pi fun _ => C) :
    O k ∈ observableTerms E k C d :=
  ⟨hO.isDistribution k, ⟨C, subset_rfl, hC, hs⟩, hO.isSymmetric k, hO.isOfDegree k⟩

variable [SecondCountableTopology M]

/-- A bounded set of observables agrees, up to each polynomial degree, with observables supported
in one compact subset of `U`. -/
theorem exists_truncation (hU : IsOpen U) (hB : ∀ O ∈ B, IsClassicalObservable U d O)
    (hbd : IsScalarlyBounded (observableValue U) B) (N : ℕ) :
    ∃ C ⊆ U, IsCompact C ∧ ∀ O ∈ B, ∃ O' : Jet E,
      (∀ j ≤ N, O' j = O j) ∧ IsClassicalObservable C d O' := by
  choose C hCU hC hsupp using exists_common_support hU hB hbd
  have hD : IsCompact (⋃ j ∈ Finset.range (N + 1), C j) :=
    Finset.isCompact_biUnion _ fun j _ => hC j
  refine ⟨_, iUnion₂_subset fun j _ => hCU j, hD, fun O hO =>
    ⟨fun j => if j ≤ N then O j else 0, fun j hj => if_pos hj,
      isClassicalObservable_of_coeff fun j => ?_⟩⟩
  by_cases hj : j ≤ N
  · rw [if_pos hj]
    exact (hB O hO).coeff_of_subset hD ((hsupp j O hO).trans (pi_mono fun _ _ =>
      subset_biUnion_of_mem (u := C) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
  · rw [if_neg hj]
    exact zero_mem _

/-- **The observables of one degree on an open set form a convenient vector space.** -/
theorem isConvenientOn_observableValue (hU : IsOpen U) (d : ℤ) :
    IsConvenientOn (observableValue (E := E) U) {O | IsClassicalObservable U d O} := by
  have hadd : ∀ {O O' : Jet E}, IsClassicalObservable U d O → IsClassicalObservable U d O' →
      IsClassicalObservable U d (O + O') := fun hO hO' =>
    isClassicalObservable_of_coeff fun k => add_mem (hO.coeff k) (hO'.coeff k)
  have hsmul : ∀ (c : ℝ) {O : Jet E}, IsClassicalObservable U d O →
      IsClassicalObservable U d (c • O) := fun c O hO =>
    isClassicalObservable_of_coeff fun k => (observableTerms E k U d).smul_mem c (hO.coeff k)
  refine ⟨isClassicalObservable_of_coeff fun k => zero_mem _, fun _ hO _ hO' => hadd hO hO',
    fun c _ hO => hsmul c hO, fun a _ hO _ hO' => observableValue_add hU a hO hO',
    fun a c _ hO => observableValue_smul hU a c hO,
    fun _ hO h => IsClassicalObservable.eq_zero_of_observableValue hU hO h, ?_⟩
  intro x t B hx hBS hbd ht hdiff
  -- the values of the sequence are Cauchy
  have hcau : ∀ a : SectionOver E U, ∃ l,
      Tendsto (fun j => observableValue U a (x j)) atTop (𝓝 l) := fun a => by
    obtain ⟨c, hc⟩ := hbd a
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε / (|c| + 1)) (by positivity)
    refine ⟨max N.1 N.2, fun i hi j hj => ?_⟩
    have h1 := hN (i, j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩
    rw [Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at h1
    obtain ⟨b, hb, he⟩ := hdiff i j
    rw [Real.dist_eq, eq_add_of_sub_eq he,
      observableValue_add hU a (hsmul _ (hBS hb)) (hx j), add_sub_cancel_right,
      observableValue_smul hU a _ (hBS hb), abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hc b hb).trans
      ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _)) h1
  -- one compact support in each degree, and the limit there
  choose C hCU hC hsupp using exists_common_support hU (fun O hO => hBS hO) hbd
  choose C₀ hC₀U hC₀ hsupp₀ using (hx 0).hasCompactSupportIn
  have hmem : ∀ k j, x j k ∈ observableTerms E k (C k ∪ C₀ k) d := fun k j => by
    obtain ⟨b, hb, he⟩ := hdiff j 0
    rw [eq_add_of_sub_eq he]
    exact add_mem ((observableTerms E k _ d).smul_mem _ ((hBS hb).coeff_of_subset
        ((hC k).union (hC₀ k)) ((hsupp k b hb).trans (pi_mono fun _ _ => subset_union_left))))
      ((hx 0).coeff_of_subset ((hC k).union (hC₀ k))
        ((hsupp₀ k).trans (pi_mono fun _ _ => subset_union_right)))
  have hex : ∀ k, ∃ F : Functional E k, IsDistribution F ∧
      distSupport F ⊆ univ.pi (fun _ => C k ∪ C₀ k) ∧
      ∀ s, IsSmoothKernel s → Tendsto (fun j => x j k s) atTop (𝓝 (F s)) := fun k =>
    exists_isDistribution_of_tendsto (fun j => (hmem k j).1)
      (isCompact_univ_pi fun _ => (hC k).union (hC₀ k))
      (fun j => (hmem k j).2.1.distSupport_subset) fun s hs => by
        obtain ⟨l, hl⟩ := hcau ⟨k, s, hs.contMDiffOn⟩
        exact ⟨l, hl.congr fun j => observableValue_smooth hU (hx j) hs⟩
  choose F hF hFs hFlim using hex
  refine ⟨F, ⟨hF, fun k π s hs => ?_, fun k s hs h0 => ?_, fun k => ⟨_,
    union_subset (hCU k) (hC₀U k), (hC k).union (hC₀ k), hFs k⟩⟩, fun a => ?_⟩
  · exact tendsto_nhds_unique (hFlim k _ (hs.1.reindex π))
      ((hFlim k s hs.1).congr fun j => ((hx j).isSymmetric k π s hs).symm)
  · exact tendsto_nhds_unique (hFlim k s hs.1)
      (tendsto_const_nhds.congr fun j => ((hx j).isOfDegree k s hs h0).symm)
  · obtain ⟨s, hs, hrep⟩ := exists_representative hU a
      (isCompact_univ_pi fun _ => (hC a.degree).union (hC₀ a.degree))
      (pi_mono fun _ _ => union_subset (hCU a.degree) (hC₀U a.degree))
    rw [hrep F (hF _) (hFs _)]
    exact (hFlim _ s hs).congr fun j =>
      (hrep (x j) ((hx j).isDistribution _) (hmem _ j).2.1.distSupport_subset).symm

/-- **The action of insertions is bounded**, when their values at a point have support in that
point. -/
theorem isScalarlyBoundedMap_coderivation (hU : IsOpen U) {e : ℤ} {P : (k : ℕ) → MultiOp E k}
    (hP : ∀ k, IsInsertion e (P k)) (hPU : ∀ (V : Set M) (k : ℕ), ∃ C ⊆ V, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (P k) z c) ⊆ univ.pi fun _ => insert z C) :
    IsScalarlyBoundedMap (observableValue U) (observableValue U)
      {O : Jet E | IsClassicalObservable U d O} (coderivation e P) := by
  intro B hBS hbd a
  obtain ⟨C, hCU, hC, htr⟩ := exists_truncation hU (fun O hO => hBS hO) hbd (a.degree + 1)
  obtain ⟨w, hw, hrep⟩ := exists_representative hU a (K := univ.pi fun _ => C)
    (isCompact_univ_pi fun _ => hC) (pi_mono fun _ _ => hCU)
  choose c hc using fun (p : Finset.antidiagonal a.degree)
      (π : Equiv.Perm (Fin (p.1.1 + p.1.2))) =>
    exists_bound_of_isScalarlyBounded hU (fun O hO => hBS hO) hbd
      ((hP p.1.1).isSmoothKernel_applyFirst (((hw.degreeTwist e).castKernel
        (Finset.mem_antidiagonal.mp p.2).symm).reindex π))
  refine ⟨∑ p, ∑ π ∈ shuffles p.1.1 p.1.2, c p π, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  obtain ⟨O', hO', hobs⟩ := htr O hO
  have he : coderivation e P O a.degree = coderivation e P O' a.degree :=
    coderivation_congr P fun j hj => (hO' j hj).symm
  have hmem := coderivation_mem hP (hPU C) hobs
  rw [hrep _ (he ▸ hmem.isDistribution _)
    (he ▸ (hmem.hasCompactSupportIn _).distSupport_subset), coderivation_apply P O hw]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => hc p π O hO))

/-- **The Chevalley–Eilenberg differential is bounded.** -/
theorem LInfinityTheory.isScalarlyBoundedMap_ceDifferential [MeasurableSpace M]
    (T : LInfinityTheory n M) (hU : IsOpen U) :
    IsScalarlyBoundedMap (observableValue U) (observableValue U)
      {O : Jet T.bundle | IsClassicalObservable U d O} T.ceDifferential := by
  rw [funext T.ceDifferential_eq_coderivation]
  exact isScalarlyBoundedMap_coderivation hU T.isInsertion_bracket
    fun _ => T.exists_compact_bracket

end BVTheory
