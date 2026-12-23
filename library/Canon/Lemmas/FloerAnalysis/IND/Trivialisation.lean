/-
Nonvanishing cocycles on star-shaped sets and their trivialisations.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.PartitionOfUnity

/-!
# Trivialising a cocycle

Local functions `f i` on an open cover `U i` of a set `K`, with `f j = g i j * f i` on the
overlaps for non-vanishing continuous transition functions `g i j`, are the local forms of a
section of a line bundle on `K`.  When `K` is compact and star-shaped about the origin the bundle
is trivial: the local functions are non-vanishing multiples of one continuous function.  The
trivialisation is carried from the origin along the rays in finitely many short steps, each an
average of the transition functions with the weights of a partition of unity.

## Main results

* `FloerAnalysis.Index.IsCocycle.exists_trivialisation`: a cocycle on a compact star-shaped set
  is a coboundary.
-/

noncomputable section

namespace FloerAnalysis

namespace Index

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
  {K : Set E} {U : ι → Set E} {g : ι → ι → E → ℂ}

/-- The functions `g i j` are a continuous non-vanishing cocycle on the cover of `K` by the sets
`U i`, relatively open in `K`: the transition from the index `i` to the index `j`. -/
structure IsCocycle (K : Set E) (U : ι → Set E) (g : ι → ι → E → ℂ) : Prop where
  /-- The sets are relatively open. -/
  mem_nhdsWithin : ∀ i, ∀ a ∈ K, a ∈ U i → U i ∈ 𝓝[K] a
  /-- The sets cover `K`. -/
  exists_mem : ∀ a ∈ K, ∃ i, a ∈ U i
  /-- The transition functions are continuous on the overlaps. -/
  continuousWithinAt : ∀ i j, ∀ a ∈ K, a ∈ U i → a ∈ U j → ContinuousWithinAt (g i j) K a
  /-- The transition functions do not vanish on the overlaps. -/
  ne_zero : ∀ i j, ∀ a ∈ K, a ∈ U i → a ∈ U j → g i j a ≠ 0
  /-- The transitions compose. -/
  mul_eq : ∀ i j k, ∀ a ∈ K, a ∈ U i → a ∈ U j → a ∈ U k → g j k a * g i j a = g i k a

namespace IsCocycle

omit [NormedSpace ℝ E] in
/-- The transition from an index to itself is one. -/
theorem self_eq_one (hg : IsCocycle K U g) {i : ι} {a : E} (ha : a ∈ K) (hi : a ∈ U i) :
    g i i a = 1 :=
  mul_eq_left₀ (hg.ne_zero i i a ha hi hi) |>.1 (hg.mul_eq i i i a ha hi hi hi)

/-- On a compact star-shaped set a continuous non-vanishing cocycle is a coboundary: there are
continuous non-vanishing functions `s i` with `s i = s j * g i j` on the overlaps. -/
theorem exists_trivialisation (hg : IsCocycle K U g) (hK : IsCompact K)
    (hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K) :
    ∃ s : ι → E → ℂ, (∀ i, ∀ a ∈ K, a ∈ U i → ContinuousWithinAt (s i) K a ∧ s i a ≠ 0) ∧
      ∀ i j, ∀ a ∈ K, a ∈ U i → a ∈ U j → s i a = s j a * g i j a := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | ⟨a₀, ha₀⟩
  · subst hKe
    exact ⟨fun _ _ => 1, fun i a ha => ha.elim, fun i j a ha => ha.elim⟩
  have : Nonempty ι := ⟨(hg.exists_mem a₀ ha₀).choose⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- finitely many of the sets, with weights
  have hopen : ∀ i, IsOpen ((Subtype.val : K → E) ⁻¹' U i) := fun i => by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    exact mem_nhds_subtype_iff_nhdsWithin.2 (mem_of_superset (inter_mem
      (hg.mem_nhdsWithin i a a.2 ha) self_mem_nhdsWithin) fun b hb => ⟨⟨b, hb.2⟩, hb.1, rfl⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    fun a _ => mem_iUnion.2 (hg.exists_mem a.1 a.2)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := K) isClosed_univ
    (fun i : ↥t => (Subtype.val : K → E) ⁻¹' U i) (fun i => hopen _) fun a ha => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht ha)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  set χ : ↥t → E → ℂ := fun i a => if h : a ∈ K then (ρ i ⟨a, h⟩ : ℂ) else 0 with hχ
  have hχc : ∀ i, ContinuousOn (χ i) K := fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict (χ i) = fun a => (ρ i a : ℂ) := funext fun a => by
      simp only [Set.domRestrict_apply, hχ, dif_pos a.2]
    rw [this]
    exact Complex.continuous_ofReal.comp (ρ i).continuous
  have hsum : ∀ a ∈ K, ∑ i, χ i a = 1 := fun a ha => by
    have := ρ.sum_eq_one (x := ⟨a, ha⟩) (mem_univ _)
    rw [finsum_eq_sum_of_fintype] at this
    simp only [hχ, dif_pos ha]
    rw [← Complex.ofReal_sum, this, Complex.ofReal_one]
  -- where a weight may be non-zero its set is a neighbourhood
  have hsupp : ∀ i : ↥t, ∀ a ∈ K, a ∉ U i → ∀ᶠ b in 𝓝[K] a, χ i b = 0 := by
    intro i a ha h
    have h1 : (⟨a, ha⟩ : K) ∉ tsupport (ρ i) := fun h2 => h (hρ i h2)
    have h2 : ∀ᶠ b : K in 𝓝 ⟨a, ha⟩, ρ i b = 0 := notMem_tsupport_iff_eventuallyEq.1 h1
    rw [nhdsWithin_eq_map_subtype_coe ha, eventually_map]
    filter_upwards [h2] with b hb
    simp only [hχ, dif_pos b.2, hb, Complex.ofReal_zero]
  -- one index at each point
  choose! i₀ hi₀ using hg.exists_mem
  set step : E × E → ℂ := fun p =>
    ∑ l : ↥t, χ l p.2 * (g l (i₀ p.1) p.1 * g (i₀ p.2) l p.2) with hstep
  have hdiag : ∀ a ∈ K, ∀ᶠ p in 𝓝[K ×ˢ K] (a, a),
      (∀ l : ↥t, a ∉ U l → ∀ᶠ b in 𝓝[K] p.2, χ l b = 0) ∧
      (∀ l : ↥t, a ∈ U l → p.1 ∈ U l ∧ p.2 ∈ U l) ∧ step p ≠ 0 := by
    intro a ha
    have hia := hi₀ a ha
    have hfst : Tendsto (Prod.fst : E × E → E) (𝓝[K ×ˢ K] (a, a)) (𝓝[K] a) :=
      tendsto_fst.mono_left (le_of_eq (nhdsWithin_prod_eq a a K K))
    have hsnd : Tendsto (Prod.snd : E × E → E) (𝓝[K ×ˢ K] (a, a)) (𝓝[K] a) :=
      tendsto_snd.mono_left (le_of_eq (nhdsWithin_prod_eq a a K K))
    have h0 : ∀ᶠ p in 𝓝[K ×ˢ K] (a, a), ∀ l : ↥t, a ∉ U l →
        ∀ᶠ b in 𝓝[K] p.2, χ l b = 0 :=
      eventually_all.2 fun l => eventually_imp_distrib_left.2 fun h =>
        hsnd.eventually (eventually_eventually_nhdsWithin.2 (hsupp l a ha h))
    have h1 : ∀ᶠ p in 𝓝[K ×ˢ K] (a, a), ∀ l : ↥t, a ∈ U l → p.1 ∈ U l ∧ p.2 ∈ U l :=
      eventually_all.2 fun l => eventually_imp_distrib_left.2 fun h =>
        (hfst.eventually (hg.mem_nhdsWithin _ a ha h)).and
          (hsnd.eventually (hg.mem_nhdsWithin _ a ha h))
    have hbase : ∀ᶠ p in 𝓝[K ×ˢ K] (a, a), p.1 ∈ U (i₀ a) ∧ p.2 ∈ U (i₀ a) :=
      (hfst.eventually (hg.mem_nhdsWithin _ a ha hia)).and
        (hsnd.eventually (hg.mem_nhdsWithin _ a ha hia))
    -- the step read in the index at `a`
    set R : E × E → ℂ := fun p => ∑ l : ↥t,
      if a ∈ U l then χ l p.2 * (g l (i₀ a) p.1 * g (i₀ a) l p.2) else 0 with hR
    have hRa : R (a, a) = 1 := by
      refine (Finset.sum_congr rfl fun l _ => ?_).trans (hsum a ha)
      split_ifs with h
      · rw [hg.mul_eq _ _ _ a ha hia h hia, hg.self_eq_one ha hia, mul_one]
      · exact ((hsupp l a ha h).self_of_nhdsWithin ha).symm
    have hRc : ContinuousWithinAt R (K ×ˢ K) (a, a) := by
      refine tendsto_finsetSum _ fun l _ => ?_
      split_ifs with h
      · exact (Tendsto.comp (hχc l a ha) hsnd).mul
          ((Tendsto.comp (hg.continuousWithinAt _ _ a ha h hia) hfst).mul
            (Tendsto.comp (hg.continuousWithinAt _ _ a ha hia h) hsnd))
      · exact tendsto_const_nhds
    filter_upwards [h0, h1, hbase, hRc.eventually_ne (by rw [hRa]; exact one_ne_zero),
      eventually_mem_nhdsWithin] with p hp0 hp1 hpa hpR hpK
    refine ⟨hp0, hp1, fun hzero => hpR ?_⟩
    have hA := hi₀ p.1 hpK.1
    have hB := hi₀ p.2 hpK.2
    have : R p = g (i₀ p.1) (i₀ a) p.1 * g (i₀ a) (i₀ p.2) p.2 * step p := by
      simp only [hR, hstep, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h
      · rw [← hg.mul_eq l (i₀ p.1) (i₀ a) p.1 hpK.1 (hp1 l h).1 hA hpa.1,
          ← hg.mul_eq (i₀ a) (i₀ p.2) l p.2 hpK.2 hpa.2 hB (hp1 l h).2]
        ring
      · rw [(hp0 l h).self_of_nhdsWithin hpK.2]
        ring
    rw [this, hzero, mul_zero]
  -- a uniform number of steps
  choose! ε hε hεgood using fun a (ha : a ∈ K) => Metric.mem_nhdsWithin_iff.1 (hdiag a ha)
  obtain ⟨δ, hδ, hδball⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun a : K => ball (a : E) (ε a)) (fun a => isOpen_ball)
    fun a ha => mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball_self (hε a ha)⟩
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (le_max_right M 0) hδ.le) hN
  set P : ℕ → E → E := fun m z => ((m : ℝ) / N) • z with hP
  have hPK : ∀ m, m ≤ N → MapsTo (P m) K K := fun m hm z hz =>
    hray z hz _ ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hm)⟩
  have hPN : ∀ z, P N z = z := fun z => by simp [hP, div_self hN0.ne']
  have hPc : ∀ m, Continuous (P m) := fun m => by fun_prop
  have hpair : ∀ z ∈ K, ∀ m, m + 1 ≤ N → ∃ a ∈ K,
      (∀ l : ↥t, a ∉ U l → ∀ᶠ b in 𝓝[K] P (m + 1) z, χ l b = 0) ∧
      (∀ l : ↥t, a ∈ U l → P m z ∈ U l ∧ P (m + 1) z ∈ U l) ∧
      step (P m z, P (m + 1) z) ≠ 0 := by
    intro z hz m hm
    obtain ⟨a, ha⟩ := hδball _ (hPK m (Nat.le_of_succ_le hm) hz)
    suffices h : (P m z, P (m + 1) z) ∈ ball ((a : E), (a : E)) (ε a) from
      ⟨a, a.2, (hεgood a a.2 ⟨h, hPK m (Nat.le_of_succ_le hm) hz, hPK _ hm hz⟩ :)⟩
    rw [← ball_prod_same]
    refine ⟨ha (mem_ball_self hδ), ha ?_⟩
    rw [mem_ball, dist_eq_norm, hP, ← sub_smul, norm_smul, Real.norm_eq_abs, Nat.cast_add,
      Nat.cast_one, show ((m : ℝ) + 1) / N - (m : ℝ) / N = 1 / N by ring,
      abs_of_pos (by positivity), one_div_mul_eq_div, div_lt_iff₀ hN0]
    calc ‖z‖ ≤ max M 0 := (hM z hz).trans (le_max_left _ _)
      _ < δ * N := by rw [div_lt_iff₀ hδ] at hN; linarith
  -- the products of the steps along the rays
  set T : ℕ → E → ℂ := fun m z => ∏ l ∈ Finset.range m, step (P l z, P (l + 1) z) with hT
  have key : ∀ m, m ≤ N → ∀ z ∈ K, T m z ≠ 0 ∧ ∀ i, P m z ∈ U i →
      ContinuousWithinAt (fun b => T m b * g i (i₀ (P m b)) (P m b)) K z := by
    intro m
    induction m with
    | zero =>
      intro _ z hz
      refine ⟨by simp [hT], fun i _ => ?_⟩
      simp only [hT, Finset.range_zero, Finset.prod_empty, hP, Nat.cast_zero, zero_div, zero_smul]
      exact continuousWithinAt_const
    | succ m ih =>
      intro hm z hz
      obtain ⟨ihd, ihc⟩ := ih (Nat.le_of_succ_le hm) z hz
      obtain ⟨a, ha, hp0, hp1, hne⟩ := hpair z hz m hm
      refine ⟨?_, fun i hi => ?_⟩
      · simp only [hT, Finset.prod_range_succ]
        exact mul_ne_zero ihd hne
      have hA : Tendsto (P m) (𝓝[K] z) (𝓝[K] P m z) :=
        (hPc m).continuousWithinAt.tendsto_nhdsWithin (hPK m (Nat.le_of_succ_le hm))
      have hB : Tendsto (P (m + 1)) (𝓝[K] z) (𝓝[K] P (m + 1) z) :=
        (hPc _).continuousWithinAt.tendsto_nhdsWithin (hPK _ hm)
      set G : ↥t → E → ℂ := fun l b => if a ∈ U l then
        χ l (P (m + 1) b) *
          (T m b * g l (i₀ (P m b)) (P m b) * g i l (P (m + 1) b)) else 0 with hG
      have hGc : ContinuousWithinAt (fun b => ∑ l, G l b) K z := by
        refine tendsto_finsetSum _ fun l _ => ?_
        simp only [hG]
        split_ifs with h
        · exact (Tendsto.comp (hχc l _ (hPK _ hm hz)) hB).mul ((ihc l (hp1 l h).1).mul
            (Tendsto.comp (hg.continuousWithinAt _ _ _ (hPK _ hm hz) hi (hp1 l h).2) hB))
        · exact tendsto_const_nhds
      have hgood : ∀ᶠ b in 𝓝[K] z, ∀ l : ↥t,
          (a ∈ U l → P m b ∈ U l ∧ P (m + 1) b ∈ U l) ∧
          (a ∉ U l → χ l (P (m + 1) b) = 0) := by
        refine eventually_all.2 fun l => ?_
        by_cases h : a ∈ U l
        · filter_upwards [hA.eventually
            (hg.mem_nhdsWithin _ _ (hPK m (Nat.le_of_succ_le hm) hz) (hp1 l h).1),
            hB.eventually (hg.mem_nhdsWithin _ _ (hPK _ hm hz) (hp1 l h).2)] with b h1 h2
          exact ⟨fun _ => ⟨h1, h2⟩, fun h' => absurd h h'⟩
        · filter_upwards [hB.eventually (hp0 l h)] with b hb
          exact ⟨fun h' => absurd h' h, fun _ => hb⟩
      have heq : ∀ᶠ b in 𝓝[K] z,
          T (m + 1) b * g i (i₀ (P (m + 1) b)) (P (m + 1) b) = ∑ l, G l b := by
        filter_upwards [hgood, eventually_mem_nhdsWithin,
          hB.eventually (hg.mem_nhdsWithin _ _ (hPK _ hm hz) hi)] with b hb hbK hbi
        have hbB := hPK _ hm hbK
        simp only [hT, Finset.prod_range_succ, hstep, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [hG]
        split_ifs with h
        · rw [← hg.mul_eq i (i₀ (P (m + 1) b)) l _ hbB hbi (hi₀ _ hbB) ((hb l).1 h).2]
          ring
        · rw [(hb l).2 h]
          ring
      exact hGc.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hz)
  refine ⟨fun i z => T N z * g i (i₀ z) z, fun i a ha hai => ⟨?_, ?_⟩, fun i j a ha hi hj => ?_⟩
  · have h := (key N le_rfl a ha).2 i (by rwa [hPN])
    simpa only [hPN] using h
  · exact mul_ne_zero (key N le_rfl a ha).1 (hg.ne_zero _ _ a ha hai (hi₀ a ha))
  · rw [mul_assoc, hg.mul_eq i j (i₀ a) a ha hi hj (hi₀ a ha)]

end IsCocycle

end Index

end FloerAnalysis
