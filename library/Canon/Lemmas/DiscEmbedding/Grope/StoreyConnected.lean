/-
Storeys are locally path connected.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction

/-!
# Storeys are locally path connected

A storey is a finite union of compact sets, each a continuous image of a disc, a disc with holes,
a cylinder or a square with a hole, so it is locally path connected. Hence every path in a thin
neighbourhood of it deforms into it, and its loops speak for those of the neighbourhood.

## Main results

* `DiscEmbedding.IsStorey.locallyPathConnected`: storeys are locally path connected.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- The image of a compact locally path connected set is locally path connected. -/
theorem locallyPathConnected_image {K : Set X} (hK : IsCompact K)
    (hl : LocallyPathConnectedSpace ↥K) {f : X → Y} (hf : ContinuousOn f K) :
    LocallyPathConnectedSpace ↥(f '' K) := by
  have := isCompact_iff_compactSpace.1 hK
  exact (Topology.IsQuotientMap.of_surjective_continuous (surjective_mapsTo_image_restrict f K)
    (hf.mapsToRestrict (mapsTo_image f K))).locallyPathConnectedSpace

/-- The union of two compact locally path connected sets is locally path connected. -/
theorem locallyPathConnected_union {A B : Set Y} (hA : IsCompact A)
    (hlA : LocallyPathConnectedSpace ↥A) (hB : IsCompact B) (hlB : LocallyPathConnectedSpace ↥B) :
    LocallyPathConnectedSpace ↥(A ∪ B) := by
  have := isCompact_iff_compactSpace.1 hB
  have h := locallyPathConnected_union_range hA hlA
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y))
  rwa [ContinuousMap.coe_mk, Subtype.range_coe] at h

/-- So is a union of finitely many. -/
theorem locallyPathConnected_biUnion {ι : Type*} (s : Finset ι) {K : ι → Set Y}
    (hK : ∀ i ∈ s, IsCompact (K i)) (hl : ∀ i ∈ s, LocallyPathConnectedSpace ↥(K i)) :
    LocallyPathConnectedSpace ↥(⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine locallyPathConnectedSpace_iff_isOpen_pathComponentIn.2 fun y => ?_
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 y.2
    exact absurd hi (Finset.notMem_empty i)
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact locallyPathConnected_union (hK i (by simp)) (hl i (by simp))
      (s.isCompact_biUnion fun j hj => hK j (by simp [hj]))
      (ih (fun j hj => hK j (by simp [hj])) fun j hj => hl j (by simp [hj]))

end General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)}

/-- A tube is locally path connected. -/
theorem locallyPathConnected_tube (h : pq ∈ T.pairs) :
    LocallyPathConnectedSpace ↥(T.tube pq) := by
  obtain ⟨_, _⟩ := cylinder_pathConnected
  let e : Circle × unitInterval → M := fun p =>
    T.toFun pq.1.1 (pq.1.2 + T.tubeRadius • (p.1 : ℂ), ((T.height * p.2 : ℝ) : ℂ))
  have hr := T.tubeRadius_pos.1
  have hh := T.height_pos.1
  have he : T.tube pq = range e := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
      refine ⟨(⟨T.tubeRadius⁻¹ • a, mem_sphere_zero_iff_norm.2 ?_⟩,
        ⟨t / T.height, div_nonneg ht.1 hh.le, (div_le_one hh).2 ht.2⟩), ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 ha,
          inv_mul_cancel₀ hr.ne']
      · have : T.height * (t / T.height) = t := mul_div_cancel₀ _ hh.ne'
        simp only [e, this, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro _ ⟨⟨z, t⟩, rfl⟩
      refine ⟨(T.tubeRadius • (z : ℂ), T.height * t), ⟨?_, ?_, ?_⟩, rfl⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe,
          mul_one]
      · exact mul_nonneg hh.le t.2.1
      · exact mul_le_of_le_one_right hh.le t.2.2
  have hec : Continuous e := (T.continuousOn_toFun _).comp_continuous (by fun_prop) fun p => by
    refine T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h ?_)
      (T.norm_ofReal_lt_radius ⟨mul_nonneg hh.le p.2.2.1, mul_le_of_le_one_right hh.le p.2.2.2⟩)
    rw [norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
    exact T.tubeRadius_lt_radius
  rw [he, ← image_univ]
  exact locallyPathConnected_image isCompact_univ
    (Homeomorph.Set.univ _).symm.isQuotientMap.locallyPathConnectedSpace hec.continuousOn

/-- A punctured torus is locally path connected. -/
theorem locallyPathConnected_punctured (h : pq ∈ T.pairs) :
    LocallyPathConnectedSpace ↥(T.punctured pq) := by
  set r := T.tubeRadius
  have hr : 0 < r := T.tubeRadius_pos.1
  have hr4 : r ≤ 1 / 4 := T.tubeRadius_pos.2.2.le
  -- the square less the open hole is a retract of the plane less a point
  set K : Set ℂ := {z | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2 ∧ r ≤ ‖z‖}
  let clamp : ℝ → ℝ := fun a => max (-(1 / 2)) (min (1 / 2) a)
  let push : ℂ → ℂ := fun x => (max 1 (r / ‖x‖) : ℝ) • x
  let p : ↥({0}ᶜ : Set ℂ) → ↥K := fun x => ⟨⟨clamp (push x).re, clamp (push x).im⟩, by
    have hx : 0 < ‖(x : ℂ)‖ := norm_pos_iff.2 x.2
    have hb : r ≤ ‖push x‖ := by
      simp only [push, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
      exact ((div_le_iff₀ hx).1 (le_max_right 1 _))
    have hc : ∀ a, |clamp a| ≤ 1 / 2 := fun a => abs_le.2
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    refine ⟨hc _, hc _, ?_⟩
    have hid : ∀ a : ℝ, |a| ≤ 1 / 2 → clamp a = a := fun a ha => by
      obtain ⟨h1, h2⟩ := abs_le.1 ha
      simp only [clamp]
      rw [min_eq_right h2, max_eq_right h1]
    have hbig : ∀ a : ℝ, 1 / 2 < |a| → |clamp a| = 1 / 2 := fun a ha => by
      rcases lt_abs.1 ha with h' | h'
      · simp only [clamp]
        rw [min_eq_left h'.le, max_eq_right (by linarith), abs_of_pos (by norm_num)]
      · simp only [clamp]
        rw [min_eq_right (show a ≤ 1 / 2 by linarith),
          max_eq_left (show a ≤ -(1 / 2) by linarith), abs_neg, abs_of_pos (by norm_num)]
    rcases le_or_gt |(push x).re| (1 / 2) with h1 | h1
    · rcases le_or_gt |(push x).im| (1 / 2) with h2 | h2
      · rw [hid _ h1, hid _ h2, Complex.eta]
        exact hb
      · exact le_trans (by linarith [hbig _ h2]) (Complex.abs_im_le_norm _)
    · exact le_trans (by linarith [hbig _ h1]) (Complex.abs_re_le_norm _)⟩
  have hKl : LocallyPathConnectedSpace ↥K := by
    have := (isOpen_compl_singleton (x := (0 : ℂ))).locallyPathConnectedSpace
    have hp : Continuous p := by
      refine Continuous.subtype_mk ?_ _
      have hpush : Continuous fun x : ↥({0}ᶜ : Set ℂ) => push x :=
        (continuous_const.max (continuous_const.div (continuous_norm.comp continuous_subtype_val)
          fun x => norm_ne_zero_iff.2 x.2)).smul continuous_subtype_val
      exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const.max (continuous_const.min (Complex.continuous_re.comp hpush))).prodMk
          (continuous_const.max (continuous_const.min (Complex.continuous_im.comp hpush))))
    have hmem : ∀ z : ↥K, (z : ℂ) ∈ ({0}ᶜ : Set ℂ) := fun z hz => by
      have := z.2.2.2
      rw [show (z : ℂ) = 0 from hz, norm_zero] at this
      linarith
    refine (Topology.IsQuotientMap.of_inverse (f := fun z : ↥K => (⟨z, hmem z⟩ : ↥({0}ᶜ : Set ℂ)))
      (continuous_subtype_val.subtype_mk _) hp fun z => Subtype.ext ?_).locallyPathConnectedSpace
    have hz := norm_pos_iff.2 (hmem z)
    obtain ⟨h1, h2⟩ := abs_le.1 z.2.1
    obtain ⟨h3, h4⟩ := abs_le.1 z.2.2.1
    have : push z = z := by simp [push, max_eq_left ((div_le_one hz).2 z.2.2.2)]
    simp only [p, this, clamp, min_eq_right h2, max_eq_right h1, min_eq_right h4, max_eq_right h3,
      Complex.eta]
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz => ?_
    · simp only [K, ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le continuous_const (by fun_prop)))
    · rw [mem_closedBall_zero_iff]
      linarith [Complex.norm_le_abs_re_add_abs_im z, hz.1, hz.2.1]
  have he : T.punctured pq = (fun z => T.torus pq (z, 0)) '' K := by
    refine Subset.antisymm ?_ (image_mono fun z hz l hl => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      set l : ℂ := (⌊z.re + 1 / 2⌋ : ℂ) + (⌊z.im + 1 / 2⌋ : ℂ) * Complex.I
      have hl : l ∈ gaussLattice := mem_gaussLattice.2
        ⟨⟨⌊z.re + 1 / 2⌋, by simp [l]⟩, ⌊z.im + 1 / 2⌋, by simp [l]⟩
      have hfl : ∀ a : ℝ, |a - ⌊a + 1 / 2⌋| ≤ 1 / 2 := fun a => abs_le.2
        ⟨by linarith [Int.floor_le (a + 1 / 2)], by linarith [Int.lt_floor_add_one (a + 1 / 2)]⟩
      refine ⟨z - l, ⟨by simpa [l] using hfl z.re, by simpa [l] using hfl z.im, hz l hl⟩, ?_⟩
      have := (T.isTube_torus pq h).apply_add hl (z - l) 0
      rw [sub_add_cancel] at this
      exact this.symm
    · obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
      by_cases h0 : m = 0 ∧ n = 0
      · have : l = 0 := Complex.ext (by simp [hm, h0.1]) (by simp [hn, h0.2])
        simpa [this] using hz.2.2
      · have key : ∀ (a : ℝ) (j : ℤ), j ≠ 0 → |a| ≤ 1 / 2 → 1 / 2 ≤ |a - j| := fun a j hj ha => by
          have : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
          linarith [abs_sub_abs_le_abs_sub (j : ℝ) a, abs_sub_comm (j : ℝ) a]
        rcases not_and_or.1 h0 with h0 | h0
        · have := key z.re m h0 hz.1
          rw [show z.re - m = (z - l).re by simp [hm]] at this
          linarith [Complex.abs_re_le_norm (z - l)]
        · have := key z.im n h0 hz.2.1
          rw [show z.im - n = (z - l).im by simp [hn]] at this
          linarith [Complex.abs_im_le_norm (z - l)]
  rw [he]
  exact locallyPathConnected_image hKc hKl
    ((T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop)).continuousOn

/-- A stage is locally path connected. -/
theorem locallyPathConnected_stage (i : ι) : LocallyPathConnectedSpace ↥(T.stage i) := by
  classical
  have heq : T.stage i = (fun x => T.toFun i (x, 0)) '' T.kept i ∪
      ⋃ pq ∈ T.pairs.filter fun pq => pq.1.1 = i, T.tube pq ∪ T.punctured pq := by
    simp only [stage, Finset.mem_filter, iUnion_and]
  have hkc : ContinuousOn (fun x => T.toFun i (x, 0)) (T.kept i) :=
    (T.continuousOn_toFun i).comp (by fun_prop) fun x hx =>
      T.mk_mem_domain (T.kept_subset_closedBall i hx) (by simpa using T.radius_pos)
  have hp : ∀ pq ∈ T.pairs.filter fun pq => pq.1.1 = i, IsCompact (T.tube pq ∪ T.punctured pq) :=
    fun pq hpq => (T.isCompact_tube (Finset.mem_filter.1 hpq).1).union
      (T.isCompact_punctured (Finset.mem_filter.1 hpq).1)
  rw [heq]
  refine locallyPathConnected_union ((T.isCompact_kept i).image_of_continuousOn hkc)
    (locallyPathConnected_image (T.isCompact_kept i) (T.pathConnected_kept i).2 hkc)
    (Finset.isCompact_biUnion _ hp) (locallyPathConnected_biUnion _ hp fun pq hpq => ?_)
  obtain ⟨h, -⟩ := Finset.mem_filter.1 hpq
  exact locallyPathConnected_union (T.isCompact_tube h) (T.locallyPathConnected_tube h)
    (T.isCompact_punctured h) (T.locallyPathConnected_punctured h)

end TubedDiscs

/-- **A storey is locally path connected.** -/
theorem IsStorey.locallyPathConnected {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S) :
    LocallyPathConnectedSpace ↥S := by
  induction h with
  | @caps X κ _ C D hX hC hD =>
    cases nonempty_fintype κ
    have hc : ∀ i, ContinuousOn (fun x : ℂ => D.toFun i (x, 0)) (closedBall 0 1) := fun i =>
      (D.contMDiffOn i).continuousOn.comp (by fun_prop) fun x hx =>
        ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D.radius_pos⟩
    have heq : D.support = ⋃ i ∈ (Finset.univ : Finset κ), D.disc i := by
      simp [PlumbedDiscs.support]
    rw [heq]
    exact locallyPathConnected_biUnion _
      (fun i _ => (isCompact_closedBall 0 1).image_of_continuousOn (hc i))
      fun i _ => locallyPathConnected_image (isCompact_closedBall 0 1)
        (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace (hc i)
  | @stage X κ _ C n A B PA PB T hX hC hoff _ hA hB ihA ihB =>
    cases nonempty_fintype κ
    have hst := locallyPathConnected_biUnion (Finset.univ : Finset κ)
      (fun k _ => T.isCompact_stage k) fun k _ => T.locallyPathConnected_stage k
    rw [show (⋃ k ∈ (Finset.univ : Finset κ), T.stage k) = ⋃ k, T.stage k by simp] at hst
    have hc := isCompact_iUnion fun k => T.isCompact_stage k
    exact locallyPathConnected_union (hc.union hA.isCompact)
      (locallyPathConnected_union hc hst hA.isCompact ihA) hB.isCompact ihB

end DiscEmbedding
