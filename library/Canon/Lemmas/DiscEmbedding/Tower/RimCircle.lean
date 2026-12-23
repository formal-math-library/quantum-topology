/-
Fibre circles of collared discs which die near the rims off first stages and storeys.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar
import Canon.Lemmas.DiscEmbedding.Grope.Negligible
import Canon.Lemmas.DiscEmbedding.Tower.FirstStageSheets
import Canon.Lemmas.Port.Topology.CircleMapLoop
import Canon.Lemmas.Surface.TypeCircle

/-!
# Null fibre circles near the rims over a covering

Let the interior off the half collars and a closed set `C`, such as first stages, which near the
inner edges of the half collars meets only the cores of the discs, have simply connected preimage in a covering, and let a compact set `W` off the half
collars be negligible there.  A thin fibre circle of each disc just inside its half collar then
has a closed lift, so it dies in a compact set off `C` and `W`; together with the radial segment
out to the half collar this set meets the half collars in circles of one radius.

## Main results

* `DiscEmbedding.IsCollared.eventually_snd_eq_zero_of_mem_stage`: stages near the inner edges.
* `DiscEmbedding.IsCollared.exists_null_rimCircles`: the circles and the compact set.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] {ι : Type*} [Finite ι]
  {f : ι → Plane → M} {F : ι → Plane × Plane → M} {δ : ℝ}
  {E : Type*} [TopologicalSpace E] {p : E → M}

omit [Finite ι] in
/-- Near the inner edge of a half collar only the core of the disc lies in the first stages. -/
theorem IsCollared.eventually_snd_eq_zero_of_mem_stage (h : IsCollared F δ)
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) (P : PairedDiscs (𝓡∂ 4) M ι) {ε : ℝ}
    (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius)
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) (collarUnion F δ))
    (hdisc : ∀ j, P.disc j = (fun x => shrunkDisc (F j) δ (x, 0)) '' closedBall 0 1)
    (i : ι) (s : sphere (0 : Plane) 1) :
    ∀ᶠ q in 𝓝 ((1 - δ / 2) • (s : Plane), (0 : Plane)),
      F i q ∈ ⋃ j, P.stage ε j → q.2 = 0 := by
  have hδ := h.pos
  have hδ1 := h.lt_one
  have hn : ‖(1 - δ / 2) • (s : Plane)‖ = 1 - δ / 2 := by
    rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg (by linarith)]
  have hc : ContinuousAt (F i) ((1 - δ / 2) • (s : Plane), (0 : Plane)) :=
    (hF i).contMDiffOn.continuousOn.continuousAt (prod_mem_nhds (mem_of_superset
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (show ‖(1 - δ / 2) • (s : Plane)‖ < 1 by
        rw [hn]; linarith))) ball_subset_closedBall) univ_mem)
  have hmem : F i ((1 - δ / 2) • (s : Plane), (0 : Plane)) ∈ collarUnion F δ :=
    mem_iUnion.2 ⟨i, mem_image_of_mem _
      ⟨hn.symm.le, hn.trans_le (by linarith), by rw [norm_zero]; linarith⟩⟩
  have htubes : ∀ᶠ q in 𝓝 ((1 - δ / 2) • (s : Plane), (0 : Plane)),
      ∀ k ∈ P.couples, F i q ∉ P.tubeCore ε k :=
    P.couples.eventually_all.2 fun k hk => hc.preimage_mem_nhds
      ((P.isCompact_tubeCore hε hεr hk).isClosed.isOpen_compl.mem_nhds
        (disjoint_right.1 (htube k hk) hmem))
  have h1 : ∀ᶠ q in 𝓝 ((1 - δ / 2) • (s : Plane), (0 : Plane)),
      1 - δ < ‖q.1‖ ∧ ‖q.1‖ < 1 ∧ ‖q.2‖ < δ :=
    (((isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))).mem_nhds
          ⟨by rw [mem_ofPred, hn]; linarith, by rw [mem_ofPred, hn]; linarith,
            by rw [mem_ofPred, norm_zero]; exact hδ⟩)
  filter_upwards [htubes, h1] with q hq ⟨ha, hb, hc'⟩ hm
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  rcases P.mem_stage_iff.1 hj with ⟨x, hx, he⟩ | ⟨k, hk, -, z, hz, he⟩
  · obtain ⟨x', hx', he'⟩ := (hdisc j).subset ⟨x, mem_closedBall_zero_iff.2 hx.1, rfl⟩
    obtain ⟨-, hq'⟩ := h.eq_of_apply_eq i j q ⟨ha.le, hb.le, hc'.le⟩ (shrinkDisc δ x', 0)
      ((norm_shrinkDisc_lt hδ1 x').le.trans (by linarith)) (by rw [norm_zero]; exact hδ.le)
      (he.symm.trans (he'.symm.trans (by simp [shrunkDisc, shrinkMap])))
    rw [hq']
  · exact absurd ⟨z, hz, he⟩ (hq k hk)

omit [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] in
/-- A circle on a plane in a manifold dies off a negligible set in a set with simply connected
preimage in a covering: the lift of the plane closes it. -/
theorem exists_nullhomotopic_circle_plane (hp : IsCoveringMap p) (hsurj : Surjective p)
    {Y W : Set M} (hY : IsSimplyConnected (p ⁻¹' Y)) (hneg : IsNegligible Y W) {g : Plane → M}
    (hg : Continuous g) {ρ : ℝ} (hmem : ∀ z, g (ρ • Surface.circlePlane z) ∈ Y \ W) :
    ∃ γ : C(Circle, ↥(Y \ W)),
      (∀ z, (γ z : M) = g (ρ • Surface.circlePlane z)) ∧ γ.Nullhomotopic := by
  obtain ⟨e₀, he₀⟩ := hsurj (g 0)
  obtain ⟨Φ, hΦ, hΦp, -⟩ := exists_continuousOn_lift_of_isCoveringMap hp isOpen_univ convex_univ
    hg.continuousOn (mem_univ (0 : Plane)) he₀
  have hcp := Surface.continuous_circlePlane
  let l : C(Circle, ↥(p ⁻¹' Y)) := ⟨fun z => ⟨Φ (ρ • Surface.circlePlane z),
      show p _ ∈ Y by rw [hΦp _ (mem_univ _)]; exact (hmem z).1⟩,
    ((continuousOn_univ.1 hΦ).comp (hcp.const_smul ρ)).subtype_mk _⟩
  have := hY.simplyConnectedSpace
  let γ : C(Circle, ↥(Y \ W)) :=
    ⟨fun z => ⟨_, hmem z⟩, (hg.comp (hcp.const_smul ρ)).subtype_mk _⟩
  refine ⟨γ, fun z => rfl, hneg γ ?_⟩
  have := (Port.nullhomotopic_of_simplyConnectedSpace l).comp_right
    ((ContinuousMap.mk p hp.continuous).restrictPreimage Y)
  convert this using 1
  exact ContinuousMap.ext fun z => Subtype.ext (hΦp _ (mem_univ _)).symm

/-- Just inside the half collars the fibre circles of one small radius lie in the interior, off a
compact set off the half collars and off any set meeting the collars only in the discs. -/
theorem IsCollared.exists_rimRadius (h : IsCollared F δ)
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) {C : Set M}
    (hCF : ∀ i (s : sphere (0 : Plane) 1),
      ∀ᶠ q in 𝓝 ((1 - δ / 2) • (s : Plane), (0 : Plane)), F i q ∈ C → q.2 = 0) {W : Set M} (hW : IsCompact W)
    (hWX : Disjoint W (collarUnion F δ)) (s : sphere (0 : Plane) 1) {η : ℝ} (hη : 0 < η) :
    ∃ ρ r₀ : ℝ, 0 < ρ ∧ ρ < η ∧ ρ ≤ δ / 2 ∧ 0 ≤ r₀ ∧ r₀ < 1 - δ / 2 ∧
      (∀ i, ∀ r ∈ Icc r₀ (1 - δ / 2), ∀ v : Plane, ‖v‖ = ρ →
        F i (r • (s : Plane), v) ∈ (𝓡∂ 4).interior M \ (C ∪ W)) ∧
      ∀ i, ∀ r ∈ Ico r₀ (1 - δ / 2), ∀ v : Plane, ‖v‖ = ρ →
        F i (r • (s : Plane), v) ∉ collarUnion F δ := by
  have hδ := h.pos
  have hδ1 := h.lt_one
  have hrs : ∀ {r : ℝ}, 0 ≤ r → ‖r • (s : Plane)‖ = r := fun hr => by
    rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg hr]
  have hint : IsOpen ((𝓡∂ 4).interior M \ W) :=
    ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)).sdiff hW.isClosed
  have hev : ∀ᶠ q : ℝ × Plane in 𝓝 (1 - δ / 2, 0), ∀ i,
      F i (q.1 • (s : Plane), q.2) ∈ (𝓡∂ 4).interior M \ W ∧
        (F i (q.1 • (s : Plane), q.2) ∈ C → q.2 = 0) := by
    refine eventually_all.2 fun i => ?_
    have hn : ‖(1 - δ / 2) • (s : Plane)‖ = 1 - δ / 2 := hrs (by linarith)
    have hq : F i ((1 - δ / 2) • (s : Plane), (0 : Plane)) ∈ (𝓡∂ 4).interior M \ W :=
      ⟨by
        rw [← ModelWithCorners.compl_boundary, mem_compl_iff, (hF i).mem_boundary_iff _
          (mem_closedBall_zero_iff.2 (by rw [hn]; linarith)), mem_sphere_zero_iff_norm, hn]
        linarith,
      fun hm => disjoint_left.1 hWX hm (mem_iUnion.2 ⟨i, mem_image_of_mem _
        ⟨hn.symm.le, hn.trans_le (by linarith), by rw [norm_zero]; linarith⟩⟩)⟩
    have hc : ContinuousAt (fun q : ℝ × Plane => F i (q.1 • (s : Plane), q.2)) (1 - δ / 2, 0) :=
      ((hF i).contMDiffOn.continuousOn.continuousAt
        (prod_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds
          (mem_ball_zero_iff.2 (show ‖(1 - δ / 2) • (s : Plane)‖ < 1 by rw [hn]; linarith)))
            ball_subset_closedBall) univ_mem)).comp
        (f := fun q : ℝ × Plane => (q.1 • (s : Plane), q.2)) (by fun_prop)
    refine Filter.Eventually.and (hc.preimage_mem_nhds (hint.mem_nhds hq)) ?_
    have hmap : Tendsto (fun q : ℝ × Plane => (q.1 • (s : Plane), q.2))
        (𝓝 ((1 - δ / 2 : ℝ), (0 : Plane))) (𝓝 ((1 - δ / 2) • (s : Plane), (0 : Plane))) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    exact hmap.eventually (hCF i s)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ρ, hρ, hρδ, hρη, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ / 4 ∧ ρ ≤ η / 2 ∧ ρ ≤ ε / 2 :=
    ⟨min (δ / 4) (min (η / 2) (ε / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ρ, 1 - δ / 2 - ρ, hρ, by linarith, by linarith, by linarith, by linarith,
    fun i r hr v hv => ?_, fun i r hr v hv hm => ?_⟩
  · have hd : dist (r, v) ((1 - δ / 2 : ℝ), (0 : Plane)) < ε := by
      rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
      refine ⟨?_, by simp only [Prod.snd_sub, sub_zero]; linarith⟩
      rw [Prod.fst_sub, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    obtain ⟨⟨hi, hnW⟩, hC0⟩ := hball hd i
    refine ⟨hi, fun hm => hm.elim (fun hC => ?_) hnW⟩
    have h0 : v = 0 := hC0 hC
    rw [h0, norm_zero] at hv
    linarith
  · obtain ⟨k, q, hq, hqe⟩ := mem_iUnion.1 hm
    have hn := hrs (r := r) (by linarith [hr.1])
    obtain ⟨-, rfl⟩ := h.eq_of_apply_eq k i q (rimBlock_half_subset hδ.le hq) (r • (s : Plane), v)
      (by rw [hn]; linarith [hr.2]) (by rw [hv]; linarith) hqe
    have h1 := hq.1
    rw [hn] at h1
    linarith [hr.2]

/-- **Null circles near the rims**: for every `η` a compact set off `C` and `W` holds, for each
disc, a fibre circle of radius `ρ < η` just inside the half collar, a null homotopy of it off the
half collars and the radial segment out to the half collar; it meets the half collars only in
fibre circles of radius `ρ`. -/
theorem IsCollared.exists_null_rimCircles (h : IsCollared F δ)
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) (hp : IsCoveringMap p)
    (hsurj : Surjective p)
    {C : Set M} (hCF : ∀ i (s : sphere (0 : Plane) 1),
      ∀ᶠ q in 𝓝 ((1 - δ / 2) • (s : Plane), (0 : Plane)), F i q ∈ C → q.2 = 0)
    (hs : IsSimplyConnected (p ⁻¹' ((𝓡∂ 4).interior M \ (collarUnion F δ ∪ C))))
    {W : Set M} (hW : IsCompact W) (hWX : Disjoint W (collarUnion F δ))
    (hneg : IsNegligible ((𝓡∂ 4).interior M \ (collarUnion F δ ∪ C)) W)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : ℝ) (K : Set M), 0 < ρ ∧ ρ < η ∧ ρ ≤ δ / 2 ∧ IsCompact K ∧
      K ⊆ (𝓡∂ 4).interior M ∧ Disjoint K (C ∪ W) ∧
      K ∩ collarUnion F δ ⊆ ⋃ i, F i '' {q | q ∈ rimBlock (δ / 2) ∧ ‖q.2‖ = ρ} ∧
      ∀ i, ∃ (s : sphere (0 : Plane) 1) (r₀ : ℝ), 0 ≤ r₀ ∧ r₀ < 1 - δ / 2 ∧
        (∀ r ∈ Ico r₀ (1 - δ / 2), ∀ v : Plane, ‖v‖ = ρ → F i (r • (s : Plane), v) ∈ K) ∧
        ∃ m : C(Circle, ↥(K \ collarUnion F δ)),
          (∀ z, (m z : M) = F i (r₀ • (s : Plane), ρ • Surface.circlePlane z)) ∧
            m.Nullhomotopic := by
  have hδ := h.pos
  have hδ1 := h.lt_one
  set s : sphere (0 : Plane) 1 := ⟨Surface.circlePlane 1,
    mem_sphere_zero_iff_norm.2 (Surface.norm_circlePlane 1)⟩
  have hs1 : ‖(s : Plane)‖ = 1 := Surface.norm_circlePlane 1
  have hrs : ∀ {r : ℝ}, 0 ≤ r → ‖r • (s : Plane)‖ = r := fun hr => by
    rw [norm_smul, hs1, mul_one, Real.norm_of_nonneg hr]
  obtain ⟨ρ, r₀, hρ, hρη, hρδ, hr₀0, hr₀1, hin, hoff⟩ := h.exists_rimRadius hF hCF hW hWX s hη
  -- the circles die off `C` and `W`
  set Y : Set M := (𝓡∂ 4).interior M \ (collarUnion F δ ∪ C)
  have hcirc : ∀ i, ∃ γ : C(Circle, ↥(Y \ W)),
      (∀ z, (γ z : M) = F i (r₀ • (s : Plane), ρ • Surface.circlePlane z)) ∧ γ.Nullhomotopic := by
    intro i
    have hfib : ∀ z : Circle, ‖ρ • Surface.circlePlane z‖ = ρ := fun z => by
      rw [norm_smul, Surface.norm_circlePlane, mul_one, Real.norm_of_nonneg hρ.le]
    refine exists_nullhomotopic_circle_plane hp hsurj hs hneg
      (g := fun v : Plane => F i (r₀ • (s : Plane), v))
      ((hF i).contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun v =>
        ⟨mem_closedBall_zero_iff.2 (by rw [hrs hr₀0]; linarith), mem_univ _⟩)
      fun z => ?_
    obtain ⟨h1, h2⟩ := hin i r₀ ⟨le_rfl, hr₀1.le⟩ _ (hfib z)
    exact ⟨⟨h1, fun hm => hm.elim (hoff i r₀ ⟨le_rfl, hr₀1⟩ _ (hfib z)) fun h3 => h2 (Or.inl h3)⟩,
      fun hm => h2 (Or.inr hm)⟩
  choose γ hγ hnull using hcirc
  choose y hy using hnull
  let H := fun i => Nonempty.some (hy i)
  set Hset : ι → Set M := fun i => range fun q => ((H i q : ↥(Y \ W)) : M)
  set seg : ι → Set M := fun i =>
    (fun q : ℝ × Plane => F i (q.1 • (s : Plane), q.2)) '' (Icc r₀ (1 - δ / 2) ×ˢ Metric.sphere 0 ρ)
  have hH' : ∀ i, IsCompact (Hset i) := fun i =>
    isCompact_range (continuous_subtype_val.comp (H i).continuous)
  have hseg : ∀ i, IsCompact (seg i) := fun i =>
    (isCompact_Icc.prod (isCompact_sphere 0 ρ)).image_of_continuousOn
      ((hF i).contMDiffOn.continuousOn.comp (by fun_prop) fun q hq =>
        ⟨mem_closedBall_zero_iff.2 (by rw [hrs (hr₀0.trans hq.1.1)]; linarith [hq.1.2]),
          mem_univ _⟩)
  have hHY : ∀ i, Hset i ⊆ Y \ W := fun i => range_subset_iff.2 fun q => (H i q).2
  refine ⟨ρ, (⋃ i, Hset i) ∪ ⋃ i, seg i, hρ, hρη, hρδ,
    (isCompact_iUnion hH').union (isCompact_iUnion hseg), ?_, ?_, ?_, fun i => ?_⟩
  · refine union_subset (iUnion_subset fun i => ((hHY i).trans sdiff_subset).trans sdiff_subset)
      (iUnion_subset fun i => ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact (hin i q.1 hq.1 q.2 (mem_sphere_zero_iff_norm.1 hq.2)).1
  · refine disjoint_left.2 fun x hx hCW => ?_
    rcases hx with hx | hx <;> obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    · obtain ⟨⟨-, hXC⟩, hnW⟩ := hHY i hx
      exact hCW.elim (fun hC => hXC (Or.inr hC)) hnW
    · obtain ⟨q, hq, rfl⟩ := hx
      exact (hin i q.1 hq.1 q.2 (mem_sphere_zero_iff_norm.1 hq.2)).2 hCW
  · rintro x ⟨hx | hx, hX⟩ <;> obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    · exact absurd (Or.inl hX) (hHY i hx).1.2
    · obtain ⟨⟨r, v⟩, ⟨hr, hv⟩, rfl⟩ := hx
      have hv' := mem_sphere_zero_iff_norm.1 hv
      obtain rfl : r = 1 - δ / 2 :=
        by_contra fun hne => hoff i r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩ v hv' hX
      have hn := hrs (r := 1 - δ / 2) (by linarith)
      have hq : ((1 - δ / 2) • (s : Plane), v) ∈ rimBlock (δ / 2) :=
        ⟨hn.symm.le, hn.trans_le (by linarith), hv'.trans_le (by linarith)⟩
      refine mem_iUnion.2 ⟨i, ((1 - δ / 2) • (s : Plane), v), ⟨hq, hv'⟩, ?_⟩
      rfl
  · have hi : ∀ q, ((H i q : ↥(Y \ W)) : M) ∈
        ((⋃ j, Hset j) ∪ ⋃ j, seg j) \ collarUnion F δ :=
      fun q => ⟨Or.inl (mem_iUnion.2 ⟨i, q, rfl⟩), fun hX => (H i q).2.1.2 (Or.inl hX)⟩
    refine ⟨s, r₀, hr₀0, hr₀1, fun r hr v hv => Or.inr (mem_iUnion.2 ⟨i, (r, v),
      ⟨⟨hr.1, hr.2.le⟩, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩),
      ⟨fun z => ⟨_, hi (0, z)⟩, (continuous_subtype_val.comp
        ((H i).continuous.comp (by fun_prop))).subtype_mk _⟩, fun z => ?_,
      ⟨_, hi (1, 1)⟩, ⟨{ toFun := fun q => ⟨_, hi q⟩
                         continuous_toFun :=
                           (continuous_subtype_val.comp (H i).continuous).subtype_mk _
                         map_zero_left := fun z => rfl
                         map_one_left := fun z => Subtype.ext (by simp) }⟩⟩
    show ((H i (0, z) : ↥(Y \ W)) : M) = _
    rw [(H i).apply_zero]
    exact hγ i z

end DiscEmbedding

end
