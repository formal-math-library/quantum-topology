/-
Tests of smooth regular neighbourhoods in manifolds.
-/
import Canon.Lemmas.Supplements.SphereCriticalPoint
import Canon.Lemmas.Manifold.KinkedBody
import Canon.Lemmas.Manifold.SphereInversion
import Canon.Manifold3.WaldhausenSphere
import Canon.FurtherTheorems.SmoothNeighbourhood

/-!
# Tests of smooth regular neighbourhoods in manifolds
-/

noncomputable section

namespace Supplements.SmoothNeighbourhoodSanity

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Metric Module

/-- The unit sphere of four-dimensional Euclidean space. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M']

/-- On Euclidean space the notion is the one given by smooth functions and derivatives there. -/
theorem iff_euclidean (X N : Set (EuclideanSpace ℝ (Fin n))) :
    IsSmoothRegularNeighbourhood n X N ↔
      IsCompact N ∧ ∃ (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ),
        0 < ε ∧ ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x ∈ X) ∧ N = {x | ρ x ≤ ε} ∧
          ∀ x ∈ N, x ∉ X → fderiv ℝ ρ x ≠ 0 := by
  simp only [IsSmoothRegularNeighbourhood, contMDiff_iff_contDiff, mfderiv_eq_fderiv] <;> rfl

/-- The set and each of its regular neighbourhoods are closed. -/
theorem isClosed {X N : Set M} (h : IsSmoothRegularNeighbourhood n X N) :
    IsClosed X ∧ IsClosed N := by
  obtain ⟨-, r, ε, -, hr, -, hz, rfl, -⟩ := h
  refine ⟨?_, isClosed_le hr.continuous continuous_const⟩
  rw [← Set.ext fun x => hz x]
  exact isClosed_eq hr.continuous continuous_const

/-- The set lies in the interior of each of its regular neighbourhoods. -/
theorem subset_interior {X N : Set M} (h : IsSmoothRegularNeighbourhood n X N) :
    X ⊆ interior N := by
  obtain ⟨-, r, ε, hε, hr, -, hz, rfl, -⟩ := h
  refine fun x hx => interior_maximal (fun y hy => le_of_lt hy)
    (isOpen_lt hr.continuous continuous_const) (show r x < ε from ?_)
  rwa [(hz x).2 hx]

/-- A regular neighbourhood contains smaller ones inside every open set around the set. -/
theorem exists_subset_open {X N U : Set M} (h : IsSmoothRegularNeighbourhood n X N)
    (hU : IsOpen U) (hX : X ⊆ U) : ∃ N' ⊆ U, IsSmoothRegularNeighbourhood n X N' := by
  obtain ⟨hN, r, ε, hε, hr, hnn, hz, rfl, hc⟩ := h
  obtain ⟨δ, hδ, hδε, hδU⟩ : ∃ δ > 0, δ ≤ ε ∧ {x | r x ≤ δ} ⊆ U := by
    rcases ({x | r x ≤ ε} \ U).eq_empty_or_nonempty with he | hne
    · exact ⟨ε, hε, le_rfl, sdiff_eq_empty.1 he⟩
    obtain ⟨m, hm, hmin⟩ := (hN.diff hU).exists_isMinOn hne hr.continuous.continuousOn
    have hpos : 0 < r m := (hnn m).lt_of_ne' fun e => hm.2 (hX ((hz m).1 e))
    have hle : r m ≤ ε := hm.1
    refine ⟨r m / 2, half_pos hpos, by linarith, fun x (hx : r x ≤ r m / 2) => ?_⟩
    by_contra hxU
    have : r m ≤ r x := hmin ⟨show r x ≤ ε by linarith, hxU⟩
    linarith
  exact ⟨_, hδU, hN.of_isClosed_subset (isClosed_le hr.continuous continuous_const)
    fun x hx => le_trans hx hδε, r, δ, hδ, hr, hnn, hz, rfl, fun x hx => hc x (le_trans hx hδε)⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of a smooth function vanishes at a local extremum. -/
theorem mfderiv_eq_zero_of_isLocalExtr {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (h : IsLocalExtr f x) : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = 0 := by
  rw [(hf x).mdifferentiableAt (by simp) |>.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  refine IsLocalExtr.fderiv_eq_zero (f := f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) ?_
  refine IsLocalExtr.comp_continuous (f := f) ?_
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).continuousAt_symm (mem_chart_target _ x))
  rwa [(chartAt _ x).left_inv (mem_chart_source _ x)]

/-- Every non-empty part of a regular neighbourhood that is separated from the rest of it meets the
set. -/
theorem part_meets {X N A : Set M} (h : IsSmoothRegularNeighbourhood n X N) (hAN : A ⊆ N)
    (hA : IsClosed A) (hA' : IsClosed (N \ A)) (hne : A.Nonempty) : (A ∩ X).Nonempty := by
  obtain ⟨hN, r, ε, hε, hr, hnn, hz, rfl, hc⟩ := h
  obtain ⟨m, hm, hmin⟩ := (hN.of_isClosed_subset hA hAN).exists_isMinOn hne
    hr.continuous.continuousOn
  refine ⟨m, hm, by_contra fun hmX =>
    hc m (hAN hm) hmX (mfderiv_eq_zero_of_isLocalExtr hr (.inl ?_))⟩
  filter_upwards [hA'.isOpen_compl.mem_nhds fun h' => h'.2 hm] with y hy
  by_cases hyA : y ∈ A
  · exact hmin hyA
  · exact (hAN hm).trans (not_le.1 fun h' => hy ⟨h', hyA⟩).le

/-- The empty set alone is a regular neighbourhood of the empty set. -/
theorem empty_iff (N : Set M) : IsSmoothRegularNeighbourhood n ∅ N ↔ N = ∅ := by
  refine ⟨fun h => by_contra fun hN => ?_, ?_⟩
  · have := part_meets h subset_rfl (isClosed h).2 (by simp) (nonempty_iff_ne_empty.2 hN)
    simp at this
  · rintro rfl
    refine ⟨isCompact_empty, fun _ => 2, 1, one_pos, contMDiff_const, by norm_num, by norm_num,
      ?_, by simp⟩
    norm_num

/-- The whole of a closed manifold is a regular neighbourhood of itself alone. -/
theorem univ_iff [CompactSpace M] (X : Set M) :
    IsSmoothRegularNeighbourhood n X univ ↔ X = univ := by
  refine ⟨fun h => by_contra fun hX => ?_, ?_⟩
  · obtain ⟨-, r, ε, hε, hr, hnn, hz, -, hc⟩ := h
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem X).1 hX
    obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hr.continuous.continuousOn
    have hmX : m ∉ X := fun h' => hx ((hz x).1 (le_antisymm ((hz m).2 h' ▸ hm (mem_univ x))
      (hnn x)))
    exact hc m (mem_univ m) hmX (mfderiv_eq_zero_of_isLocalExtr hr
      (.inr (Filter.Eventually.of_forall fun y => hm (mem_univ y))))
  · rintro rfl
    exact ⟨isCompact_univ, fun _ => 0, 1, one_pos, contMDiff_const, by simp, by simp, by simp,
      by simp⟩

/-- Nothing but the whole 3-sphere is a regular neighbourhood of the whole 3-sphere. -/
theorem sphere_univ_iff (N : Set S3) : IsSmoothRegularNeighbourhood 3 univ N ↔ N = univ := by
  refine ⟨fun h => univ_subset_iff.1 ((subset_interior h).trans _root_.interior_subset), ?_⟩
  rintro rfl
  exact (univ_iff univ).2 rfl

/-- Three-space is no regular neighbourhood of any of its subsets. -/
theorem not_space (X : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSmoothRegularNeighbourhood 3 X univ :=
  fun h => noncompact_univ _ h.1

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M'] in
/-- Coordinates do not matter for critical points. -/
theorem mfderiv_comp_eq_zero_iff {r : M → ℝ} {j : M' → M} {x : M'}
    (hj : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x)
    (hr : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) r (j x)) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (r ∘ j) x = 0 ↔ mfderiv (𝓡 n) 𝓘(ℝ, ℝ) r (j x) = 0 := by
  have hc := mfderiv_comp x hr (hj.mdifferentiableAt (by simp))
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => ?_⟩
  · have h1 := DFunLike.congr_fun (hc.symm.trans h)
      ((hj.mfderivToContinuousLinearEquiv (by simp)).symm v)
    have h2 := (hj.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply v
    rw [← h2]
    exact h1
  · rw [hc, h]
    exact ContinuousLinearMap.zero_comp _

/-- Diffeomorphisms carry regular neighbourhoods to regular neighbourhoods. -/
theorem image {X N : Set M} (h : IsSmoothRegularNeighbourhood n X N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M') : IsSmoothRegularNeighbourhood n (e '' X) (e '' N) := by
  obtain ⟨hN, r, ε, hε, hr, hnn, hz, rfl, hc⟩ := h
  refine ⟨hN.image e.continuous, r ∘ e.symm, ε, hε, hr.comp e.symm.contMDiff, fun y => hnn _,
    fun y => ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hz]
    exact ⟨fun hy => ⟨_, hy, e.apply_symm_apply y⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  · ext y
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy => ⟨_, hy, e.apply_symm_apply y⟩⟩
  · rintro _ ⟨x, hx, rfl⟩ hxX h0
    have h1 := (mfderiv_comp_eq_zero_iff (e.symm.isLocalDiffeomorph (e x))
      ((hr _).mdifferentiableAt (by simp))).1 h0
    rw [e.symm_apply_apply] at h1
    exact hc x hx (fun hx' => hxX ⟨x, hx', rfl⟩) h1

/-- Inside the image of a coordinate system that covers a whole Euclidean space, the regular
neighbourhoods are those of the coordinates. -/
theorem coordinates_iff [T2Space M] {j : EuclideanSpace ℝ (Fin n) → M}
    (hj : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ j) (hinj : Function.Injective j)
    (X N : Set (EuclideanSpace ℝ (Fin n))) :
    IsSmoothRegularNeighbourhood n (j '' X) (j '' N) ↔
      IsSmoothRegularNeighbourhood n X N := by
  have hemb : Topology.IsOpenEmbedding j := hj.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  constructor
  · rintro ⟨hN, r, ε, hε, hr, hnn, hz, hNr, hc⟩
    refine ⟨hemb.isInducing.isCompact_iff.2 hN, r ∘ j, ε, hε, hr.comp hj.contMDiff,
      fun x => hnn _, fun x => (hz _).trans hinj.mem_set_image, ?_, fun x hx hxX h0 => ?_⟩
    · ext x
      rw [← hinj.mem_set_image (s := N), hNr]
      rfl
    · exact hc (j x) (mem_image_of_mem j hx) (fun h' => hxX (hinj.mem_set_image.1 h'))
        ((mfderiv_comp_eq_zero_iff (hj x) ((hr _).mdifferentiableAt (by simp))).1 h0)
  · rintro ⟨hN, r, ε, hε, hr, hnn, hz, rfl, hc⟩
    obtain ⟨R, hR, hNR⟩ := hN.isBounded.subset_ball_lt 0 0
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨R, R + 1, hR, by linarith⟩
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => b x * r x + (1 - b x) * (ε + 1)
    have hg1 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, g x = r x := fun x hx => by
      simp [g, b.one_of_mem_closedBall (ball_subset_closedBall hx)]
    have hg2 : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) R, ε < g x := fun x hx => by
      have h1 : 0 < r x - ε := sub_pos.2 (not_le.1 fun h' => hx (hNR h'))
      rcases (b.le_one (x := x)).lt_or_eq with h2 | h2
      · have h3 := mul_nonneg (b.nonneg (x := x)) h1.le
        simp only [g]
        linarith
      · simp only [g, h2]
        linarith
    have hg3 : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1), g x = ε + 1 := fun x hx => by
      simp [g, b.zero_of_le_dist (not_lt.1 hx)]
    have hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := by
      rw [contMDiff_iff_contDiff] at hr ⊢
      exact (b.contDiff.mul hr).add ((contDiff_const.sub b.contDiff).mul contDiff_const)
    let G : M → ℝ := Function.extend j g fun _ => ε + 1
    have hGj : ∀ x, G (j x) = g x := fun x => hinj.extend_apply _ _ _
    have hout : ∀ y ∉ range j, G y = ε + 1 := fun y hy => Function.extend_apply' _ _ _ hy
    have hG : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ G := by
      intro y
      by_cases hy : y ∈ range j
      · obtain ⟨x, rfl⟩ := hy
        have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g ∘ (hj x).localInverse) (j x) :=
          (hg _).comp _ (hj x).localInverse_contMDiffAt
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [(hj x).localInverse_eventuallyEq_right] with z hz
        exact (congrArg G (show j ((hj x).localInverse z) = z from hz)).symm.trans (hGj _)
      · have h1 : IsClosed (j '' closedBall 0 (R + 1)) :=
          ((isCompact_closedBall _ _).image hemb.continuous).isClosed
        refine contMDiffAt_const.congr_of_eventuallyEq (f₁ := G) (f := fun _ => ε + 1) ?_
        filter_upwards [h1.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
        by_cases hz' : z ∈ range j
        · obtain ⟨x, rfl⟩ := hz'
          rw [hGj, hg3 x fun h => hz (mem_image_of_mem j (ball_subset_closedBall h))]
        · exact hout z hz'
    have hle : ∀ x, g x ≤ ε ↔ r x ≤ ε := fun x => by
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
      · rw [hg1 x hx]
      · exact iff_of_false (not_le.2 (hg2 x hx)) fun h => hx (hNR h)
    refine ⟨hN.image hemb.continuous, G, ε, hε, hG, fun y => ?_, fun y => ?_, ?_, ?_⟩
    · by_cases hy : y ∈ range j
      · obtain ⟨x, rfl⟩ := hy
        rw [hGj]
        by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
        · exact (hnn x).trans_eq (hg1 x hx).symm
        · exact hε.le.trans (hg2 x hx).le
      · rw [hout y hy]
        linarith
    · by_cases hy : y ∈ range j
      · obtain ⟨x, rfl⟩ := hy
        rw [hGj, hinj.mem_set_image, ← hz]
        by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
        · rw [hg1 x hx]
        · exact iff_of_false (hε.trans (hg2 x hx)).ne' fun h => hx (hNR (h.trans_le hε.le))
      · rw [hout y hy]
        exact iff_of_false (by linarith) fun h => hy (image_subset_range _ _ h)
    · ext y
      by_cases hy : y ∈ range j
      · obtain ⟨x, rfl⟩ := hy
        rw [hinj.mem_set_image]
        show r x ≤ ε ↔ G (j x) ≤ ε
        rw [hGj, hle]
      · refine iff_of_false (fun h => hy (image_subset_range _ _ h)) fun h => ?_
        have h1 : G y ≤ ε := h
        rw [hout y hy] at h1
        linarith
    · rintro _ ⟨x, hx, rfl⟩ hxX h0
      refine hc x hx (fun h => hxX (mem_image_of_mem j h)) ?_
      have h1 : G ∘ j =ᶠ[𝓝 x] r := by
        filter_upwards [isOpen_ball.mem_nhds (hNR hx)] with z hz
        exact (hGj z).trans (hg1 z hz)
      have h2 := h1.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))
      rw [(mfderiv_comp_eq_zero_iff (hj x) ((hG _).mdifferentiableAt (by simp))).2 h0] at h2
      exact h2.symm

/-- Inverse stereographic projection carries the regular neighbourhoods in space onto those in the
3-sphere that miss the pole. -/
theorem stereoInv_iff (X N : Set (EuclideanSpace ℝ (Fin 3))) :
    IsSmoothRegularNeighbourhood 3 (Knot.stereoInv '' X) (Knot.stereoInv '' N) ↔
      IsSmoothRegularNeighbourhood 3 X N :=
  coordinates_iff Manifold.isLocalDiffeomorph_stereoInv Knot.stereoInv_injective X N

/-- The cap `1 - ⟪p, x⟫ ≤ ε` of a unit sphere of any dimension is a regular neighbourhood of its
centre `p` exactly if it is not the whole sphere. -/
theorem cap_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = n + 1)] (p : sphere (0 : E) 1) {ε : ℝ} (hε : 0 < ε) :
    IsSmoothRegularNeighbourhood n {p} {x : sphere (0 : E) 1 | 1 - ⟪(p : E), x⟫ ≤ ε} ↔ ε < 2 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hn : ∀ x : sphere (0 : E) 1, ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere
  have hle : ∀ x : sphere (0 : E) 1, |⟪(p : E), x⟫| ≤ 1 := fun x => by
    simpa [hn] using abs_real_inner_le_norm (p : E) x
  refine ⟨fun h => not_le.1 fun h2 => ?_, fun h2 => ⟨?_, fun x => 1 - ⟪(p : E), x⟫, ε, hε,
    contMDiff_inner (contDiff_const.sub contDiff_id) (p : E),
    fun x => sub_nonneg.2 (abs_le.1 (hle x)).2, fun x => ?_, rfl, fun x hx hxp => ?_⟩⟩
  · rw [show {x : sphere (0 : E) 1 | 1 - ⟪(p : E), x⟫ ≤ ε} = univ from
      eq_univ_of_forall fun x => (by linarith [(abs_le.1 (hle x)).1] : 1 - ⟪(p : E), x⟫ ≤ ε),
      univ_iff] at h
    exact ne_neg_of_mem_unit_sphere ℝ p (h.ge (mem_univ (-p))).symm
  · exact (isClosed_le (by fun_prop) continuous_const).isCompact
  · rw [sub_eq_zero, eq_comm, inner_eq_one_iff_of_norm_eq_one (hn p) (hn x), mem_singleton_iff,
      Subtype.ext_iff, eq_comm]
  · refine mfderiv_inner_ne_zero ((hasDerivAt_id _).const_sub 1) (by norm_num) hxp ?_
    rintro rfl
    have h3 : 1 - ⟪(p : E), (-p : sphere (0 : E) 1)⟫ ≤ ε := hx
    rw [coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq, hn] at h3
    linarith

/-- A closed hemisphere of the 3-sphere is a regular neighbourhood of its pole. -/
theorem hemisphere (p : S3) :
    IsSmoothRegularNeighbourhood 3 {p} {x | 0 ≤ ⟪(p : EuclideanSpace ℝ (Fin 4)), x⟫} := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  simpa using (cap_iff (n := 3) p one_pos).2 one_lt_two

/-- A point of the 3-sphere is no regular neighbourhood of itself. -/
theorem not_point (p : S3) : ¬ IsSmoothRegularNeighbourhood 3 {p} {p} := by
  intro h
  have := Manifold.connectedSpace_sphere 3
  have h1 : IsClopen ({p} : Set S3) :=
    ⟨isClosed_singleton, subset_interior_iff_isOpen.1 (subset_interior h)⟩
  rcases isClopen_iff.1 h1 with h2 | h2
  · exact singleton_ne_empty p h2
  · exact ne_neg_of_mem_unit_sphere ℝ p (h2.ge (mem_univ (-p))).symm

/-- Two disjoint caps about `p` and `-p` are no regular neighbourhood of `p`. -/
theorem not_twoCaps (p : S3) :
    ¬ IsSmoothRegularNeighbourhood 3 {p} {x | (1 - ⟪(p : EuclideanSpace ℝ (Fin 4)), x⟫) *
      (⟪(p : EuclideanSpace ℝ (Fin 4)), x⟫ + 5 / 4) ≤ 1} := by
  intro h
  let t : S3 → ℝ := fun x => ⟪(p : EuclideanSpace ℝ (Fin 4)), x⟫
  have ht : Continuous t := by fun_prop
  have hp : t p = 1 := by simp [t]
  have h0 : ∀ x, (1 - t x) * (t x + 5 / 4) ≤ 1 → t x ≠ 0 := fun x hx h0 => by
    rw [h0] at hx
    norm_num at hx
  have hc : IsClosed ({x | (1 - t x) * (t x + 5 / 4) ≤ 1} \ {x | t x ≤ 0}) := by
    convert (isClosed h).2.inter (isClosed_le continuous_const ht : IsClosed {x | 0 ≤ t x}) using 1
    ext x
    exact ⟨fun hx => ⟨hx.1, show 0 ≤ t x from le_of_not_ge hx.2⟩,
      fun hx => ⟨hx.1, fun h' => h0 x hx.1 (le_antisymm h' hx.2)⟩⟩
  obtain ⟨x, ⟨-, hx⟩, rfl⟩ := part_meets h inter_subset_left
    ((isClosed h).2.inter (isClosed_le ht continuous_const : IsClosed {x | t x ≤ 0}))
    (by rwa [sdiff_self_inter]) ⟨-p, by norm_num [t], by simp [t]⟩
  exact absurd (hp.symm.trans_le hx) (by norm_num)

/-- The great circle `x₂ = x₃ = 0` of the 3-sphere. -/
abbrev greatCircle : Set S3 :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}

/-- The solid torus `x₂² + x₃² ≤ ε` of the 3-sphere is a regular neighbourhood of a great circle, for
`ε < 1`. -/
theorem greatCircle_torus {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    IsSmoothRegularNeighbourhood 3 greatCircle
      {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤ ε} := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y 2 ^ 2 + y 3 ^ 2 := by fun_prop
  refine ⟨(isClosed_le (by fun_prop) continuous_const).isCompact,
    fun x => (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2, ε, hε,
    hs.contMDiff.comp contMDiff_coe_sphere, fun x => by positivity, fun x => ?_, rfl,
    fun x hx hxX => ?_⟩
  · rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
    rfl
  · obtain ⟨x, hx1⟩ := x
    have hn := Knot.norm_sq_eq_sum_four x
    rw [mem_sphere_zero_iff_norm.1 hx1] at hn
    have hb : 0 < x 2 ^ 2 + x 3 ^ 2 := (by positivity : 0 ≤ x 2 ^ 2 + x 3 ^ 2).lt_of_ne' fun h0 =>
      hxX (by
        rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
          sq_eq_zero_iff] at h0
        exact h0)
    have hx' : x 2 ^ 2 + x 3 ^ 2 ≤ ε := hx
    have hp : ∀ i : Fin 4, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
    refine mfderiv_sphere_ne_zero (x := ⟨x, hx1⟩) (((hp 2).pow 2).fun_add ((hp 3).pow 2))
      (v := !₂[-(x 2 ^ 2 + x 3 ^ 2) * x 0, -(x 2 ^ 2 + x 3 ^ 2) * x 1,
        (x 0 ^ 2 + x 1 ^ 2) * x 2, (x 0 ^ 2 + x 1 ^ 2) * x 3]) ?_ ?_
    · simp [PiLp.inner_apply, Fin.sum_univ_four]
      ring
    · have ha : 0 < x 0 ^ 2 + x 1 ^ 2 := by linarith
      have := mul_pos ha hb
      simp
      intro h
      linarith

/-- Half a ball and half a spheroid, glued along a disc with a boundary that is once and not twice
differentiable, are no regular neighbourhood of the centre. -/
theorem not_kinkedBody : ¬ IsSmoothRegularNeighbourhood 3 ({0} : Set (EuclideanSpace ℝ (Fin 3)))
    {x | x 0 ^ 2 + 3 * max (x 0) 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1} := by
  rw [iff_euclidean]
  rintro ⟨-, ρ, ε, -, hρ, -, -, hN, hc⟩
  obtain ⟨hm, h0⟩ := Manifold3.exists_fderiv_eq_zero_of_kinkedBody hρ hN
  exact hc _ hm (by simp) h0

end Supplements.SmoothNeighbourhoodSanity

end
