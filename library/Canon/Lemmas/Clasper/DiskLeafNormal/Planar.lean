/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Analysis/Normed/Module/Convex.lean
  Copyright (c) 2020 Yury Kudryashov. Authors: Alexander Bentkamp, Yury Kudryashov
-/
/-
Smooth levels exhausting the standard disc of a star chart, transversal to the rays also after a
change of the coordinates of the disc.
-/
import Canon.Lemmas.Clasper.DiskLeafNormal.StarRegion
import Canon.Lemmas.Clasper.EdgeTree
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth levels in the standard disc

The standard disc is cut out of the plane by four inequalities `diskBound i ≤ 0`.  The sum of the
exponentials of `m` times the four functions is a smooth function whose level `1` lies in the
interior of the disc, approaches the boundary as `m` grows and meets every ray from the centre
transversally.  For large `m` this stays true after any change of coordinates of the disc that
carries it onto itself, corners included.

## Main results

* `Clasper.exists_starLevel_pair`: one parameter for which the level and its pullback are both
  star-shaped about the centre and contain a given disc.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-- The standard disc, seen in the plane. -/
def planarDisc : Set ℂ :=
  {z | ‖z‖ ≤ 29 / 10 ∧ ∀ k : Fin 3, ((starRingEnd ℂ) (slotDir k) * z).re ≤ 2}

/-- The four functions whose common negativity cuts out the disc. -/
def diskBound : Option (Fin 3) → ℂ → ℝ
  | none, z => Complex.normSq z / (841 / 100) - 1
  | some k, z => ((starRingEnd ℂ) (slotDir k) * z).re / 2 - 1

/-- The smooth level function of parameter `m`. -/
def diskLevel (m : ℝ) (z : ℂ) : ℝ := ∑ i, Real.exp (m * diskBound i z)

/-- A point of height zero lies in the standard disc when its plane coordinate lies in the planar
disc. -/
theorem mem_stdDisc_iff {p : ℝ × ℂ} : p ∈ stdDisc ↔ p.1 = 0 ∧ p.2 ∈ planarDisc := Iff.rfl

/-- The disc is the set where the four functions are non-positive. -/
theorem mem_planarDisc_iff {z : ℂ} : z ∈ planarDisc ↔ ∀ i, diskBound i z ≤ 0 := by
  have h1 : ‖z‖ ≤ 29 / 10 ↔ diskBound none z ≤ 0 := by
    show _ ↔ Complex.normSq z / (841 / 100) - 1 ≤ 0
    rw [sub_nonpos, div_le_one (by norm_num), Complex.normSq_eq_norm_sq,
      show (841 / 100 : ℝ) = (29 / 10) ^ 2 by norm_num,
      pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero]
  have h2 : ∀ k : Fin 3,
      ((starRingEnd ℂ) (slotDir k) * z).re ≤ 2 ↔ diskBound (some k) z ≤ 0 := fun k => by
    show _ ↔ _ / 2 - 1 ≤ 0
    rw [sub_nonpos, div_le_one two_pos]
  exact ⟨fun h => fun | none => h1.1 h.1 | some k => (h2 k).1 (h.2 k),
    fun h => ⟨h1.2 (h none), fun k => (h2 k).2 (h (some k))⟩⟩

/-- The four functions are smooth. -/
theorem contDiff_diskBound (i : Option (Fin 3)) : ContDiff ℝ ∞ (diskBound i) := by
  cases i with
  | none =>
    show ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z / (841 / 100) - 1
    simp only [Complex.normSq_apply]
    exact (((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).div_const _).sub contDiff_const
  | some k =>
    exact ((Complex.reCLM.contDiff.comp (contDiff_const.mul contDiff_id)).div_const _).sub
      contDiff_const

/-- Along a ray each of the functions grows at least as fast as towards its value at the
centre, which is `-1`. -/
theorem diskBound_add_one_le_fderiv (i : Option (Fin 3)) (z : ℂ) :
    diskBound i z + 1 ≤ fderiv ℝ (diskBound i) z z := by
  have hray : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have hd : HasDerivAt (fun t : ℝ => diskBound i (t • z)) (fderiv ℝ (diskBound i) z z) 1 := by
    have h := ((contDiff_diskBound i).differentiable (by simp) z).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (1 : ℝ) (by rwa [one_smul]) hray
  cases i with
  | none =>
    have e : (fun t : ℝ => diskBound none (t • z)) =
        fun t : ℝ => t ^ 2 * (Complex.normSq z / (841 / 100)) - 1 := by
      funext t
      show Complex.normSq (t • z) / (841 / 100) - 1 = _
      rw [Complex.real_smul, map_mul, Complex.normSq_ofReal]
      ring
    rw [e] at hd
    have h2 := hd.unique (((hasDerivAt_pow 2 (1 : ℝ)).mul_const _).sub_const 1)
    rw [h2]
    show Complex.normSq z / (841 / 100) - 1 + 1 ≤ _
    have := Complex.normSq_nonneg z
    push_cast
    linarith [div_nonneg this (show (0 : ℝ) ≤ 841 / 100 by norm_num)]
  | some k =>
    have e : (fun t : ℝ => diskBound (some k) (t • z)) =
        fun t : ℝ => t * (((starRingEnd ℂ) (slotDir k) * z).re / 2) - 1 := by
      funext t
      show ((starRingEnd ℂ) (slotDir k) * (t • z)).re / 2 - 1 = _
      rw [Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul]
      ring
    rw [e] at hd
    have h2 := hd.unique (((hasDerivAt_id (1 : ℝ)).mul_const _).sub_const 1)
    rw [h2]
    show ((starRingEnd ℂ) (slotDir k) * z).re / 2 - 1 + 1 ≤ _
    simp

/-- The points where the four functions are negative are interior. -/
theorem mem_interior_planarDisc {z : ℂ} (h : ∀ i, diskBound i z < 0) :
    z ∈ interior planarDisc :=
  mem_interior.2 ⟨⋂ i, {w | diskBound i w < 0},
    fun _ hw => mem_planarDisc_iff.2 fun i => (mem_iInter.1 hw i).le,
    isOpen_iInter_of_finite fun i => isOpen_lt (contDiff_diskBound i).continuous continuous_const,
    mem_iInter.2 h⟩

/-- At interior points the four functions are negative. -/
theorem diskBound_neg_of_mem_interior {z : ℂ} (h : z ∈ interior planarDisc) (i : Option (Fin 3)) :
    diskBound i z < 0 := by
  refine (mem_planarDisc_iff.1 (interior_subset h) i).lt_of_ne fun h0 => ?_
  -- moving outwards along the ray would increase a function with value `0`
  have hd : HasDerivAt (fun t : ℝ => diskBound i (t • z)) (fderiv ℝ (diskBound i) z z) 1 :=
    HasFDerivAt.comp_hasDerivAt (l := diskBound i) (1 : ℝ)
      (by rw [one_smul]; exact ((contDiff_diskBound i).differentiable (by simp) z).hasFDerivAt)
      (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const z)
  have hmax : IsLocalMax (fun t : ℝ => diskBound i (t • z)) 1 := by
    have hc : ContinuousAt (fun t : ℝ => t • z) 1 :=
      (continuous_id.smul continuous_const).continuousAt
    filter_upwards [hc.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 h)] with t ht
    simpa [h0] using mem_planarDisc_iff.1 ht i
  have := diskBound_add_one_le_fderiv i z
  rw [h0, hmax.hasDerivAt_eq_zero hd] at this
  norm_num at this

/-- The disc is compact. -/
theorem isCompact_planarDisc : IsCompact planarDisc := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 29 / 10)).subset fun z hz =>
      mem_closedBall_zero_iff.2 hz.1)
  have e : planarDisc = ⋂ i, {w | diskBound i w ≤ 0} := by
    ext w
    simp [mem_planarDisc_iff]
  rw [e]
  exact isClosed_iInter fun i => isClosed_le (contDiff_diskBound i).continuous continuous_const

/-- The disc is convex. -/
theorem convex_planarDisc : Convex ℝ planarDisc := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun k => ?_⟩
  · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb]
      _ ≤ a * (29 / 10) + b * (29 / 10) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = 29 / 10 := by rw [← add_mul, hab, one_mul]
  · rw [mul_add, Complex.add_re, Complex.real_smul, Complex.real_smul, mul_left_comm,
      Complex.re_ofReal_mul, mul_left_comm, Complex.re_ofReal_mul]
    calc a * ((starRingEnd ℂ) (slotDir k) * x).re + b * ((starRingEnd ℂ) (slotDir k) * y).re
        ≤ a * 2 + b * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 k) ha) (mul_le_mul_of_nonneg_left (hy.2 k) hb)
      _ = 2 := by rw [← add_mul, hab, one_mul]

/-- A disc of radius less than `2` about the centre lies in the interior. -/
theorem closedBall_subset_interior_planarDisc {r : ℝ} (hr : r < 2) :
    closedBall (0 : ℂ) r ⊆ interior planarDisc := fun z hz => by
  rw [mem_closedBall_zero_iff] at hz
  refine mem_interior_planarDisc fun i => ?_
  cases i with
  | none =>
    show Complex.normSq z / (841 / 100) - 1 < 0
    rw [Complex.normSq_eq_norm_sq, sub_neg, div_lt_one (by norm_num)]
    nlinarith [norm_nonneg z]
  | some k =>
    show ((starRingEnd ℂ) (slotDir k) * z).re / 2 - 1 < 0
    have := (Complex.re_le_norm ((starRingEnd ℂ) (slotDir k) * z))
    rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul] at this
    linarith

/-- On the boundary one of the functions vanishes. -/
theorem exists_diskBound_eq_zero {z : ℂ} (hz : z ∈ frontier planarDisc) :
    z ∈ planarDisc ∧ ∃ i, diskBound i z = 0 := by
  have hzD : z ∈ planarDisc := isCompact_planarDisc.isClosed.frontier_subset hz
  refine ⟨hzD, ?_⟩
  by_contra hcon
  push Not at hcon
  exact hz.2 (mem_interior_planarDisc fun i =>
    (mem_planarDisc_iff.1 hzD i).lt_of_ne (hcon i))

/-- Where one of the functions vanishes the level function exceeds `1`. -/
theorem one_lt_diskLevel (m : ℝ) {z : ℂ} {i : Option (Fin 3)} (h : diskBound i z = 0) :
    1 < diskLevel m z := by
  classical
  rw [diskLevel, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, mul_zero, Real.exp_zero]
  refine lt_add_of_pos_right _ (Finset.sum_pos (fun j _ => Real.exp_pos _) ?_)
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

/-- The level function is smooth. -/
theorem contDiff_diskLevel (m : ℝ) : ContDiff ℝ ∞ (diskLevel m) :=
  ContDiff.sum fun i _ => (contDiff_const.mul (contDiff_diskBound i)).exp

/-- A property which holds near each point of a compact set for all large parameters holds on
the whole set for all large parameters. -/
theorem eventually_atTop_forall_mem {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {P : ℝ → X → Prop}
    (hP : ∀ y ∈ K, ∀ᶠ q : ℝ × X in atTop ×ˢ 𝓝 y, P q.1 q.2) :
    ∀ᶠ m in atTop, ∀ y ∈ K, P m y :=
  (Eventually.curry (hK.mem_prod_nhdsSet_of_forall (s := {q : ℝ × X | P q.1 q.2}) hP)).mono
    fun _ hm y hy => hm.self_of_nhdsSet y hy

/-- On a compact subset of the interior the level function is eventually below `1`. -/
theorem eventually_diskLevel_lt {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ interior planarDisc) :
    ∀ᶠ m : ℝ in atTop, ∀ z ∈ K, diskLevel m z < 1 := by
  refine eventually_atTop_forall_mem hK fun z hz => ?_
  obtain ⟨δ, hδ, hδz⟩ : ∃ δ > 0, ∀ i, diskBound i z < -δ := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => diskBound i z)
      ⟨none, Finset.mem_univ _⟩
    have h0 := diskBound_neg_of_mem_interior (hKD hz) i₀
    exact ⟨-(diskBound i₀ z) / 2, by linarith, fun i => by
      linarith [hi₀ i (Finset.mem_univ _)]⟩
  have hev : ∀ᶠ w in 𝓝 z, ∀ i, diskBound i w < -δ := eventually_all.2 fun i =>
    (contDiff_diskBound i).continuous.continuousAt.eventually (Iio_mem_nhds (hδz i))
  have hlim : Tendsto (fun m : ℝ => 4 * Real.exp (-(m * δ))) atTop (𝓝 (4 * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hδ)).const_mul 4
  have hm : ∀ᶠ m : ℝ in atTop, 0 ≤ m ∧ 4 * Real.exp (-(m * δ)) < 1 :=
    (eventually_ge_atTop 0).and (hlim.eventually (Iio_mem_nhds (by norm_num)))
  filter_upwards [hm.prod_mk hev] with q hq
  obtain ⟨⟨hm0, hm4⟩, hq2⟩ := hq
  calc diskLevel q.1 q.2 ≤ ∑ _i : Option (Fin 3), Real.exp (-(q.1 * δ)) :=
        Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 (by nlinarith [hq2 i])
    _ = 4 * Real.exp (-(q.1 * δ)) := by simp
    _ < 1 := hm4

section Pullback

variable {τ σ : ℂ → ℂ}

/-- Mutually inverse maps of the disc have mutually inverse differentials on it. -/
theorem fderiv_comp_fderiv_eq_id (hτ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ τ z)
    (hσ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ σ z) (hτD : MapsTo τ planarDisc planarDisc)
    (hστ : ∀ z ∈ planarDisc, σ (τ z) = z) {u : ℂ} (hu : u ∈ planarDisc) :
    fderiv ℝ σ (τ u) ∘L fderiv ℝ τ u = ContinuousLinearMap.id ℝ ℂ := by
  have h1 : HasFDerivWithinAt (σ ∘ τ) (fderiv ℝ σ (τ u) ∘L fderiv ℝ τ u) planarDisc u :=
    (((hσ _ (hτD hu)).differentiableAt (by simp)).hasFDerivAt.comp u
      ((hτ u hu).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (σ ∘ τ) (ContinuousLinearMap.id ℝ ℂ) planarDisc u :=
    (hasFDerivWithinAt_id u planarDisc).congr (fun z hz => hστ z hz) (hστ u hu)
  exact (uniqueDiffOn_convex convex_planarDisc
    ⟨0, closedBall_subset_interior_planarDisc (show (0 : ℝ) < 2 by norm_num)
      (mem_closedBall_self le_rfl)⟩ u hu).eq h1 h2

/-- A change of coordinates of the disc carries interior points to interior points. -/
theorem mem_interior_of_mem_interior (hτ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ τ z)
    (hσ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ σ z) (hτD : MapsTo τ planarDisc planarDisc)
    (hσD : MapsTo σ planarDisc planarDisc) (hστ : ∀ z ∈ planarDisc, σ (τ z) = z)
    (hτσ : ∀ z ∈ planarDisc, τ (σ z) = z) {u : ℂ} (hu : u ∈ interior planarDisc) :
    τ u ∈ interior planarDisc := by
  have huD := interior_subset hu
  have h1 := fderiv_comp_fderiv_eq_id hτ hσ hτD hστ huD
  have h2 : fderiv ℝ τ u ∘L fderiv ℝ σ (τ u) = ContinuousLinearMap.id ℝ ℂ := by
    have h := fderiv_comp_fderiv_eq_id hσ hτ hσD hτσ (hτD huD)
    rwa [hστ u huD] at h
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ τ u) (fderiv ℝ σ (τ u))
    (fun w => DFunLike.congr_fun h1 w) fun w => DFunLike.congr_fun h2 w
  have hs : HasStrictFDerivAt τ (e : ℂ →L[ℝ] ℂ) u := (hτ u huD).hasStrictFDerivAt (by simp)
  rw [mem_interior_iff_mem_nhds, ← hs.map_nhds_eq_of_equiv, mem_map]
  exact mem_of_superset (isOpen_interior.mem_nhds hu) fun w hw => hτD (interior_subset hw)

/-- After a change of coordinates of the disc, a function which vanishes at a boundary point
increases strictly along the ray through it. -/
theorem fderiv_diskBound_comp_pos (hτ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ τ z)
    (hσ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ σ z) (hτD : MapsTo τ planarDisc planarDisc)
    (hσD : MapsTo σ planarDisc planarDisc) (hστ : ∀ z ∈ planarDisc, σ (τ z) = z)
    (hτσ : ∀ z ∈ planarDisc, τ (σ z) = z) {u : ℂ} (hu : u ∈ planarDisc) {i : Option (Fin 3)}
    (hi : diskBound i (τ u) = 0) : 0 < fderiv ℝ (diskBound i) (τ u) (fderiv ℝ τ u u) := by
  set L := fderiv ℝ (diskBound i) (τ u) ∘L fderiv ℝ τ u with hL
  have hLd : HasFDerivAt (diskBound i ∘ τ) L u :=
    ((contDiff_diskBound i).differentiable (by simp) _).hasFDerivAt.comp u
      ((hτ u hu).differentiableAt (by simp)).hasFDerivAt
  have hball : ∀ w ∈ closedBall (0 : ℂ) 1, L (w - u) ≤ 0 := fun w hw => by
    have hwD : w ∈ planarDisc :=
      interior_subset (closedBall_subset_interior_planarDisc (by norm_num) hw)
    refine (IsLocalMaxOn.hasFDerivWithinAt_nonpos ?_ hLd.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (convex_planarDisc.segment_subset hu hwD)))
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [hi] using mem_planarDisc_iff.1 (hτD hz) i
  by_contra hcon
  rw [not_lt] at hcon
  have hz : ∀ w ∈ closedBall (0 : ℂ) 1, L w ≤ 0 := fun w hw => by
    have := hball w hw
    rw [map_sub] at this
    linarith [show L u ≤ 0 from hcon]
  have hzero : ∀ w, L w = 0 := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact map_zero L
    · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hmem : ‖w‖⁻¹ • w ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 := hz _ hmem
      have h2 := hz (-(‖w‖⁻¹ • w)) (by rwa [mem_closedBall_zero_iff, norm_neg,
        ← mem_closedBall_zero_iff])
      rw [map_neg, map_smul, smul_eq_mul] at h2
      rw [map_smul, smul_eq_mul] at h1
      have : ‖w‖⁻¹ * L w = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hn.ne')
  have h2 := fderiv_comp_fderiv_eq_id hσ hτ hσD hτσ (hτD hu)
  rw [hστ u hu] at h2
  have h3 := hzero (fderiv ℝ σ (τ u) (τ u))
  rw [hL, ContinuousLinearMap.comp_apply,
    show fderiv ℝ τ u (fderiv ℝ σ (τ u) (τ u)) = τ u from DFunLike.congr_fun h2 (τ u)] at h3
  have := diskBound_add_one_le_fderiv i (τ u)
  rw [hi, h3] at this
  norm_num at this

/-- For large parameters the pulled back level is transversal to the rays. -/
theorem eventually_radial_pos (hτ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ τ z)
    (hσ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ σ z) (hτD : MapsTo τ planarDisc planarDisc)
    (hσD : MapsTo σ planarDisc planarDisc) (hστ : ∀ z ∈ planarDisc, σ (τ z) = z)
    (hτσ : ∀ z ∈ planarDisc, τ (σ z) = z) :
    ∀ᶠ m : ℝ in atTop, ∀ u ∈ planarDisc, diskLevel m (τ u) = 1 →
      0 < fderiv ℝ (diskLevel m ∘ τ) u u := by
  set L : Option (Fin 3) → ℂ → ℝ := fun i z => fderiv ℝ (diskBound i) (τ z) (fderiv ℝ τ z z)
  refine eventually_atTop_forall_mem isCompact_planarDisc fun u hu => ?_
  classical
  have hLc : ∀ i, ContinuousAt (L i) u := fun i => by
    have h1 : ContinuousAt (fun z => fderiv ℝ (diskBound i) (τ z)) u :=
      ((contDiff_diskBound i).continuous_fderiv (by simp)).continuousAt.comp (hτ u hu).continuousAt
    exact h1.clm_apply (((hτ u hu).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_id)
  obtain ⟨δ, hδ, hact, hin⟩ : ∃ δ > 0,
      (∀ i, diskBound i (τ u) = 0 → δ < L i u) ∧
      ∀ i, diskBound i (τ u) ≠ 0 → diskBound i (τ u) < -δ := by
    set g : Option (Fin 3) → ℝ := fun i =>
      if diskBound i (τ u) = 0 then L i u else -diskBound i (τ u)
    have hg : ∀ i, 0 < g i := fun i => by
      by_cases h : diskBound i (τ u) = 0
      · simp only [g, if_pos h]
        exact fderiv_diskBound_comp_pos hτ hσ hτD hσD hστ hτσ hu h
      · simp only [g, if_neg h]
        exact neg_pos.2 ((mem_planarDisc_iff.1 (hτD hu) i).lt_of_ne h)
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ g ⟨none, Finset.mem_univ _⟩
    refine ⟨g i₀ / 2, by linarith [hg i₀], fun i h => ?_, fun i h => ?_⟩
    · have := hi₀ i (Finset.mem_univ _)
      simp only [g, if_pos h] at this ⊢
      linarith [hg i₀]
    · have := hi₀ i (Finset.mem_univ _)
      simp only [g, if_neg h] at this ⊢
      linarith [hg i₀]
  set B : ℝ := ∑ i, (|L i u| + 1)
  have hev : ∀ᶠ z in 𝓝 u, ContDiffAt ℝ 1 τ z ∧ ∀ i,
      |L i z| ≤ B ∧ (diskBound i (τ u) = 0 → δ < L i z) ∧
      (diskBound i (τ u) ≠ 0 → diskBound i (τ z) < -δ) := by
    refine (((hτ u hu).of_le (m := 1) (by simp)).eventually (by simp)).and
        (eventually_all.2 fun i => ?_)
    have hB : |L i u| < B :=
      (lt_add_one _).trans_le (Finset.single_le_sum (f := fun i => |L i u| + 1)
        (fun i _ => by positivity) (Finset.mem_univ i))
    refine ((hLc i).abs.eventually (Iic_mem_nhds hB)).and ?_
    by_cases h : diskBound i (τ u) = 0
    · filter_upwards [(hLc i).eventually (Ioi_mem_nhds (hact i h))] with z hz
        using ⟨fun _ => hz, fun h' => absurd h h'⟩
    · filter_upwards [((contDiff_diskBound i).continuous.continuousAt.comp
        (hτ u hu).continuousAt).eventually (Iio_mem_nhds (hin i h))] with z hz
        using ⟨fun h' => absurd h' h, fun _ => hz⟩
  have hlim : Tendsto (fun m : ℝ => 4 * (δ + B) * Real.exp (-(m * δ))) atTop
      (𝓝 (4 * (δ + B) * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hδ)).const_mul _
  have hm : ∀ᶠ m : ℝ in atTop, 0 < m ∧ 4 * (δ + B) * Real.exp (-(m * δ)) < δ :=
    (eventually_gt_atTop 0).and (hlim.eventually (Iio_mem_nhds (by simpa using hδ)))
  filter_upwards [hm.prod_mk hev] with q hq hlev
  obtain ⟨⟨hm0, hm1⟩, hcd, hq2⟩ := hq
  have hderiv : fderiv ℝ (diskLevel q.1 ∘ τ) q.2 q.2 =
      q.1 * ∑ i, Real.exp (q.1 * diskBound i (τ q.2)) * L i q.2 := by
    have hG : HasFDerivAt (diskLevel q.1)
        (∑ i, Real.exp (q.1 * diskBound i (τ q.2)) • q.1 • fderiv ℝ (diskBound i) (τ q.2))
        (τ q.2) := HasFDerivAt.fun_sum fun i _ =>
      (((contDiff_diskBound i).differentiable (by simp) _).hasFDerivAt.const_mul q.1).exp
    rw [(hG.comp q.2 (hcd.differentiableAt (by simp)).hasFDerivAt).fderiv, Finset.mul_sum]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, L]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hderiv]
  refine mul_pos hm0 ?_
  have hterm : ∀ i, δ * Real.exp (q.1 * diskBound i (τ q.2)) - (δ + B) * Real.exp (-(q.1 * δ)) ≤
      Real.exp (q.1 * diskBound i (τ q.2)) * L i q.2 := fun i => by
    obtain ⟨hb, hp, hn⟩ := hq2 i
    have hb0 : 0 ≤ B := (abs_nonneg _).trans hb
    have he := Real.exp_pos (q.1 * diskBound i (τ q.2))
    have he' := Real.exp_pos (-(q.1 * δ))
    by_cases h : diskBound i (τ u) = 0
    · nlinarith [hp h]
    · have hle : Real.exp (q.1 * diskBound i (τ q.2)) ≤ Real.exp (-(q.1 * δ)) :=
        Real.exp_le_exp.2 (by nlinarith [hn h])
      nlinarith [neg_abs_le (L i q.2)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    show (∑ i, Real.exp (q.1 * diskBound i (τ q.2))) = 1 from hlev] at hsum
  simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hsum
  push_cast at hsum
  linarith

/-- **Star-shaped levels before and after a change of coordinates.**  For mutually inverse changes
of coordinates `τ`, `σ` of the disc, some parameter makes the level and its pullback along `τ`
star-shaped about the centre, with the closed disc of radius `a < 2` inside both regions. -/
theorem exists_starLevel_pair (hτ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ τ z)
    (hσ : ∀ z ∈ planarDisc, ContDiffAt ℝ ∞ σ z) (hτD : MapsTo τ planarDisc planarDisc)
    (hσD : MapsTo σ planarDisc planarDisc) (hστ : ∀ z ∈ planarDisc, σ (τ z) = z)
    (hτσ : ∀ z ∈ planarDisc, τ (σ z) = z) {a : ℝ} (ha : a < 2) :
    ∃ m, StarLevel planarDisc (diskLevel m) ∧ StarLevel planarDisc (diskLevel m ∘ τ) ∧
      ∀ z ∈ closedBall (0 : ℂ) a, diskLevel m z < 1 ∧ diskLevel m (τ z) < 1 := by
  have h0 := mem_closedBall_self (x := (0 : ℂ)) (show (0 : ℝ) ≤ |a| from abs_nonneg a)
  have hint : interior planarDisc ⊇ closedBall (0 : ℂ) (max a 0) :=
    closedBall_subset_interior_planarDisc (max_lt ha two_pos)
  have hKτ : IsCompact (τ '' closedBall (0 : ℂ) (max a 0)) :=
    (isCompact_closedBall _ _).image_of_continuousOn fun z hz =>
      (hτ z (interior_subset (hint hz))).continuousAt.continuousWithinAt
  obtain ⟨m, h1, h2, h3, h4⟩ := ((eventually_diskLevel_lt (isCompact_closedBall _ _) hint).and
    ((eventually_diskLevel_lt hKτ (by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_interior_of_mem_interior hτ hσ hτD hσD hστ hτσ (hint hz))).and
    ((eventually_radial_pos (τ := id) (σ := id) (fun z _ => contDiffAt_id)
      (fun z _ => contDiffAt_id) (mapsTo_id _) (mapsTo_id _) (fun _ _ => rfl) fun _ _ => rfl).and
    (eventually_radial_pos hτ hσ hτD hσD hστ hτσ)))).exists
  have hz0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (max a 0) := mem_closedBall_self (le_max_right _ _)
  refine ⟨m, ⟨isCompact_planarDisc, convex_planarDisc, hint hz0,
      fun z _ => (contDiff_diskLevel m).contDiffAt, h1 0 hz0, fun z hz => ?_,
      fun z hz hG => h3 z hz hG⟩,
    ⟨isCompact_planarDisc, convex_planarDisc, hint hz0,
      fun z hz => (contDiff_diskLevel m).contDiffAt.comp z (hτ z hz),
      h2 _ (mem_image_of_mem τ hz0), fun z hz => ?_, h4⟩,
    fun z hz => ?_⟩
  · obtain ⟨-, i, hi⟩ := exists_diskBound_eq_zero hz
    exact one_lt_diskLevel m hi
  · have hzD := isCompact_planarDisc.isClosed.frontier_subset hz
    have hτz : τ z ∈ frontier planarDisc := ⟨subset_closure (hτD hzD), fun hi => hz.2 (by
      have := mem_interior_of_mem_interior hσ hτ hσD hτD hτσ hστ hi
      rwa [hστ z hzD] at this)⟩
    obtain ⟨-, i, hi⟩ := exists_diskBound_eq_zero hτz
    exact one_lt_diskLevel m hi
  · have hz' := closedBall_subset_closedBall (le_max_left a 0) hz
    exact ⟨h1 z hz', h2 _ (mem_image_of_mem τ hz')⟩

end Pullback

end Clasper
