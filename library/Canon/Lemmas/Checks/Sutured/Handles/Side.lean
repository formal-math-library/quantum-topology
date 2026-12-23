/-
One side of the surface of a balanced diagram is a product with two-handles.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Handle

/-!
# One side of the surface

From the level zero the trajectories run to the top or into the side of a handle.  So what lies
above the level outside the handles is the product of the level and an interval, and the handles are
attached to its upper end.

## Main definitions

* `Checks.Handles.IsSideProduct u g h G`: the product of the level and the unit interval.

## Main results

* `Checks.Handles.IsHandles.exists_product`: it exists.
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Topology

noncomputable section

namespace Checks.Handles

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {d : ℕ} {b : Fin d → M}
  {c : Fin d → Plane × ℝ → M} {r : ℝ} {τ : M → ℝ} {h : Fin d → Plane × ℝ → M}

/-- The handles without their sides. -/
def openPart (h : Fin d → Plane × ℝ → M) : Set M := ⋃ j, h j '' {q | q ∈ solid ∧ ‖q.1‖ < 1}

/-- The sides of the handles. -/
def sides (h : Fin d → Plane × ℝ → M) : Set M := ⋃ j, h j '' {q | q ∈ solid ∧ ‖q.1‖ = 1}

/-- The map `G` is the product of the level zero and the unit interval, laid along the trajectories.
Its image is what lies above the level outside the open parts of the handles, and its upper end
consists of the points on the sides of the handles or at the top. -/
structure IsSideProduct (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (h : Fin d → Plane × ℝ → M)
    (G : M × ℝ → M) : Prop where
  continuousOn : ContinuousOn G ({x | g x = 0} ×ˢ Icc 0 1)
  injOn : InjOn G ({x | g x = 0} ×ˢ Icc 0 1)
  image_eq : G '' ({x | g x = 0} ×ˢ Icc 0 1) = {y | 0 ≤ g y ∧ y ∉ openPart h}
  start : ∀ x, g x = 0 → G (x, 0) = x
  end_iff : ∀ x s, g x = 0 → s ∈ Icc (0 : ℝ) 1 → (G (x, s) ∈ sides h ∪ {y | g y = 1} ↔ s = 1)
  reaches : ∀ x s, g x = 0 → s ∈ Icc (0 : ℝ) 1 → ∃ t, 0 ≤ t ∧ CurveReaches u x t (G (x, s))

theorem isCompact_solid : IsCompact solid := by
  have h1 : solid = closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext p
    simp [solid, abs_le]
  rw [h1]
  exact (isCompact_closedBall 0 1).prod isCompact_Icc

namespace IsHandles

variable (hs : IsSide u g b) (hH : IsHandles u g b c r τ h)

include hs hH

/-- The handles lie above the level zero. -/
theorem handle_pos {j : Fin d} {p : Plane × ℝ} (hp : p ∈ solid) : 0 < g (h j p) := by
  obtain ⟨hr0, hr1⟩ := hH.radius
  obtain ⟨v, s⟩ := p
  rcases abs_le_half_or hp.2 with h1 | ⟨σ, l, hσ, hl, e⟩
  · rw [hH.low j v s hp.1 h1]
    refine hH.pos j _ ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
      nlinarith [show ‖v‖ ≤ 1 from hp.1, norm_nonneg v]
    · rw [abs_mul, abs_two]
      linarith [show |s| ≤ 1 from hp.2]
  · obtain rfl : s = _ := e
    have hl' := Ioc_subset_Icc_self hl
    have h1 := norm_exit_le hr0.le hp.1 hl'
    exact (hH.pos j ((r * (1 + l) / 2) • v, σ) ⟨h1.trans (hr1.trans one_le_two),
      hσ.le.trans one_le_two⟩).trans_le (hs.le (mul_nonneg hl.1.le (hH.top j _ σ hσ h1).1.le)
        (hH.high j v σ l hp.1 hσ hl'))

theorem isOpen_openPart : IsOpen (openPart h) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
  exact mem_of_superset (hH.image_mem_nhds hs hp.1 hp.2) (subset_iUnion_of_subset j subset_rfl)

/-- Trajectories stay in the open parts. -/
theorem mem_openPart {j : Fin d} {p : Plane × ℝ} {t : ℝ} {y : M} (hp : p ∈ solid) (ht : 0 < t)
    (hy : CurveReaches u (h j p) t y) : y ∈ openPart h := by
  obtain ⟨q, hq, hq1, rfl⟩ := hH.forward hs hp ht hy
  exact mem_iUnion.2 ⟨j, q, ⟨hq, hq1⟩, rfl⟩

omit hs [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
theorem isClosed_sides : IsClosed (sides h) := by
  refine isClosed_iUnion_of_finite fun j => (IsCompact.image_of_continuousOn ?_
    ((hH.continuous_handle j).mono fun q hq => hq.1)).isClosed
  exact isCompact_solid.inter_right (isClosed_eq continuous_fst.norm continuous_const)

omit hs [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
theorem isClosed_handles : IsClosed (⋃ j, h j '' solid) :=
  isClosed_iUnion_of_finite fun j =>
    (isCompact_solid.image_of_continuousOn (hH.continuous_handle j)).isClosed

omit hs [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The saddles lie in the open parts. -/
theorem zero_mem_openPart (j : Fin d) : b j ∈ openPart h := by
  refine mem_iUnion.2 ⟨j, (0, 0), ⟨by simp [solid], by simp⟩, ?_⟩
  rw [hH.low j 0 0 (by simp) (by simp), smul_zero, mul_zero]
  exact hH.zero j

/-- Trajectories from the level zero run to the top or into the side of a handle. -/
theorem exists_stop {x : M} (hx : g x = 0) :
    ∃ t, 0 ≤ t ∧ ∃ y ∈ (sides h ∪ {y | g y = 1}) ∩ (openPart h)ᶜ, CurveReaches u x t y := by
  have hopen := hH.isOpen_openPart hs
  have hxN : x ∉ openPart h := fun hx' => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx'
    exact (hH.handle_pos hs hp.1).ne' hx
  -- the trajectory reaches the top outside the open parts, or it enters them
  have hcase : (∃ t y, 0 ≤ t ∧ g y = 1 ∧ y ∉ openPart h ∧ CurveReaches u x t y) ∨
      ∃ t y, 0 ≤ t ∧ y ∈ openPart h ∧ CurveReaches u x t y := by
    rcases hs.reaches_or_endless x with ⟨t, y, ht, hy, hxy⟩ | hall
    · by_cases hyo : y ∈ openPart h
      exacts [Or.inr ⟨t, y, ht, hyo, hxy⟩, Or.inl ⟨t, y, ht, hy, hyo, hxy⟩]
    · have hu : u x ≠ 0 := fun h0 => by
        obtain ⟨j, rfl⟩ := (hs.zero_iff x hx.ge).1 h0
        exact (hs.pos j).ne' hx
      obtain ⟨p, hp, hlt, C, hC, rfl, hlim⟩ := hs.exists_runsInto hall hu
      obtain ⟨j, rfl⟩ := (hs.zero_iff p (hx.symm.trans_lt hlt).le).1 hp
      obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (hopen.eventually_mem
        (hH.zero_mem_openPart j))).and (eventually_ge_atTop 0)).exists
      exact Or.inr ⟨t, C t, ht0, ht, by
        simpa using CurveReaches.of_curve hC ordConnected_Ici self_mem_Ici (mem_Ici.2 ht0)⟩
  rcases hcase with ⟨t, y, ht, hy, hyo, hxy⟩ | ⟨T, y, hT, hy, C, hC, rfl, rfl⟩
  · exact ⟨t, ht, y, ⟨Or.inr hy, hyo⟩, hxy⟩
  -- the last point outside
  rw [uIcc_of_le hT] at hC
  obtain ⟨t, ⟨ht, htN⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    (hC.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl)
      inter_subset_left).exists_isGreatest ⟨0, left_mem_Icc.2 hT, hxN⟩
  have htT : t < T := ht.2.lt_of_ne fun e => htN (e ▸ hy)
  have hmem : C t ∈ ⋃ j, h j '' solid := by
    have hIoo : Ioo t T ∈ 𝓝[>] t := Ioo_mem_nhdsGT htT
    refine hH.isClosed_handles.mem_of_tendsto (f := C) (b := 𝓝[>] t) ?_
      (mem_of_superset hIoo fun s hs' => ?_)
    · exact (hC.continuousOn t ht).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset hIoo fun s hs' => ⟨ht.1.trans hs'.1.le, hs'.2.le⟩))
    · have h1 : C s ∈ openPart h := by_contra fun hn =>
        (hmax ⟨⟨ht.1.trans hs'.1.le, hs'.2.le⟩, hn⟩).not_gt hs'.1
      obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨j, q, hq.1, he⟩
  obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hmem
  have hq1 : ‖q.1‖ = 1 := le_antisymm hq.1 (not_lt.1 fun hlt =>
    htN (mem_iUnion.2 ⟨j, q, ⟨hq, hlt⟩, he⟩))
  exact ⟨t, ht.1, C t, ⟨Or.inl (mem_iUnion.2 ⟨j, q, ⟨hq, hq1⟩, he⟩), htN⟩, by
    simpa using CurveReaches.of_curve hC ordConnected_Icc (left_mem_Icc.2 hT) ht⟩

/-- Trajectories above the level zero and outside the open parts come from the level zero. -/
theorem exists_start {y : M} (hy : 0 ≤ g y) (hyo : y ∉ openPart h) :
    ∃ x t, g x = 0 ∧ 0 ≤ t ∧ CurveReaches u x t y := by
  have hlow : ∀ {z : M} {t : ℝ}, g z ≤ 0 → 0 ≤ t → CurveReaches (fun q => -u q) y t z →
      ∃ x t, g x = 0 ∧ 0 ≤ t ∧ CurveReaches u x t y := fun {z t} hz ht hyz => by
    have h1 : CurveReaches u z t y := by simpa using hyz.neg.symm
    obtain ⟨x, s, hs', hx, -, hxy⟩ := exists_level hs.continuous ht h1 ⟨hz, hy⟩
    exact ⟨x, t - s, hx, sub_nonneg.2 hs'.2, hxy⟩
  rcases hs.neg.reaches_or_endless y with ⟨t, z, ht, hz, hyz⟩ | hall
  · exact hlow (by linarith) ht hyz
  have hu : -u y ≠ 0 := fun h0 => by
    obtain ⟨j, rfl⟩ := (hs.zero_iff y hy).1 (neg_eq_zero.1 h0)
    exact hyo (hH.zero_mem_openPart j)
  obtain ⟨p, hp, -, C, hC, rfl, hlim⟩ := hs.neg.exists_runsInto hall hu
  have hcurve : ∀ t, 0 ≤ t → CurveReaches (fun q => -u q) (C 0) t (C t) := fun t ht => by
    simpa using CurveReaches.of_curve hC ordConnected_Ici self_mem_Ici (mem_Ici.2 ht)
  rcases lt_or_ge (g p) 0 with hneg | hpos
  · obtain ⟨t, ht, ht0⟩ := ((((hs.continuous.tendsto p).comp hlim).eventually
      (eventually_lt_nhds hneg)).and (eventually_ge_atTop 0)).exists
    exact hlow (le_of_lt ht) ht0 (hcurve t ht0)
  · obtain ⟨j, rfl⟩ := (hs.zero_iff p hpos).1 (neg_eq_zero.1 hp)
    obtain ⟨t, ht, ht0⟩ := ((hlim.eventually ((hH.isOpen_openPart hs).eventually_mem
      (hH.zero_mem_openPart j))).and (eventually_gt_atTop 0)).exists
    obtain ⟨k, q, hq, he⟩ := mem_iUnion.1 ht
    refine absurd (hH.mem_openPart hs (j := k) hq.1 ht0 ?_) hyo
    rw [he]
    simpa using (hcurve t ht0.le).neg.symm

/-- **The product exists.** -/
theorem exists_product : ∃ G, IsSideProduct u g h G := by
  have hopen := hH.isOpen_openPart hs
  have hstop : ∀ z ∈ sides h ∪ {y | g y = 1}, ∀ y ∈ (openPart h)ᶜ, ∀ t, 0 < t →
      ¬ CurveReaches u z t y := by
    rintro z (hz | hz) y hy t ht hzy
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hz
      exact hy (hH.mem_openPart hs hq.1 ht hzy)
    · exact hs.top hz ht hzy
  have hback : ∀ x y t, 0 ≤ t → CurveReaches u x t y → y ∈ (openPart h)ᶜ → x ∈ (openPart h)ᶜ := by
    intro x y t ht hxy hy hx
    rcases ht.eq_or_lt with rfl | ht
    · obtain ⟨C, -, rfl, rfl⟩ := hxy
      exact hy hx
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact hy (hH.mem_openPart hs hq.1 ht hxy)
  obtain ⟨T, hTc, hT⟩ := exists_stopTime (K := {x | g x = 0}) (N := (openPart h)ᶜ)
    (F := sides h ∪ {y | g y = 1}) hs.smooth hopen.isClosed_compl
    (hH.isClosed_sides.union (isClosed_eq hs.continuous continuous_const)) hback hstop
    fun x hx => hH.exists_stop hs hx
  have hT0 : ∀ x, g x = 0 → 0 < T x := fun x hx => by
    obtain ⟨h1, y, hy, hxy⟩ := hT x hx
    refine h1.lt_of_ne fun e => ?_
    rw [← e] at hxy
    obtain ⟨C, -, h2, h3⟩ := hxy
    obtain rfl : x = y := h2.symm.trans h3
    rcases hy.1 with h4 | h4
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 h4
      exact (hH.handle_pos hs hq.1).ne' hx
    · exact one_ne_zero (h4.symm.trans hx)
  obtain ⟨G, hGc, hG⟩ := exists_flowMap hs.smooth (X := M × ℝ) (A := {x | g x = 0} ×ˢ Icc 0 1)
    (x := Prod.fst) (t := fun p => p.2 * T p.1) continuousOn_fst
    (continuousOn_snd.mul (hTc.comp continuousOn_fst fun p hp => hp.1)) fun p hp => by
      obtain ⟨h1, y, -, hy⟩ := hT p.1 hp.1
      obtain ⟨z, hz, -⟩ := exists_curveReaches_mid hy (s := p.2 * T p.1) (by
        rw [uIcc_of_le h1]
        exact ⟨mul_nonneg hp.2.1 h1, mul_le_of_le_one_left h1 hp.2.2⟩)
      exact ⟨z, hz⟩
  have hG1 : ∀ x, g x = 0 → G (x, 1) ∈ (sides h ∪ {y | g y = 1}) ∩ (openPart h)ᶜ := fun x hx => by
    obtain ⟨-, y, hy, hxy⟩ := hT x hx
    have h1 := hG (x, 1) ⟨hx, right_mem_Icc.2 zero_le_one⟩
    rw [one_mul] at h1
    rwa [h1.eq hs.smooth hxy]
  have hend : ∀ x, g x = 0 → CurveReaches u x (T x) (G (x, 1)) := fun x hx => by
    simpa using hG (x, 1) ⟨hx, right_mem_Icc.2 zero_le_one⟩
  have hrest : ∀ x s, g x = 0 → s ∈ Icc (0 : ℝ) 1 →
      CurveReaches u (G (x, s)) (T x - s * T x) (G (x, 1)) := fun x s hx hs' =>
    curveReaches_between hs.smooth (hG (x, s) ⟨hx, hs'⟩) (hend x hx)
  have hsame : ∀ x x' t, g x = 0 → g x' = 0 → CurveReaches u x t x' → t ≤ 0 := by
    intro x x' t hx hx' hxx
    by_contra ht
    refine (hs.lt x x' t (not_le.1 ht) hxx fun h0 => ?_).ne (hx.trans hx'.symm)
    obtain ⟨j, rfl⟩ := (hs.zero_iff x hx.ge).1 h0
    exact (hs.pos j).ne' hx
  refine ⟨G, hGc, ?_, ?_, fun x hx => ?_, fun x s hx hs' => ⟨fun h1 => ?_, ?_⟩,
    fun x s hx hs' => ⟨s * T x, mul_nonneg hs'.1 (hT0 x hx).le, hG (x, s) ⟨hx, hs'⟩⟩⟩
  · rintro ⟨x, s⟩ ⟨hx, hs1⟩ ⟨x', s'⟩ ⟨hx', hs2⟩ he
    have hx : g x = 0 := hx
    have hx' : g x' = 0 := hx'
    have h1 := hG (x, s) ⟨hx, hs1⟩
    have h2 := hG (x', s') ⟨hx', hs2⟩
    rw [← he] at h2
    have h3 := curveReaches_between hs.smooth h1.symm h2.symm
    have h4 : -(s' * T x') - -(s * T x) = 0 :=
      le_antisymm (hsame _ _ _ hx hx' h3) (neg_nonpos.1 (hsame _ _ _ hx' hx h3.symm))
    rw [h4] at h3
    obtain ⟨C, -, h5, h6⟩ := h3
    obtain rfl : x = x' := h5.symm.trans h6
    rw [mul_right_cancel₀ (hT0 x hx).ne' (show s * T x = s' * T x by linarith)]
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨⟨x, s⟩, ⟨hx, hs'⟩, rfl⟩
      have hx : g x = 0 := hx
      exact ⟨hx.ge.trans (hs.le (mul_nonneg hs'.1 (hT0 x hx).le) (hG (x, s) ⟨hx, hs'⟩)),
        hback _ _ _ (sub_nonneg.2 (mul_le_of_le_one_left (hT0 x hx).le hs'.2))
          (hrest x s hx hs') (hG1 x hx).2⟩
    · obtain ⟨x, t, hx, ht, hxy⟩ := hH.exists_start hs hy.1 hy.2
      have htT : t ≤ T x := not_lt.1 fun hlt => hstop _ (hG1 x hx).1 y hy.2 _ (sub_pos.2 hlt)
        (curveReaches_between hs.smooth (hend x hx) hxy)
      have hs' : t / T x ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht (hT0 x hx).le, div_le_one_of_le₀ htT (hT0 x hx).le⟩
      have h1 := hG (x, t / T x) ⟨hx, hs'⟩
      rw [div_mul_cancel₀ t (hT0 x hx).ne'] at h1
      exact ⟨(x, t / T x), ⟨hx, hs'⟩, h1.eq hs.smooth hxy⟩
  · obtain ⟨C, -, h1, h2⟩ := hG (x, 0) ⟨hx, left_mem_Icc.2 zero_le_one⟩
    rw [zero_mul] at h2
    exact h2.symm.trans h1
  · by_contra hne
    have := hs'.2.lt_of_ne hne
    exact hstop _ h1 _ (hG1 x hx).2 _ (by nlinarith [hT0 x hx]) (hrest x s hx hs')
  · rintro rfl
    exact (hG1 x hx).1

end IsHandles

end Checks.Handles

end
