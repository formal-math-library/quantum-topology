/-
Small widths for the five families with the auxiliary one.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxQuadruple
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxWindows

/-!
# Small widths with the auxiliary family

A frame is generic for the auxiliary family when the lower circles avoid the finitely many places
of the coarse picture near which that family meets an upper one and which are not avoided already:
two phases in each tunnel and a point of the meridian.  Then for small `ε` the lower circles meet
the auxiliary family once in each window and nowhere else, and none of its common points with the
upper families.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.IsAuxGeneric`: the genericity.
* `FloerAnalysis.Surgery.TriangleFrame.IsAuxSmall`: the position of the five families.
* `FloerAnalysis.Surgery.TriangleFrame.auxPlaces`: the places to avoid.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.isAuxGeneric_of_disjoint`: the genericity from the places.
* `FloerAnalysis.Surgery.TriangleFrame.mem_auxSystem_upper`: the common points.
* `FloerAnalysis.Surgery.TriangleFrame.exists_isAuxSmall_of_farData`: small widths exist.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The frame is generic for the auxiliary family: the lower circles miss the cores at the phases
at which the wave of that family agrees with the middle or the third wave, and the meridian at
the point to which the far common point with the middle curve tends. -/
structure IsAuxGeneric : Prop where
  /-- The phases. -/
  phases : ∀ i s, Real.cos s + Real.sin s = 0 ∨ Real.cos s + 2 * Real.sin (s - π / 3) = 0 →
    F.band i (s, 0) ∉ circleSet F.lower
  /-- The far point. -/
  far : F.torus (0, middleStep (1 / 8) (19 / 40)) ∉ circleSet F.lower

/-- The width `ε` is small also for the auxiliary family: it misses `K`, the lower circles meet it
once in each window and only there, and they miss its common points with the upper families. -/
structure IsAuxSmall (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
    (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1) : Prop where
  /-- The width is small for the upper families. -/
  isSmall : F.IsSmall Q K circ lo hi ch q hε hε'
  /-- The auxiliary family misses `K`. -/
  aux_disjoint : Disjoint K (circleSet (F.auxSystem hε hε'))
  /-- Every window has one crossing with the auxiliary family. -/
  aux_once : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
    MeetsOnce (F.lower (circ p)) (F.auxSystem hε hε') (lo p) (hi p)
  /-- There are no others. -/
  aux_outside : ∀ k θ, F.lower k (Circle.exp θ) ∈ circleSet (F.auxSystem hε hε') →
    ∃ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem, circ p = k ∧
      ∃ s ∈ Ioo (lo p) (hi p), Circle.exp s = Circle.exp θ
  /-- The common points with the upper families are off the lower circles. -/
  aux_upper : Disjoint (circleSet F.lower)
    (circleSet (F.auxSystem hε hε') ∩ F.upperSet hε hε')

/-- In bands and coordinates of the torus, the finitely many places that the lower circles avoid
in a frame that is generic for the auxiliary family. -/
def auxPlaces (G : Fin t → ℝ × ℝ → S) (A : ℝ × ℝ → S) : Set S :=
  insert (A (0, middleStep (1 / 8) (19 / 40))) <| range fun x : Fin t × Fin 2 × Fin 2 =>
    G x.1 (![3 * π / 4, Real.arctan (√3 - 1)] x.2.1 + (x.2.2 : ℕ) * π, 0)

/-- Lower circles off these places make the frame generic. -/
theorem isAuxGeneric_of_disjoint
    (h : ∀ k, Disjoint (range (F.lower k)) (auxPlaces F.band F.torus)) : F.IsAuxGeneric := by
  have hoff : ∀ p ∈ auxPlaces F.band F.torus, p ∉ circleSet F.lower := fun p hp hl =>
    let ⟨k, hk⟩ := mem_iUnion.1 hl
    disjoint_left.1 (h k) hk hp
  refine ⟨fun i s hs => ?_, hoff _ (mem_insert _ _)⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 2,
      Real.sin (s - ![3 * π / 4, Real.arctan (√3 - 1)] j) = 0 := by
    rcases hs with hs | hs
    · refine ⟨0, ?_⟩
      show Real.sin (s - 3 * π / 4) = 0
      rw [Real.sin_sub, show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination -(√2 / 2) * hs
    · refine ⟨1, ?_⟩
      show Real.sin (s - Real.arctan (√3 - 1)) = 0
      rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hs
      rw [Real.sin_sub]
      have htan := Real.tan_arctan (√3 - 1)
      rw [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos _).ne'] at htan
      rw [htan]
      linear_combination Real.cos (Real.arctan (√3 - 1)) * hs
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hj
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  all_goals
    subst hm
    push_cast at hk
  · rw [show s = ![3 * π / 4, Real.arctan (√3 - 1)] j + ((0 : Fin 2) : ℕ) * π + m * (2 * π) by
      simp; linarith, (F.isBand i).periodic_int]
    exact hoff _ (mem_insert_of_mem _ ⟨(i, j, 0), rfl⟩)
  · rw [show s = ![3 * π / 4, Real.arctan (√3 - 1)] j + ((1 : Fin 2) : ℕ) * π + m * (2 * π) by
      simp; linarith, (F.isBand i).periodic_int]
    exact hoff _ (mem_insert_of_mem _ ⟨(i, j, 1), rfl⟩)

section Points

variable {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)

include hr in
/-- **The common points of the auxiliary family and the upper ones**: in the tunnels at three
pairs of phases, on the torus in the square about the origin or at the far point. -/
theorem mem_auxSystem_upper {p : S}
    (h : p ∈ circleSet (F.auxSystem hε (by linarith)) ∩ F.upperSet hε (by linarith)) :
    (∃ i s, (Real.cos s = 0 ∨ Real.cos s + Real.sin s = 0 ∨
        Real.cos s + 2 * Real.sin (s - π / 3) = 0) ∧ p = F.band i (s, -(ε * Real.cos s))) ∨
      (∃ x : ℝ × ℝ, |x.1| ≤ ε ∧ |x.2| ≤ ε ∧ p = F.torus x) ∨
      p = F.squeezedTorus ε (33 / 40, 19 / 40) := by
  have hε1 : ε < 1 := by linarith
  obtain ⟨hd, hu⟩ := h
  obtain ⟨hβT, hδT, hγT⟩ := F.range_torus_subset hε hε1.le hr
  rw [circleSet_auxSystem] at hd
  rcases hd with hd | hd
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hd
    refine Or.inl ⟨i, s, ?_, rfl⟩
    have hx : |-(ε * Real.cos s)| < 1 := (abs_auxGraph_le hε s).trans_lt hε1
    rw [upperSet, circleSet_meridianSystem, circleSet_middleSystem,
      circleSet_longitudeSystem] at hu
    rcases hu with (hu | hu) | hu
    · have e := (F.band_mem_iff i (h := fun _ => 0) (fun _ => rfl) (fun _ => by simp) hβT
        (x := (s, -(ε * Real.cos s))) hx).1 hu
      exact Or.inl ((mul_eq_zero.1 (neg_eq_zero.1 e)).resolve_left hε.ne')
    · have e := (F.band_mem_iff i (h := fun s => ε * Real.sin s) (fun s => by simp)
        (abs_middleGraph_lt hε hε1) hγT (x := (s, -(ε * Real.cos s))) hx).1 hu
      exact Or.inr (Or.inl ((mul_eq_zero.1 (show ε * (Real.cos s + Real.sin s) = 0 by
        simp only at e; linarith)).resolve_left hε.ne'))
    · have e := (F.band_mem_iff i (h := fun s => 2 * ε * Real.sin (s - π / 3)) (fun s => by
        simp only
        rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi])
        (abs_longitudeGraph_lt hε hε2) hδT (x := (s, -(ε * Real.cos s))) hx).1 hu
      exact Or.inr (Or.inr ((mul_eq_zero.1
        (show ε * (Real.cos s + 2 * Real.sin (s - π / 3)) = 0 by
          simp only at e; linarith)).resolve_left hε.ne'))
  · right
    obtain ⟨y, hy, rfl⟩ := (F.range_auxTorus_subset hε hε1.le (r := F.radius) (by linarith)) hd
    obtain ⟨v, hv⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) y.1
    obtain ⟨v', hv'⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) y.2
    have e : squeezePair ε (v, v') = y := Prod.ext hv hv'
    have hp : squeezePair ε (v, v') ∈ cross F.radius := e ▸ hy
    have he : F.squeezedTorus ε (v, v') = F.torus y := congrArg F.torus e
    rw [← he] at hd hu ⊢
    obtain ⟨a, ha⟩ := (F.squeezedTorus_mem_auxSystem_iff hε hε1 hr hp).1 (by
      rw [circleSet_auxSystem]; exact Or.inr hd)
    simp only at ha
    have small : ∀ (x : ℝ × ℝ) (m n : ℤ), |x.1| < 3 / 8 → |x.2| < 3 / 8 →
        v = x.1 + m → v' = x.2 + n →
        ∃ z : ℝ × ℝ, |z.1| ≤ ε ∧ |z.2| ≤ ε ∧ F.squeezedTorus ε (v, v') = F.torus z := by
      intro x m n h₁ h₂ hm hn
      refine ⟨(ε * x.1, ε * x.2), ?_, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos hε]
        nlinarith
      · rw [abs_mul, abs_of_pos hε]
        nlinarith
      · rw [hm, hn, F.squeezedTorus_periodic (ε := ε) x]
        simp only [squeezedTorus, squeezePair]
        rw [squeeze_eighth_of_abs_lt (m := 0) (by simpa using h₁),
          squeeze_eighth_of_abs_lt (m := 0) (by simpa using h₂)]
        simp
    rcases hu with (hu | hu) | hu
    · obtain ⟨b, hb⟩ := (F.squeezedTorus_mem_meridianSystem_iff hε hε1.le hp).1 hu
      exact Or.inl (small (0, -(7 / 20)) b (b - a) (by norm_num) (by norm_num [abs_lt])
        (by simpa using hb) (by push_cast; simp only at hb; linarith))
    · obtain ⟨b, hb⟩ := (F.squeezedTorus_mem_middleSystem_iff hε hε1.le hr hp).1 hu
      simp only at hb
      rcases Int.even_or_odd' (a + b) with ⟨k, hk | hk⟩
      · have hk' : (a : ℝ) + b = 2 * k := by exact_mod_cast hk
        exact Or.inl (small (13 / 40, -(1 / 40)) k (k - a) (by norm_num [abs_lt])
          (by norm_num [abs_lt]) (by simp only; linarith) (by push_cast; linarith))
      · have hk' : (a : ℝ) + b = 2 * k + 1 := by exact_mod_cast hk
        refine Or.inr ?_
        rw [← F.squeezedTorus_periodic (ε := ε) ((33 / 40 : ℝ), (19 / 40 : ℝ)) k (k - a)]
        congr 2
        · linarith
        · push_cast; linarith
    · obtain ⟨b, hb⟩ := (F.squeezedTorus_mem_longitudeSystem_iff hε hε2 hp).1 hu
      exact Or.inl (small (7 / 20, 0) (a + b) b (by norm_num [abs_lt]) (by norm_num)
        (by push_cast; simp only at hb; linarith) (by simpa using hb))

end Points

/-- The auxiliary family is thin. -/
theorem auxSystem_subset {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    circleSet (F.auxSystem hε hε') ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ 2 * ε}) ∪ F.torus '' cross (2 * ε) := by
  rw [circleSet_auxSystem]
  exact union_subset_union (iUnion_mono fun i => range_subset_iff.2 fun s =>
      ⟨(s, _), (abs_auxGraph_le hε s).trans (by linarith), rfl⟩)
    (F.range_auxTorus_subset hε hε' (by linarith))

variable [RiemannSurface S] [CompactSpace S]

omit [CompactSpace S] in
/-- **For small widths the common points with the upper families are off the lower circles.** -/
theorem exists_disjoint_aux_upper (hF : F.IsAuxGeneric) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      Disjoint (circleSet F.lower) (circleSet (F.auxSystem hε hε') ∩ F.upperSet hε hε') := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have hac : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  set P : Set ℝ := Icc 0 (2 * π) ∩ {s | Real.cos s = 0 ∨ Real.cos s + Real.sin s = 0 ∨
    Real.cos s + 2 * Real.sin (s - π / 3) = 0} with hP
  have hPc : IsCompact P := isCompact_Icc.inter_right
    ((isClosed_eq (by fun_prop) (by fun_prop)).union
      ((isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))))
  have hband : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ∀ s ∈ P,
      F.band i (s, -(ε * Real.cos s)) ∉ circleSet F.lower := by
    refine eventually_all.2 fun i => hPc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun z : ℝ × ℝ => F.band i (z.2, -(z.1 * Real.cos z.2)) :=
      (F.isBand i).contMDiff.continuous.comp (by fun_prop)
    refine hc.continuousAt.preimage_mem_nhds (hac.isOpen_compl.mem_nhds ?_)
    simp only [mem_compl_iff, zero_mul, neg_zero]
    rcases hs.2 with h | h
    · exact F.lower_avoids_phases i s (Or.inr (Or.inl h))
    · exact hF.phases i s h
  have hfar : ∀ᶠ ε in 𝓝 (0 : ℝ), F.squeezedTorus ε (33 / 40, 19 / 40) ∉ circleSet F.lower := by
    have h33 : squeeze (1 / 8) 0 (33 / 40) = (1 : ℝ) := by
      rw [squeeze_eighth_of_abs_lt (m := 1) (by norm_num [abs_lt])]
      simp
    have h19 : squeeze (1 / 8) 0 (19 / 40) = middleStep (1 / 8) (19 / 40) := by
      simp [squeeze, Int.fract, show ⌊(19 / 40 : ℝ)⌋ = 0 from Int.floor_eq_iff.2 (by norm_num)]
    have hsq : Continuous fun ε : ℝ => squeezePair ε (33 / 40, 19 / 40) := by
      simp only [squeezePair, squeeze]
      fun_prop
    have e : squeezePair 0 (33 / 40, 19 / 40) = ((1 : ℝ), middleStep (1 / 8) (19 / 40)) :=
      Prod.ext h33 h19
    have hc : ContinuousAt (fun ε : ℝ => F.squeezedTorus ε (33 / 40, 19 / 40)) 0 :=
      ContinuousAt.comp (g := F.torus) (F.torus_isLocalDiffeomorphAt _ (by
        rw [e]
        exact mem_cross.2 (Or.inl ⟨1, by simpa using F.radius_pos⟩))).contMDiffAt.continuousAt
        hsq.continuousAt
    refine hc.preimage_mem_nhds (hac.isOpen_compl.mem_nhds ?_)
    rw [mem_compl_iff, squeezedTorus, e]
    have := F.torus_periodic ((0 : ℝ), middleStep (1 / 8) (19 / 40)) 1 0
    simp only [Int.cast_one, zero_add, Int.cast_zero, add_zero] at this
    rw [this]
    exact hF.far
  obtain ⟨ε₁, hε₁, hsmall⟩ := Metric.eventually_nhds_iff.1 (hband.and hfar)
  refine ⟨min ε₁ (min F.radius (1 / 2)), lt_min hε₁ (lt_min F.radius_pos (by norm_num)),
    fun ε hε hε' hlt => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨hb, hf⟩ := hsmall (y := ε) (by simpa [abs_of_pos hε] using hlt.1)
  rw [disjoint_left]
  intro p hp hmem
  rcases F.mem_auxSystem_upper hε hlt.2.2 hlt.2.1.le hmem with
    ⟨i, s, hs, rfl⟩ | ⟨x, h₁, h₂, rfl⟩ | rfl
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, s + m * (2 * π) ∈ Icc 0 (2 * π) := by
      refine ⟨-⌊s / (2 * π)⌋, ?_⟩
      have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (s / (2 * π)))
      have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (s / (2 * π)))
      constructor <;> push_cast <;> linarith
    refine hb i (s + m * (2 * π)) ⟨hm, ?_⟩ ?_
    · simp only [mem_ofPred_eq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        add_sub_right_comm]
      exact hs
    · rwa [Real.cos_add_int_mul_two_pi, (F.isBand i).periodic_int]
  · exact F.lower_avoids x (h₁.trans hlt.2.1.le) (h₂.trans hlt.2.1.le) hp
  · exact hf hp

omit [CompactSpace S] in
/-- **Small widths are small for the five families**, for given far data. -/
theorem exists_isAuxSmall_of_farData (hF : F.IsAuxGeneric) {Q K : Set S}
    {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      F.IsSmall Q K circ lo hi ch q hε hε' → F.IsAuxSmall Q K circ lo hi ch q hε hε' := by
  classical
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨ε₃, hε₃, hupper⟩ := F.exists_disjoint_aux_upper hF
  set Z := circleSet F.lower ∩ circleSet F.coarseSystem with hZ
  have hfin : Z.Finite := by
    rw [hZ, circleSet_coarseSystem, inter_union_distrib_left]
    exact (finite_curves_inter ha F.isCurveFamily_meridianSystem F.crosses_lower_axes.1).union
      (finite_curves_inter ha F.isCurveFamily_coreLongitude F.crosses_lower_axes.2)
  -- one window
  have hlocal : ∀ p ∈ Z, ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε < 1 / 2), ε ≤ F.radius → ε < ε₀ →
        Disjoint C (circleSet (F.auxSystem hε (hε'.le.trans (by norm_num)))) →
        MeetsOnce (F.lower (circ p)) (F.auxSystem hε (hε'.le.trans (by norm_num))) (lo p)
          (hi p) := by
    intro p hp
    obtain ⟨-, θ₀, hθ, hθp⟩ := hfar.window p hp
    have honly : ∀ θ ∈ Icc (lo p) (hi p),
        F.lower (circ p) (Circle.exp θ) ∈ circleSet F.coarseSystem → θ = θ₀ :=
      fun θ hθ' h => window_only hfar hp (Ioo_subset_Icc_self hθ) hθp hθ' h
    have hpa : p ∈ circleSet F.lower := hp.1
    have hp2 := hp.2
    rw [circleSet_coarseSystem, circleSet_meridianSystem, circleSet_coreLongitude] at hp2
    rcases (show p ∈ (⋃ i, range fun s => F.band i (s, 0)) ∨
        (p ∈ range fun v => F.torus (0, v)) ∨ (p ∈ range fun u => F.torus (u, 0)) by
      rcases hp2 with (h | h) | (h | h)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]) with h | ⟨v, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact F.exists_meetsOnce_aux_core hθ (hθp.trans hs.symm) honly
    · exact F.exists_meetsOnce_aux_meridian hθ hθp (F.ne_intCast_of_meridian hpa) honly
    · exact F.exists_meetsOnce_aux_longitude hθ hθp (F.ne_intCast_of_longitude hpa) honly
  choose! C hC hCA ε₁ hε₁ hgood using hlocal
  -- the rest of the lower circles
  set O : Fin (t + 1) → Set ℝ := fun k =>
    ⋃ p ∈ {p ∈ Z | circ p = k}, ⋃ m : ℤ, Ioo (lo p + m * (2 * π)) (hi p + m * (2 * π))
  set R : Set S := ⋃ k, (fun θ => F.lower k (Circle.exp θ)) '' (Icc 0 (2 * π) \ O k) with hR
  have hRc : IsCompact R := isCompact_iUnion fun k =>
    (isCompact_Icc.diff (isOpen_biUnion fun p _ => isOpen_iUnion fun m => isOpen_Ioo)).image
      (ha.contMDiff k).continuous
  have hRA : Disjoint R (circleSet F.coarseSystem) := by
    rw [disjoint_left]
    intro x hx hxA
    obtain ⟨k, θ, ⟨-, hθO⟩, rfl⟩ := mem_iUnion.1 hx
    set p := F.lower k (Circle.exp θ) with hpdef
    have hp : p ∈ Z := ⟨mem_iUnion.2 ⟨_, _, rfl⟩, hxA⟩
    obtain ⟨-, θ', hθ', hθp⟩ := hfar.window p hp
    have hck : circ p = k := by
      by_contra hne
      exact disjoint_left.1 (ha.disjoint hne) ⟨_, hθp⟩ ⟨_, rfl⟩
    rw [hck] at hθp
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ha.injective _ hθp)
    refine hθO (mem_iUnion₂.2 ⟨p, ⟨hp, hck⟩, mem_iUnion.2 ⟨-m, ?_, ?_⟩⟩) <;> push_cast
    · linarith [hθ'.1]
    · linarith [hθ'.2]
  obtain ⟨δ, hδ, hδr, hδ1, hdisj⟩ := F.exists_disjoint_thin
    ((hfar.isCompact.union hRc).union (hfin.isCompact_biUnion fun p hp => hC p hp))
    (((hfar.disjoint).union_left hRA).union_left (disjoint_iUnion₂_left.2 fun p hp => hCA p hp))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ / 2 ∧ ε < 1 / 4 ∧ ε < F.radius ∧ ε < ε₃ ∧
      ∀ p ∈ Z, ε < ε₁ p := by
    have hsm : ∀ {c : ℝ}, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := fun hc =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
    exact (hsm (half_pos hδ)).and ((hsm (by norm_num)).and ((hsm F.radius_pos).and
      (((hsm hε₃).and (hfin.eventually_all.2 fun p hp => hsm (hε₁ p hp))))))
  obtain ⟨ε₀, ⟨hεδ, hε4, hεR, hεU, hεp⟩, hε₀⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ε₀, hε₀, fun ε hε hε' hlt hs => ?_⟩
  have hthin : circleSet (F.auxSystem hε hε') ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ δ}) ∪ F.torus '' cross δ :=
    (F.auxSystem_subset hε hε').trans (union_subset_union
      (iUnion_mono fun i => image_mono fun p (hp : |p.2| ≤ 2 * ε) =>
        show |p.2| ≤ δ by linarith)
      (image_mono fun x hx => mem_cross.2 ((mem_cross.1 hx).imp
        (fun ⟨m, h⟩ => ⟨m, h.trans (by linarith)⟩) fun ⟨m, h⟩ => ⟨m, h.trans (by linarith)⟩)))
  refine ⟨hs,
    (hdisj.mono_left (subset_union_of_subset_left subset_union_left _)).mono_right hthin,
    fun p hp => hgood p hp ε hε (by linarith) (by linarith) (hlt.trans (hεp p hp))
      ((hdisj.mono_left (subset_union_of_subset_right (subset_biUnion_of_mem hp) _)).mono_right
        hthin),
    fun k θ hθ => ?_, hupper ε hε hε' (hlt.trans hεU)⟩
  obtain ⟨φ, hφ, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos θ
  have hO : φ ∈ O k := by
    by_contra hn
    refine disjoint_left.1 hdisj (Or.inl (Or.inr ?_)) (hthin hθ)
    exact mem_iUnion.2 ⟨k, φ, ⟨Ico_subset_Icc_self hφ, hn⟩, by rw [he]⟩
  obtain ⟨p, ⟨hp, hck⟩, hm⟩ := mem_iUnion₂.1 hO
  obtain ⟨m, hm⟩ := mem_iUnion.1 hm
  exact ⟨p, hp, hck, φ - m * (2 * π), ⟨by linarith [hm.1], by linarith [hm.2]⟩,
    (Circle.periodic_exp.sub_int_mul_eq m).trans he.symm⟩

variable {F} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

omit [CompactSpace S] in
/-- The lower circles cross the auxiliary family transversally. -/
theorem IsAuxSmall.crosses_lower (h : F.IsAuxSmall Q K circ lo hi ch q hε hε') :
    Crosses F.lower (F.auxSystem hε hε') := by
  have h2 := h.isSmall.lt_half
  refine crosses_of_meetsOnce (Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_auxSystem hε (by linarith) h.isSmall.le_radius)
    (F.disjoint_auxSystem hε (by linarith) h.isSmall.le_radius)) fun k θ hθ => ?_
  obtain ⟨p, hp, rfl, s, hs, he⟩ := h.aux_outside k θ hθ
  exact ⟨_, _, s, Ioo_subset_Icc_self hs, he, h.aux_once p hp⟩

end FloerAnalysis.Surgery.TriangleFrame
