/-
Thin families meet the lower circles in the windows of the coarse picture.
-/
import Canon.Lemmas.FloerAnalysis.HS.FarData
import Canon.Lemmas.FloerAnalysis.SURG.TriangleLocal

/-!
# The windows of the surgery triangle

The lower circles with the coarse picture have far data.  For small `ε` the thin families miss its
compact set and meet every lower circle only in the windows: the middle family once in each, the
third family once in those of the cores and the longitude and never in those of the meridian.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.IsThin`: this position of the thin families.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_coarseFarData`: the far data.
* `FloerAnalysis.Surgery.TriangleFrame.exists_isThin`: small `ε` are thin.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The lower circles meet the longitude only off the origin. -/
theorem ne_intCast_of_longitude {u : ℝ} (h : F.torus (u, 0) ∈ circleSet F.lower) (m : ℤ) :
    u ≠ m := by
  rintro rfl
  refine F.lower_avoids (0, 0) (by simp [F.radius_pos.le]) (by simp [F.radius_pos.le]) ?_
  rw [← F.torus_periodic (0, 0) m 0]
  simpa using h

/-- The lower circles meet the meridian only off the origin. -/
theorem ne_intCast_of_meridian {v : ℝ} (h : F.torus (0, v) ∈ circleSet F.lower) (m : ℤ) :
    v ≠ m := by
  rintro rfl
  refine F.lower_avoids (0, 0) (by simp [F.radius_pos.le]) (by simp [F.radius_pos.le]) ?_
  rw [← F.torus_periodic (0, 0) 0 m]
  simpa using h

/-- A point of a core is off the meridian and the longitude. -/
theorem band_notMem_axes (i : Fin t) (s : ℝ) :
    F.band i (s, 0) ∉ range (graphCircle F.meridianChart 0) ∧
      F.band i (s, 0) ∉ range (graphCircle F.longitudeChart 0) := by
  rw [range_meridian, range_longitude]
  exact ⟨fun ⟨v, hv⟩ => F.band_ne_torus i (s, 0) (by simp) _ (F.meridian_mem_cross v) hv.symm,
    fun ⟨u, hu⟩ => F.band_ne_torus i (s, 0) (by simp) _ (F.longitude_mem_cross u) hu.symm⟩

/-- The crossings of the lower circles with the meridian are off the longitude. -/
theorem notMem_longitude {p : S} (hp : p ∈ circleSet F.lower ∩ circleSet F.meridianSystem) :
    p ∉ range (graphCircle F.longitudeChart 0) := by
  rw [circleSet_meridianSystem] at hp
  rcases hp.2 with h | ⟨v, rfl⟩
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact (F.band_notMem_axes i s).2
  · rw [range_longitude]
    rintro ⟨u, hu⟩
    obtain ⟨⟨m, hm⟩, -⟩ :=
      F.torus_injective _ (F.longitude_mem_cross u) _ (F.meridian_mem_cross v) hu
    simp only at hm
    refine F.ne_intCast_of_longitude (u := u) ?_ m (by linarith)
    show F.torus (u, 0) ∈ circleSet F.lower
    rw [show F.torus (u, 0) = F.torus (0, v) from hu]
    exact hp.1

/-- The crossings of the lower circles with the longitude are off the meridian. -/
theorem notMem_meridian {p : S} (hp : p ∈ circleSet F.lower ∩ circleSet F.coreLongitude) :
    p ∉ range (graphCircle F.meridianChart 0) := by
  intro hm
  refine F.notMem_longitude (p := p) ⟨hp.1, ?_⟩ ?_
  · rw [circleSet_meridianSystem, ← range_meridian]
    exact Or.inr hm
  · rw [circleSet_coreLongitude, ← range_longitude] at hp
    refine hp.2.resolve_left fun h => ?_
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact (F.band_notMem_axes i s).1 hm

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- The longitude repeats with the period. -/
theorem periodic_longitude :
    Periodic (fun s => F.longitudeChart (s, (0 : ℝ → ℝ) s)) (2 * Real.pi) :=
  F.periodic_longitudeChart (h := fun _ => 0) fun _ => ⟨0, by simp⟩

/-- The longitude is an embedded circle. -/
theorem isSmoothEmbedding_longitude :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle F.longitudeChart 0) :=
  F.isSmoothEmbedding_longitudeChart (h := fun _ => 0) contDiff_const (fun _ => ⟨0, by simp⟩)
    F.longitude_mem_cross

/-- The cores and the longitude are a family of curves. -/
theorem isCurveFamily_coreLongitude : IsCurveFamily F.coreLongitude :=
  Diag.isCurveFamily_of_isSmoothEmbedding (fun k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [coreLongitude, Fin.snoc_last]
      exact F.isSmoothEmbedding_longitude
    | cast i =>
      simp only [coreLongitude, Fin.snoc_castSucc]
      exact (F.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp)
    (F.disjoint_snoc (fun _ _ => ⟨(_, 0), by simp, rfl⟩)
      fun u => ⟨(Complex.arg (u : ℂ) / (2 * Real.pi), 0), F.longitude_mem_cross _, rfl⟩)

/-- The cores and the meridian are a family of curves. -/
theorem isCurveFamily_meridianSystem : IsCurveFamily F.meridianSystem :=
  Diag.isCurveFamily_of_isSmoothEmbedding F.isSmoothEmbedding_meridianSystem
    F.disjoint_meridianSystem

omit [RiemannSurface S] in
/-- A translation by integers does not change the differential of the coordinates. -/
theorem bandDeriv_torus_translate {x y : ℝ × ℝ} (hx : x ∈ cross F.radius) (m n : ℤ)
    (hy : y = (x.1 + m, x.2 + n)) :
    Isotopy.bandDeriv F.torus y = Isotopy.bandDeriv F.torus x := by
  subst hy
  have hT : HasFDerivAt (fun z : ℝ × ℝ => (z.1 + (m : ℝ), z.2 + (n : ℝ)))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
    (hasFDerivAt_id x).add_const ((m : ℝ), (n : ℝ))
  have hmem : ((x.1 + m, x.2 + n) : ℝ × ℝ) ∈ cross F.radius :=
    mem_cross.2 ((mem_cross.1 hx).imp (fun ⟨k, h⟩ => ⟨k + m, by push_cast; simpa using h⟩)
      fun ⟨k, h⟩ => ⟨k + n, by push_cast; simpa using h⟩)
  refine ContinuousLinearMap.ext fun v => ?_
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.torus ∘ fun z => (z.1 + (m : ℝ), z.2 + (n : ℝ))) x v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (x.1 + m, x.2 + n)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => (z.1 + (m : ℝ), z.2 + (n : ℝ))) x v) :=
    mfderiv_comp_apply x ((F.torus_isLocalDiffeomorphAt _ hmem).mdifferentiableAt (by simp))
      hT.differentiableAt.mdifferentiableAt v
  rw [hT.hasMFDerivAt.mfderiv,
    show (F.torus ∘ fun z => (z.1 + (m : ℝ), z.2 + (n : ℝ))) = F.torus from
      funext fun z => F.torus_periodic z m n] at h
  exact h.symm

/-- The velocity of a circle that runs as a graph of height zero. -/
theorem velocity_graphCircle_zero {G : ℝ × ℝ → S}
    (hper : Periodic (fun s => G (s, (0 : ℝ → ℝ) s)) (2 * Real.pi))
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => graphCircle G 0 (Circle.exp θ)) {s : ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, 0)) :
    velocity (graphCircle G 0) (Circle.exp s) =
      Isotopy.bandDeriv G (s, 0) ((1 : ℝ), (0 : ℝ)) := by
  rw [← RegionIndex.curveVelocity_comp_exp hc s]
  exact curveVelocity_comp (q := fun u => (u, (0 : ℝ))) hG
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ (0 : ℝ)))
    (Eventually.of_forall fun u => circleDescent_exp hper u)

/-- The lower circles cross the cores, the meridian and the longitude transversally. -/
theorem crosses_lower_axes :
    Crosses F.lower F.meridianSystem ∧ Crosses F.lower F.coreLongitude := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have core : ∀ (i : Fin t) (k : Fin (t + 1)) (θ φ : ℝ),
      F.lower k (Circle.exp θ) = graphCircle (F.band i) 0 (Circle.exp φ) →
      (conj (velocity (F.lower k) (Circle.exp θ)) *
        velocity (graphCircle (F.band i) 0) (Circle.exp φ)).im ≠ 0 := by
    intro i k θ φ h
    have hper := (F.isBand i).periodic_graph (h := 0) fun _ => rfl
    rw [graphCircle, circleDescent_exp hper] at h
    rw [velocity_graphCircle_zero hper (by
        have := (F.isCurveFamily_meridianSystem).contMDiff (Fin.castSucc i)
        simpa only [meridianSystem, Fin.snoc_castSucc] using this)
      (((F.isBand i).contMDiff _).mdifferentiableAt (by simp)), im_conj_mul_eq_signedArea,
      ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k)]
    exact F.lower_transverse_core k θ i φ h
  constructor <;> intro k j s u h <;>
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s <;> obtain ⟨φ, rfl⟩ := Circle.exp_surjective u <;>
    induction j using Fin.lastCases with
    | cast i =>
      simp only [meridianSystem, coreLongitude, Fin.snoc_castSucc] at h ⊢
      exact core i k θ φ h
    | last => ?_
  · have hc := (F.isCurveFamily_meridianSystem).contMDiff (Fin.last t)
    simp only [meridianSystem, Fin.snoc_last] at h hc ⊢
    rw [graphCircle, circleDescent_exp F.periodic_meridianChart] at h
    rw [velocity_graphCircle_zero F.periodic_meridianChart hc
      ((F.isLocalDiffeomorphAt_meridianChart (F.meridian_mem_cross _)).mdifferentiableAt (by simp)),
      im_conj_mul_eq_signedArea, ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k)]
    have hd := F.mfderiv_meridianChart (φ / (2 * Real.pi))
    rw [div_mul_cancel₀ φ Real.two_pi_pos.ne'] at hd
    rw [show Isotopy.bandDeriv F.meridianChart (φ, 0) ((1 : ℝ), (0 : ℝ)) = _ from hd]
    exact (signedArea_smul_right _ _ _).trans_ne (mul_ne_zero (inv_ne_zero Real.two_pi_pos.ne')
      (F.lower_transverse_meridian k θ (φ / (2 * Real.pi)) h))
  · have hper := F.periodic_longitude
    have hc := (F.isCurveFamily_coreLongitude).contMDiff (Fin.last t)
    simp only [coreLongitude, Fin.snoc_last] at h hc ⊢
    rw [graphCircle, circleDescent_exp hper] at h
    rw [velocity_graphCircle_zero hper hc
      ((F.isLocalDiffeomorphAt_longitudeChart (F.longitude_mem_cross _)).mdifferentiableAt
        (by simp)),
      im_conj_mul_eq_signedArea, ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k)]
    have hd := F.mfderiv_longitudeChart (φ / (2 * Real.pi))
    rw [div_mul_cancel₀ φ Real.two_pi_pos.ne'] at hd
    rw [show Isotopy.bandDeriv F.longitudeChart (φ, 0) ((1 : ℝ), (0 : ℝ)) = _ from hd]
    exact (signedArea_smul_right _ _ _).trans_ne (mul_ne_zero (inv_ne_zero Real.two_pi_pos.ne')
      (F.lower_transverse_longitude k θ (φ / (2 * Real.pi)) h))

/-- Meridian and longitude cross transversally. -/
theorem crosses_meridian_longitude (j : Fin (t + 1)) (s u : Circle)
    (h : F.meridianSystem j s = graphCircle F.longitudeChart 0 u) :
    (conj (velocity (F.meridianSystem j) s) * velocity (graphCircle F.longitudeChart 0) u).im ≠ 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
  induction j using Fin.lastCases with
  | cast i =>
    have hper := (F.isBand i).periodic_graph (h := 0) fun _ => rfl
    simp only [meridianSystem, Fin.snoc_castSucc] at h
    rw [show graphCircle (F.band i) 0 (Circle.exp θ) = F.band i (θ, 0) from
      circleDescent_exp hper θ] at h
    exact absurd ⟨_, h.symm⟩ (F.band_notMem_axes i θ).2
  | last =>
    have hper := F.periodic_longitude
    have hc := (F.isCurveFamily_meridianSystem).contMDiff (Fin.last t)
    have hc' := (F.isCurveFamily_coreLongitude).contMDiff (Fin.last t)
    simp only [meridianSystem, Fin.snoc_last] at h hc ⊢
    simp only [coreLongitude, Fin.snoc_last] at hc'
    rw [graphCircle, circleDescent_exp F.periodic_meridianChart, graphCircle,
      circleDescent_exp hper] at h
    set v := θ / (2 * Real.pi) with hv
    set w := φ / (2 * Real.pi) with hw
    change F.torus (0, v) = F.torus (w, 0) at h
    obtain ⟨⟨m, hm⟩, n, hn⟩ :=
      F.torus_injective _ (F.meridian_mem_cross v) _ (F.longitude_mem_cross w) h
    simp only at hm hn
    have hd := F.mfderiv_meridianChart v
    have hd' := F.mfderiv_longitudeChart w
    rw [div_mul_cancel₀ θ Real.two_pi_pos.ne'] at hd
    rw [div_mul_cancel₀ φ Real.two_pi_pos.ne'] at hd'
    rw [velocity_graphCircle_zero F.periodic_meridianChart hc
        ((F.isLocalDiffeomorphAt_meridianChart (F.meridian_mem_cross _)).mdifferentiableAt
          (by simp)),
      velocity_graphCircle_zero hper hc'
        ((F.isLocalDiffeomorphAt_longitudeChart (F.longitude_mem_cross _)).mdifferentiableAt
          (by simp)), im_conj_mul_eq_signedArea,
      show Isotopy.bandDeriv F.meridianChart (θ, 0) ((1 : ℝ), (0 : ℝ)) = _ from hd,
      show Isotopy.bandDeriv F.longitudeChart (φ, 0) ((1 : ℝ), (0 : ℝ)) = _ from hd']
    -- both velocities are read at the same point through one translation
    have key : Isotopy.bandDeriv F.torus (w, 0) = Isotopy.bandDeriv F.torus (0, v) :=
      F.bandDeriv_torus_translate (F.meridian_mem_cross v) (-m) (-n) (by
        ext <;> simp <;> linarith)
    show signedArea ((2 * Real.pi)⁻¹ • Isotopy.bandDeriv F.torus (0, v) ((0 : ℝ), (1 : ℝ)))
      ((2 * Real.pi)⁻¹ • Isotopy.bandDeriv F.torus (w, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0
    rw [key, ← map_smul, ← map_smul, Isotopy.signedArea_map]
    refine mul_ne_zero ?_ (Isotopy.signedArea_unit_ne_zero
      ((F.torus_isLocalDiffeomorphAt _ (F.meridian_mem_cross v)).bijective_mfderiv (by simp)).1)
    simp

variable [CompactSpace S]

/-- **Finitely many points meet every coarse region**, with given finitely many ones. -/
theorem exists_finite_meets_coarse {W : Set S} (hW : W.Finite)
    (hWoff : Disjoint W (circleSet F.lower ∪ circleSet F.coarseSystem)) :
    ∃ B : Set S, B.Finite ∧ W ⊆ B ∧ Disjoint B (circleSet F.lower ∪ circleSet F.coarseSystem) ∧
      ∀ x ∉ circleSet F.lower ∪ circleSet F.coarseSystem, ∃ z ∈ B,
        z ∈ connectedComponentIn (circleSet F.lower ∪ circleSet F.coarseSystem)ᶜ x := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have hLc : IsClosed (range (graphCircle F.longitudeChart 0)) :=
    (isCompact_range F.isSmoothEmbedding_longitude.isEmbedding.continuous).isClosed
  have hMc : IsClosed (range (graphCircle F.meridianChart 0)) :=
    (isCompact_range F.isSmoothEmbedding_meridianChart.isEmbedding.continuous).isClosed
  have hac : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  have hcoarse : circleSet F.coarseSystem =
      circleSet F.meridianSystem ∪ range (graphCircle F.longitudeChart 0) := circleSet_snoc _ _
  have hlon : circleSet F.coarseSystem ⊆
      circleSet F.coreLongitude ∪ range (graphCircle F.meridianChart 0) := by
    rw [circleSet_coarseSystem, circleSet_meridianSystem, range_meridian]
    rintro y ((hy | hy) | hy)
    · exact Or.inl (by rw [circleSet_coreLongitude]; exact Or.inl hy)
    · exact Or.inr hy
    · exact Or.inl hy
  refine Diag.exists_finite_meets_compl (fun p => ?_) hW hWoff
  by_cases hpL : p ∈ range (graphCircle F.longitudeChart 0)
  · by_cases hpM : p ∈ range (graphCircle F.meridianChart 0)
    · have hpa : p ∉ circleSet F.lower := by
        intro hpa
        refine F.notMem_longitude ⟨hpa, ?_⟩ hpL
        rw [circleSet_meridianSystem, ← range_meridian]
        exact Or.inr hpM
      refine Diag.exists_preconnected_cover_of_eventually F.isCurveFamily_meridianSystem
        (b := fun _ : Fin 1 => graphCircle F.longitudeChart 0)
        (Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => F.isSmoothEmbedding_longitude)
          fun i j hij => absurd (Subsingleton.elim i j) hij)
        (fun i _ s u h => F.crosses_meridian_longitude i s u h) ?_
      filter_upwards [hac.isOpen_compl.mem_nhds hpa] with y hy hyC
      rw [hcoarse] at hyC
      rcases hyC with h | h | h
      · exact absurd h hy
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.2 ⟨0, h⟩)
    · refine Diag.exists_preconnected_cover_of_eventually ha F.isCurveFamily_coreLongitude
        F.crosses_lower_axes.2 ?_
      filter_upwards [hMc.isOpen_compl.mem_nhds hpM] with y hy hyC
      exact hyC.imp id fun h => (hlon h).resolve_right hy
  · refine Diag.exists_preconnected_cover_of_eventually ha F.isCurveFamily_meridianSystem
      F.crosses_lower_axes.1 ?_
    filter_upwards [hLc.isOpen_compl.mem_nhds hpL] with y hy hyC
    exact hyC.imp id fun h => (hcoarse ▸ h).resolve_right hy

/-- **Far data of the coarse picture**, with given finitely many points among the far ones. -/
theorem exists_coarseFarData {E : Set S} (hE : E.Finite)
    (hEoff : E ⊆ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) :
    ∃ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      E ⊆ Q ∧ HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have hLc : IsClosed (range (graphCircle F.longitudeChart 0)) :=
    (isCompact_range F.isSmoothEmbedding_longitude.isEmbedding.continuous).isClosed
  have hMc : IsClosed (range (graphCircle F.meridianChart 0)) :=
    (isCompact_range F.isSmoothEmbedding_meridianChart.isEmbedding.continuous).isClosed
  have hac : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  have hcoarse : circleSet F.coarseSystem =
      circleSet F.meridianSystem ∪ range (graphCircle F.longitudeChart 0) := circleSet_snoc _ _
  have hlon : circleSet F.coarseSystem ⊆
      circleSet F.coreLongitude ∪ range (graphCircle F.meridianChart 0) := by
    rw [circleSet_coarseSystem, circleSet_meridianSystem, range_meridian]
    rintro y ((hy | hy) | hy)
    · exact Or.inl (by rw [circleSet_coreLongitude]; exact Or.inl hy)
    · exact Or.inr hy
    · exact Or.inl hy
  refine HS.exists_farData_union (κ := Bool)
    (c := fun b => cond b F.meridianSystem F.coreLongitude) ha
    (fun b => by cases b <;> [exact F.isCurveFamily_coreLongitude;
      exact F.isCurveFamily_meridianSystem])
    (fun b => by cases b <;> [exact F.crosses_lower_axes.2; exact F.crosses_lower_axes.1])
    (by rw [circleSet_coarseSystem, union_eq_iUnion]; exact iUnion_congr fun b => by cases b <;> rfl) ?_ ?_ hE hEoff
  · intro b p hp
    cases b
    · filter_upwards [hMc.isOpen_compl.mem_nhds (F.notMem_meridian hp)] with y hy hyb
      exact (hlon hyb).resolve_right hy
    · filter_upwards [hLc.isOpen_compl.mem_nhds (F.notMem_longitude hp)] with y hy hyb
      exact (hcoarse ▸ hyb).resolve_right hy
  · intro W hW hWoff
    exact F.exists_finite_meets_coarse hW hWoff

/-- The thin families of width `ε` miss `K`, and the lower circles meet them only in the windows:
the middle family once in each, the third family once in those of the cores and the longitude and
never in those of the meridian. -/
structure IsThin (K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1) : Prop where
  /-- The middle family misses `K`. -/
  middle_disjoint : Disjoint K (circleSet (F.middleSystem hε hε'))
  /-- The third family misses `K`. -/
  longitude_disjoint : Disjoint K (circleSet (F.longitudeSystem ε))
  /-- Every window has one crossing with the middle family. -/
  middle_once : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
    MeetsOnce (F.lower (circ p)) (F.middleSystem hε hε') (lo p) (hi p)
  /-- Every window of a core or of the longitude has one crossing with the third family. -/
  longitude_once : ∀ p ∈ circleSet F.lower ∩ circleSet F.coreLongitude,
    MeetsOnce (F.lower (circ p)) (F.longitudeSystem ε) (lo p) (hi p)
  /-- The windows of the meridian have none. -/
  longitude_never : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
    p ∉ circleSet F.coreLongitude → ∀ θ ∈ Icc (lo p) (hi p),
      F.lower (circ p) (Circle.exp θ) ∉ circleSet (F.longitudeSystem ε)
  /-- There are no crossings outside the windows. -/
  outside : ∀ k θ, F.lower k (Circle.exp θ) ∈
      circleSet (F.middleSystem hε hε') ∪ circleSet (F.longitudeSystem ε) →
    ∃ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem, circ p = k ∧
      ∃ s ∈ Ioo (lo p) (hi p), Circle.exp s = Circle.exp θ

variable {F} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

omit [CompactSpace S] in
/-- In its window a lower circle meets the coarse picture only at the crossing. -/
theorem window_only (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q) {p : S}
    (hp : p ∈ circleSet F.lower ∩ circleSet F.coarseSystem) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Icc (lo p) (hi p)) (h₀ : F.lower (circ p) (Circle.exp θ₀) = p) {θ : ℝ}
    (hθ : θ ∈ Icc (lo p) (hi p))
    (hmem : F.lower (circ p) (Circle.exp θ) ∈ circleSet F.coarseSystem) : θ = θ₀ := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  set p' := F.lower (circ p) (Circle.exp θ) with hp'
  have hp'' : p' ∈ circleSet F.lower ∩ circleSet F.coarseSystem :=
    ⟨mem_iUnion.2 ⟨_, _, rfl⟩, hmem⟩
  obtain ⟨-, θ', hθ', hθp'⟩ := hfar.window p' hp''
  have hck : circ p' = circ p := by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) ⟨_, hθp'⟩ ⟨_, rfl⟩
  rw [hck] at hθp'
  have heq : p' = p := hfar.separated p' hp'' p hp hck θ' (Ioo_subset_Icc_self hθ') θ hθ
    (ha.injective _ hθp')
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ha.injective _ (heq.trans h₀.symm))
  have hlen := (hfar.window p hp).1
  have a : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hθ.2, hθ₀.1]
  have b : (-1 : ℝ) * (2 * Real.pi) < m * (2 * Real.pi) := by linarith [hθ.1, hθ₀.2]
  have a' : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right a Real.two_pi_pos.le
  have b' : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right b Real.two_pi_pos.le
  rw [show m = 0 by omega] at hm
  simpa using hm

omit [CompactSpace S] in
/-- **Small `ε` are thin.** -/
theorem exists_isThin (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q) :
    ∃ ε₀ > 0, ε₀ ≤ F.radius ∧ ε₀ ≤ 1 / 4 ∧ ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      F.IsThin K circ lo hi hε hε' := by
  classical
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  set Z := circleSet F.lower ∩ circleSet F.coarseSystem with hZ
  have hfin : Z.Finite := by
    rw [hZ, circleSet_coarseSystem, inter_union_distrib_left]
    exact (finite_curves_inter ha F.isCurveFamily_meridianSystem F.crosses_lower_axes.1).union
      (finite_curves_inter ha F.isCurveFamily_coreLongitude F.crosses_lower_axes.2)
  -- one window
  have hlocal : ∀ p ∈ Z, ∃ C : Set S, IsCompact C ∧ Disjoint C (circleSet F.coarseSystem) ∧
      ∃ ε₀ > 0, ε₀ ≤ F.radius ∧ ε₀ ≤ 1 / 4 ∧ ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
        Disjoint C (circleSet (F.middleSystem hε hε') ∪ circleSet (F.longitudeSystem ε)) →
        MeetsOnce (F.lower (circ p)) (F.middleSystem hε hε') (lo p) (hi p) ∧
          (p ∈ circleSet F.coreLongitude →
            MeetsOnce (F.lower (circ p)) (F.longitudeSystem ε) (lo p) (hi p)) ∧
          (p ∉ circleSet F.coreLongitude → ∀ θ ∈ Icc (lo p) (hi p),
            F.lower (circ p) (Circle.exp θ) ∉ circleSet (F.longitudeSystem ε)) := by
    intro p hp
    obtain ⟨-, θ₀, hθ, hθp⟩ := hfar.window p hp
    have honly : ∀ θ ∈ Icc (lo p) (hi p),
        F.lower (circ p) (Circle.exp θ) ∈ circleSet F.coarseSystem → θ = θ₀ :=
      fun θ hθ' h => window_only hfar hp (Ioo_subset_Icc_self hθ) hθp hθ' h
    have hpa : p ∈ circleSet F.lower := hp.1
    have hp2 := hp.2
    rw [circleSet_coarseSystem, circleSet_meridianSystem, circleSet_coreLongitude] at hp2
    have hcl : ∀ x, x ∈ circleSet F.coreLongitude ↔
        x ∈ (⋃ i, range fun s => F.band i (s, 0)) ∨ x ∈ range fun u => F.torus (u, 0) := by
      intro x
      rw [circleSet_coreLongitude]
      rfl
    have pack : ∀ {ε₁ : ℝ}, 0 < ε₁ →
        0 < min ε₁ (min F.radius (1 / 4)) ∧ min ε₁ (min F.radius (1 / 4)) ≤ F.radius ∧
          min ε₁ (min F.radius (1 / 4)) ≤ 1 / 4 := fun h =>
      ⟨lt_min h (lt_min F.radius_pos (by norm_num)),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    rcases (show p ∈ (⋃ i, range fun s => F.band i (s, 0)) ∨
        (p ∈ range fun v => F.torus (0, v)) ∨ (p ∈ range fun u => F.torus (u, 0)) by
      rcases hp2 with (h | h) | (h | h)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]) with h | ⟨v, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      obtain ⟨C, hC, hCA, ε₁, hε₁, hsmall⟩ :=
        F.exists_meetsOnce_core hθ (hθp.trans hs.symm) honly
      refine ⟨C, hC, hCA, _, (pack hε₁).1, (pack hε₁).2.1, (pack hε₁).2.2,
        fun ε hε hε' hlt hdis => ?_⟩
      simp only [lt_min_iff] at hlt
      obtain ⟨h1, h2⟩ := hsmall ε hε (by linarith) hlt.2.1.le hlt.1
      rw [disjoint_union_right] at hdis
      exact ⟨h1 hdis.1, fun _ => h2 hdis.2, fun hn => absurd ((hcl _).2 (Or.inl h)) hn⟩
    · obtain ⟨C, hC, hCA, ε₁, hε₁, hsmall⟩ :=
        F.exists_meetsOnce_meridian hθ hθp (F.ne_intCast_of_meridian hpa) honly
      obtain ⟨C', hC', hCA', hsmall'⟩ :=
        F.exists_disjoint_meridian hθp (F.ne_intCast_of_meridian hpa) honly
      refine ⟨C ∪ C', hC.union hC', hCA.union_left hCA', _, (pack hε₁).1, (pack hε₁).2.1,
        (pack hε₁).2.2, fun ε hε hε' hlt hdis => ?_⟩
      simp only [lt_min_iff] at hlt
      simp only [disjoint_union_left, disjoint_union_right] at hdis
      refine ⟨hsmall ε hε (by linarith) hlt.2.1.le hlt.1 hdis.1.1, fun hcore => ?_,
        fun _ => hsmall' ε hε hlt.2.2.le hdis.2.2⟩
      refine absurd ?_ (F.notMem_meridian ⟨hpa, hcore⟩)
      rw [range_meridian]
      exact ⟨v, rfl⟩
    · obtain ⟨C, hC, hCA, ε₁, hε₁, hsmall⟩ :=
        F.exists_meetsOnce_longitude hθ hθp (F.ne_intCast_of_longitude hpa) honly
      refine ⟨C, hC, hCA, _, (pack hε₁).1, (pack hε₁).2.1, (pack hε₁).2.2,
        fun ε hε hε' hlt hdis => ?_⟩
      simp only [lt_min_iff] at hlt
      obtain ⟨h1, h2⟩ := hsmall ε hε (by linarith) hlt.2.1.le hlt.1
      rw [disjoint_union_right] at hdis
      exact ⟨h1 hdis.1, fun _ => h2 hdis.2,
        fun hn => absurd ((hcl _).2 (Or.inr ⟨u, rfl⟩)) hn⟩
  choose! C hC hCA ε₁ hε₁ hεr hεq hgood using hlocal
  -- the rest of the lower circles
  set O : Fin (t + 1) → Set ℝ := fun k =>
    ⋃ p ∈ {p ∈ Z | circ p = k}, ⋃ m : ℤ, Ioo (lo p + m * (2 * Real.pi)) (hi p + m * (2 * Real.pi))
  set R : Set S := ⋃ k, (fun θ => F.lower k (Circle.exp θ)) '' (Icc 0 (2 * Real.pi) \ O k) with hR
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
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ / 2 ∧ ε < 1 / 4 ∧ ε < F.radius ∧ ∀ p ∈ Z, ε < ε₁ p := by
    have hsm : ∀ {c : ℝ}, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := fun hc =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
    exact (hsm (half_pos hδ)).and ((hsm (by norm_num)).and ((hsm F.radius_pos).and
      (hfin.eventually_all.2 fun p hp => hsm (hε₁ p hp))))
  obtain ⟨ε₀, ⟨hεδ, hε4, hεR, hεp⟩, hε₀⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ε₀, hε₀, hεR.le, hε4.le, fun ε hε hε' hlt => ?_⟩
  have hsub : cross (2 * ε) ⊆ cross δ := fun x hx => mem_cross.2 <| (mem_cross.1 hx).imp
    (fun ⟨m, h⟩ => ⟨m, h.trans (by linarith)⟩) fun ⟨m, h⟩ => ⟨m, h.trans (by linarith)⟩
  have hsub' : (⋃ i, F.band i '' {p | |p.2| ≤ 2 * ε}) ∪ F.torus '' cross (2 * ε) ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ δ}) ∪ F.torus '' cross δ :=
    union_subset_union (iUnion_mono fun i => image_mono fun p (hp : |p.2| ≤ 2 * ε) =>
      show |p.2| ≤ δ by linarith) (image_mono hsub)
  have hthin : circleSet (F.middleSystem hε hε') ∪ circleSet (F.longitudeSystem ε) ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ δ}) ∪ F.torus '' cross δ :=
    union_subset ((F.middleSystem_subset hε hε').trans hsub')
      ((F.longitudeSystem_subset hε).trans hsub')
  have hwin : ∀ p ∈ Z, _ := fun p hp => hgood p hp ε hε hε' (hlt.trans (hεp p hp))
    ((hdisj.mono_left (subset_union_of_subset_right (subset_biUnion_of_mem hp) _)).mono_right hthin)
  refine ⟨(hdisj.mono_left (subset_union_of_subset_left subset_union_left _)).mono_right
      (subset_union_left.trans hthin),
    (hdisj.mono_left (subset_union_of_subset_left subset_union_left _)).mono_right
      (subset_union_right.trans hthin),
    fun p hp => (hwin p hp).1,
    fun p hp => (hwin p ⟨hp.1, by rw [circleSet_coarseSystem]; exact Or.inr hp.2⟩).2.1 hp.2,
    fun p hp hn => (hwin p hp).2.2 hn, fun k θ hθ => ?_⟩
  obtain ⟨φ, hφ, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos θ
  have hO : φ ∈ O k := by
    by_contra hn
    refine disjoint_left.1 hdisj (Or.inl (Or.inr ?_)) (hthin hθ)
    exact mem_iUnion.2 ⟨k, φ, ⟨Ico_subset_Icc_self hφ, hn⟩, by rw [he]⟩
  obtain ⟨p, ⟨hp, hck⟩, hm⟩ := mem_iUnion₂.1 hO
  obtain ⟨m, hm⟩ := mem_iUnion.1 hm
  exact ⟨p, hp, hck, φ - m * (2 * Real.pi), ⟨by linarith [hm.1], by linarith [hm.2]⟩,
    (Circle.periodic_exp.sub_int_mul_eq m).trans he.symm⟩

end FloerAnalysis.Surgery.TriangleFrame
