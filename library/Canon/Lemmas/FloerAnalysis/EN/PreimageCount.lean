/-
The area density of a map into a symmetric product against the signed count of its intersections
with the divisors of the points of the surface.
-/
import Canon.Lemmas.FloerAnalysis.EN.Density
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea

/-!
# Area of a map into the symmetric product and signed preimage counts

Let `u` be a map of an open set `Ω` of the plane into `Sym^d(S)`, meeting the diagonal in a
countable set and lifting locally to `d` maps into `S` off it.  The area formula, applied to the
lifts piece by piece and chart by chart, computes the integral of the area density as the integral
over `S` of the signed number of the points of `Ω` whose tuple contains the point of `S`.  At
almost every point of `S` these are transverse crossings of the divisor of the point, so a bound
on the signed counts bounds the integral by the area of the surface.

## Main results

* `FloerAnalysis.lintegral_areaDensity_le_of_partition`: the bound by the areas of given pieces.
* `FloerAnalysis.exists_lintegral_areaDensity_le`: the bound by a constant of the surface.
-/

noncomputable section

open MeasureTheory Set Function Complex Filter SymmetricProductSpace
open scoped ENNReal NNReal Topology Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The maps `P k` lift `u` on the open set `W` to tuples of distinct points, with derivatives. -/
def IsLocalLift (u : ℂ → SymmetricProductSpace S d) (W : Set ℂ) (P : ℂ → Fin d → S) : Prop :=
  IsOpen W ∧ ∀ z ∈ W, mk (P z) = u z ∧ Injective (P z) ∧
    (∀ k, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => P z k) z) ∧
    ∀ v : ℂ, mkDeriv (P z) (fun k => derivAt (fun z => P z k) z v) = planeDeriv u z v

/-- A set of the surface is null when its trace in the chart at every point is. -/
def IsChartNull (N : Set S) : Prop :=
  ∀ c : S, volume (chartAt ℂ c '' (N ∩ (chartAt ℂ c).source)) = 0

omit [RiemannSurface S] [Nonempty S] in
/-- A countable set is null. -/
theorem isChartNull_of_countable {N : Set S} (hN : N.Countable) : IsChartNull N :=
  fun _ => ((hN.mono inter_subset_left).image _).measure_zero _

omit [RiemannSurface S] [Nonempty S] in
/-- A union of two null sets is null. -/
theorem IsChartNull.union {N N' : Set S} (h : IsChartNull N) (h' : IsChartNull N') :
    IsChartNull (N ∪ N') := fun c => by
  rw [union_inter_distrib_right, image_union]
  exact measure_union_null (h c) (h' c)

omit [RiemannSurface S] [Nonempty S] in
/-- A countable union of null sets is null. -/
theorem isChartNull_iUnion {ι : Type*} [Countable ι] {N : ι → Set S}
    (h : ∀ i, IsChartNull (N i)) : IsChartNull (⋃ i, N i) := fun c => by
  rw [iUnion_inter, image_iUnion]
  exact measure_iUnion_null fun i => h i c

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
  fun p : S => TangentSpace 𝓘(ℝ, ℂ) p} {u : ℂ → SymmetricProductSpace S d}
  {W : Set ℂ} {P : ℂ → Fin d → S} {z : ℂ}

/-- A local lift gives a lift of the two derivative vectors. -/
theorem IsLocalLift.isVectorLift (hP : IsLocalLift u W P) (hz : z ∈ W) :
    IsVectorLift u z (P z) (fun k => derivAt (fun z => P z k) z 1)
      (fun k => derivAt (fun z => P z k) z I) :=
  ⟨(hP.2 z hz).1, (hP.2 z hz).2.1, (hP.2 z hz).2.2.2 1, (hP.2 z hz).2.2.2 I⟩

/-- The density is the sum of the pullbacks of the area form by the entries of a lift. -/
theorem areaDensity_eq_sum_areaJacobian (hP : IsLocalLift u W P) (hz : z ∈ W) :
    areaDensity g u z = ∑ k, areaJacobian g (fun z => P z k) z :=
  areaDensity_eq_of_lift (hP.isVectorLift hz)

omit [RiemannSurface S] [Nonempty S] in
/-- The entries of a lift are continuous. -/
theorem continuousOn_entry
    (hP : ∀ z ∈ W, ∀ k, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => P z k) z) (k : Fin d) :
    ContinuousOn (fun z => P z k) W :=
  fun z hz => (hP z hz k).continuousAt.continuousWithinAt

/-- Countably many local lifts cover the points sent off the diagonal. -/
theorem exists_countable_lifts {T : Set ℂ}
    (hlift : ∀ z ∈ T, ∃ W P, z ∈ W ∧ IsLocalLift u W P) :
    ∃ (W : ℕ → Set ℂ) (P : ℕ → ℂ → Fin d → S),
      (∀ n, IsLocalLift u (W n) (P n)) ∧ T ⊆ ⋃ n, W n := by
  classical
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (Fin d → S))
  choose! W P hzW hWP using hlift
  obtain ⟨T₀, hT₀, hsub, hcover⟩ : ∃ T₀ : Set ℂ, T₀.Countable ∧ T₀ ⊆ T ∧ T ⊆ ⋃ z ∈ T₀, W z := by
    obtain ⟨A, hA, hAeq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun z : T => W z) fun z => (hWP z z.2).1
    refine ⟨Subtype.val '' A, hA.image _, fun z ⟨a, _, h⟩ => h ▸ a.2, fun z hz => ?_⟩
    have : z ∈ ⋃ i ∈ A, W (i : T) := hAeq ▸ mem_iUnion.2 ⟨⟨z, hz⟩, hzW z hz⟩
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 this
    exact mem_iUnion₂.2 ⟨a.1, ⟨a, ha, rfl⟩, hza⟩
  obtain ⟨e, he⟩ := ((hT₀.image some).insert none).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun n => (e n).elim ∅ W, fun n => (e n).elim (fun _ => p₀) P, fun n => ?_,
    fun z hz => ?_⟩
  · have hn : e n ∈ insert none (some '' T₀) := he ▸ mem_range_self n
    show IsLocalLift u ((e n).elim ∅ W) ((e n).elim (fun _ => p₀) P)
    generalize e n = o at hn ⊢
    rcases o with _ | a
    · exact ⟨isOpen_empty, fun z hz => (Set.notMem_empty z hz).elim⟩
    · obtain ⟨b, hb, hab⟩ := hn.resolve_left (by simp)
      exact hWP a (hsub (Option.some_injective _ hab ▸ hb))
  · obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (hcover hz)
    obtain ⟨n, hn⟩ : some a ∈ range e := he ▸ Or.inr ⟨a, ha, rfl⟩
    exact mem_iUnion.2 ⟨n, by simp [hn, hza]⟩

omit [Nonempty S] in
/-- Near a regular preimage of `w` on one entry of a lift no other tuple contains `w`. -/
theorem eventually_forall_ne {k : Fin d} {w : S}
    (hd : ∀ k, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => P z k) z)
    (hinj : Injective (P z)) (hk : P z k = w)
    (hdet : (derivAt (fun z => P z k) z).det ≠ 0) :
    ∀ᶠ y in 𝓝[≠] z, ∀ k', P y k' ≠ w := by
  refine eventually_all.2 fun k' => ?_
  by_cases hk' : k' = k
  · subst hk'
    set L := derivAt (fun z => P z k') z with hL
    have hf := HeegaardFloer.StandardDisk.hasFDerivAt_chartAt_comp (hd k') hL
    set e := L.toContinuousLinearEquivOfDetNeZero hdet
    have hne : ∀ᶠ y in 𝓝[≠] z, chartAt ℂ (P z k') (P y k') ≠ chartAt ℂ (P z k') (P z k') :=
      hf.eventually_ne (by
        refine ⟨‖(e.symm : ℂ →L[ℝ] ℂ)‖₊, ?_⟩
        refine (AntilipschitzWith.of_le_mul_dist fun a b => ?_)
        have he : e.symm (L (a - b)) = a - b := e.symm_apply_apply (a - b)
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, coe_nnnorm]
        calc ‖a - b‖ = ‖(e.symm : ℂ →L[ℝ] ℂ) (L (a - b))‖ := (congrArg norm he).symm
          _ ≤ _ := (e.symm : ℂ →L[ℝ] ℂ).le_opNorm _)
    filter_upwards [hne] with y hy hy'
    exact hy (congrArg (chartAt ℂ (P z k')) (hy'.trans hk.symm))
  · have hne : P z k' ≠ w := fun h => hk' (hinj (h.trans hk.symm))
    exact ((hd k').continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds

/-- **The integral of the area density against the pieces of a partition.**  A bound `M` on the
signed counts of preimages bounds the integral by `M` times the areas of the pieces in their
charts. -/
theorem lintegral_areaDensity_le_of_partition (hg : IsInvariantI g) {m : ℕ} {c : Fin m → S}
    {A B : Fin m → Set S}
    (hAB : ∀ j, IsOpen (A j) ∧ IsOpen (B j) ∧ A j ⊆ (chartAt ℂ (c j)).source)
    (huniq : ∀ x, ∃! j, x ∈ A j \ B j) {Ω : Set ℂ} {u : ℂ → SymmetricProductSpace S d}
    (hΩ : IsOpen Ω) (hZ : {z ∈ Ω | ¬(points (u z)).Nodup}.Countable)
    (hlift : ∀ z ∈ Ω, (points (u z)).Nodup → ∃ W P, z ∈ W ∧ IsLocalLift u W P)
    (hD : ∀ z ∈ Ω, 0 ≤ areaDensity g u z) {h : ℂ → ℝ≥0∞} (hh : ∫⁻ z in Ω, h z ≠ ⊤)
    (hneg : ∀ z ∈ Ω, ∀ (p : Fin d → S) (v w : Fin d → ℂ), IsVectorLift u z p v w →
      ∑ k, ENNReal.ofReal (-g.inner (p k) (I * v k : ℂ) (w k)) ≤ h z)
    {N : Set S} (hN : IsChartNull N) (hcompact : ∀ w ∉ N, IsCompact {z ∈ Ω | w ∈ points (u z)})
    {M : ℕ} (hcount : ∀ w ∉ N, ∀ (F : Finset ℂ) (ε : ℂ → ℤ),
      (∀ z, z ∈ Ω ∧ w ∈ points (u z) ↔ z ∈ F) →
      (∀ z ∈ F, (ε z = 1 ∨ ε z = -1) ∧ ∃ W P k, z ∈ W ∧ IsLocalLift u W P ∧ P z k = w ∧
        0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) →
      ∑ z ∈ F, ε z ≤ M) :
    ∫⁻ z in Ω, ENNReal.ofReal (areaDensity g u z) ≤
      (∑ j, ∫⁻ y in chartAt ℂ (c j) '' (A j \ B j), ENNReal.ofReal (chartArea g (c j) y)) * M := by
  classical
  set T : Fin m → Set ℂ := fun j => chartAt ℂ (c j) '' (A j \ B j) with hT
  set K : ℝ≥0∞ := ∑ j, ∫⁻ y in T j, ENNReal.ofReal (chartArea g (c j) y) with hK
  set Z : Set ℂ := {z ∈ Ω | ¬(points (u z)).Nodup} with hZdef
  obtain ⟨W, P, hWP, hcover⟩ := exists_countable_lifts (u := u) (T := Ω \ Z) fun z hz =>
    hlift z hz.1 (not_not.1 fun hn => hz.2 ⟨hz.1, hn⟩)
  set E : ℕ → Set ℂ := fun n => disjointed W n ∩ (Ω \ Z) with hE
  have hEW : ∀ n, E n ⊆ W n := fun n z hz => disjointed_subset W n hz.1
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    (MeasurableSet.disjointed (fun i => (hWP i).1.measurableSet) n).inter
      (hΩ.measurableSet.diff hZ.measurableSet)
  have hEd : Pairwise (Disjoint on E) := fun i i' hi =>
    (disjoint_disjointed W hi).mono inter_subset_left inter_subset_left
  have hEU : (⋃ n, E n) = Ω \ Z := by
    rw [hE, ← iUnion_inter, iUnion_disjointed, inter_eq_right]
    exact hcover
  -- the entries
  set p : ℕ × Fin d → ℂ → S := fun a z => P a.1 z a.2 with hp
  have hpd : ∀ a, ∀ z ∈ W a.1, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p a) z := fun a z hz =>
    ((hWP a.1).2 z hz).2.2.1 a.2
  have hpc : ∀ a, ContinuousOn (p a) (W a.1) := fun a z hz =>
    (hpd a z hz).continuousAt.continuousWithinAt
  set s : ℕ × Fin d → Fin m → Set ℂ := fun a j => {z ∈ E a.1 | p a z ∈ A j \ B j} with hs
  have hsm : ∀ a j, MeasurableSet (s a j) := fun a j => by
    have he : s a j = E a.1 ∩ ((W a.1 ∩ p a ⁻¹' A j) \ (W a.1 ∩ p a ⁻¹' B j)) := by
      ext z
      simp only [hs, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨hEW _ h1, h2⟩, fun h4 => h3 h4.2⟩,
        fun ⟨h1, ⟨h0, h2⟩, h3⟩ => ⟨h1, h2, fun h4 => h3 ⟨h0, h4⟩⟩⟩
    rw [he]
    exact (hEm _).inter (((hpc a).isOpen_inter_preimage (hWP _).1 (hAB j).1).measurableSet.diff
      ((hpc a).isOpen_inter_preimage (hWP _).1 (hAB j).2.1).measurableSet)
  have hsd : ∀ a j, ∀ z ∈ s a j, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p a) z := fun a j z hz =>
    hpd a z (hEW _ hz.1)
  have hsc : ∀ a j, ∀ z ∈ s a j, p a z ∈ (chartAt ℂ (c j)).source := fun a j z hz =>
    (hAB j).2.2 hz.2.1
  have hsU : ∀ a, (⋃ j, s a j) = E a.1 := fun a => by
    ext z
    simp only [mem_iUnion]
    exact ⟨fun ⟨j, hz⟩ => hz.1, fun hz => ⟨(huniq (p a z)).choose,
      hz, (huniq (p a z)).choose_spec.1⟩⟩
  have hsdj : ∀ a, Pairwise (Disjoint on s a) := fun a j j' hjj' =>
    Set.disjoint_left.2 fun z hz hz' => hjj' ((huniq (p a z)).unique hz.2 hz'.2)
  -- the two parts
  set G : ℝ → ℕ × Fin d → Fin m → ℂ → Set ℂ := fun σ a j y =>
    {z | z ∈ s a j ∧ chartAt ℂ (c j) (p a z) = y ∧ 0 < σ * areaJacobian g (p a) z} with hG
  set ρ : Fin m → ℂ → ℝ≥0∞ := fun j => (chartAt ℂ (c j)).target.indicator
    fun y => ENNReal.ofReal (chartArea g (c j) y) with hρ
  set I' : ℝ → ℝ≥0∞ := fun σ =>
    ∑' a : ℕ × Fin d, ∫⁻ z in E a.1, ENNReal.ofReal (σ * areaJacobian g (p a) z) with hI'
  have hIeq : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      I' σ = ∑ j, ∫⁻ y, (∑' a, ((G σ a j y).encard : ℝ≥0∞)) * ρ j y := by
    intro σ hσ
    calc I' σ = ∑' a : ℕ × Fin d, ∑ j, ∫⁻ y, ((G σ a j y).encard : ℝ≥0∞) * ρ j y := by
          refine tsum_congr fun a => ?_
          rw [← hsU a, lintegral_iUnion (hsm a) (hsdj a), tsum_fintype]
          exact Finset.sum_congr rfl fun j _ =>
            lintegral_areaJacobian_eq hg (hsm a j) (hsd a j) (hsc a j) hσ
      _ = ∑ j, ∑' a : ℕ × Fin d, ∫⁻ y, ((G σ a j y).encard : ℝ≥0∞) * ρ j y :=
          (Summable.tsum_finsetSum fun j _ => ENNReal.summable)
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← lintegral_tsum fun a => by
            exact (aemeasurable_encard_areaJacobian hg (hsm a j) (hsd a j) (hsc a j) σ).mul
              (measurable_indicator_chartArea _).aemeasurable]
          exact lintegral_congr fun y => ENNReal.tsum_mul_right
  -- the bound of the counts at almost every point
  have hTm : ∀ j, MeasurableSet (T j) := fun j => by
    have he : T j = chartAt ℂ (c j) '' A j \ chartAt ℂ (c j) '' (A j ∩ B j) := by
      show chartAt ℂ (c j) '' (A j \ B j) = _
      rw [← sdiff_inter_self_eq_sdiff, inter_comm]
      exact ((chartAt ℂ (c j)).injOn.mono (hAB j).2.2).image_sdiff_subset inter_subset_left
    rw [he]
    exact ((chartAt ℂ (c j)).isOpen_image_of_subset_source (hAB j).1 (hAB j).2.2).measurableSet.diff
      ((chartAt ℂ (c j)).isOpen_image_of_subset_source ((hAB j).1.inter (hAB j).2.1)
        (inter_subset_left.trans (hAB j).2.2)).measurableSet
  have hN' : IsChartNull (N ∪ ⋃ z ∈ Z, {x : S | x ∈ points (u z)}) :=
    hN.union (isChartNull_of_countable (hZ.biUnion fun z _ =>
      (points (u z)).toFinset.finite_toSet.countable.mono fun x hx => by simpa using hx))
  have hae : ∀ j, ∀ᵐ y, (∑' a, ((G 1 a j y).encard : ℝ≥0∞)) ≤
      (T j).indicator (fun _ => (M : ℝ≥0∞)) y + ∑' a, ((G (-1) a j y).encard : ℝ≥0∞) := by
    intro j
    have hreg : ∀ a, ∀ᵐ y, ∀ z ∈ s a j, chartAt ℂ (c j) (p a z) = y →
        areaJacobian g (p a) z ≠ 0 := fun a => by
      filter_upwards [ae_forall_det_ne_zero volume (s := s a j)
        (f := fun z => chartAt ℂ (c j) (p a z))
        (f' := fderiv ℝ fun z => chartAt ℂ (c j) (p a z))
        fun z hz => (hasFDerivAt_chart_comp (hsd a j z hz) (hsc a j z hz)).hasFDerivWithinAt]
        with y hy z hz hzy
      rw [areaJacobian_eq_chartArea_mul hg (hsd a j z hz) (hsc a j z hz)]
      exact mul_ne_zero (chartArea_pos _ ((chartAt ℂ (c j)).map_source (hsc a j z hz))).ne'
        (hy z hz hzy)
    filter_upwards [ae_all_iff.2 hreg, measure_eq_zero_iff_ae_notMem.1 (hN' (c j))] with y hy hyN
    by_cases hyT : y ∈ T j
    swap
    · have h0 : ∀ a, G 1 a j y = ∅ := fun a => eq_empty_of_forall_notMem fun z hz =>
        hyT ⟨p a z, hz.1.2, hz.2.1⟩
      simp [h0]
    obtain ⟨w, hw, hwy⟩ := hyT
    have hwN : w ∉ N ∧ ∀ z ∈ Z, w ∉ points (u z) := by
      have hw' : w ∉ N ∪ ⋃ z ∈ Z, {x : S | x ∈ points (u z)} := fun hw' =>
        hyN ⟨w, ⟨hw', (hAB j).2.2 hw.1⟩, hwy⟩
      simp only [Set.mem_union, mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hw'
      exact ⟨hw'.1, hw'.2⟩
    set F : Set ℂ := {z ∈ Ω | w ∈ points (u z)} with hF
    have hmem : ∀ σ a z, z ∈ G σ a j y ↔
        z ∈ E a.1 ∧ p a z = w ∧ 0 < σ * areaJacobian g (p a) z := by
      intro σ a z
      constructor
      · rintro ⟨hz, hzy, h0⟩
        exact ⟨hz.1, (chartAt ℂ (c j)).injOn (hsc a j z hz) ((hAB j).2.2 hw.1)
          (hzy.trans hwy.symm), h0⟩
      · rintro ⟨hz, hzw, h0⟩
        exact ⟨⟨hz, hzw ▸ hw⟩, hzw ▸ hwy, h0⟩
    -- a point of the fibre lies in one piece, on one entry, and is regular
    have hpiece : ∀ z ∈ F, ∃ a : ℕ × Fin d, z ∈ E a.1 ∧ p a z = w ∧
        areaJacobian g (p a) z ≠ 0 ∧ ∀ b : ℕ × Fin d, z ∈ E b.1 → p b z = w → b = a := by
      intro z hz
      have hzT : z ∈ ⋃ n, E n := hEU.symm ▸ ⟨hz.1, fun hzZ => hwN.2 z hzZ hz.2⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hzT
      have hl := (hWP n).2 z (hEW n hn)
      obtain ⟨k, hk⟩ := mem_points_mk.1 (hl.1.symm ▸ hz.2 : w ∈ points (mk (P n z)))
      refine ⟨(n, k), hn, hk, hy (n, k) z ⟨hn, (show p (n, k) z = w from hk) ▸ hw⟩
        ((show p (n, k) z = w from hk) ▸ hwy), ?_⟩
      rintro ⟨n', k'⟩ hn' hk'
      obtain rfl : n' = n := by
        by_contra hne
        exact Set.disjoint_left.1 (hEd hne) hn' hn
      exact Prod.ext rfl (hl.2.1 (hk'.trans hk.symm))
    have hfin : F.Finite := by
      refine (hcompact w hwN.1).finite ?_
      rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
      intro z hz
      obtain ⟨a, ha, haw, hdet, -⟩ := hpiece z hz
      rw [inf_principal_eq_bot]
      have hW' := (hWP a.1).1.mem_nhds (hEW _ ha)
      have hne := eventually_forall_ne (k := a.2) ((hWP a.1).2 z (hEW _ ha)).2.2.1
        ((hWP a.1).2 z (hEW _ ha)).2.1 haw fun h0 => hdet (by
          rw [areaJacobian_eq_inner_mul_det hg, show (derivAt (p a) z).det = 0 from h0, mul_zero])
      filter_upwards [hne, mem_nhdsWithin_of_mem_nhds hW'] with z' hz' hz'W hz'F
      obtain ⟨k', hk'⟩ := mem_points_mk.1
        (((hWP a.1).2 z' hz'W).1.symm ▸ hz'F.2 : w ∈ points (mk (P a.1 z')))
      exact hz' k' hk'
    set pos : Set ℂ := {z ∈ F | ∃ a, z ∈ G 1 a j y} with hpos
    set neg : Set ℂ := {z ∈ F | ∃ a, z ∈ G (-1) a j y} with hnegset
    have hGF : ∀ σ a z, z ∈ G σ a j y → z ∈ F := by
      intro σ a z hz
      obtain ⟨hzE, hzw, -⟩ := (hmem σ a z).1 hz
      exact ⟨hzE.2.1, ((hWP a.1).2 z (hEW _ hzE)).1 ▸ mem_points_mk.2 ⟨a.2, hzw⟩⟩
    have hsum : ∀ σ : ℝ, (∑' a, ((G σ a j y).encard : ℝ≥0∞)) =
        ({z ∈ F | ∃ a, z ∈ G σ a j y}.encard : ℝ≥0∞) := by
      intro σ
      have he : {z ∈ F | ∃ a, z ∈ G σ a j y} = ⋃ a, G σ a j y := by
        ext z
        simp only [Set.mem_ofPred_eq, mem_iUnion]
        exact ⟨fun h => h.2, fun ⟨a, ha⟩ => ⟨hGF σ a z ha, a, ha⟩⟩
      rw [he, encard_iUnion_eq_tsum]
      intro a b hab
      refine Set.disjoint_left.2 fun z hz hz' => hab ?_
      obtain ⟨a₀, -, -, -, huq⟩ := hpiece z (hGF σ a z hz)
      rw [huq a ((hmem σ a z).1 hz).1 ((hmem σ a z).1 hz).2.1,
        huq b ((hmem σ b z).1 hz').1 ((hmem σ b z).1 hz').2.1]
    rw [hsum, hsum, indicator_of_mem (show y ∈ T j from ⟨w, hw, hwy⟩)]
    have hpf : pos.Finite := hfin.subset fun z hz => hz.1
    have hnf : neg.Finite := hfin.subset fun z hz => hz.1
    set ε : ℂ → ℤ := fun z => if z ∈ pos then 1 else -1 with hε
    have hb := hcount w hwN.1 hfin.toFinset ε (fun z => by simp [hF]) fun z hz => by
      have hzF : z ∈ F := hfin.mem_toFinset.1 hz
      obtain ⟨a, ha, haw, hdet, huq⟩ := hpiece z hzF
      refine ⟨by by_cases hzp : z ∈ pos <;> simp [hε, hzp], W a.1, P a.1, a.2, hEW _ ha,
        hWP a.1, haw, ?_⟩
      rw [← areaJacobian_pos_iff hg]
      by_cases hzp : z ∈ pos
      · obtain ⟨b, hb⟩ := hzp.2
        obtain rfl := huq b ((hmem 1 b z).1 hb).1 ((hmem 1 b z).1 hb).2.1
        simpa [hε, hzp] using ((hmem 1 b z).1 hb).2.2
      · have hle : ¬ 0 < areaJacobian g (p a) z := fun h0 =>
          hzp ⟨hzF, a, (hmem 1 a z).2 ⟨ha, haw, by simpa using h0⟩⟩
        simpa [hε, hzp] using lt_of_le_of_ne (not_lt.1 hle) hdet
    have hFn : hfin.toFinset.filter (fun z => z ∉ pos) = hnf.toFinset := by
      ext z
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨hzF, hzp⟩
        obtain ⟨a, ha, haw, hdet, -⟩ := hpiece z hzF
        have hle : ¬ 0 < areaJacobian g (p a) z := fun h0 =>
          hzp ⟨hzF, a, (hmem 1 a z).2 ⟨ha, haw, by simpa using h0⟩⟩
        exact ⟨hzF, a, (hmem (-1) a z).2 ⟨ha, haw,
          by simpa using lt_of_le_of_ne (not_lt.1 hle) hdet⟩⟩
      · rintro ⟨hzF, a, ha⟩
        refine ⟨hzF, fun ⟨_, b, hb⟩ => ?_⟩
        obtain ⟨a₀, -, -, -, huq⟩ := hpiece z hzF
        obtain rfl : a = b := (huq a ((hmem _ a z).1 ha).1 ((hmem _ a z).1 ha).2.1).trans
          (huq b ((hmem _ b z).1 hb).1 ((hmem _ b z).1 hb).2.1).symm
        linarith [((hmem _ a z).1 ha).2.2, ((hmem _ a z).1 hb).2.2]
    have hFp : hfin.toFinset.filter (fun z => z ∈ pos) = hpf.toFinset := by
      ext z
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have hle : hpf.toFinset.card ≤ M + hnf.toFinset.card := by
      have he : ∑ z ∈ hfin.toFinset, ε z =
          (hpf.toFinset.card : ℤ) - hnf.toFinset.card := by
        rw [← Finset.sum_filter_add_sum_filter_not hfin.toFinset (fun z => z ∈ pos),
          Finset.sum_congr rfl fun z hz => (by simp [hε, (Finset.mem_filter.1 hz).2] :
            ε z = 1), Finset.sum_congr rfl fun z hz => (by
            simp [hε, (Finset.mem_filter.1 hz).2] : ε z = -1), hFp, hFn]
        simp [sub_eq_add_neg]
      omega
    change (pos.encard : ℝ≥0∞) ≤ _ + (neg.encard : ℝ≥0∞)
    rw [hpf.encard_eq_coe_toFinset_card, hnf.encard_eq_coe_toFinset_card]
    exact_mod_cast hle
  -- assembly
  have hnegfin : I' (-1) ≤ ∫⁻ z in Ω, h z ∧ I' 1 =
      (∫⁻ z in Ω, ENNReal.ofReal (areaDensity g u z)) + I' (-1) := by
    have hEint : ∀ f : ℂ → ℝ≥0∞, ∫⁻ z in Ω, f z = ∑' n, ∫⁻ z in E n, f z := fun f => by
      rw [← lintegral_iUnion hEm hEd, hEU]
      have hae : (Ω \ Z : Set ℂ) =ᵐ[volume] Ω := ae_eq_set.2 ⟨by simp, measure_mono_null
        (fun z hz => not_not.1 fun h => hz.2 ⟨hz.1, h⟩) (hZ.measure_zero volume)⟩
      exact (setLIntegral_congr hae).symm
    have hmeas : ∀ a (σ : ℝ), AEMeasurable (fun z => ENNReal.ofReal (σ * areaJacobian g (p a) z))
        (volume.restrict (E a.1)) := fun a σ => by
      rw [← hsU a, aemeasurable_iUnion_iff]
      intro j
      set φ := chartAt ℂ (c j) with hφ
      have hc : AEMeasurable (fun z => φ (p a z)) (volume.restrict (s a j)) :=
        ContinuousOn.aemeasurable (fun z hz =>
          (hasFDerivAt_chart_comp (hsd a j z hz) (hsc a j z hz)).continuousAt.continuousWithinAt)
          (hsm a j)
      have hρm : AEMeasurable (fun z => (ρ j (φ (p a z))).toReal) (volume.restrict (s a j)) :=
        (measurable_indicator_chartArea (g := g) (c j)).ennreal_toReal.comp_aemeasurable hc
      have hdm : Measurable fun z => σ * (fderiv ℝ (fun w => φ (p a w)) z).det :=
        measurable_const.mul (ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ fun w => φ (p a w)))
      refine (hρm.mul hdm.aemeasurable).ennreal_ofReal.congr
        ((ae_restrict_iff' (hsm a j)).2 (Eventually.of_forall fun z hz => ?_))
      have hm := φ.map_source (hsc a j z hz)
      have hρz : (ρ j (φ (p a z))).toReal = chartArea g (c j) (φ (p a z)) := by
        rw [show ρ j (φ (p a z)) = ENNReal.ofReal (chartArea g (c j) (φ (p a z))) from
          indicator_of_mem hm _, ENNReal.toReal_ofReal (chartArea_pos _ hm).le]
      simp only [Pi.mul_apply, hρz]
      rw [areaJacobian_eq_chartArea_mul hg (hsd a j z hz) (hsc a j z hz), mul_left_comm σ]
    have hsplit : ∀ σ : ℝ, I' σ =
        ∑' n, ∫⁻ z in E n, ∑ k, ENNReal.ofReal (σ * areaJacobian g (p (n, k)) z) := fun σ => by
      show ∑' a : ℕ × Fin d, ∫⁻ z in E a.1, ENNReal.ofReal (σ * areaJacobian g (p a) z) = _
      rw [ENNReal.tsum_prod']
      exact tsum_congr fun n => by
        rw [tsum_fintype, lintegral_finsetSum' _ fun k _ => hmeas (n, k) σ]
    refine ⟨?_, ?_⟩
    · rw [hsplit, hEint]
      refine ENNReal.tsum_le_tsum fun n => setLIntegral_mono' (hEm n) fun z hz => ?_
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [neg_one_mul]; rfl))
        (hneg z hz.2.1 _ _ _ ((hWP n).isVectorLift (hEW n hz)))
    · rw [hsplit, hsplit, hEint, ← ENNReal.tsum_add]
      refine tsum_congr fun n => ?_
      rw [← lintegral_add_right' _ (Finset.aemeasurable_fun_sum _ fun k _ => hmeas (n, k) (-1))]
      refine setLIntegral_congr_fun (hEm n) fun z hz => ?_
      have hd0 := hD z hz.2.1
      rw [areaDensity_eq_sum_areaJacobian (hWP n) (hEW n hz)] at hd0 ⊢
      set t : Fin d → ℝ := fun k => areaJacobian g (p (n, k)) z with ht
      have hp1 : ∀ k, ENNReal.ofReal (1 * t k) = ENNReal.ofReal (max (t k) 0) := fun k => by
        rw [one_mul, ENNReal.ofReal, ENNReal.ofReal, Real.toNNReal, Real.toNNReal]
        congr 1
        ext
        simp
      have hm1 : ∀ k, ENNReal.ofReal (-1 * t k) = ENNReal.ofReal (max (-t k) 0) := fun k => by
        rw [neg_one_mul, ENNReal.ofReal, ENNReal.ofReal, Real.toNNReal, Real.toNNReal]
        congr 1
        ext
        simp
      change ∑ k, ENNReal.ofReal (1 * t k) =
        ENNReal.ofReal (∑ k, t k) + ∑ k, ENNReal.ofReal (-1 * t k)
      simp_rw [hp1, hm1]
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => le_max_right _ _,
        ← ENNReal.ofReal_sum_of_nonneg fun k _ => le_max_right _ _,
        ← ENNReal.ofReal_add hd0 (Finset.sum_nonneg fun k _ => le_max_right _ _)]
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        change max (t k) 0 = t k + max (-t k) 0
        rcases le_total (t k) 0 with h0 | h0 <;> simp [h0]
  have hineq : I' 1 ≤ K * M + I' (-1) := by
    rw [hIeq 1 (Or.inl rfl), hIeq (-1) (Or.inr rfl), hK, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∫⁻ y, (∑' a, ((G 1 a j y).encard : ℝ≥0∞)) * ρ j y
        ≤ ∫⁻ y, ((T j).indicator (fun _ => (M : ℝ≥0∞)) y * ρ j y +
          (∑' a, ((G (-1) a j y).encard : ℝ≥0∞)) * ρ j y) :=
          lintegral_mono_ae (by
            filter_upwards [hae j] with y hy
            exact (mul_le_mul_left hy _).trans (le_of_eq (add_mul _ _ _)))
      _ = (∫⁻ y in T j, ENNReal.ofReal (chartArea g (c j) y)) * M +
          ∫⁻ y, (∑' a, ((G (-1) a j y).encard : ℝ≥0∞)) * ρ j y := by
          rw [lintegral_add_left' (by exact ((measurable_const.indicator (hTm j)).mul
            (measurable_indicator_chartArea _)).aemeasurable)]
          congr 1
          rw [← lintegral_indicator (hTm j), ← lintegral_mul_const' _ _ (ENNReal.natCast_ne_top M)]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ T j
          · obtain ⟨w, hw, rfl⟩ := hy
            simp only [hρ]
            rw [indicator_of_mem (show _ ∈ T j from ⟨w, hw, rfl⟩),
              indicator_of_mem (show _ ∈ T j from ⟨w, hw, rfl⟩),
              indicator_of_mem ((chartAt ℂ (c j)).map_source ((hAB j).2.2 hw.1)), mul_comm]
          · simp [hy]
  rw [hnegfin.2] at hineq
  exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top hh hnegfin.1)).1 hineq


variable (g) in
/-- **The integral of the area density is bounded by the signed counts of preimages.**  The
constant is the area of the surface. -/
theorem exists_lintegral_areaDensity_le [CompactSpace S] (hg : IsInvariantI g) :
    ∃ K : ℝ≥0, ∀ (d : ℕ) (Ω : Set ℂ) (u : ℂ → SymmetricProductSpace S d), IsOpen Ω →
      {z ∈ Ω | ¬(points (u z)).Nodup}.Countable →
      (∀ z ∈ Ω, (points (u z)).Nodup → ∃ W P, z ∈ W ∧ IsLocalLift u W P) →
      (∀ z ∈ Ω, 0 ≤ areaDensity g u z) →
      ∀ h : ℂ → ℝ≥0∞, ∫⁻ z in Ω, h z ≠ ⊤ →
      (∀ z ∈ Ω, ∀ (p : Fin d → S) (v w : Fin d → ℂ), IsVectorLift u z p v w →
        ∑ k, ENNReal.ofReal (-g.inner (p k) (I * v k : ℂ) (w k)) ≤ h z) →
      ∀ N : Set S, IsChartNull N →
      (∀ w ∉ N, IsCompact {z ∈ Ω | w ∈ points (u z)}) →
      ∀ M : ℕ, (∀ w ∉ N, ∀ (F : Finset ℂ) (ε : ℂ → ℤ),
          (∀ z, z ∈ Ω ∧ w ∈ points (u z) ↔ z ∈ F) →
          (∀ z ∈ F, (ε z = 1 ∨ ε z = -1) ∧ ∃ W P k, z ∈ W ∧ IsLocalLift u W P ∧ P z k = w ∧
            0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) →
          ∑ z ∈ F, ε z ≤ M) →
      ∫⁻ z in Ω, ENNReal.ofReal (areaDensity g u z) ≤ K * M := by
  obtain ⟨m, c, A, B, hAB, huniq, harea⟩ := exists_area_partition g
  refine ⟨(∑ j, ∫⁻ y in chartAt ℂ (c j) '' (A j \ B j),
    ENNReal.ofReal (chartArea g (c j) y)).toNNReal,
    fun d Ω u hΩ hZ hlift hD h hh hneg N hN hcompact M hcount => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.sum_ne_top.2 fun j _ => (harea j).ne)]
  exact lintegral_areaDensity_le_of_partition hg hAB huniq hΩ hZ hlift hD hh hneg hN hcompact
    hcount

end FloerAnalysis
