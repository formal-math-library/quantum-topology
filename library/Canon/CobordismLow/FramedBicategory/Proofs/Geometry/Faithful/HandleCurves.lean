import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SystemLinks
import Mathlib.Analysis.Normed.Module.Connected
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleSystem

/-!
# The curves of a handle system

The cores of the bands and of their duals make a non-separating system of curves with a system of
duals: the core and the dual of a handle cross in one point transversely, and all other pairs are
disjoint. The surface is connected, and in the square where the two bands of a handle cross their
coordinate vectors correspond as their parameters do.

## Main results

* `CobordismLow.HandleSystem.isSystemIn_coreCurve`
* `CobordismLow.HandleSystem.isTransverse_coreCurve`
* `CobordismLow.HandleSystem.connectedSpace`
* `CobordismLow.HandleSystem.bandVector_dual`
-/

noncomputable section

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace CobordismLow

open Canon Canon.AxisPunctures

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ι : Type} {g n : ℕ} {C : EndCapping F ι}
  {Θ₀ : TangentBundle (𝓡 2) F → ℂ}

omit [IsManifold (𝓡 2) ∞ F] in
/-- A parallel of a band lies in the band. -/
theorem range_parallel_subset {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {s : ℝ} :
    (he.parallel s).range ⊆ range e :=
  range_subset_iff.2 fun t ↦ ⟨(t, s), rfl⟩

/-- The velocity of a core is continuous. -/
theorem continuous_coreLoop {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) :
    Continuous (coreLoop e) :=
  (continuous_bandVector he).comp (f := fun t : ℝ ↦ ((t, (0 : ℝ)), ((1 : ℝ), (0 : ℝ))))
    (by fun_prop)

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a core does not vanish. -/
theorem coreLoop_ne_zero {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (t : ℝ) :
    (coreLoop e t).2 ≠ 0 := fun h ↦ by
  have h' := (he.bijective_mfderiv (t, 0)).1 (h.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst (show ((1, 0) : ℝ × ℝ) = 0 from h'))

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a core has period one. -/
theorem coreLoop_add_one {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (t : ℝ) :
    coreLoop e (t + 1) = coreLoop e t :=
  bandVector_add_one he t 0 (1, 0)

namespace HandleSystem

variable (H : HandleSystem C g n Θ₀)

/-- The core of a band of the system as a closed curve. -/
def coreCurve (i : Fin g) : SimpleClosedCurve (𝓡 2) F := (H.isAnnularBand_core i).parallel 0

/-- The core of a dual band as a closed curve. -/
def dualCurve (i : Fin g) : SimpleClosedCurve (𝓡 2) F := (H.isAnnularBand_dual i).parallel 0

/-- The complement of the cores is that of their point sets. -/
theorem compl_iUnion_coreCurve : (⋃ i, (H.coreCurve i).range)ᶜ = coreCompl H.core := by
  ext x
  simp only [mem_compl_iff, mem_iUnion, not_exists, coreCompl, mem_ofPred_eq]
  exact ⟨fun h i t ht ↦ h i ⟨t, ht⟩, fun h i ⟨t, ht⟩ ↦ h i t ht⟩

/-- A point common to a core strip and the dual strip of one handle lies in the square of their
crossing, and the two parameters are related there as the bands are. -/
theorem core_eq_dual {i : Fin g} {x s u t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (h : H.core i (x, s) = H.dual i (u, t)) :
    ∃ k m : ℤ, |u + k| ≤ 1 / 4 ∧ s = 4 * (u + k) ∧ x = -t / 4 + m := by
  have hmem : H.dual i (u, t) ∈ bandStrip (H.core i) ∩ bandStrip (H.dual i) :=
    ⟨⟨(x, s), ⟨trivial, abs_le.1 hs⟩, h⟩, ⟨(u, t), ⟨trivial, abs_le.1 ht⟩, rfl⟩⟩
  rw [H.strip_inter_strip] at hmem
  obtain ⟨⟨u', t'⟩, ⟨hu', -⟩, he⟩ := hmem
  obtain ⟨h2, k, hk⟩ := (H.isAnnularBand_dual i).injective_mod (u, t) (u', t') he.symm
  simp only at h2 hk
  subst h2 hk
  have hu'' : |u + k| ≤ 1 / 4 := abs_le.2 hu'
  rw [← he, H.dual_eq_core i _ _ hu'' ht] at h
  obtain ⟨h3, m, hm⟩ := (H.isAnnularBand_core i).injective_mod _ _ h.symm
  exact ⟨k, m, hu'', h3.symm, hm⟩

/-- The dual core meets the core strip only in the square of their crossing. -/
theorem exists_of_dual_mem_core {i : Fin g} {x s u : ℝ} (hs : |s| ≤ 1)
    (h : H.core i (x, s) = H.dual i (u, 0)) :
    ∃ k : ℤ, s = 4 * (u + k) ∧ |u + k| ≤ 1 / 4 := by
  obtain ⟨k, -, hk, hsk, -⟩ := H.core_eq_dual hs (by simp) h
  exact ⟨k, hsk, hk⟩

/-- A dual core avoids every core except in the crossings. -/
theorem dual_mem_coreCompl {i : Fin g} {u : ℝ} (hu : ∀ k : ℤ, u ≠ k) :
    H.dual i (u, 0) ∈ coreCompl H.core := fun j t h ↦ by
  rcases eq_or_ne j i with rfl | hji
  · obtain ⟨k, hk, -⟩ := H.exists_of_dual_mem_core (by simp) h
    exact hu (-k) (by push_cast; linarith)
  · exact disjoint_left.1 (H.disjoint_core_dual j i hji) ⟨_, rfl⟩ ⟨_, h.symm⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The punctured plane is connected. -/
theorem _root_.CobordismLow.isConnected_axisComplement (n : ℕ) : IsConnected (complement n) := by
  have h : complement n = (range fun k : Fin n ↦ ((k : ℕ) : ℂ))ᶜ := by
    ext z
    simp [complement, eq_comm]
  rw [h]
  refine ((finite_range _).countable.isPathConnected_compl_of_one_lt_rank ?_).isConnected
  rw [Complex.rank_real_complex]
  norm_num

/-- The complement of the cores is connected. -/
theorem isConnected_coreCompl : IsConnected (coreCompl H.core) := by
  have h : H.chart.toFun '' complement n = coreCompl H.core :=
    Subset.antisymm (image_subset_iff.2 H.chart.mapsTo_toFun) fun x hx ↦
      ⟨_, H.chart.mapsTo_invFun hx, H.chart.rightInvOn hx⟩
  rw [← h]
  exact (isConnected_axisComplement n).image _ H.chart.contMDiffOn_toFun.continuousOn

/-- The complement of the cores is dense. -/
theorem dense_coreCompl : Dense (coreCompl H.core) := by
  intro x
  by_cases hx : x ∈ coreCompl H.core
  · exact subset_closure hx
  simp only [coreCompl, mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨i, t, rfl⟩ := hx
  refine mem_closure_of_tendsto
    (((H.isAnnularBand_core i).contMDiff.continuous.tendsto (t, 0)).comp
      (((continuous_const (y := t)).prodMk continuous_id).tendsto' 0 (t, 0) rfl |>.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ)))) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs j t' h
  rcases eq_or_ne j i with rfl | hji
  · exact hs ((H.isAnnularBand_core j).injective_mod _ _ h).1.symm
  · exact disjoint_left.1 (H.disjoint_core hji) ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- A surface with a handle system is connected. -/
theorem connectedSpace (H : HandleSystem C g n Θ₀) : ConnectedSpace F :=
  connectedSpace_iff_univ.2 (H.isConnected_coreCompl.subset_closure (subset_univ _)
    H.dense_coreCompl.closure_eq.ge)

/-- The cores do not separate the surface. -/
theorem isSystemIn_coreCurve : IsSystemIn univ H.coreCurve where
  subset i := subset_univ _
  disjoint i j hij := (H.disjoint_core hij).mono (range_parallel_subset _) (range_parallel_subset _)
  isPreconnected := by
    rw [← compl_eq_univ_sdiff, H.compl_iUnion_coreCurve]
    exact H.isConnected_coreCompl.isPreconnected

/-- Different handles have disjoint cores and dual cores. -/
theorem disjoint_coreCurve_dualCurve {i j : Fin g} (h : i ≠ j) :
    Disjoint (H.coreCurve i).range (H.dualCurve j).range :=
  (H.disjoint_core_dual i j h).mono (range_parallel_subset _) (range_parallel_subset _)

/-- The core and the dual core of a handle meet only at the origins of their parameters. -/
theorem coreCurve_eq_dualCurve {i : Fin g} {x u : ℝ}
    (h : H.coreCurve i x = H.dualCurve i u) : (∃ m : ℤ, x = m) ∧ ∃ m : ℤ, u = m := by
  obtain ⟨k, m, -, hk, hm⟩ := H.core_eq_dual (x := x) (u := u) (by simp) (by simp) h
  exact ⟨⟨m, by linarith⟩, -k, by push_cast; linarith⟩

/-- The core and the dual core of a handle meet in one point. -/
theorem ncard_coreCurve_inter_dualCurve (i : Fin g) :
    ((H.coreCurve i).range ∩ (H.dualCurve i).range).ncard = 1 := by
  refine Set.ncard_eq_one.2 ⟨H.core i (0, 0), Subset.antisymm ?_ ?_⟩
  · rintro - ⟨⟨x, rfl⟩, u, hu⟩
    obtain ⟨⟨m, rfl⟩, -⟩ := H.coreCurve_eq_dualCurve hu.symm
    exact (congrArg (fun z ↦ H.core i (z, 0)) (zero_add (m : ℝ)).symm).trans
      ((H.isAnnularBand_core i).apply_add_int 0 0 m)
  · rintro - rfl
    refine ⟨⟨0, rfl⟩, 0, ?_⟩
    change H.dual i (0, 0) = _
    simp [H.dual_eq_core i 0 0 (by norm_num) (by norm_num)]

/-- In the square of the crossing a vector of the dual band is the corresponding vector of the
band. -/
theorem bandVector_dual (i : Fin g) {u t : ℝ} (hu : |u| ≤ 1 / 4) (ht : |t| ≤ 1) (a b : ℝ) :
    bandVector (H.dual i) ((u, t), (a, b)) =
      bandVector (H.core i) ((-t / 4, 4 * u), (-b / 4, 4 * a)) := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((-(1 / 4) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL : ∀ q : ℝ × ℝ, L q = (-q.2 / 4, 4 * q.1) := fun q ↦ Prod.ext
    (show -(1 / 4) * q.2 = -q.2 / 4 by ring) rfl
  set Q : Set (ℝ × ℝ) := Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-1) 1
  have hQ : ∀ q ∈ Q, H.dual i q = (H.core i ∘ L) q := fun q hq ↦ by
    rw [comp_apply, hL]
    exact H.dual_eq_core i q.1 q.2 (abs_le.2 hq.1) (abs_le.2 hq.2)
  have hmem : (u, t) ∈ Q := ⟨abs_le.1 hu, abs_le.1 ht⟩
  have hQu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) Q (u, t) :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (((uniqueDiffOn_Icc (by norm_num : (-(1 / 4) : ℝ) < 1 / 4)).prod
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))) _ hmem)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.dual i) (u, t) :=
    (H.isAnnularBand_dual i).contMDiff.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.core i) (L (u, t)) :=
    (H.isAnnularBand_core i).contMDiff.mdifferentiableAt (by simp)
  have hLd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L (u, t) :=
    L.differentiableAt.mdifferentiableAt
  have hm : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.dual i) (u, t) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.core i ∘ L) (u, t) := by
    rw [← mfderivWithin_eq_mfderiv hQu hd, ← mfderivWithin_eq_mfderiv hQu (hc.comp _ hLd)]
    exact mfderivWithin_congr_of_mem hQ hmem
  change tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.dual i) _ = tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.core i) _
  have he : H.dual i (u, t) = H.core i (-t / 4, 4 * u) := by rw [hQ _ hmem, comp_apply, hL]
  refine TotalSpace.ext he (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.dual i) (u, t) (a, b) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.core i) (-t / 4, 4 * u) (-b / 4, 4 * a)
  rw [hm, mfderiv_comp _ hc hLd, mfderiv_eq_fderiv, L.fderiv, ← hL (u, t), ← hL (a, b)]
  rfl

omit [IsManifold (𝓡 2) ∞ F] in
/-- Vectors along a band are periodic. -/
theorem _root_.CobordismLow.bandVector_add_int {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (u v : ℝ) (w : ℝ × ℝ) (m : ℤ) :
    bandVector e ((u + m, v), w) = bandVector e ((u, v), w) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, bandVector_add_one he, ih]
  | pred k ih =>
    push_cast at ih ⊢
    rw [← bandVector_add_one he (u + (-(k : ℝ) - 1)) v w]
    rw [show u + (-(k : ℝ) - 1) + 1 = u + -(k : ℝ) by ring, ih]

/-- The core and the dual core of a handle cross transversely. -/
theorem isTransverse_coreCurve (i : Fin g) :
    (H.coreCurve i).IsTransverse (H.dualCurve i) := by
  intro x u h
  obtain ⟨⟨m, rfl⟩, k, rfl⟩ := H.coreCurve_eq_dualCurve h
  set D : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun w ↦
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.core i) (0, 0) w
  have hvel : ∀ (e : ℝ × ℝ → F) (he : IsAnnularBand (𝓡 2) e) (t : ℝ),
      (he.parallel 0).velocity t = (bandVector e ((t, 0), (1, 0))).2 := fun e he t ↦ by
    have hd : HasFDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const 0 t)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (e ∘ fun s : ℝ ↦ (s, (0 : ℝ))) t (1 : ℝ) = _
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) t (he.contMDiff.mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    rfl
  have h1 : (H.coreCurve i).velocity m = D (1, 0) := by
    rw [coreCurve, hvel, ← zero_add (m : ℝ), bandVector_add_int (H.isAnnularBand_core i)]
    rfl
  have h2 : (H.dualCurve i).velocity k = D (0, 4) := by
    rw [dualCurve, hvel, ← zero_add (k : ℝ), bandVector_add_int (H.isAnnularBand_dual i)]
    have hb := H.bandVector_dual i (u := 0) (t := 0) (by norm_num) (by norm_num) 1 0
    norm_num at hb
    exact congrArg (fun w : TangentBundle (𝓡 2) F ↦ (w.2 : EuclideanSpace ℝ (Fin 2))) hb
  rw [h1, h2, eq_top_iff]
  rintro v -
  obtain ⟨⟨a, b⟩, rfl⟩ := ((H.isAnnularBand_core i).bijective_mfderiv (0, 0)).2 v
  set T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (H.core i) (0, 0)
  change T (a, b) ∈ Submodule.span ℝ {T (1, 0), T (0, 4)}
  refine Submodule.mem_span_pair.2 ⟨a, b / 4, ?_⟩
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

end HandleSystem

end CobordismLow
