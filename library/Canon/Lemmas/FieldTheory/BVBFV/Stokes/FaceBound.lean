/-
Integrable bounds on the faces of a contracting cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ScalingTame
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SliceBound

/-!
# Bounds on the faces of a cluster

Along `t ↦ M₀ b + t • M₁ s`, with `s` in `ℝ × U`, let forms of codimension one be bounded, for
small `t`, on velocities which respect the scales of the configuration.  The limit of their values
on a frame of `(b, u)` at `s = (1, u)` is then bounded by a function of `(b, u)` which is integrable
over all `u` and bounded `b`.  The coordinates adapted to a cluster are such families, also where
the point of collapse meets other points.

* `BVBFV.exists_familyFace_bound`: the bound.
* `BVBFV.exists_boundaryFace_bound`, `BVBFV.exists_interiorFace_bound`: the two kinds of cluster.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- An alternating form bounded on a set of vectors is bounded on sums of three of them, up to
sign. -/
theorem abs_apply_le_of_threePieces {W : Type*} [AddCommGroup W] [Module ℝ W] {N : ℕ}
    (f : W [⋀^Fin N]→ₗ[ℝ] ℝ) (P : W → Prop) {R : ℝ}
    (hf : ∀ x, (∀ i, P (x i)) → |f x| ≤ R) {y : Fin N → W}
    (hy : ∀ i, ∃ a b c, P a ∧ P b ∧ P c ∧ y i = a + b - c) : |f y| ≤ 3 ^ N * R := by
  classical
  choose a b c ha hb hc habc using hy
  let v : Fin N → Fin 3 → W := fun i => ![a i, b i, c i]
  let s : Fin 3 → ℝ := ![1, 1, -1]
  have hv : ∀ i l, P (v i l) := fun i l => by
    fin_cases l
    exacts [ha i, hb i, hc i]
  have hs : ∀ l, |s l| = 1 := fun l => by fin_cases l <;> simp [s]
  have hy' : y = fun i => ∑ l, s l • v i l := funext fun i => by
    simp [v, s, Fin.sum_univ_three, habc, sub_eq_add_neg]
  rw [hy', ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun r _ => ?_).trans_eq (b := ∑ _r : Fin N → Fin 3, R) (by simp)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
  simp only [hs, Finset.prod_const_one, one_mul]
  exact hf _ fun i => hv i _

variable {n k m : ℕ} {α : Type*} (cl : Fin k ⊕ Fin m → α)

/-- A map positive on a slice stays positive on its scalings. -/
theorem IsLeadingSeparated.smul {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {M₀ : B →L[ℝ] ConfigurationVector n k m}
    {M₁ : S →L[ℝ] ConfigurationVector n k m} {b : B} {s : S}
    (hz : IsLeadingSeparated cl M₀ M₁ (b, s)) {r : ℝ} (hr : 0 < r) :
    IsLeadingSeparated cl M₀ M₁ (b, r • s) := by
  refine ⟨fun v => ?_, fun pq => ?_⟩
  · have h := hz.1 v
    by_cases h0 : (bulkHeight v).comp M₀ = 0
    · rw [leadingTerm_of_eq_zero M₀ M₁ h0] at h ⊢
      rw [map_smul, map_smul]
      exact mul_pos hr h
    · rwa [leadingTerm_of_ne_zero M₀ M₁ h0] at h ⊢
  · have h := hz.2 pq
    by_cases h0 : (clusterSeparation cl pq).comp M₀ = 0
    · rw [leadingTerm_of_eq_zero M₀ M₁ h0] at h ⊢
      rw [map_smul, map_smul]
      exact smul_ne_zero hr.ne' h
    · rwa [leadingTerm_of_ne_zero M₀ M₁ h0] at h ⊢

/-- Leading scales of a separated family, when those of the limit which are not of the limit alone
are not degenerate. -/
theorem isLeadingSeparated_of_isSeparated {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {M₀ : B →L[ℝ] ConfigurationVector n k m}
    {M₁ : S →L[ℝ] ConfigurationVector n k m} {z : B × S} {t : ℝ} (ht : 0 < t)
    (hsep : IsSeparated cl (M₀ z.1 + t • M₁ z.2))
    (hH : ∀ v, (bulkHeight v).comp M₀ = 0 ∨ (bulkHeight v).comp M₁ = 0 ∨
      0 < bulkHeight v (M₀ z.1))
    (hD : ∀ pq, (clusterSeparation cl pq).comp M₀ = 0 ∨ (clusterSeparation cl pq).comp M₁ = 0 ∨
      clusterSeparation cl pq (M₀ z.1) ≠ 0) :
    IsLeadingSeparated cl M₀ M₁ z := by
  refine ⟨fun v => ?_, fun pq => ?_⟩
  · have h : 0 < bulkHeight v (M₀ z.1 + t • M₁ z.2) := hsep.1 v
    rw [map_add, map_smul, smul_eq_mul] at h
    by_cases h0 : (bulkHeight v).comp M₀ = 0
    · rw [leadingTerm_of_eq_zero M₀ M₁ h0]
      rw [show bulkHeight v (M₀ z.1) = 0 from DFunLike.congr_fun h0 z.1, zero_add] at h
      exact pos_of_mul_pos_right h ht.le
    · rw [leadingTerm_of_ne_zero M₀ M₁ h0]
      rcases hH v with h1 | h1 | h1
      · exact absurd h1 h0
      · rwa [show bulkHeight v (M₁ z.2) = 0 from DFunLike.congr_fun h1 z.2, mul_zero,
          add_zero] at h
      · exact h1
  · have h : clusterSeparation cl pq (M₀ z.1 + t • M₁ z.2) ≠ 0 :=
      sub_ne_zero.2 (hsep.2 _ _ pq.2.1 pq.2.2).symm
    rw [map_add, map_smul] at h
    by_cases h0 : (clusterSeparation cl pq).comp M₀ = 0
    · rw [leadingTerm_of_eq_zero M₀ M₁ h0]
      rw [show clusterSeparation cl pq (M₀ z.1) = 0 from DFunLike.congr_fun h0 z.1, zero_add] at h
      exact fun h' => h (by rw [h', smul_zero])
    · rw [leadingTerm_of_ne_zero M₀ M₁ h0]
      rcases hD pq with h1 | h1 | h1
      · exact absurd h1 h0
      · rwa [show clusterSeparation cl pq (M₁ z.2) = 0 from DFunLike.congr_fun h1 z.2, smul_zero,
          add_zero] at h
      · exact h1

section Family

variable {B U : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]

/-- **The bound on the face of a family.** -/
theorem exists_familyFace_bound (M₀ : B →L[ℝ] ConfigurationVector n k m)
    (M₁ : ℝ × U →L[ℝ] ConfigurationVector n k m) (μB : Measure B) [μB.IsAddHaarMeasure]
    (μU : Measure U) [μU.IsAddHaarMeasure] {N : ℕ} (e : Basis (Fin N) ℝ (B × U)) :
    ∃ (C : ℝ) (g : B × U → ℝ),
      (∀ S : Set B, Bornology.IsBounded S → IntegrableOn g (S ×ˢ univ) (μB.prod μU)) ∧
      ∀ b u, IsLeadingSeparated cl M₀ M₁ (b, (1, u)) →
        ∀ (ω : ℝ → ConfigurationVector n k m [⋀^Fin N]→ₗ[ℝ] ℝ) (R L : ℝ),
          (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Fin N → ConfigurationVector n k m,
            (∀ i, IsClusterTame cl C (M₀ b + t • M₁ (1, u)) (x i)) → |ω t x| ≤ R) →
          Tendsto (fun t => ω t fun i => M₀ (e i).1 + t • M₁ (0, (e i).2)) (𝓝[>] 0) (𝓝 L) →
          |L| ≤ R * g (b, u) := by
  classical
  let H := fun v : Fin k => leadingTerm M₀ M₁ (bulkHeight v)
  let D := fun pq : ClusterPair cl => leadingTerm M₀ M₁ (clusterSeparation cl pq)
  obtain ⟨C₀, g, hg, hbound⟩ := exists_sliceBound H D μB μU e
  obtain ⟨C, hC⟩ := exists_threePieces cl M₀ M₁ (max C₀ 1)
  refine ⟨C, fun x => 3 ^ N * g x, fun S hS => (hg S hS).const_mul _,
    fun b u hz ω R L hω hlim => ?_⟩
  let T : ℝ → B × ℝ × U →ₗ[ℝ] ConfigurationVector n k m := fun t =>
    (M₀.coprod (t • M₁)).toLinearMap
  have hT : ∀ t x, T t x = M₀ x.1 + t • M₁ x.2 := fun t x => by simp [T]
  have hzr : ∀ r : ℝ, 0 < r → IsLeadingSeparated cl M₀ M₁ (scaledSlice b u r) := fun r hr => by
    have h := hz.smul cl hr
    simpa [scaledSlice, Prod.smul_mk] using h
  have hconf : ∀ t r : ℝ, M₀ b + t • M₁ (r, r • u) = M₀ b + (t * r) • M₁ (1, u) := fun t r => by
    rw [show ((r, r • u) : ℝ × U) = r • (1, u) by simp, map_smul, smul_smul]
  have hmap : ∀ r : ℝ, 0 < r → Tendsto (fun t => t * r) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := fun r hr =>
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const r,
      eventually_mem_nhdsWithin.mono fun t ht => mul_pos ht hr⟩
  -- the bound on combinations of three tame velocities
  have hthree : ∀ r : ℝ, 0 < r → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y : Fin N → B × ℝ × U,
      (∀ i, ∃ a c d, IsClusterTame cl C (M₀ b + t • M₁ (r, r • u)) a ∧
        IsClusterTame cl C (M₀ b + t • M₁ (r, r • u)) c ∧
        IsClusterTame cl C (M₀ b + t • M₁ (r, r • u)) d ∧ T t (y i) = a + c - d) →
      |ω (t * r) (T t ∘ y)| ≤ 3 ^ N * R := by
    intro r hr
    filter_upwards [(hmap r hr).eventually hω] with t ht y hy
    refine abs_apply_le_of_threePieces _
      (IsClusterTame cl C (M₀ b + t • M₁ (r, r • u))) (fun x hx => ht x fun i => ?_) hy
    rw [← hconf]
    exact hx i
  have hmono : ∀ {z x}, (∀ j, 0 < H j z) → IsLinearScaleTame H D C₀ z x →
      IsLinearScaleTame H D (max C₀ 1) z x := by
    intro z x hH ⟨hn, σ, lam, hlam, hls, h1, h2⟩
    have hle : C₀ ≤ max C₀ 1 := le_max_left _ _
    exact ⟨hn.trans hle, σ, lam, hlam, hls.trans hle,
      fun j => ⟨(h1 j).1, fun h => ⟨((h1 j).2 h).1.trans (mul_le_mul_of_nonneg_right hle (hH j).le),
        ((h1 j).2 h).2.trans (mul_le_mul_of_nonneg_right hle (hH j).le)⟩⟩,
      fun a => ⟨(h2 a).1, fun h => ⟨((h2 a).2 h).1.trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
        ((h2 a).2 h).2.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩⟩⟩
  refine le_trans (hbound b u (fun r hr => ⟨(hzr r hr).1, (hzr r hr).2⟩)
    (fun r t => (ω (t * r)).compLinearMap (T t)) (3 ^ N * R) L (fun r hr => ?_)
    (fun r hr x hx => ?_) fun r hr => ?_) (le_of_eq (by ring))
  · -- tame vectors split into three tame velocities
    filter_upwards [hthree r hr, (hC _ (hzr r hr)).1] with t ht hsplit x hx
    refine ht x fun i => ?_
    obtain ⟨a, c, d, ha, hc, hd, heq⟩ := hsplit (x i) (hmono (hzr r hr).1 (hx i))
    exact ⟨a, c, d, ha, hc, hd, (hT t _).trans heq⟩
  · -- multiples of the scaling are tame
    obtain ⟨i₀, hi₀⟩ := hx
    have hexists : ∀ v : B × ℝ × U, ∃ c : ℝ, 0 < c ∧
        IsLinearScaleTame H D (max C₀ 1) (scaledSlice b u r) (c • v) := by
      intro v
      have h1 := eventually_mul_le one_pos ‖v‖
      have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ j, c * |H j v| ≤ H j (scaledSlice b u r) :=
        eventually_all.2 fun j => eventually_mul_le ((hzr r hr).1 j) _
      have h3 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ a, c * coordinateNorm (D a v) ≤
          coordinateNorm (D a (scaledSlice b u r)) :=
        eventually_all.2 fun a => eventually_mul_le (coordinateNorm_pos ((hzr r hr).2 a)) _
      obtain ⟨c, c1, c2, c3, hc⟩ := (h1.and (h2.and (h3.and eventually_mem_nhdsWithin))).exists
      have hc : 0 < c := hc
      have h1C : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
      refine ⟨c, hc, ?_, 0, 0, le_rfl, by simp [zero_le_one.trans h1C],
        fun j => ⟨fun h => absurd h ((hzr r hr).1 j).not_ge, fun h => ⟨?_, ?_⟩⟩,
        fun a => ⟨fun h => absurd h (coordinateNorm_pos ((hzr r hr).2 a)).not_ge,
          fun h => ⟨?_, ?_⟩⟩⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        exact c1.trans h1C
      · rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hc]
        exact (c2 j).trans (le_mul_of_one_le_left ((hzr r hr).1 j).le h1C)
      · rw [zero_mul]
        exact mul_nonneg (zero_le_one.trans h1C) h.le
      · rw [map_smul, coordinateNorm_smul, abs_of_pos hc]
        exact (c3 a).trans (le_mul_of_one_le_left (norm_nonneg _) h1C)
      · rw [zero_mul]
        exact mul_nonneg (zero_le_one.trans h1C) h.le
    choose c hc0 hc using fun i => hexists (x i)
    rw [Metric.tendsto_nhds]
    intro ε hε
    set P := ∏ i ∈ Finset.univ \ {i₀}, c i
    have hP : 0 < P := Finset.prod_pos fun i _ => hc0 i
    set K := (|3 ^ N * R| + 1) / (ε * P)
    have hK : 0 < K := div_pos (by positivity) (mul_pos hε hP)
    filter_upwards [hthree r hr, (hC _ (hzr r hr)).1, (hC _ (hzr r hr)).2 K hK.le]
      with t ht hsplit hdil
    let c' := Function.update c i₀ K
    have hy := ht (fun i => c' i • x i) fun i => ?_
    · rw [show (T t ∘ fun i => c' i • x i) = fun i => c' i • T t (x i) from
        funext fun i => map_smul _ _ _, ← AlternatingMap.coe_multilinearMap,
        MultilinearMap.map_smul_univ, Finset.prod_update_of_mem (Finset.mem_univ i₀), smul_eq_mul,
        abs_mul, abs_of_pos (mul_pos hK hP)] at hy
      rw [dist_zero_right, Real.norm_eq_abs]
      refine lt_of_mul_lt_mul_left (lt_of_le_of_lt hy ?_) (mul_pos hK hP).le
      calc 3 ^ N * R < |3 ^ N * R| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
        _ = K * P * ε := by
          simp only [K]
          field_simp
    · by_cases hi : i = i₀
      · subst hi
        refine ⟨_, _, _, hdil, hdil, hdil, ?_⟩
        rw [add_sub_cancel_right, hT, hi₀]
        simp only [c', Function.update_self, scaledSlice, Prod.smul_mk, smul_zero, map_zero,
          zero_add, ← smul_smul]
        rw [← Prod.smul_mk, map_smul, smul_comm]
      · obtain ⟨a, d, f, ha, hd, hf, heq⟩ := hsplit _ (hc i)
        refine ⟨a, d, f, ha, hd, hf, ?_⟩
        simp only [c', Function.update_of_ne hi]
        exact (hT t _).trans heq
  · refine (hlim.comp (hmap r hr)).congr fun t => ?_
    show ω (t * r) _ = ω (t * r) _
    refine congrArg _ (funext fun i => ?_)
    show _ = T t (sliceFrame r (e i))
    rw [hT, sliceFrame_apply, show ((0 : ℝ), r • (e i).2) = r • ((0 : ℝ), (e i).2) by simp,
      map_smul, smul_smul]

end Family

section Boundary

variable {k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The coordinates at a boundary cluster are a linear family. -/
theorem boundaryModelMap_eq_add (t : ℝ) (b : ConfigurationVector n kOut (mOut + 1))
    (s : ℝ × ConfigurationVector n k' m') :
    boundaryModelMap σ π t (b, s) =
      boundaryModelMap σ π 0 (b, 0) + t • boundaryModelMap σ π 1 (0, s) := by
  refine Prod.ext (funext fun v => ?_) (funext fun c => ?_)
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        boundaryModelMap_fst_inl, zero_smul, one_smul, Prod.snd_zero, Pi.zero_apply, map_zero,
        add_zero, zero_add]
      congr 2
    · simp [boundaryModelMap_fst_inr]
  · obtain ⟨i | i, rfl⟩ := π.surjective c
    · simp [boundaryModelMap_snd_inl]
    · simp [boundaryModelMap_snd_inr]

/-- **The bound on the face of a cluster at the boundary**, at every collapse. -/
theorem exists_boundaryFace_bound {N : ℕ}
    (e : Basis (Fin N) ℝ
      (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) :
    ∃ (C : ℝ) (g : ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m' → ℝ),
      (∀ S : Set (ConfigurationVector n kOut (mOut + 1)), Bornology.IsBounded S →
        IntegrableOn g (S ×ˢ univ) (volume.prod volume)) ∧
      ∀ b u, (∃ t > 0, IsSeparated cl (boundaryModelMap σ π t (b, boundarySlice u))) →
        (∀ p ∈ boundaryClusterSet σ π, ∀ q ∉ boundaryClusterSet σ π, cl p = cl q →
          configurationPosition q (boundaryModelMap σ π 0 (b, boundarySlice u)) ≠
            configurationPosition p (boundaryModelMap σ π 0 (b, boundarySlice u))) →
        ∀ (ω : ℝ → ConfigurationVector n k m [⋀^Fin N]→ₗ[ℝ] ℝ) (R L : ℝ),
          (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Fin N → ConfigurationVector n k m,
            (∀ i, IsClusterTame cl C (boundaryModelMap σ π t (b, boundarySlice u)) (x i)) →
              |ω t x| ≤ R) →
          Tendsto (fun t => ω t fun i => boundaryModelMap σ π t ((e i).1, (0, (e i).2)))
            (𝓝[>] 0) (𝓝 L) →
          |L| ≤ R * g (b, u) := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := kOut) (m := mOut + 1)
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k') (m := m')
  let M₀ := (boundaryModelMap (n := n) σ π 0).comp (ContinuousLinearMap.inl ℝ _ _)
  let M₁ := (boundaryModelMap (n := n) σ π 1).comp (ContinuousLinearMap.inr ℝ _ _)
  have hM : ∀ t b s, boundaryModelMap σ π t (b, s) = M₀ b + t • M₁ s := boundaryModelMap_eq_add σ π
  obtain ⟨C, g, hg, hbound⟩ := exists_familyFace_bound cl M₀ M₁ volume volume e
  refine ⟨C, g, fun S hS => hg S hS, fun b u ⟨t, ht, hsep⟩ hfoot ω R L hω hlim => ?_⟩
  have hout : ∀ p ∉ boundaryClusterSet σ π, ∀ s, configurationPosition p (M₁ s) = 0 :=
    fun p hp s => by
      refine (configurationPosition_boundaryModelMap_of_notMem σ π hp 1 (0, s)).trans ?_
      rw [← configurationPosition_boundaryModelMap_of_notMem σ π hp 0, hM, zero_smul, add_zero,
        map_zero, map_zero]
  have hin : ∀ p ∈ boundaryClusterSet σ π, ∀ y : ConfigurationVector n kOut (mOut + 1),
      configurationPosition p (M₀ y) = horizontalLift n (y.2 0) := fun p hp y => by
    refine (configurationPosition_boundaryModelMap_of_mem σ π hp 0 (y, 0)).trans ?_
    rw [zero_smul, add_zero]
  have hz : IsLeadingSeparated cl M₀ M₁ (b, (1, u)) := by
    refine isLeadingSeparated_of_isSeparated cl ht (by rw [← hM]; exact hsep) (fun v => ?_)
      fun pq => ?_
    · by_cases hv : Sum.inl v ∈ boundaryClusterSet σ π
      · refine Or.inl (ContinuousLinearMap.ext fun y => ?_)
        show configurationPosition (Sum.inl v) (M₀ y) 0 = 0
        rw [hin _ hv, horizontalLift_apply_zero]
      · refine Or.inr (Or.inl (ContinuousLinearMap.ext fun s => ?_))
        show configurationPosition (Sum.inl v) (M₁ s) 0 = 0
        rw [hout _ hv]
        rfl
    · obtain ⟨⟨p, q⟩, hpq, -⟩ := pq
      by_cases hp : p ∈ boundaryClusterSet σ π <;> by_cases hq : q ∈ boundaryClusterSet σ π
      · refine Or.inl (ContinuousLinearMap.ext fun y => ?_)
        simp [clusterSeparation, hin _ hp, hin _ hq]
      · refine Or.inr (Or.inr (sub_ne_zero.2 ?_))
        simpa [hM] using hfoot p hp q hq hpq
      · refine Or.inr (Or.inr (sub_ne_zero.2 fun h => ?_))
        exact hfoot q hq p hp hpq.symm (by simpa [hM] using h.symm)
      · refine Or.inr (Or.inl (ContinuousLinearMap.ext fun s => ?_))
        simp [clusterSeparation, hout _ hp, hout _ hq]
  refine hbound b u hz ω R L ?_ ?_
  · simpa only [boundarySlice, hM] using hω
  · simpa only [hM] using hlim

end Boundary

section Interior

variable {j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The coordinates at a cluster in the interior are a linear family. -/
theorem interiorModelMap_eq_add (t : ℝ) (b : ConfigurationVector n (kOut + 1) m)
    (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    interiorModelMap σ t (b, s) =
      interiorModelMap σ 0 (b, 0) + t • interiorModelMap σ 1 (0, s) := by
  refine Prod.ext (funext fun v => ?_) (by simp [interiorModelMap_snd])
  obtain ⟨i | i, rfl⟩ := σ.surjective v
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      interiorModelMap_fst_inl, zero_smul, one_smul, Prod.fst_zero, Pi.zero_apply, add_zero,
      zero_add]
    congr 2
  · simp [interiorModelMap_fst_inr]

/-- The relative positions on the cone over the slice `ε`. -/
def interiorSliceCone (ε : ℝ) :
    ℝ × ConfigurationVector n j 1 →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => interiorSlice (ε * x.1) x.2
      map_add' := fun x y => by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · ext l
          refine Fin.cases ?_ (fun l => ?_) l <;> simp [interiorSlice, interiorRelative, mul_add]
        · simp [interiorSlice, interiorRelative]
      map_smul' := fun c x => by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · ext l
          refine Fin.cases ?_ (fun l => ?_) l <;>
            simp [interiorSlice, interiorRelative, mul_left_comm]
        · simp [interiorSlice, interiorRelative] }

theorem interiorSliceCone_apply (ε r : ℝ) (u : ConfigurationVector n j 1) :
    interiorSliceCone ε (r, u) = interiorSlice (ε * r) u :=
  rfl

/-- **The bound on the face of a cluster in the interior**, at every collapse off the boundary. -/
theorem exists_interiorFace_bound (ε : ℝ) {N : ℕ}
    (e : Basis (Fin N) ℝ (ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1)) :
    ∃ (C : ℝ) (g : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1 → ℝ),
      (∀ S : Set (ConfigurationVector n (kOut + 1) m), Bornology.IsBounded S →
        IntegrableOn g (S ×ˢ univ) (volume.prod volume)) ∧
      ∀ b u, 0 < b.1 0 0 →
        (∃ t > 0, IsSeparated cl (interiorModelMap σ t (b, interiorSlice ε u))) →
        (∀ p ∈ interiorClusterSet (m := m) σ, ∀ q ∉ interiorClusterSet (m := m) σ, cl p = cl q →
          configurationPosition q (interiorModelMap σ 0 (b, interiorSlice ε u)) ≠
            configurationPosition p (interiorModelMap σ 0 (b, interiorSlice ε u))) →
        ∀ (ω : ℝ → ConfigurationVector n k m [⋀^Fin N]→ₗ[ℝ] ℝ) (R L : ℝ),
          (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Fin N → ConfigurationVector n k m,
            (∀ i, IsClusterTame cl C (interiorModelMap σ t (b, interiorSlice ε u)) (x i)) →
              |ω t x| ≤ R) →
          Tendsto (fun t => ω t fun i => interiorModelMap σ t ((e i).1, interiorSlice 0 (e i).2))
            (𝓝[>] 0) (𝓝 L) →
          |L| ≤ R * g (b, u) := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := kOut + 1) (m := m)
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  let M₀ := (interiorModelMap (n := n) (m := m) σ 0).comp (ContinuousLinearMap.inl ℝ _ _)
  let M₁ := ((interiorModelMap (n := n) (m := m) σ 1).comp (ContinuousLinearMap.inr ℝ _ _)).comp
    (interiorSliceCone ε)
  have hM : ∀ t b r u, interiorModelMap σ t (b, interiorSlice (ε * r) u) =
      M₀ b + t • M₁ (r, u) := fun t b r u => interiorModelMap_eq_add σ t b _
  obtain ⟨C, g, hg, hbound⟩ := exists_familyFace_bound cl M₀ M₁ volume volume e
  refine ⟨C, g, fun S hS => hg S hS, fun b u hb ⟨t, ht, hsep⟩ hfoot ω R L hω hlim => ?_⟩
  have hout : ∀ p ∉ interiorClusterSet (m := m) σ, ∀ s, configurationPosition p (M₁ s) = 0 :=
    fun p hp s => by
      refine (configurationPosition_interiorModelMap_of_notMem σ hp 1
        (0, interiorSliceCone ε s)).trans ?_
      rw [← configurationPosition_interiorModelMap_of_notMem σ hp 0, interiorModelMap_eq_add,
        zero_smul, add_zero, show ((0, 0) : InteriorModel n j kOut m) = 0 from rfl, map_zero,
        map_zero]
  have hin : ∀ p ∈ interiorClusterSet (m := m) σ, ∀ y : ConfigurationVector n (kOut + 1) m,
      configurationPosition p (M₀ y) = y.1 0 := fun p hp y => by
    refine (configurationPosition_interiorModelMap_of_mem σ hp 0 (y, 0)).trans ?_
    rw [zero_smul, add_zero]
  have h0 : ∀ q, configurationPosition q (interiorModelMap σ 0 (b, interiorSlice ε u)) =
      configurationPosition q (M₀ b) := fun q => by
    rw [show interiorSlice ε u = interiorSlice (ε * 1) u by rw [mul_one], hM, zero_smul, add_zero]
  have hz : IsLeadingSeparated cl M₀ M₁ (b, (1, u)) := by
    refine isLeadingSeparated_of_isSeparated cl ht (by rw [← hM, mul_one]; exact hsep) (fun v => ?_)
      fun pq => ?_
    · by_cases hv : Sum.inl v ∈ interiorClusterSet (m := m) σ
      · refine Or.inr (Or.inr ?_)
        show 0 < configurationPosition (Sum.inl v) (M₀ b) 0
        rwa [hin _ hv]
      · refine Or.inr (Or.inl (ContinuousLinearMap.ext fun s => ?_))
        show configurationPosition (Sum.inl v) (M₁ s) 0 = 0
        rw [hout _ hv]
        rfl
    · obtain ⟨⟨p, q⟩, hpq, -⟩ := pq
      by_cases hp : p ∈ interiorClusterSet (m := m) σ <;>
        by_cases hq : q ∈ interiorClusterSet (m := m) σ
      · refine Or.inl (ContinuousLinearMap.ext fun y => ?_)
        simp [clusterSeparation, hin _ hp, hin _ hq]
      · refine Or.inr (Or.inr (sub_ne_zero.2 ?_))
        simpa [h0] using hfoot p hp q hq hpq
      · refine Or.inr (Or.inr (sub_ne_zero.2 fun h => ?_))
        exact hfoot q hq p hp hpq.symm (by simpa [h0] using h.symm)
      · refine Or.inr (Or.inl (ContinuousLinearMap.ext fun s => ?_))
        simp [clusterSeparation, hout _ hp, hout _ hq]
  refine hbound b u hz ω R L ?_ ?_
  · simpa only [← hM, mul_one] using hω
  · simpa only [← hM, mul_zero] using hlim

end Interior

end BVBFV
