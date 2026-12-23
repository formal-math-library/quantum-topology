/-
The density of an interior face is integrable over the relative positions at every configuration.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceIntegrable

/-!
# Integrable fibres of the faces in the interior

The bound of the density of a face in the interior is integrable over the relative positions at
almost every outer configuration.  Halving a cluster towards a nearby point compares the
velocities respecting the scales of the cluster at two outer configurations, so the density is
integrable over the relative positions at every outer configuration of distinct points off the
boundary.

* `BVBFV.integrableOn_interiorDensity_fibre`: the integrability.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Module
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}
  {G : GaugeData n P.M P.N} {S : List (PointFactor n k m P.M P.N)}

/-- Two points which stay apart, each off the boundary or moving along it, have tame velocities
once these are bounded. -/
theorem isPairTame_of_apart {C C' δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hCC : C ≤ C')
    (hCδ : C ≤ C' * δ) {a b v v' : EuclideanSpace ℝ (Fin (n + 1))}
    (ha : δ ≤ a 0 ∨ (a 0 = 0 ∧ v 0 = 0)) (hab : δ ≤ coordinateNorm (b - a)) (hv : ‖v‖ ≤ C)
    (hvv : coordinateNorm (v' - v) ≤ C) :
    IsPairTame C' a b (v, v') := by
  have hC' : 0 ≤ C' := hC.trans hCC
  refine ⟨hv.trans hCC, 0, 0, le_rfl, by simpa using hC', fun h => ?_, fun h => ⟨?_, ?_⟩,
    fun h => absurd h (not_le.2 (hδ.trans_le hab)), fun _ => ⟨?_, ?_⟩⟩
  · rcases ha with ha | ⟨-, hv0⟩
    · exact absurd h (not_le.2 (hδ.trans_le ha))
    · simpa using hv0
  · rcases ha with ha | ⟨ha, -⟩
    · refine le_trans ?_ (hCδ.trans (mul_le_mul_of_nonneg_left ha hC'))
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans hv
    · exact absurd ha h.ne'
  · simpa using mul_nonneg hC' h.le
  · exact hvv.trans (hCδ.trans (mul_le_mul_of_nonneg_left hab hC'))
  · simpa [coordinateNorm] using
      mul_nonneg hC' (norm_nonneg (EuclideanSpace.equiv (Fin (n + 1)) ℝ (b - a)))

variable {j kOut : ℕ} {σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k}

/-- The scaling of a scaled configuration. -/
theorem interiorScaling_interiorModelMap (r t : ℝ) (z : InteriorModel n j kOut m) :
    interiorScaling σ r (interiorModelMap σ t z) = interiorModelMap σ (r * t) z := by
  obtain ⟨b, s⟩ := z
  rw [show interiorModelMap σ t (b, s) = interiorModelMap σ 1 (b, t • s) by
    rw [interiorModelMap_smul, one_mul]]
  rw [interiorScaling, ContinuousLinearMap.comp_apply, interiorModelCoordinates_modelMap,
    interiorModelMap_smul]

variable (σ) in
/-- The class of a point: the cluster, or the point alone. -/
private def clusterClass (p : Fin k ⊕ Fin m) : Option (Fin k ⊕ Fin m) :=
  open Classical in if p ∈ interiorClusterSet (m := m) σ then none else some p

private theorem mem_of_clusterClass_eq {p q : Fin k ⊕ Fin m} (hne : p ≠ q)
    (h : clusterClass σ p = clusterClass σ q) :
    p ∈ interiorClusterSet (m := m) σ ∧ q ∈ interiorClusterSet (m := m) σ := by
  unfold clusterClass at h
  split_ifs at h with hp hq
  · exact ⟨hp, hq⟩
  · exact absurd (Option.some.inj h) hne

variable (σ) in
/-- Halving a cluster towards a point off the boundary takes velocities respecting the scales of
the cluster to velocities respecting those of every clustering, where the other pairs stay
apart. -/
private theorem exists_halving_tame {α : Type*} (cl : Fin k ⊕ Fin m → α) (C : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C', ∀ (w w' x : ConfigurationVector n k m) (f : EuclideanSpace ℝ (Fin (n + 1))), δ ≤ f 0 →
      (∀ i, δ ≤ w.1 (σ (Sum.inl i)) 0) → (∀ v, δ ≤ w'.1 v 0) →
      (∀ p q, cl p = cl q → p ≠ q →
        ¬(p ∈ interiorClusterSet (m := m) σ ∧ q ∈ interiorClusterSet (m := m) σ) →
        δ ≤ coordinateNorm (configurationPosition q w' - configurationPosition p w')) →
      (∀ i, w'.1 (σ (Sum.inl i)) = f + (2⁻¹ : ℝ) • (w.1 (σ (Sum.inl i)) - f)) →
      IsClusterTame (clusterClass (m := m) σ) C w x →
      IsClusterTame cl C' w' (interiorScaling σ (2⁻¹ : ℝ) x) := by
  set L := interiorScaling (n := n) (m := m) σ (2⁻¹ : ℝ)
  let Kc := ‖((EuclideanSpace.equiv (Fin (n + 1)) ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ))‖
  set C₁ := max |C| (2 * |C| / δ)
  set C₂ := max C₁ (‖L‖ * |C|)
  set C₃ := max ((1 + ‖horizontalLift n‖) * C₂) (Kc * (2 * ((1 + ‖horizontalLift n‖) * C₂)))
  refine ⟨max (max C₂ C₃) (C₃ / δ), fun w w' x f hf hw hw' hsep hpos hx => ?_⟩
  obtain ⟨hxn, hxp⟩ := hx
  have hC₀ : ‖x‖ ≤ |C| := hxn.trans (le_abs_self C)
  have hLn : ‖L x‖ ≤ C₂ := ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hC₀ (norm_nonneg _))).trans (le_max_right _ _)
  have hC₂0 : 0 ≤ C₂ := le_max_of_le_left (le_max_of_le_left (abs_nonneg C))
  refine ⟨hLn.trans (le_max_of_le_left (le_max_left _ _)), fun p q hc hne => ?_⟩
  by_cases hmem : p ∈ interiorClusterSet (m := m) σ ∧ q ∈ interiorClusterSet (m := m) σ
  · obtain ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩ := hmem
    have hvel : ∀ c, configurationPosition (Sum.inl (σ (Sum.inl c))) (L x) =
        x.1 (σ (Sum.inl 0)) + (2⁻¹ : ℝ) •
          (configurationPosition (Sum.inl (σ (Sum.inl c))) x - x.1 (σ (Sum.inl 0))) := by
      intro c
      have h := configurationPosition_interiorModelMap_of_mem (m := m) σ
        (p := Sum.inl (σ (Sum.inl c))) ⟨c, rfl⟩ (2⁻¹ : ℝ) (interiorModelCoordinates σ x)
      rw [interiorModelMap_coordinates, ← interiorModelMap_fst_first σ 1,
        interiorModelMap_coordinates] at h
      exact h
    have hg : ‖x.1 (σ (Sum.inl 0))‖ ≤ |C| :=
      ((norm_le_pi_norm _ _).trans (norm_fst_le _)).trans hC₀
    have key := ((hxp _ _ (by simp [clusterClass, interiorClusterSet]) hne).contract_interior
      (C' := C₁) hδ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) (le_abs_self C) (le_max_left _ _)
      (le_max_right _ _) (by simpa [configurationPosition_inl] using hw a) hf hg)
    refine IsPairTame.mono (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))) ?_ ?_
    · simpa [configurationPosition_inl] using hδ.le.trans (hw' (σ (Sum.inl a)))
    simp only [Function.comp_apply, configurationPosition_inl, hpos] at key ⊢
    rw [← configurationPosition_inl (σ (Sum.inl a)) (L x), hvel,
      ← configurationPosition_inl (σ (Sum.inl c)) (L x), hvel]
    simpa [configurationPosition_inl] using key
  · have h0 : 0 ≤ configurationPosition p w' 0 := by
      rcases p with v | c
      · exact hδ.le.trans (hw' v)
      · exact (horizontalLift_apply_zero _).ge
    refine IsPairTame.mono le_rfl h0 (isPairTame_of_apart (C := C₃)
      (le_max_of_le_left (by positivity)) hδ (le_max_of_le_left (le_max_right _ _))
      ((div_le_iff₀ hδ).1 (le_max_right _ _)) ?_ (hsep p q hc hne hmem) ?_ ?_)
    · rcases p with v | c
      · exact Or.inl (hw' v)
      · exact Or.inr ⟨horizontalLift_apply_zero _, horizontalLift_apply_zero _⟩
    · exact (norm_configurationPosition_le hLn p).trans (le_max_left _ _)
    · refine ((((EuclideanSpace.equiv (Fin (n + 1)) ℝ) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))).trans (le_max_right _ _)
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_configurationPosition_le hLn p, norm_configurationPosition_le hLn q]

variable {z₀ : P.M}

/-- **The density of a face in the interior is integrable over the relative positions** at every
outer configuration of distinct points off the boundary. -/
theorem integrableOn_interiorDensity_fibre (heta : IsSmoothOnTwoPoints P G.eta)
    (hbase : (x₀, y₀) ∈ interiorLocus P σ) (hz₀ : z₀ = x₀ (σ (Sum.inl 0)))
    (hS : ∀ i ∈ S, i.IsRegular) {b : ConfigurationVector n (kOut + 1) m}
    (hb : b ∈ straightInterior P (Fin.cons z₀ (outerBulk P x₀ σ)) y₀)
    (hcol : interiorModelMap σ 0 (b, 0) ∈ straightRegion P x₀ y₀) (ε : ℝ) :
    IntegrableOn (fun u => interiorDensity σ P x₀ y₀ G S ε (b, u)) (interiorDomain ε) := by
  classical
  rcases (interiorDomain (n := n) (j := j) ε).eq_empty_or_nonempty with he | ⟨u₀, hu₀⟩
  · rw [he]
    exact integrableOn_empty
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := kOut + 1) (m := m)
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  set H := b.1 0 0 with hH
  have hH0 : 0 < H := hb.2 0
  let e := ((configurationBasis n (kOut + 1) m).prod
    (configurationBasis n j 1)).reindex finSumFinEquiv
  obtain ⟨C, g, hg, hbound⟩ := exists_interiorFace_bound (clusterClass (m := m) σ) σ ε e
  -- the collapsed configuration
  set v₀ := interiorModelMap σ 0 (b, 0) with hv₀
  have hblow : ∀ s, interiorBlowup σ (0, b, s) = v₀ := fun s => by
    rw [interiorBlowup, interiorModelMap_eq_add, zero_smul, add_zero]
  have hrel : ∀ u, (Fin.cons 0 (interiorSlice ε u) : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)))
      = interiorRelative ε u := fun u => funext fun i => by
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]
  have hZ : ∀ u ∈ interiorDomain ε,
      ((0 : ℝ), b, interiorSlice ε u) ∈ interiorBlowupRegion σ P x₀ y₀ z₀ := fun u hu =>
    ⟨le_rfl, show Function.Injective (Fin.cons 0 (interiorSlice ε u) : Fin (j + 2) → _) by
      rw [hrel]; exact hu, hb, (hblow _).symm ▸ hcol, fun h => absurd h (lt_irrefl _)⟩
  have hptne : ∀ p q : Fin k ⊕ Fin m, p ≠ q →
      ¬(p ∈ interiorClusterSet (m := m) σ ∧ q ∈ interiorClusterSet (m := m) σ) →
      configurationPoint P.incl (straightBulk P x₀ v₀) (straightBoundary P y₀ v₀) p ≠
        configurationPoint P.incl (straightBulk P x₀ v₀) (straightBoundary P y₀ v₀) q := by
    intro p q hne hnot
    have h := configurationPoint_interiorBlowup_ne hbase hz₀ (hZ u₀ hu₀) hne
      fun a c hac => hnot ⟨⟨a, hac.1⟩, ⟨c, hac.2⟩⟩
    rwa [hblow] at h
  have hap : IsApart P x₀ y₀ v₀ := fun p q hc => hptne p q (fun h => hc (h ▸ rfl))
    fun hmem => hc (by
      obtain ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩ := hmem
      exact (hbase a).trans (hbase c).symm)
  obtain ⟨K, hK, hKreg, hKap, hKnhds⟩ := exists_compact_straightRegion (P := P) (x₀ := x₀)
    (y₀ := y₀) isCompact_singleton (singleton_subset_iff.2 hcol) fun v hv => hv ▸ hap
  -- heights and separations at the collapsed configuration
  have hheight : ∀ i, 0 < v₀.1 i 0 := fun i => by
    obtain ⟨a | a, rfl⟩ := σ.surjective i
    · simpa [hv₀, interiorModelMap_fst_inl] using hb.2 0
    · simpa [hv₀, interiorModelMap_fst_inr] using hb.2 a.succ
  have hsep : ∀ p q : Fin k ⊕ Fin m, straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q → p ≠ q →
      ¬(p ∈ interiorClusterSet (m := m) σ ∧ q ∈ interiorClusterSet (m := m) σ) →
      0 < coordinateNorm (configurationPosition q v₀ - configurationPosition p v₀) := by
    intro p q hc hne hnot
    refine coordinateNorm_pos (sub_ne_zero.2 fun h => hptne p q hne hnot ?_)
    rw [straightPoint_eq hcol, straightPoint_eq hcol, hc, h]
  obtain ⟨δ, ⟨hδH, hδi, hδsep⟩, hδ⟩ : ∃ δ, (δ < H / 4 ∧ (∀ i, δ < v₀.1 i 0) ∧
      ∀ p q : Fin k ⊕ Fin m, straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q → p ≠ q →
        ¬(p ∈ interiorClusterSet (m := m) σ ∧ q ∈ interiorClusterSet (m := m) σ) →
        δ < coordinateNorm (configurationPosition q v₀ - configurationPosition p v₀)) ∧
      0 < δ := by
    have h1 : ∀ c : ℝ, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < c := fun c hc =>
      nhdsWithin_le_nhds (eventually_lt_nhds hc)
    refine (((h1 _ (by positivity)).and ((eventually_all.2 fun i => h1 _ (hheight i)).and
      (eventually_all.2 fun p => eventually_all.2 fun q => ?_))).and self_mem_nhdsWithin).exists
    by_cases hpq : straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q ∧ p ≠ q ∧
        ¬(p ∈ interiorClusterSet (m := m) σ ∧ q ∈ interiorClusterSet (m := m) σ)
    · filter_upwards [h1 _ (hsep p q hpq.1 hpq.2.1 hpq.2.2)] with δ hδ _ _ _ using hδ
    · exact Eventually.of_forall fun δ hc hne hnot => absurd ⟨hc, hne, hnot⟩ hpq
  obtain ⟨C', hC'⟩ := exists_halving_tame (n := n) σ (straightCentre P x₀ y₀) C hδ
  obtain ⟨R, -, hR⟩ := exists_straightWedge_bound (G := G) heta hK hKreg hKap hS C'
    (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n))
  -- an outer configuration nearby with an integrable bound
  set A : Set (ConfigurationVector n (kOut + 1) m) :=
    Metric.ball b 1 ∩ ((fun c => c.1 0 0) ⁻¹' Ioo (H / 2) (3 / 2 * H) ∩
      ⋂ i, (fun c => c.1 i 0) ⁻¹' Ioi 0)
  have hcoord : ∀ i, Continuous fun c : ConfigurationVector n (kOut + 1) m => c.1 i 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
      ((continuous_apply i).comp continuous_fst)
  have hA : IsOpen A := Metric.isOpen_ball.inter ((isOpen_Ioo.preimage (hcoord 0)).inter
    (isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (hcoord i)))
  have hAb : b ∈ A := ⟨Metric.mem_ball_self one_pos,
    ⟨show H / 2 < H by linarith, show H < 3 / 2 * H by linarith⟩, mem_iInter.2 hb.2⟩
  obtain ⟨b', ⟨-, hb'0, hb'i⟩, hgint⟩ : ∃ b' ∈ A, Integrable (fun u => g (b', u)) := by
    have hne : NeBot (ae (volume.restrict A)) :=
      ae_neBot.2 (by rw [Ne, Measure.restrict_eq_zero]; exact hA.measure_ne_zero _ ⟨b, hAb⟩)
    have h := hg A (Metric.isBounded_ball.subset inter_subset_left)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact ((ae_restrict_mem hA.measurableSet).and h.prod_right_ae).exists
  obtain ⟨hcont, hlim⟩ := exists_interiorDensity_limit (G := G) heta hbase hz₀ hS ε
  have hmeas : MeasurableSet (interiorDomain (n := n) (j := j) ε) :=
    (isOpen_interiorSliceDomain ε).measurableSet
  refine Integrable.mono' (hgint.restrict.const_mul R)
    ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn hZ).aestronglyMeasurable
      hmeas) ?_
  filter_upwards [ae_restrict_mem hmeas] with u hu
  rw [Real.norm_eq_abs]
  set s := interiorSlice ε u
  have hhalf : Tendsto (fun t : ℝ => 2⁻¹ * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht =>
        mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) ht⟩
  -- the target configurations
  have hmap : ∀ z : InteriorModel n j kOut m, Continuous fun t => interiorModelMap σ t z :=
    fun z => by
    have h : Continuous fun t : ℝ => ((t, z) : ℝ × InteriorModel n j kOut m) :=
      continuous_id.prodMk continuous_const
    exact ((contDiff_interiorBlowup (r := 1) σ).continuous.comp h).congr fun t => rfl
  have hzero : interiorModelMap σ 0 (b, s) = v₀ := by
    rw [← hblow s, interiorBlowup]
  have hlimv : Tendsto (fun t => interiorModelMap σ t (b, s)) (𝓝[>] 0) (𝓝 v₀) :=
    ((hmap (b, s)).tendsto' 0 v₀ hzero).mono_left nhdsWithin_le_nhds
  have hint : ∀ᶠ t in 𝓝[>] (0 : ℝ), interiorModelMap σ t (b, s) ∈ straightInterior P x₀ y₀ := by
    filter_upwards [eventually_mem_interiorBlowupRegion hbase hz₀ (hZ u hu), self_mem_nhdsWithin]
      with t h1 h2 using h1.2.2.2.2 h2
  have hKev := eventually_mem_of_compact (γ := fun t => interiorModelMap σ t (b, s))
    (hmap (b, s)) (by rw [hzero]; exact hKnhds _ rfl) hint
  have hco : ∀ i, Continuous fun w : ConfigurationVector n k m => w.1 i 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
      ((continuous_apply i).comp continuous_fst)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, δ ≤ (interiorModelMap σ t (b, s)).1 i 0) ∧
      ∀ p q : Fin k ⊕ Fin m, straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q → p ≠ q →
        ¬(p ∈ interiorClusterSet (m := m) σ ∧ q ∈ interiorClusterSet (m := m) σ) →
        δ ≤ coordinateNorm (configurationPosition q (interiorModelMap σ t (b, s)) -
          configurationPosition p (interiorModelMap σ t (b, s))) := by
    refine (eventually_all.2 fun i => ?_).and
      (eventually_all.2 fun p => eventually_all.2 fun q => ?_)
    · exact (((hco i).tendsto v₀).comp hlimv).eventually_const_le (hδi i)
    · by_cases hpq : straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q ∧ p ≠ q ∧
          ¬(p ∈ interiorClusterSet (m := m) σ ∧ q ∈ interiorClusterSet (m := m) σ)
      · filter_upwards [((((continuous_coordinateNorm (n := n)).comp
          ((configurationPosition q).continuous.sub (configurationPosition p).continuous)
          ).tendsto v₀).comp hlimv).eventually_const_le (hδsep p q hpq.1 hpq.2.1 hpq.2.2)]
          with t ht _ _ _ using ht
      · exact Eventually.of_forall fun t hc hne hnot => absurd ⟨hc, hne, hnot⟩ hpq
  -- the source configurations
  have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ i, δ ≤ (interiorModelMap σ t (b', s)).1 (σ (Sum.inl i)) 0) ∧
        IsSeparated (clusterClass (m := m) σ) (interiorModelMap σ t (b', s)) := by
    have hc : ∀ i, Tendsto (fun t => (interiorModelMap σ t (b', s)).1 i 0) (𝓝[>] 0)
        (𝓝 ((interiorModelMap σ 0 (b', s)).1 i 0)) := fun i =>
      (((hco i).comp (hmap (b', s))).tendsto 0).mono_left nhdsWithin_le_nhds
    have hpos : ∀ i, 0 < (interiorModelMap σ 0 (b', s)).1 i 0 := fun i => by
      obtain ⟨a | a, rfl⟩ := σ.surjective i
      · simpa [interiorModelMap_fst_inl] using mem_iInter.1 hb'i 0
      · simpa [interiorModelMap_fst_inr] using mem_iInter.1 hb'i a.succ
    filter_upwards [eventually_all.2 fun i : Fin (j + 2) => (hc (σ (Sum.inl i))).eventually_const_le
      (show δ < (interiorModelMap σ 0 (b', s)).1 (σ (Sum.inl i)) 0 by
        have h0 : H / 2 < b'.1 0 0 := hb'0.1
        simp [interiorModelMap_fst_inl]
        linarith), eventually_all.2 fun i => (hc i).eventually_const_lt (hpos i),
      self_mem_nhdsWithin] with t h1 h2 (ht : 0 < t)
    refine ⟨h1, h2, fun p q hpq hne he => ?_⟩
    obtain ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩ := mem_of_clusterClass_eq hne hpq
    simp only [Function.comp_apply, configurationPosition_inl, interiorModelMap_fst_inl] at he
    rw [interiorModelBulk_interiorSlice, interiorModelBulk_interiorSlice] at he
    exact hne (congrArg (fun c => Sum.inl (σ (Sum.inl c)))
      (hu (smul_right_injective _ ht.ne' (add_left_cancel he))))
  choose Ω hΩ using fun t => exists_alternatingMap_eq_wedgeValue (S.map fun i =>
    (⟨i.degree, straightValue P x₀ y₀ G (interiorBlowup σ (t, b, s)) i⟩ :
      HomForm (ConfigurationVector n k m)))
    (((kOut + 1) * (n + 1) + m * n) + (j * (n + 1) + 1 * n))
  refine hbound b' u (mem_iInter.1 hb'i 0) ?_ (fun p hp q hq h => absurd h ?_)
    (fun t => (Ω (2⁻¹ * t)).compLinearMap (interiorScaling σ (2⁻¹ : ℝ)).toLinearMap) R _ ?_ ?_
  · obtain ⟨t, h1, h2⟩ := (hsrc.and self_mem_nhdsWithin).exists
    exact ⟨t, h2, h1.2⟩
  · simp [clusterClass, hp, hq]
  · -- tame velocities at the source are halved to tame ones at the target
    filter_upwards [hhalf.eventually hint, hhalf.eventually hKev, hhalf.eventually hnear, hsrc]
      with t h1 h2 h3 h4 x hx
    rw [AlternatingMap.compLinearMap_apply, hΩ]
    refine hR _ h2 h1 _ fun i => hC' _ _ _ ((2 : ℝ) • b.1 0 - b'.1 0) ?_ h4.1 h3.1 h3.2
      (fun c => ?_) (hx i)
    · have h0 : b'.1 0 0 < 3 / 2 * H := hb'0.2
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← hH]
      linarith
    · simp only [interiorModelMap_fst_inl, interiorModelBulk_interiorSlice, s]
      module
  · refine ((hlim (b, u) (hZ u hu)).comp hhalf).congr fun t => ?_
    rw [Function.comp_apply, AlternatingMap.compLinearMap_apply, hΩ]
    refine congrArg _ (funext fun i => ?_)
    simp only [Function.comp_apply]
    have hi : interiorDensityFrame (n := n) (j := j) (kOut := kOut) (m := m) i =
        (0, ((e i).1, interiorSlice 0 (e i).2)) := by
      have h0 : interiorSlice (n := n) (j := j) 0 0 = 0 := by
        have h := map_zero (interiorSliceCone (n := n) (j := j) 0)
        rwa [← Prod.mk_zero_zero, interiorSliceCone_apply, zero_mul] at h
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
        simp [interiorDensityFrame, e, Basis.prod_apply, h0]
    rw [hi, fderiv_interiorBlowup_zero, ← interiorScaling_interiorModelMap]
    rfl

end BVBFV
