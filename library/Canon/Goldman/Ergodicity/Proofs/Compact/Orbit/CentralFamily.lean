/-
Null sets of classes in families of representations that may leave the central locus.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CentralMeasure
import Canon.Goldman.Ergodicity.Proofs.Compact.DensePair
import Canon.Goldman.Ergodicity.Proofs.Compact.NullPullback
import Canon.Goldman.Ergodicity.Proofs.Compact.SubmersionNull

/-!
# Families of representations that may leave the central locus

The Liouville measure lives on the classes of representations with central centraliser, while
motions of representations need not keep them.  In a family whose velocities and the coboundaries
span the cocycles the parameters off the central locus form a null set: almost everywhere another
handle fixes only the centre and the values on a given handle are dense modulo the centre.  So
null sets of classes have null preimages in the whole family.

## Main results

* `Goldman.CompactErgodicity.Orbit.measure_setOf_notMem_centralLocus_eq_zero`
* `Goldman.CompactErgodicity.Orbit.measure_preimage_classes_eq_zero`
-/

open Set Filter MeasureTheory Function LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

/-- In almost every tuple only central elements commute with two given entries. -/
theorem measure_pi_setOf_exists_commute_eq_zero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] [PreconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    Measure.pi (fun _ : ι => μ)
      {f | ∃ t ∉ Subgroup.center G, Commute t (f i) ∧ Commute t (f j)} = 0 := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hmap : (Measure.pi fun _ : ι => μ).map (fun f => (f i, f j)) = μ.prod μ := by
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
    have : (fun f : ι → G => (f i, f j)) ⁻¹' (s ×ˢ t) =
        univ.pi (update (update (fun _ => univ) i s) j t) := by
      ext f
      simp only [mem_preimage, mem_prod, mem_univ_pi]
      refine ⟨fun h k => ?_, fun h => ⟨by simpa [hij] using h i, by simpa using h j⟩⟩
      by_cases hkj : k = j
      · subst hkj; simpa using h.2
      · by_cases hki : k = i
        · subst hki; simpa [hkj] using h.1
        · simp [hkj, hki]
    rw [this, Measure.pi_pi, Finset.prod_eq_mul i j hij (fun k _ hk => by simp [hk.1, hk.2])
      (by simp) (by simp)]
    simp [hij]
  have h := ae_iff.1 (ae_pair_dense_mod_center_lieGroup E μ)
  rw [← hmap] at h
  refine measure_mono_null (fun f hf => ?_)
    (nonpos_iff_eq_zero.1 ((Measure.le_map_apply (by fun_prop) _).trans h.le))
  intro hd
  obtain ⟨t, ht, hti, htj⟩ := hf
  refine ht (Subgroup.mem_center_iff.2 fun u => ?_)
  have hu : u ∈ Subgroup.centralizer ({t} : Set G) := by
    rw [hd _ (Set.isClosed_centralizer _) (Subgroup.center_le_centralizer _)
      (Subgroup.mem_centralizer_iff.2 fun _ hs => (Set.mem_singleton_iff.1 hs) ▸ hti.eq)
      (Subgroup.mem_centralizer_iff.2 fun _ hs => (Set.mem_singleton_iff.1 hs) ▸ htj.eq)]
    exact Subgroup.mem_top u
  exact (Subgroup.mem_centralizer_iff.1 hu t rfl).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g)
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ a b, Bc a b = B a b) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) (hg : 2 ≤ g)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus π G) ν)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] {V : Set X}
  (hV : IsOpen V) {τ : X → (π →* G)}
  (hτ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun w => τ w γ) y)
  (hspan : ∀ y ∈ V, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
    ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun w => τ w γ) y v +
      (z - chartAd 𝓘(ℝ, E) (τ y γ) z))

include e hB hsym hpos hg hV hτ in
/-- **Leaving the central locus is a null condition.** -/
theorem measure_setOf_notMem_centralLocus_eq_zero :
    μ {y ∈ V | (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun w => τ w γ) y v +
          (z - chartAd 𝓘(ℝ, E) (τ y γ) z)) ∧ τ y ∉ centralLocus π G} = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  borelize G
  let μG : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μG := ⟨Measure.haarMeasure_self⟩
  have : μG.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μG
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨j, hji⟩ := exists_ne (⟨0, by omega⟩ : Fin g)
  -- the values off the handle `j` at which the first handle has a non-central centraliser
  let pa : OffHandle j := ⟨.inl ⟨0, by omega⟩, hji.symm⟩
  let pb : OffHandle j := ⟨.inr ⟨0, by omega⟩, hji.symm⟩
  have h1 := measure_setOf_handle_fixed_eq_zero e hB hsym hpos hg μ hV hτ j
  have h2 := measure_setOf_genValues_mem_eq_zero e hB hsym hpos μG μ hτ j
    (measure_pi_setOf_exists_commute_eq_zero E μG (i := pa) (j := pb)
      fun h => by cases congrArg Subtype.val h)
    fun k f ⟨t, ht, hta, htb⟩ => ⟨k * t * k⁻¹,
      fun hc => ht (by simpa [mul_assoc] using
        Subgroup.Normal.conj_mem inferInstance _ hc k⁻¹),
      hta.map (MulAut.conj k), htb.map (MulAut.conj k)⟩
  refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 h2)
  by_cases hfix : ∀ η, chartAd 𝓘(ℝ, E) (τ y (e.symm (surfaceA g j))) η = η →
      chartAd 𝓘(ℝ, E) (τ y (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G
  · obtain ⟨hyV, hys, hyU⟩ := hy
    obtain ⟨t, ht, htc⟩ : ∃ t, (MulAut.conj t).toMonoidHom.comp (τ y) = τ y ∧
        t ∉ Subgroup.center G := by
      by_contra h
      exact hyU fun t ht => by_contra fun htc => h ⟨t, ht, htc⟩
    exact Or.inr ⟨hyV, hys, hfix, t, htc, mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun ht _),
      mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun ht _)⟩
  · push Not at hfix
    obtain ⟨η, ha, hb, hη⟩ := hfix
    exact Or.inl ⟨hy.1, hy.2.1, η, hη, ha, hb⟩

include hBc hB hsym hpos hg hcyc hν hr hval hV hτ hspan in
/-- **Null sets of classes have null preimages** in a family whose velocities and the coboundaries
span the cocycles. -/
theorem measure_preimage_classes_eq_zero {T : Set (HomConj π G)} (hT : ν T = 0) :
    μ (V ∩ (fun y => HomConj.mk (τ y)) ⁻¹' T) = 0 := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : ProperSpace X := FiniteDimensional.proper_real X
  refine measure_mono_null (t := {y ∈ V | (∀ u : π → E,
      (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun w => τ w γ) y v +
          (z - chartAd 𝓘(ℝ, E) (τ y γ) z)) ∧ τ y ∉ centralLocus π G} ∪
    {y ∈ V | τ y ∈ centralLocus π G ∧ HomConj.mk (τ y) ∈ T}) (fun y hy => ?_)
    (measure_union_null (measure_setOf_notMem_centralLocus_eq_zero e hB hsym hpos hg μ hV hτ)
      (measure_null_of_locally_null _ fun y ⟨hyV, hyU, _⟩ => ?_))
  · exact (em (τ y ∈ centralLocus π G)).elim (fun h => .inr ⟨hy.1, h, hy.2⟩)
      fun h => .inl ⟨hy.1, hspan y hy.1, h⟩
  obtain ⟨N, hN, hyN, h⟩ := exists_nhds_classes_null_iff_of_family e B hBc hB hsym
    (fun a ha => by_contra fun hne => (hpos a hne).ne' (ha a)) hcyc centralLocus_subset_minimal hν
    hr hval μ (isOpen_centralLocus_of_compact (E := E) π) hyU (hτ y hyV) fun u hu => by
      obtain ⟨v, z, hvz⟩ := hspan y hyV u hu
      exact ⟨v, -z, fun γ => by rw [hvz γ, map_neg, sub_neg_eq_add]; abel⟩
  exact ⟨_, inter_mem_nhdsWithin _ (hN.mem_nhds hyN),
    measure_mono_null (t := N ∩ (fun y => HomConj.mk (τ y)) ⁻¹' T)
      (fun z hz => ⟨hz.2, hz.1.2.2⟩) (((h N subset_rfl hN).2 T).1 hT)⟩

end Goldman.CompactErgodicity.Orbit
