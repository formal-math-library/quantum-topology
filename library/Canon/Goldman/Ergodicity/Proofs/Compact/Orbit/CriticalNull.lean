/-
At almost every class the commutator of every handle is a regular value.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.NullClasses
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.RegularTuples

/-!
# Regular values at almost every class

Call a value of a lift of the commutator regular when the pairs over it fix only central vectors
infinitesimally.  The regular values form an open set, and at almost every class the lifted
commutators of all handles are regular.

## Main results

* `Goldman.CompactErgodicity.Orbit.isOpen_setOf_regularValue`
* `Goldman.CompactErgodicity.Orbit.measure_exists_not_regularValue_eq_zero`
-/

open Filter Function MeasureTheory Module Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The pairs fixing only central vectors form an open set. -/
theorem isOpen_setOf_forall_fixed_mem_center : IsOpen {w : G × G |
    ∀ x, chartAd 𝓘(ℝ, E) w.1 x = x → chartAd 𝓘(ℝ, E) w.2 x = x →
      x ∈ centerSubmodule 𝓘(ℝ, E) G} := by
  let T : G × G → E →ₗ[ℝ] E × E := fun w =>
    ((chartAd 𝓘(ℝ, E) w.1).toLinearMap - LinearMap.id).prod
      ((chartAd 𝓘(ℝ, E) w.2).toLinearMap - LinearMap.id)
  have hT : ∀ {w x}, x ∈ LinearMap.ker (T w) ↔
      chartAd 𝓘(ℝ, E) w.1 x = x ∧ chartAd 𝓘(ℝ, E) w.2 x = x := by simp [T, sub_eq_zero]
  refine isOpen_iff_mem_nhds.2 fun w₀ hw₀ => ?_
  have hc : Continuous fun k : G => chartAd 𝓘(ℝ, E) k := continuous_chartAd
  have hlim : ∀ v, Tendsto (fun w => T w v) (𝓝 w₀) (𝓝 (T w₀ v)) := fun v =>
    ((((hc.comp continuous_fst).clm_apply continuous_const).sub continuous_const).prodMk
      (((hc.comp continuous_snd).clm_apply continuous_const).sub continuous_const)).tendsto w₀
  filter_upwards [eventually_finrank_ker_le hlim] with w hw x hx₁ hx₂
  have hle : centerSubmodule 𝓘(ℝ, E) G ≤ LinearMap.ker (T w) := fun z hz =>
    hT.2 ⟨chartAd_apply_of_mem_centerSubmodule _ hz _, chartAd_apply_of_mem_centerSubmodule _ hz _⟩
  rw [Submodule.eq_of_le_of_finrank_le hle (hw.trans (Submodule.finrank_mono fun z hz =>
    hw₀ z (hT.1 hz).1 (hT.1 hz).2))]
  exact hT.2 ⟨hx₁, hx₂⟩

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- Fixing only central vectors is kept by conjugation. -/
theorem mem_center_of_conj_fixed {a b : G}
    (h : ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
      x ∈ centerSubmodule 𝓘(ℝ, E) G) (K : G) {x : E}
    (ha : chartAd 𝓘(ℝ, E) (K * a * K⁻¹) x = x) (hb : chartAd 𝓘(ℝ, E) (K * b * K⁻¹) x = x) :
    x ∈ centerSubmodule 𝓘(ℝ, E) G := by
  have hfix : ∀ c, chartAd 𝓘(ℝ, E) (K * c * K⁻¹) x = x →
      chartAd 𝓘(ℝ, E) c (chartAd 𝓘(ℝ, E) K⁻¹ x) = chartAd 𝓘(ℝ, E) K⁻¹ x := fun c hc => by
    conv_rhs => rw [← hc]
    simp [← ContinuousLinearMap.comp_apply, ← chartAd_mul, mul_assoc]
  have hz := chartAd_mem_centerSubmodule 𝓘(ℝ, E) K (h _ (hfix a ha) (hfix b hb))
  rwa [← ContinuousLinearMap.comp_apply, ← chartAd_mul, mul_inv_cancel, chartAd_one,
    ContinuousLinearMap.id_apply] at hz

/-- **The regular values of a lift of the commutator form an open set.** -/
theorem isOpen_setOf_regularValue {P : Type*} [TopologicalSpace P] [T2Space P] {c : G → G → P}
    (hc : Continuous fun x : G × G => c x.1 x.2) : IsOpen {y : P | ∀ a b, c a b = y →
      ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
        x ∈ centerSubmodule 𝓘(ℝ, E) G} := by
  convert ((isOpen_setOf_forall_fixed_mem_center (E := E) (G := G)).isClosed_compl.isCompact.image
    hc).isClosed.isOpen_compl using 1
  ext y
  simp only [mem_compl_iff, mem_image, mem_ofPred_eq, Prod.exists, not_exists, not_and']
  exact forall₂_congr fun a b => ⟨fun h e h' => h' (h e), fun h e => not_not.1 (h e)⟩

variable {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {z : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ z.support, (z ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {U : Set (π →* G)} (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
  (hUo : IsOpen[homTopology π G] U)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B z U ν)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ z.support, (z ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

include hBc hB hsym hpos hcyc hUW hUo hν hr hval in
/-- **At almost every class every lifted commutator is a regular value.**  Here `c` is any map
whose value at a pair determines the commutator through `j`. -/
theorem measure_exists_not_regularValue_eq_zero (hg : 2 ≤ g) {P : Type*} {c : G → G → P}
    {j : P → G} (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆) :
    ν (HomConj.mk '' {φ | ∃ i, ¬ ∀ a b,
      c a b = c (genValues e φ (.inl i)) (genValues e φ (.inr i)) →
      ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
        x ∈ centerSubmodule 𝓘(ℝ, E) G}) = 0 := by
  let _ := homConjTopology π G
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  rw [Set.ofPred_exists, image_iUnion]
  refine measure_iUnion_null fun i => ?_
  obtain ⟨l, hl⟩ := exists_ne i
  refine measure_eq_zero_of_forall_slice e B hBc hB hsym hpos hcyc hUW hUo hν
    fun D σ hS hDU => ?_
  refine measure_mono_null ?_ (measure_union_null (measure_union_null
    (measure_setOf_handle_fixed_eq_zero e hB hsym hpos hg volume hS.isOpen hS.contMDiffAt l)
    (measure_setOf_handle_fixed_eq_zero e hB hsym hpos hg volume hS.isOpen hS.contMDiffAt i))
    (measure_setOf_criticalValue_eq_zero e hB hsym hpos hS.isOpen hS.contMDiffAt hl.symm volume))
  rintro q ⟨hq, φ, hφ, hmk⟩
  rw [mem_ofPred_eq] at hφ
  push Not at hφ
  obtain ⟨a, b, hab, x, hxa, hxb, hx⟩ := hφ
  obtain ⟨k, hk⟩ := homConj_mk_eq_iff.1 hmk
  have hspan := exists_velocity_add_coboundary_of_isSliceChart e B hBc hB hsym hpos hcyc hUW hr
    hval hS hDU hq
  by_cases hfl : ∃ η ∉ centerSubmodule 𝓘(ℝ, E) G,
      chartAd 𝓘(ℝ, E) (σ q (e.symm (surfaceA g l))) η = η ∧
        chartAd 𝓘(ℝ, E) (σ q (e.symm (surfaceB g l))) η = η
  · exact .inl (.inl ⟨hq, hspan, hfl⟩)
  by_cases hfi : ∃ η ∉ centerSubmodule 𝓘(ℝ, E) G,
      chartAd 𝓘(ℝ, E) (σ q (e.symm (surfaceA g i))) η = η ∧
        chartAd 𝓘(ℝ, E) (σ q (e.symm (surfaceB g i))) η = η
  · exact .inl (.inr ⟨hq, hspan, hfi⟩)
  push Not at hfl hfi
  refine .inr ⟨hq, hspan, fun η h1 h2 => by_contra fun h => hfl η h h1 h2,
    fun η h1 h2 => by_contra fun h => hfi η h h1 h2, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, structureForm 𝓘(ℝ, E) G x u ≠ 0 := by
    by_contra! h
    exact hx ((mem_centerSubmodule 𝓘(ℝ, E)).2 fun u => by rw [structureForm_swap, h u, neg_zero])
  obtain ⟨a', b', η, hne, ha', hb', h⟩ := criticalValue_conj_mul ⟨u, hu⟩ hxa hxb
    (k := ⁅genValues e φ (.inl i), genValues e φ (.inr i)⁆)
    (by rw [← hcomm, ← hab, hcomm, commutatorElement_def]) (z := (1 : G)) (h := k) (chartAd_one _)
  refine ⟨a', b', η, hne, ha', hb', ?_⟩
  rw [← h]
  congr 1
  simp [← hk, genValues, commutatorElement_def, mul_assoc]

end Goldman.CompactErgodicity.Orbit
