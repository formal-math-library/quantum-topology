/-
A set of classes that is null or conull in the parameters of a family is so near its classes.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CentralFamily
import Canon.Goldman.Ergodicity.Proofs.Compact.LocalTransitive

/-!
# From parameters to classes

Let a family of representations with spanning velocities cover a neighbourhood of each of its
members.  If a set of classes is null or conull in the parameters near one of them it is null or
conull near its class, even where the family leaves the central locus.  In the parameters this
holds at a point where motions that keep the set have spanning velocities, and it passes over a
null set whose removal leaves a neighbourhood connected.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_isOpen_null_or_conull_of_family`: the passage.
* `Goldman.CompactErgodicity.Orbit.exists_isOpen_null_or_conull_of_locally`: with a small set
  absorbed.
* `Goldman.CompactErgodicity.Orbit.exists_nhds_null_or_conull_of_parameterMotions`: spanning
  velocities.
* `Goldman.CompactErgodicity.Orbit.image_mem_nhds_of_chart`: charts cover neighbourhoods.
-/

open Set Filter Function MeasureTheory LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] {V : Set X}
  {τ : X → (π →* G)} (hτ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun w => τ w γ) y)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
include hτ in
/-- The classes of a smooth family depend continuously on the parameter. -/
theorem continuousOn_mk_comp :
    letI := homConjTopology π G
    ContinuousOn (fun y => HomConj.mk (τ y)) V := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  intro y hy
  refine (continuous_coinduced_rng (f := (HomConj.mk : (π →* G) → HomConj π G))).continuousAt.comp
    (f := τ) ?_ |>.continuousWithinAt
  rw [(Topology.IsInducing.induced fun φ : π →* G => (φ : π → G)).continuousAt_iff]
  exact continuousAt_pi.2 fun γ => (hτ y hy γ).continuousAt

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [LieGroup 𝓘(ℝ, E) ∞ G] in
include hτ in
/-- **Spanning velocities in the parameters.**  If motions of the parameters that start at the
identity have velocities at `z₀` spanning them and keep the classes in `A` up to null sets, then
the parameters of `A` are null or conull near `z₀`. -/
theorem exists_nhds_null_or_conull_of_parameterMotions (hV : IsOpen V) {A : Set (HomConj π G)}
    (hA : letI := homConjTopology π G; MeasurableSet[borel (HomConj π G)] A) {z₀ : X}
    (hz₀ : z₀ ∈ V) {n : ℕ} {F : Fin n → ℝ × X → X} (hF : ∀ i, ContDiffAt ℝ 1 (F i) (0, z₀))
    (h0 : ∀ i, ∀ᶠ y in 𝓝 z₀, F i (0, y) = y)
    (hspan : Submodule.span ℝ (range fun i => fderiv ℝ (F i) (0, z₀) (1, 0)) = ⊤)
    (hnull : ∀ i, ∃ N ∈ 𝓝 z₀, ∀ᶠ s in 𝓝 (0 : ℝ),
      μ {y ∈ N | ¬(HomConj.mk (τ (F i (s, y))) ∈ A ↔ HomConj.mk (τ y) ∈ A)} = 0) :
    ∃ O, IsOpen O ∧ z₀ ∈ O ∧ O ⊆ V ∧
      (μ (O ∩ (fun y => HomConj.mk (τ y)) ⁻¹' A) = 0 ∨
        μ (O \ (fun y => HomConj.mk (τ y)) ⁻¹' A) = 0) := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  set A' : Set X := V ∩ (fun y => HomConj.mk (τ y)) ⁻¹' A
  have hA' : MeasurableSet A' := by
    have h : A' = Subtype.val '' (V.domRestrict (fun y => HomConj.mk (τ y)) ⁻¹' A) := by
      ext y
      simp [A', domRestrict_apply, and_comm]
    rw [h]
    exact hV.measurableSet.subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 (continuousOn_mk_comp hτ)).measurable hA)
  obtain ⟨W, hW, hWA⟩ := exists_nhds_null_or_conull_of_families (μ := μ) hA' hF h0 hspan
    fun i => by
      obtain ⟨N, hN, hNA⟩ := hnull i
      have hin : ∀ᶠ q in 𝓝 ((0 : ℝ), z₀), F i q ∈ V ∧ q.2 ∈ V :=
        ((hF i).continuousAt.eventually (hV.mem_nhds (by rwa [(h0 i).self_of_nhds]))).and
          (continuousAt_snd.eventually (hV.mem_nhds hz₀))
      obtain ⟨pt, ht, px, hx, hall⟩ := eventually_prod_iff.1 (nhds_prod_eq (X := ℝ) (Y := X) ▸ hin)
      refine ⟨N ∩ {y | px y}, inter_mem hN hx, ?_⟩
      filter_upwards [hNA, ht] with s hs hst
      refine measure_mono_null (fun y hy => ?_) hs
      obtain ⟨⟨hyN, hyx⟩, hne⟩ := hy
      obtain ⟨h1, h2⟩ := hall hst hyx
      exact ⟨hyN, fun h => hne ⟨fun h' => ⟨h2, h.1 h'.2⟩, fun h' => ⟨h1, h.2 h'.2⟩⟩⟩
  refine ⟨interior W ∩ V, isOpen_interior.inter hV, ⟨mem_interior_iff_mem_nhds.2 hW, hz₀⟩,
    inter_subset_right, hWA.imp (fun h => ?_) fun h => ?_⟩
  · refine measure_mono_null ?_ h
    exact fun y hy => ⟨interior_subset hy.1.1, hy.1.2, hy.2⟩
  · refine measure_mono_null ?_ h
    exact fun y hy => ⟨interior_subset hy.1.1, fun h' => hy.2 h'.2⟩

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] in
/-- A family with a continuous left inverse on the representations with values in an open set of
tuples covers a neighbourhood of each member. -/
theorem image_mem_nhds_of_chart {K : Type*} {T : Type*} [TopologicalSpace T]
    {val : (π →* G) → K → T}
    (hval : letI := homTopology π G; Continuous val) {W : Set (K → T)} (hW : IsOpen W)
    {χ : (K → T) → X} (hχ : ContinuousOn χ W)
    (hinv : ∀ ψ, val ψ ∈ W → τ (χ (val ψ)) = ψ) {φ : π →* G} (hφ : val φ ∈ W) {z₀ : X}
    (hz₀ : χ (val φ) = z₀) {O : Set X} (hO : O ∈ 𝓝 z₀) :
    letI := homTopology π G
    τ '' O ∈ 𝓝 φ := by
  let _ := homTopology π G
  have h : ContinuousAt (fun ψ => χ (val ψ)) φ :=
    (hχ.continuousAt (hW.mem_nhds hφ)).comp hval.continuousAt
  refine mem_of_superset (inter_mem (hval.continuousAt.preimage_mem_nhds (hW.mem_nhds hφ))
    (h.preimage_mem_nhds (hz₀ ▸ hO))) fun ψ hψ => ⟨_, hψ.2, hinv ψ hψ.1⟩

variable (e : π ≃* SurfaceGroup g) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ a b, Bc a b = B a b) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus π G) ν)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  (hV : IsOpen V)
  (hspan : ∀ y ∈ V, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
    ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun w => τ w γ) y v +
      (z - chartAd 𝓘(ℝ, E) (τ y γ) z))
  {A : Set (HomConj π G)} (hA : letI := homConjTopology π G; MeasurableSet[borel (HomConj π G)] A)
  {z₀ : X} (hcov : letI := homTopology π G; ∀ O ∈ 𝓝 z₀, τ '' O ∈ 𝓝 (τ z₀))

omit hV in
include e hBc hB hsym hpos hcyc hν hr hval hτ hspan hA hcov in
/-- **From parameters to classes.**  If a set of classes is null or conull in the parameters near
`z₀`, and the family covers a neighbourhood of `τ z₀`, then it is null or conull near the class of
`τ z₀`. -/
theorem exists_isOpen_null_or_conull_of_family {O : Set X} (hO : IsOpen O) (hzO : z₀ ∈ O)
    (hOV : O ⊆ V)
    (hnc : μ (O ∩ (fun y => HomConj.mk (τ y)) ⁻¹' A) = 0 ∨
      μ (O \ (fun y => HomConj.mk (τ y)) ⁻¹' A) = 0) :
    letI := homConjTopology π G
    ∃ Q : Set (HomConj π G), IsOpen Q ∧ HomConj.mk (τ z₀) ∈ Q ∧
      (ν (Q ∩ A) = 0 ∨ ν (Q \ A) = 0) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨N, hNsub, hN, hφN⟩ := mem_nhds_iff.1 (hcov O (hO.mem_nhds hzO))
  have key : ∀ T : Set (HomConj π G), MeasurableSet T →
      μ (O ∩ (fun y => HomConj.mk (τ y)) ⁻¹' T) = 0 → ν (HomConj.mk '' N ∩ T) = 0 := by
    intro T hT hT0
    have hloc : ∀ y ∈ O ∩ τ ⁻¹' centralLocus π G, ∃ M, IsOpen M ∧ y ∈ M ∧
        ν ((fun y => HomConj.mk (τ y)) '' M ∩ T) = 0 := by
      intro y ⟨hyO, hyU⟩
      obtain ⟨M, hM, hyM, h⟩ := exists_nhds_classes_null_iff_of_family e B hBc hB hsym
        (fun a ha => by_contra fun hne => (hpos a hne).ne' (ha a)) hcyc centralLocus_subset_minimal
        hν hr hval μ (isOpen_centralLocus_of_compact (E := E) π) hyU (hτ y (hOV hyO))
        fun u hu => by
          obtain ⟨v, z, hvz⟩ := hspan y (hOV hyO) u hu
          exact ⟨v, -z, fun γ => by rw [hvz γ, map_neg, sub_neg_eq_add]; abel⟩
      refine ⟨M ∩ O, hM.inter hO, ⟨hyM, hyO⟩, ((h _ inter_subset_left (hM.inter hO)).2 T).2 hT ?_⟩
      exact measure_mono_null (inter_subset_inter_left _ inter_subset_right) hT0
    choose M hMo hMy hM0 using hloc
    obtain ⟨t, htc, hcovt⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun p : ↥(O ∩ τ ⁻¹' centralLocus π G) => M p p.2) fun p => hMo p p.2
    refine measure_mono_null (fun z hz => ?_) (measure_union_null hν.2.1
      ((measure_biUnion_null_iff htc).2 fun p _ => hM0 p p.2))
    obtain ⟨⟨ψ, hψN, rfl⟩, hzT⟩ := hz
    by_cases hU : HomConj.mk ψ ∈ HomConj.mk '' centralLocus π G
    · obtain ⟨χ, hχ, hχψ⟩ := hU
      obtain ⟨k, rfl⟩ := homConj_mk_eq_iff.1 hχψ
      obtain ⟨y, hyO, hy⟩ := hNsub hψN
      have hyU : y ∈ O ∩ τ ⁻¹' centralLocus π G :=
        ⟨hyO, show τ y ∈ centralLocus π G by rw [hy]; exact conjHom_mem_centralLocus k hχ⟩
      have hyM : y ∈ ⋃ p ∈ t, M p p.2 := hcovt ▸ mem_iUnion.2 ⟨⟨y, hyU⟩, hMy y hyU⟩
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hyM
      exact .inr (mem_iUnion₂.2 ⟨p, hp, ⟨y, hyp, congrArg HomConj.mk hy⟩, hzT⟩)
    · exact .inl hU
  refine ⟨HomConj.mk '' N, isOpen_image_mk hN, ⟨_, hφN, rfl⟩, hnc.imp (key A hA) fun h => ?_⟩
  refine measure_mono_null ?_ (key Aᶜ hA.compl h)
  exact fun z hz => ⟨hz.1, hz.2⟩

omit hV in
include e hBc hB hsym hpos hcyc hν hr hval hτ hspan hA hcov in
/-- **Absorbing a small set.**  If near `z₀` the parameters of `A` are null or conull near each
point off a null set whose removal leaves a preconnected open set, then `A` is null or conull
near the class of `τ z₀`. -/
theorem exists_isOpen_null_or_conull_of_locally {O S : Set X} (hO : IsOpen O) (hzO : z₀ ∈ O)
    (hOV : O ⊆ V) (hS : μ S = 0) (hOSo : IsOpen (O \ S)) (hOS : IsPreconnected (O \ S))
    (hloc : ∀ y ∈ O \ S, ∃ Q, IsOpen Q ∧ y ∈ Q ∧
      (μ (Q ∩ (fun y => HomConj.mk (τ y)) ⁻¹' A) = 0 ∨
        μ (Q \ (fun y => HomConj.mk (τ y)) ⁻¹' A) = 0)) :
    letI := homConjTopology π G
    ∃ Q : Set (HomConj π G), IsOpen Q ∧ HomConj.mk (τ z₀) ∈ Q ∧
      (ν (Q ∩ A) = 0 ∨ ν (Q \ A) = 0) := by
  refine exists_isOpen_null_or_conull_of_family μ hτ e B hBc hB hsym hpos hcyc hν hr hval hspan
    hA hcov hO hzO hOV ?_
  refine (measure_inter_eq_zero_or_sdiff_eq_zero_of_locally hOS hOSo
    (fun Q _ hQ h => hQ.eq_empty_of_measure_zero h) hloc).imp (fun h => ?_) fun h => ?_ <;>
    refine measure_mono_null (fun y hy => ?_) (measure_union_null h hS) <;>
    by_cases hyS : y ∈ S
  · exact .inr hyS
  · exact .inl ⟨⟨hy.1, hyS⟩, hy.2⟩
  · exact .inr hyS
  · exact .inl ⟨⟨hy.1, hyS⟩, hy.2⟩

end Goldman.CompactErgodicity.Orbit
