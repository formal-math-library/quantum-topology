import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Isotopy
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Straight
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex

/-!
# Making two triangulations compatible over one more chart

Two complexes of class `C¹` are compatible over an open set when the change from the first to the
second is piecewise affine over it. Over a further compact part of a chart, inside an open set that
the first image covers and the second image contains, they become compatible after small
displacements supported in that open set: the second complex is made affine in the
chart and the first is moved along where they are already compatible; then the first is made affine
in the chart, which does not move it where they are compatible, as secant maps reproduce affine
maps.

## Main results

* `Canon.IsC1Complex.exists_compatible_step`
* `Canon.IsC1Complex.exists_compatible_step_straight`: the displacements keep the sets which are
  straight in the chart and images of unions of faces of both complexes
-/

open Set Filter Geometry Metric Function
open scoped Topology NNReal

namespace Canon

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]

/-- Over the set `U` the change from the map `f` of `K` to the map `g` of `L` is piecewise
affine. -/
def IsCompatibleOn (K : SimplicialComplex ℝ E) (f : E → M) (L : SimplicialComplex ℝ E₂)
    (g : E₂ → M) (U : Set M) : Prop :=
  IsPiecewiseAffineOn (fun z => invFunOn g L.space (f z)) (K.space ∩ f ⁻¹' U)

omit [NormedSpace ℝ F] in
/-- Small motions in a chart move a compact subset of an open set within the image of that set. -/
theorem exists_radius_subset_image [T2Space M] [ProperSpace F] (φ : OpenPartialHomeomorph M F)
    {A : Set F} (hA : IsCompact A) (hAt : A ⊆ φ.target) {C O : Set M} (hC : IsCompact C)
    (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ δ₀ > 0, ∀ Ψ : M ≃ₜ M, (∀ p ∉ φ.symm '' A, Ψ p = p) →
      (∀ p ∈ φ.source, Ψ p ∈ φ.source ∧ ‖φ (Ψ p) - φ p‖ ≤ δ₀) → C ⊆ Ψ '' O := by
  have hcl : IsClosed (φ.symm '' A) :=
    (hA.image_of_continuousOn (φ.continuousOn_symm.mono hAt)).isClosed
  have hAs : φ.symm '' A ⊆ φ.source := by
    rintro _ ⟨a, ha, rfl⟩
    exact φ.map_target (hAt ha)
  have hCs : IsCompact (φ '' (C ∩ φ.symm '' A)) :=
    (hC.inter_right hcl).image_of_continuousOn (φ.continuousOn.mono fun p hp => hAs hp.2)
  obtain ⟨δ₀, hδ₀, hδ₀O⟩ := hCs.exists_cthickening_subset_open
    (φ.isOpen_image_of_subset_source (φ.open_source.inter hO) inter_subset_left)
    (image_mono fun p hp => ⟨hAs hp.2, hCO hp.1⟩)
  refine ⟨δ₀, hδ₀, fun Ψ hfix hmove p hp => ?_⟩
  obtain ⟨p₀, rfl⟩ := Ψ.surjective p
  by_cases hp₀ : p₀ ∈ φ.symm '' A
  · by_cases hpA : Ψ p₀ ∈ φ.symm '' A
    · have hd : φ p₀ ∈ cthickening δ₀ (φ '' (C ∩ φ.symm '' A)) := by
        refine mem_cthickening_of_dist_le _ _ _ _ ⟨_, ⟨hp, hpA⟩, rfl⟩ ?_
        rw [dist_comm, dist_eq_norm]
        exact (hmove p₀ (hAs hp₀)).2
      obtain ⟨o, ho, hoe⟩ := hδ₀O hd
      exact ⟨p₀, φ.injOn ho.1 (hAs hp₀) hoe ▸ ho.2, rfl⟩
    · exact absurd (by rw [Ψ.injective (hfix _ hpA)]; exact hp₀) hpA
  · exact ⟨p₀, hfix p₀ hp₀ ▸ hCO hp, rfl⟩

/-- A product with a cut-off function keeps a small Lipschitz constant. -/
theorem lipschitzWith_smul_of_bound {D : F → F} {δ L : ℝ≥0} (hD : LipschitzWith δ D)
    (hb : ∀ q, ‖D q‖ ≤ δ) {γ : F → ℝ} (hγ : LipschitzWith L γ) (hγb : ∀ q, |γ q| ≤ 1) :
    LipschitzWith ((L + 1) * δ) fun q => γ q • D q := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h : γ a • D a - γ b • D b = (γ a - γ b) • D a + γ b • (D a - D b) := by module
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖γ a - γ b‖ * ‖D a‖ ≤ L * ‖a - b‖ * δ :=
    mul_le_mul (hγ.norm_sub_le a b) (hb a) (norm_nonneg _) (by positivity)
  have h2 : ‖γ b‖ * ‖D a - D b‖ ≤ 1 * (δ * ‖a - b‖) :=
    mul_le_mul (hγb b) (hD.norm_sub_le a b) (norm_nonneg _) zero_le_one
  push_cast
  nlinarith

/-- A bijection which moves only points of a subset carries the set to itself. -/
theorem image_eq_of_fixed_outside (Ψ : M ≃ₜ M) {O S : Set M} (hΨ : ∀ p ∉ O, Ψ p = p)
    (hOS : O ⊆ S) : Ψ '' S = S := by
  refine subset_antisymm (image_subset_iff.2 fun p hp => ?_) fun p hp => ?_
  · by_contra hp'
    have h : Ψ p = p := Ψ.injective (hΨ _ fun h => hp' (hOS h))
    exact hp' (show Ψ p ∈ S by rwa [h])
  · obtain ⟨p₀, rfl⟩ := Ψ.surjective p
    refine ⟨p₀, by_contra fun h => h ?_, rfl⟩
    rwa [hΨ p₀ fun hO => h (hOS hO)] at hp

namespace IsC1Complex

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M}

/-- The second complex is made affine near a compact part of a chart, the first one being moved
along where the two are compatible. -/
theorem exists_affine_in_chart [T2Space M] [LocallyCompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfg : f '' K.space ⊆ g '' L.space)
    {U : Set M} (hU : IsOpen U) (hτ : IsCompatibleOn K f L g U) {C₀ : Set M}
    (hC₀ : IsCompact C₀) (hC₀U : C₀ ⊆ U) {φ : OpenPartialHomeomorph M F} (hφ : φ ∈ 𝔄)
    {O : Set M} (hO : IsOpen O) (hOφ : O ⊆ φ.source) (hOf : O ⊆ f '' K.space) {C : Set M}
    (hC : IsCompact C) (hCO : C ⊆ O) :
    ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M)
      (su : E₂ → F) (U₁ V : Set M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        IsSubdivision K₁ K ∧ IsSubdivision L₁ L ∧
        ContinuousMap.HomotopicWith (Φ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn O) ∧
        ContinuousMap.HomotopicWith (Γ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn O) ∧
        IsOpen U₁ ∧ C₀ ⊆ U₁ ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U₁ ∧
        (∀ p ∉ O, Φ p = p) ∧ (∀ p ∉ O, Γ p = p) ∧
        IsOpen V ∧ C ⊆ V ∧ V ⊆ φ.source ∧ V ⊆ O ∧ IsPiecewiseAffineOn su L₁.space ∧
        (∀ y ∈ L₁.space, Γ (g y) ∈ V → φ (Γ (g y)) = su y) ∧
        (∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
          (Λ : F →L[ℝ] G) (a : G) (Z : Set M) (A : Set E₂),
          IsCellUnion L A →
          (∀ p ∈ O, p ∈ Z ↔ p ∈ g '' A) → (∀ p ∈ O, p ∈ Z ↔ Λ (φ p) = a) →
          ∀ p, (Φ p ∈ Z ↔ p ∈ Z) ∧ (Γ p ∈ Z ↔ p ∈ Z)) ∧
        IsC1Isotopic 𝔄 K₁ O f (Φ ∘ f) ∧ IsC1Isotopic 𝔄 L₁ O g (Γ ∘ g) := by
  classical
  have hgmem : ∀ x ∈ K.space, invFunOn g L.space (f x) ∈ L.space ∧
      g (invFunOn g L.space (f x)) = f x := fun x hx =>
    ⟨invFunOn_mem (hfg (mem_image_of_mem f hx)), invFunOn_eq (hfg (mem_image_of_mem f hx))⟩
  have hCφ : C ⊆ φ.source := hCO.trans hOφ
  -- the cut-off functions
  obtain ⟨α, hα, hαc, hαO, hα1, -⟩ := exists_c1Cutoff
    (hC.image_of_continuousOn (φ.continuousOn.mono hCφ))
    (φ.isOpen_image_of_subset_source hO hOφ) (image_mono hCO)
  have hαt : tsupport α ⊆ φ.target := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hαO hq
    exact φ.map_source (hOφ hp)
  have hαO' : φ.symm '' tsupport α ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hαO hq
    rwa [φ.left_inv (hOφ hp)]
  obtain ⟨V₀, hV₀, hCV₀, hV₀1⟩ := eventually_nhdsSet_iff_exists.1 hα1
  obtain ⟨R, hR, hCR, hRU⟩ := exists_compact_between hC₀ hU hC₀U
  have hαs : IsClosed (φ.symm '' tsupport α) :=
    (hαc.image_of_continuousOn (φ.continuousOn_symm.mono hαt)).isClosed
  have hPU : R ∩ φ.symm '' tsupport α ⊆ O ∩ U := fun p hp => ⟨hαO' hp.2, hRU hp.1⟩
  obtain ⟨γ, hγ, hγc, hγU, hγ1, hγb⟩ := exists_c1Cutoff
    ((hR.inter_right hαs).image_of_continuousOn
      (φ.continuousOn.mono fun p hp => hOφ (hPU hp).1))
    (φ.isOpen_image_of_subset_source (hO.inter hU) fun p hp => hOφ hp.1) (image_mono hPU)
  have hγt : tsupport γ ⊆ φ.target := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hγU hq
    exact φ.map_source (hOφ hp.1)
  have hγO : φ.symm '' tsupport γ ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hγU hq
    rw [φ.left_inv (hOφ hp.1)]
    exact hp.1
  obtain ⟨Lγ, hLγ⟩ := hγ.lipschitzWith_of_hasCompactSupport hγc one_ne_zero
  -- the radii
  obtain ⟨δ₁, hδ₁, hclose₁⟩ :=
    exists_radius_subset_image φ hαc hαt hC₀ isOpen_interior hCR
  obtain ⟨δ₂, hδ₂, hclose₂⟩ := exists_radius_subset_image φ hαc hαt hC
    (φ.continuousOn.isOpen_inter_preimage φ.open_source hV₀)
    fun p hp => ⟨hCφ hp, hCV₀ ⟨p, hp, rfl⟩⟩
  obtain ⟨δ, hδ0, hδ₁', hδ₂', hδγ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ) ≤ δ₁ ∧ (δ : ℝ) ≤ δ₂ ∧
      (Lγ + 1) * δ < 1 := by
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ 1 / (2 * ((Lγ : ℝ) + 1)) :=
      ⟨min δ₁ (min δ₂ (1 / (2 * ((Lγ : ℝ) + 1)))),
        lt_min hδ₁ (lt_min hδ₂ (by positivity)), min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    refine ⟨⟨δ, hδ0.le⟩, hδ0, hδ.1, hδ.2.1, ?_⟩
    rw [← NNReal.coe_lt_coe]
    push_cast
    change ((Lγ : ℝ) + 1) * δ < 1
    have := (le_div_iff₀ (by positivity)).1 hδ.2.2
    nlinarith
  have hδ1 : δ < 1 := by
    refine lt_of_le_of_lt ?_ hδγ
    exact le_mul_of_one_le_left δ.2 le_add_self
  obtain ⟨N, e, he⟩ := exists_isVertexNumbering hg.finite
  obtain ⟨n, ⟨hLip, hbd⟩, hstraight⟩ :=
    ((hg.eventually_lipschitzWith_displacement hφ he hα hαc hαt
      (hαO'.trans (interior_maximal (hOf.trans hfg) hO)) hδ0).and
      (hg.eventually_displacement_straight he φ hαc hαt hO hαO' (hOf.trans hfg))).exists
  set su := secantMap L e n fun y => φ (g y)
  set Dg : F → F := fun q => α q • (su (invFunOn g L.space (φ.symm q)) - q)
  have hDg0 : ∀ q ∉ tsupport α, Dg q = 0 := fun q hq => by
    simp [Dg, image_eq_zero_of_notMem_tsupport hq]
  obtain ⟨Γ, hΓfix, hΓ, hΓh⟩ := exists_homeomorph_of_displacement φ hαc hαt hLip hδ1 hDg0
  have hDf0 : ∀ q ∉ tsupport γ, γ q • Dg q = 0 := fun q hq => by
    rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
  have hDfLip := lipschitzWith_smul_of_bound hLip hbd hLγ hγb
  obtain ⟨Φ, hΦfix, hΦ, hΦh⟩ :=
    exists_homeomorph_of_displacement φ hγc hγt hDfLip hδγ hDf0
  have hsu : IsPiecewiseAffineOn su L.space := isPiecewiseAffineOn_secantMap he hg.finite _
  -- the second complex
  obtain ⟨L₁, hL₁, hLsub, hLaff⟩ := exists_isSubdivision_eqOn_vertexMap hg.finite hsu
  have hg₀ := hg.of_isSubdivision hL₁ hLsub
  have hgi : IsC1Isotopic 𝔄 L₁ O g (Γ ∘ g) := by
    refine hg₀.isC1Isotopic_displace hat hφ hαc hαt hαO' hLip hδ1 hDg0 hΓfix hΓ
      fun s hs x hx hxs _ => ?_
    have hsL : convexHull ℝ (s : Set E₂) ⊆ L.space :=
      hLsub.space_eq ▸ L₁.convexHull_subset_space hs
    obtain ⟨a, ha⟩ := exists_affine_interpolation (L₁.indep hs) su
    obtain ⟨A, hA, -⟩ := hg₀.strict φ hφ s hs x hx hxs
    have hα' := hA.comp_strict hx ((hα.contDiffAt).hasStrictFDerivAt one_ne_zero)
    obtain ⟨B, hB⟩ := hα'.smul ((StrictWithin.of_affine a _ x).sub hA) hx
    refine ⟨B, hB.congr_of_eqOn (inter_mem self_mem_nhdsWithin
      (((hg₀.continuousOn.mono (L₁.convexHull_subset_space hs)) x hx).preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds hxs))) fun y hy => ?_⟩
    have hya : su y = a y := by
      rw [← hLaff (hsL hy.1), vertexMap_eq_affine hs hy.1 ha]
    simp only [Dg, φ.left_inv hy.2, hg.injOn.leftInvOn_invFunOn (hsL hy.1), hya]
  have hg₁ := hgi.isC1Complex hg₀
  -- the first complex
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hf.continuousOn U hU
  have hZ : IsCompact (K.space ∩ f ⁻¹' (φ.symm '' tsupport γ)) :=
    hf.isCompact_space.of_isClosed_subset
      (hf.continuousOn.preimage_isClosed_of_isClosed hf.isCompact_space.isClosed
        (hγc.image_of_continuousOn (φ.continuousOn_symm.mono hγt)).isClosed) inter_subset_left
  have hZW : K.space ∩ f ⁻¹' (φ.symm '' tsupport γ) ⊆ W := by
    rintro x ⟨hx, q, hq, hqx⟩
    obtain ⟨p, hp, hpq⟩ := hγU hq
    rw [← hpq, φ.left_inv (hOφ hp.1)] at hqx
    exact (hWeq.subset ⟨show f x ∈ U from hqx ▸ hp.2, hx⟩).1
  have hF : IsPiecewiseAffineOn (fun x => su (invFunOn g L.space (f x))) (K.space ∩ W) := by
    refine hsu.comp (hτ.mono fun x hx => ⟨hx.1, (hWeq.superset ⟨hx.2, hx.1⟩).1⟩) ?_
    exact fun x hx => (hgmem x hx.1).1
  obtain ⟨K₁, hK₁, hKsub, hKaff⟩ := exists_subdivision_affine_near hf.finite hW hF hZ hZW
  have hf₀ := hf.of_isSubdivision hK₁ hKsub
  have hfi : IsC1Isotopic 𝔄 K₁ O f (Φ ∘ f) := by
    refine hf₀.isC1Isotopic_displace hat hφ hγc hγt hγO hDfLip hδγ hDf0 hΦfix hΦ
      fun s hs x hx hxs hxA => ?_
    have hsK : convexHull ℝ (s : Set E) ⊆ K.space :=
      hKsub.space_eq ▸ K₁.convexHull_subset_space hs
    obtain ⟨a, ha, -⟩ := hKaff s hs
      ⟨x, hx, hsK hx, ⟨φ (f x), hxA, φ.left_inv hxs⟩⟩
    obtain ⟨A, hA, -⟩ := hf₀.strict φ hφ s hs x hx hxs
    have hα' := hA.comp_strict hx ((hα.contDiffAt).hasStrictFDerivAt one_ne_zero)
    have hγ' := hA.comp_strict hx ((hγ.contDiffAt).hasStrictFDerivAt one_ne_zero)
    obtain ⟨B, hB⟩ := hα'.smul ((StrictWithin.of_affine a _ x).sub hA) hx
    obtain ⟨B', hB'⟩ := hγ'.smul hB hx
    refine ⟨B', hB'.congr_of_eqOn (inter_mem self_mem_nhdsWithin
      (((hf₀.continuousOn.mono (K₁.convexHull_subset_space hs)) x hx).preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds hxs))) fun y hy => ?_⟩
    have hya : su (invFunOn g L.space (f y)) = a y := ha hy.1
    simp only [Dg, φ.left_inv hy.2, hya]
  have hf₁ := hfi.isC1Complex hf₀
  -- where the two displacements agree
  have hagree : ∀ p ∈ R, Φ p = Γ p := by
    intro p hp
    by_cases hps : p ∈ φ.source
    · refine φ.injOn (hΦ p hps).1 (hΓ p hps).1 ?_
      rw [(hΦ p hps).2, (hΓ p hps).2]
      by_cases hpA : φ p ∈ tsupport α
      · rw [hγ1.self_of_nhdsSet _ ⟨p, ⟨hp, φ p, hpA, φ.left_inv hps⟩, rfl⟩, one_smul]
      · rw [hDg0 _ hpA, smul_zero]
    · rw [hΦfix p fun ⟨a, ha, hap⟩ => hps (hap ▸ φ.map_target (hγt ha)),
        hΓfix p fun ⟨a, ha, hap⟩ => hps (hap ▸ φ.map_target (hαt ha))]
  have hΓO : ∀ p ∉ O, Γ p = p := fun p hp => hΓfix p fun h => hp (hαO' h)
  refine ⟨K₁, L₁, Φ, Γ, su, Γ '' interior R, Γ '' (φ.source ∩ φ ⁻¹' V₀) ∩ O, hf₁, hg₁,
    hKsub, hLsub, homotopicWith_isSupportedOn_mono hΦh hγO,
    homotopicWith_isSupportedOn_mono hΓh hαO', Γ.isOpenMap _ isOpen_interior, ?_, ?_,
    fun p hp => hΦfix p fun h => hp (hγO h), hΓO,
    (Γ.isOpenMap _ (φ.continuousOn.isOpen_inter_preimage φ.open_source hV₀)).inter hO, ?_, ?_,
    inter_subset_right, hLsub.space_eq ▸ hsu, ?_,
    fun G _ _ _ Λ a Z A hA hAZ hΛ p => ?_, hfi, hgi⟩
  · refine hclose₁ Γ hΓfix fun p hp => ⟨(hΓ p hp).1, ?_⟩
    rw [(hΓ p hp).2, add_sub_cancel_left]
    exact (hbd _).trans hδ₁'
  · -- the change is unchanged there
    have key : ∀ z ∈ K₁.space ∩ (Φ ∘ f) ⁻¹' (Γ '' interior R),
        f z ∈ U ∧ invFunOn (Γ ∘ g) L₁.space (Φ (f z)) = invFunOn g L.space (f z) := by
      rintro z ⟨hz, p, hp, hpz⟩
      have hpz' : Φ (f z) = Γ p := hpz.symm
      have hfz : f z = p :=
        Φ.injective (hpz'.trans (hagree p (interior_subset hp)).symm)
      refine ⟨hfz ▸ hRU (interior_subset hp), ?_⟩
      have hzK : z ∈ K.space := hKsub.space_eq ▸ hz
      have hmem : invFunOn g L.space (f z) ∈ L₁.space := hLsub.space_eq ▸ (hgmem z hzK).1
      have heq : (Γ ∘ g) (invFunOn g L.space (f z)) = Φ (f z) := by
        rw [Function.comp_apply, (hgmem z hzK).2, hpz', hfz]
      rw [← heq]
      exact hg₁.injOn.leftInvOn_invFunOn hmem
    exact (hτ.mono fun z hz => ⟨hKsub.space_eq ▸ hz.1, (key z hz).1⟩).congr
      fun z hz => (key z hz).2
  · refine subset_inter (hclose₂ Γ hΓfix fun p hp => ⟨(hΓ p hp).1, ?_⟩) hCO
    rw [(hΓ p hp).2, add_sub_cancel_left]
    exact (hbd _).trans hδ₂'
  · rintro _ ⟨⟨p, hp, rfl⟩, -⟩
    exact (hΓ p hp.1).1
  · rintro y hy ⟨⟨p, ⟨hps, hpV⟩, hpy⟩, -⟩
    obtain rfl := Γ.injective hpy
    rw [(hΓ _ hps).2]
    simp only [Dg, φ.left_inv hps, hg.injOn.leftInvOn_invFunOn (hLsub.space_eq ▸ hy),
      hV₀1 _ hpV, one_smul, add_sub_cancel]
  · have hD : ∀ q, Λ q = a → Λ (Dg q) = 0 :=
      hstraight G Λ a A hA fun p hp => (hAZ p hp).symm.trans (hΛ p hp)
    exact ⟨mem_image_iff_of_displacement φ hγt hDfLip hδγ hΦfix hΦ hγO Λ a
      (fun q hq => by rw [map_smul, hD q hq, smul_zero]) hΛ p,
      mem_image_iff_of_displacement φ hαt hLip hδ1 hΓfix hΓ hαO' Λ a hD hΛ p⟩

/-- The first complex is made affine in a chart where the second one is, without moving it where
the two are compatible; then they are compatible there too. -/
theorem exists_compatible_of_affine [T2Space M] [LocallyCompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfg : f '' K.space ⊆ g '' L.space)
    {U : Set M} (hU : IsOpen U) (hτ : IsCompatibleOn K f L g U)
    {C₀ : Set M} (hC₀ : IsCompact C₀) (hC₀U : C₀ ⊆ U) {φ : OpenPartialHomeomorph M F}
    (hφ : φ ∈ 𝔄) {C V : Set M} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V)
    (hVφ : V ⊆ φ.source) (hVf : V ⊆ f '' K.space) {su : E₂ → F}
    (hsu : IsPiecewiseAffineOn su L.space)
    (hVsu : ∀ y ∈ L.space, g y ∈ V → φ (g y) = su y) :
    ∃ (K₁ : SimplicialComplex ℝ E) (Φ : M ≃ₜ M) (U₁ : Set M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsSubdivision K₁ K ∧
        ContinuousMap.HomotopicWith (Φ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn V) ∧
        (∀ p ∉ V, Φ p = p) ∧
        IsOpen U₁ ∧ C₀ ⊆ U₁ ∧ C ⊆ U₁ ∧ IsCompatibleOn K₁ (Φ ∘ f) L g U₁ ∧
        (∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
          (Λ : F →L[ℝ] G) (a : G) (Z : Set M) (A : Set E),
          IsCellUnion K A →
          (∀ p ∈ V, p ∈ Z ↔ p ∈ f '' A) → (∀ p ∈ V, p ∈ Z ↔ Λ (φ p) = a) →
          ∀ p, Φ p ∈ Z ↔ p ∈ Z) ∧
        IsC1Isotopic 𝔄 K₁ V f (Φ ∘ f) := by
  classical
  have hgmem : ∀ p ∈ f '' K.space,
      invFunOn g L.space p ∈ L.space ∧ g (invFunOn g L.space p) = p := fun p hp =>
    ⟨invFunOn_mem (hfg hp), invFunOn_eq (hfg hp)⟩
  obtain ⟨R, hR, hCR, hRU⟩ := exists_compact_between hC₀ hU hC₀U
  obtain ⟨Cb, hCb, hCCb, hCbV⟩ := exists_compact_between hC hV hCV
  obtain ⟨β, hβ, hβc, hβV, hβ1, -⟩ := exists_c1Cutoff
    (hC.image_of_continuousOn (φ.continuousOn.mono (hCV.trans hVφ)))
    (φ.isOpen_image_of_subset_source hV hVφ) (image_mono hCV)
  obtain ⟨V₂, hV₂, hCV₂, hV₂1⟩ := eventually_nhdsSet_iff_exists.1 hβ1
  have hβt : tsupport β ⊆ φ.target := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hβV hq
    exact φ.map_source (hVφ hp)
  have hβs : IsClosed (φ.symm '' tsupport β) :=
    (hβc.image_of_continuousOn (φ.continuousOn_symm.mono hβt)).isClosed
  have hβV' : φ.symm '' tsupport β ⊆ V := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hβV hq
    rwa [φ.left_inv (hVφ hp)]
  -- a subdivision on which the first map is affine in the chart where it must not move
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hf.continuousOn (U ∩ V) (hU.inter hV)
  have hZ : IsCompact (K.space ∩ f ⁻¹' (R ∩ φ.symm '' tsupport β)) :=
    hf.isCompact_space.of_isClosed_subset
      (hf.continuousOn.preimage_isClosed_of_isClosed hf.isCompact_space.isClosed
        (hR.isClosed.inter hβs)) inter_subset_left
  have hZW : K.space ∩ f ⁻¹' (R ∩ φ.symm '' tsupport β) ⊆ W := fun x hx =>
    (hWeq.subset ⟨⟨hRU hx.2.1, hβV' hx.2.2⟩, hx.1⟩).1
  have hFeq : ∀ x ∈ K.space ∩ W, φ (f x) = su (invFunOn g L.space (f x)) := fun x hx => by
    have h : f x ∈ U ∩ V := (hWeq.superset ⟨hx.2, hx.1⟩).1
    obtain ⟨hmem, hval⟩ := hgmem (f x) (mem_image_of_mem f hx.1)
    rw [← hVsu _ hmem (by rw [hval]; exact h.2), hval]
  have hF : IsPiecewiseAffineOn (fun x => φ (f x)) (K.space ∩ W) := by
    refine IsPiecewiseAffineOn.congr ?_ hFeq
    exact hsu.comp (hτ.mono fun x hx => ⟨hx.1, (hWeq.superset ⟨hx.2, hx.1⟩).1.1⟩)
      fun x hx => (hgmem (f x) (mem_image_of_mem f hx.1)).1
  obtain ⟨K₂, hK₂, hK₂sub, hK₂aff⟩ := exists_subdivision_affine_near hf.finite hW hF hZ hZW
  have hf₂ := hf.of_isSubdivision hK₂ hK₂sub
  obtain ⟨δ₁, hδ₁, hclose₁⟩ := exists_radius_subset_image φ hβc hβt hC
    ((φ.continuousOn.isOpen_inter_preimage φ.open_source hV₂))
    fun p hp => ⟨hVφ (hCV hp), hCV₂ ⟨p, hp, rfl⟩⟩
  obtain ⟨δ, hδ0, hδ₁', hδ1⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ) ≤ δ₁ ∧ δ < 1 :=
    ⟨min ⟨δ₁, hδ₁.le⟩ (1 / 2), lt_min hδ₁ (by norm_num),
      NNReal.coe_le_coe.2 (min_le_left (⟨δ₁, hδ₁.le⟩ : ℝ≥0) (1 / 2)),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨N, e, he⟩ := exists_isVertexNumbering hK₂
  obtain ⟨n, ⟨⟨hLip, hbd⟩, hn⟩, hstraight⟩ :=
    (((hf₂.eventually_lipschitzWith_displacement hφ he hβ hβc hβt
      (hβV'.trans (interior_maximal (hK₂sub.space_eq ▸ hVf) hV)) hδ0).and
      (eventually_gt_atTop 0)).and (hf₂.eventually_displacement_straight he φ hβc hβt hV hβV'
        (hK₂sub.space_eq ▸ hVf))).exists
  set su₂ := secantMap K₂ e n fun y => φ (f y)
  set D : F → F := fun q => β q • (su₂ (invFunOn f K₂.space (φ.symm q)) - q)
  have hD0 : ∀ q ∉ tsupport β, D q = 0 := fun q hq => by
    simp [D, image_eq_zero_of_notMem_tsupport hq]
  obtain ⟨Φ, hΦfix, hΦ, hΦh⟩ := exists_homeomorph_of_displacement φ hβc hβt hLip hδ1 hD0
  have hsu₂ : IsPiecewiseAffineOn su₂ K₂.space := isPiecewiseAffineOn_secantMap he hK₂ _
  obtain ⟨K₃, hK₃, hK₃sub, hK₃aff⟩ := exists_isSubdivision_eqOn_vertexMap hK₂ hsu₂
  have hf₂' := hf₂.of_isSubdivision hK₃ hK₃sub
  have hfi : IsC1Isotopic 𝔄 K₃ V f (Φ ∘ f) := by
    refine hf₂'.isC1Isotopic_displace hat hφ hβc hβt hβV' hLip hδ1 hD0 hΦfix hΦ
      fun s hs x hx hxs _ => ?_
    have hsK : convexHull ℝ (s : Set E) ⊆ K₂.space :=
      hK₃sub.space_eq ▸ K₃.convexHull_subset_space hs
    obtain ⟨a, ha⟩ := exists_affine_interpolation (K₃.indep hs) su₂
    obtain ⟨A, hA, -⟩ := hf₂'.strict φ hφ s hs x hx hxs
    have hβ' := hA.comp_strict hx ((hβ.contDiffAt).hasStrictFDerivAt one_ne_zero)
    obtain ⟨B, hB⟩ := hβ'.smul ((StrictWithin.of_affine a _ x).sub hA) hx
    refine ⟨B, hB.congr_of_eqOn (inter_mem self_mem_nhdsWithin
      (((hf₂'.continuousOn.mono (K₃.convexHull_subset_space hs)) x hx).preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds hxs))) fun y hy => ?_⟩
    have hya : su₂ y = a y := by
      rw [← hK₃aff (hsK hy.1), vertexMap_eq_affine hs hy.1 ha]
    simp only [D, φ.left_inv hy.2, hf₂.injOn.leftInvOn_invFunOn (hsK hy.1), hya]
  have hf₃ := hfi.isC1Complex hf₂'
  -- the set where nothing moves
  have hfix : ∀ p ∈ R, Φ p = p := by
    intro p hp
    by_cases hpA : p ∈ φ.symm '' tsupport β
    · have hps : p ∈ φ.source := hVφ (hβV' hpA)
      obtain ⟨z, hz, hzp⟩ : ∃ z ∈ K₂.space, f z = p := by
        have h : p ∈ f '' K₂.space := by
          rw [hK₂sub.space_eq]
          exact hVf (hβV' hpA)
        exact h
      refine φ.injOn (hΦ p hps).1 hps ?_
      rw [(hΦ p hps).2]
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
      obtain ⟨a, ha, -⟩ := hK₂aff s hs
        ⟨z, hzs, hK₂sub.space_eq ▸ hz, by rw [mem_preimage, hzp]; exact ⟨hp, hpA⟩⟩
      have hv : invFunOn f K₂.space p = z := hzp ▸ hf₂.injOn.leftInvOn_invFunOn hz
      have hexact : su₂ z = φ (f z) := secantMap_eq_of_eqOn_affine he hs ha hn hzs
      simp only [D, φ.left_inv hps, hv, hexact, hzp, sub_self, smul_zero, add_zero]
    · exact hΦfix p hpA
  -- the inverse of the second map in the chart, on a polyhedron around `Cb`
  obtain ⟨WL, hWL, hWLeq⟩ := continuousOn_iff'.1 hg.continuousOn V hV
  obtain ⟨L', hL', hL'sub, hL'aff⟩ := exists_subdivision_affine_near hg.finite hWL
    (hsu.mono inter_subset_left)
    (hg.isCompact_space.of_isClosed_subset
      (hg.continuousOn.preimage_isClosed_of_isClosed hg.isCompact_space.isClosed hCb.isClosed)
      inter_subset_left)
    fun y hy => (hWLeq.subset ⟨hCbV hy.2, hy.1⟩).1
  obtain ⟨L₀, hL₀, hL₀sp, hL₀mem⟩ := exists_subcomplex_subset hL' WL
  rw [hL'sub.space_eq] at hL₀sp
  have hL₀V : ∀ y ∈ L₀.space, g y ∈ V := fun y hy =>
    (hWLeq.superset ⟨(hL₀sp hy).2, (hL₀sp hy).1⟩).1
  obtain ⟨-, gi, -, -, hgi, hgileft⟩ := exists_inverse_of_injOn hL₀
    (hsu.mono fun y hy => (hL₀sp hy).1) fun a ha b hb hab => by
      refine hg.injOn (hL₀sp ha).1 (hL₀sp hb).1
        (φ.injOn (hVφ (hL₀V a ha)) (hVφ (hL₀V b hb)) ?_)
      rw [hVsu a (hL₀sp ha).1 (hL₀V a ha), hVsu b (hL₀sp hb).1 (hL₀V b hb), hab]
  refine ⟨K₃, Φ, interior R ∪ Φ '' (φ.source ∩ φ ⁻¹' V₂) ∩ interior Cb, hf₃,
    hK₃sub.trans hK₂sub, homotopicWith_isSupportedOn_mono hΦh hβV',
    fun p hp => hΦfix p fun h => hp (hβV' h),
    isOpen_interior.union ((Φ.isOpenMap _
      (φ.continuousOn.isOpen_inter_preimage φ.open_source hV₂)).inter isOpen_interior),
    hCR.trans subset_union_left, fun p hp => Or.inr ⟨?_, hCCb hp⟩, ?_,
    fun G _ _ _ Λ a Z A hA hAZ hΛ => mem_image_iff_of_displacement φ hβt hLip hδ1 hΦfix hΦ
      hβV' Λ a (hstraight G Λ a A (hA.of_isSubdivision hK₂sub)
        fun p hp => (hAZ p hp).symm.trans (hΛ p hp)) hΛ, hfi⟩
  · refine hclose₁ Φ hΦfix (fun p hp => ⟨(hΦ p hp).1, ?_⟩) hp
    rw [(hΦ p hp).2, add_sub_cancel_left]
    exact (hbd _).trans hδ₁'
  refine isPiecewiseAffineOn_of_locally fun z hz => ?_
  have hspace : K₃.space = K.space := hK₃sub.space_eq.trans hK₂sub.space_eq
  rcases hz.2 with hzR | hzC
  · obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hf₃.continuousOn (interior R) isOpen_interior
    refine ⟨O, hO, (hOeq.subset ⟨hzR, hz.1⟩).1, ?_⟩
    have key : ∀ w ∈ K₃.space ∩ (Φ ∘ f) ⁻¹'
        (interior R ∪ Φ '' (φ.source ∩ φ ⁻¹' V₂) ∩ interior Cb) ∩ O,
        f w ∈ U ∧ Φ (f w) = f w := fun w hw => by
      have hwR : Φ (f w) ∈ R := interior_subset (hOeq.superset ⟨hw.2, hw.1.1⟩).1
      have h := Φ.injective (hfix _ hwR)
      exact ⟨h ▸ hRU hwR, h⟩
    exact (hτ.mono fun w hw => ⟨hspace ▸ hw.1.1, (key w hw).1⟩).congr
      fun w hw => congrArg (invFunOn g L.space) (key w hw).2
  · obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hf₃.continuousOn
      (Φ '' (φ.source ∩ φ ⁻¹' V₂) ∩ interior Cb) ((Φ.isOpenMap _
        (φ.continuousOn.isOpen_inter_preimage φ.open_source hV₂)).inter isOpen_interior)
    refine ⟨O, hO, (hOeq.subset ⟨hzC, hz.1⟩).1, ?_⟩
    have key : ∀ w ∈ K₃.space ∩ (Φ ∘ f) ⁻¹'
        (interior R ∪ Φ '' (φ.source ∩ φ ⁻¹' V₂) ∩ interior Cb) ∩ O,
        invFunOn g L.space (Φ (f w)) = gi (su₂ w) ∧ su₂ w ∈ su '' L₀.space := by
      intro w hw
      have hw₂ : w ∈ K₂.space := hK₃sub.space_eq ▸ hw.1.1
      obtain ⟨⟨p, ⟨hps, hpV⟩, hpw⟩, hwC⟩ := (hOeq.superset ⟨hw.2, hw.1.1⟩).1
      have hfw : f w = p := Φ.injective hpw.symm
      have hval : φ (Φ (f w)) = su₂ w := by
        subst hfw
        rw [(hΦ _ hps).2]
        simp only [D, φ.left_inv hps, hf₂.injOn.leftInvOn_invFunOn hw₂, hV₂1 _ hpV, one_smul,
          add_sub_cancel]
      obtain ⟨hmem, hgy⟩ := hgmem (Φ (f w)) (hVf (hCbV (interior_subset hwC)))
      have hyC : invFunOn g L.space (Φ (f w)) ∈ L.space ∩ g ⁻¹' Cb :=
        ⟨hmem, by rw [mem_preimage, hgy]; exact interior_subset hwC⟩
      have hy0 : invFunOn g L.space (Φ (f w)) ∈ L₀.space := by
        obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1
          (hL'sub.space_eq.symm ▸ hmem : invFunOn g L.space (Φ (f w)) ∈ L'.space)
        obtain ⟨-, -, hsW⟩ := hL'aff s hs ⟨_, hys, hyC⟩
        exact L₀.convexHull_subset_space (hL₀mem s hs hsW) hys
      have hsuy : su (invFunOn g L.space (Φ (f w))) = su₂ w := by
        rw [← hVsu _ hmem (hL₀V _ hy0), hgy, hval]
      exact ⟨by rw [← hsuy, hgileft hy0], ⟨_, hy0, hsuy⟩⟩
    exact (hgi.comp (hsu₂.mono fun w hw => hK₃sub.space_eq ▸ hw.1.1)
      fun w hw => (key w hw).2).congr fun w hw => (key w hw).1

/-- Two complexes of class `C¹` compatible over an open set become, after displacements homotopic
to the identity through maps supported in a given open part of a chart, compatible over a further
compact set in it; the displacements keep every set which there is straight in the chart and the
image of unions of faces of both complexes. -/
theorem exists_compatible_step_straight [T2Space M] [LocallyCompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfg : f '' K.space ⊆ g '' L.space)
    {U : Set M} (hU : IsOpen U) (hτ : IsCompatibleOn K f L g U)
    {C₀ : Set M} (hC₀ : IsCompact C₀) (hC₀U : C₀ ⊆ U) {φ : OpenPartialHomeomorph M F}
    (hφ : φ ∈ 𝔄) {O : Set M} (hO : IsOpen O) (hOφ : O ⊆ φ.source) (hOf : O ⊆ f '' K.space)
    {C : Set M} (hC : IsCompact C) (hCO : C ⊆ O) :
    ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M) (U₁ : Set M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        IsSubdivision K₁ K ∧ IsSubdivision L₁ L ∧
        ContinuousMap.HomotopicWith (Φ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn O) ∧
        ContinuousMap.HomotopicWith (Γ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn O) ∧
        (∀ p ∉ O, Φ p = p) ∧ (∀ p ∉ O, Γ p = p) ∧
        IsOpen U₁ ∧ C₀ ∪ C ⊆ U₁ ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U₁ ∧
        (∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
          (Λ : F →L[ℝ] G) (a : G) (Z : Set M) (A : Set E) (A₂ : Set E₂),
          IsCellUnion K A →
          IsCellUnion L A₂ →
          (∀ p ∈ O, p ∈ Z ↔ p ∈ f '' A) → (∀ p ∈ O, p ∈ Z ↔ p ∈ g '' A₂) →
          (∀ p ∈ O, p ∈ Z ↔ Λ (φ p) = a) → ∀ p, (Φ p ∈ Z ↔ p ∈ Z) ∧ (Γ p ∈ Z ↔ p ∈ Z)) ∧
        IsC1Isotopic 𝔄 K₁ O f (Φ ∘ f) ∧ IsC1Isotopic 𝔄 L₁ O g (Γ ∘ g) := by
  obtain ⟨K₁, L₁, Φ, Γ, su, U₁, V, hf₁, hg₁, hsub, hLsub, hΦ, hΓ, hU₁, hC₀₁, hτ₁, hΦO, hΓO, hV,
    hCV, hVφ, hVO, hsu, hVsu, hkeep, hΦi, hΓi⟩ :=
    hf.exists_affine_in_chart hat hg hfg hU hτ hC₀ hC₀U hφ hO hOφ hOf hC hCO
  have hfK : (Φ ∘ f) '' K₁.space = f '' K.space := by
    rw [image_comp, hsub.space_eq, image_eq_of_fixed_outside Φ hΦO hOf]
  have hgL : (Γ ∘ g) '' L₁.space = g '' L.space := by
    rw [image_comp, hLsub.space_eq, image_eq_of_fixed_outside Γ hΓO (hOf.trans hfg)]
  obtain ⟨K₂, Φ', U₂, hf₂, hK₂sub, hΦ', hΦ'V, hU₂, hC₀₂, hC₂, hτ₂, hkeep', hΦ'i⟩ :=
    hf₁.exists_compatible_of_affine hat hg₁ (hfK.trans_subset (hfg.trans hgL.superset))
      hU₁ hτ₁ hC₀ hC₀₁ hφ hC hV hCV hVφ (hfK.symm ▸ hVO.trans hOf) hsu hVsu
  refine ⟨K₂, L₁, Φ.trans Φ', Γ, U₂, hf₂, hg₁, hK₂sub.trans hsub, hLsub,
    homotopicWith_isSupportedOn_comp hΦ (homotopicWith_isSupportedOn_mono hΦ' hVO), hΓ,
    fun p hp => ?_, hΓO, hU₂, union_subset hC₀₂ hC₂, hτ₂,
    fun G _ _ _ Λ a Z A A₂ hA hA₂ hAZ hA₂Z hΛ p => ?_,
    (hΦi.of_isSubdivision hf₂.finite hK₂sub).trans (hΦ'i.mono hVO), hΓi⟩
  · rw [Homeomorph.trans_apply, hΦO p hp, hΦ'V p fun h => hp (hVO h)]
  have h₁ := hkeep G Λ a Z A₂ hA₂ hA₂Z hΛ
  refine ⟨?_, (h₁ p).2⟩
  rw [Homeomorph.trans_apply, hkeep' G Λ a Z A
    (hA.of_isSubdivision hsub) (fun q hq => ?_)
    (fun q hq => hΛ q (hVO hq)), (h₁ p).1]
  obtain ⟨q, rfl⟩ := Φ.surjective q
  have hqO : q ∈ O := by
    by_contra h
    exact h (hΦO q h ▸ hVO hq)
  rw [(h₁ q).1, hAZ q hqO, image_comp, Φ.injective.mem_set_image]

/-- Two complexes of class `C¹` compatible over an open set become, after displacements homotopic
to the identity through maps supported in a given open part of a chart, compatible over a further
compact set in it. -/
theorem exists_compatible_step [T2Space M] [LocallyCompactSpace M] (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfg : f '' K.space ⊆ g '' L.space)
    {U : Set M} (hU : IsOpen U) (hτ : IsCompatibleOn K f L g U)
    {C₀ : Set M} (hC₀ : IsCompact C₀) (hC₀U : C₀ ⊆ U) {φ : OpenPartialHomeomorph M F}
    (hφ : φ ∈ 𝔄) {O : Set M} (hO : IsOpen O) (hOφ : O ⊆ φ.source) (hOf : O ⊆ f '' K.space)
    {C : Set M} (hC : IsCompact C) (hCO : C ⊆ O) :
    ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M) (U₁ : Set M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        K₁.space = K.space ∧ L₁.space = L.space ∧
        ContinuousMap.HomotopicWith (Φ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn O) ∧
        ContinuousMap.HomotopicWith (Γ : C(M, M)) (ContinuousMap.id M) (IsSupportedOn O) ∧
        (∀ p ∉ O, Φ p = p) ∧ (∀ p ∉ O, Γ p = p) ∧
        IsOpen U₁ ∧ C₀ ∪ C ⊆ U₁ ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U₁ := by
  obtain ⟨K₁, L₁, Φ, Γ, U₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, -⟩ :=
    hf.exists_compatible_step_straight hat hg hfg hU hτ hC₀ hC₀U hφ hO hOφ hOf hC hCO
  exact ⟨K₁, L₁, Φ, Γ, U₁, h₁, h₂, h₃.space_eq, h₄.space_eq, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩

end IsC1Complex

end Canon
