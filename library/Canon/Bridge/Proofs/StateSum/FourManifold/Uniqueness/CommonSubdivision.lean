import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.KeptSubcomplex
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Main

/-!
# Common subdivisions of two complexes of class `C¹`

Two complexes of class `C¹` on one compact manifold have subdivisions with the same faces that are
joined by isotopies of class `C¹`. Where the change from the one complex to the other is affine, a
full subcomplex can be kept: it is not divided, and nothing moves over it.

## Main results

* `Canon.IsC1Complex.exists_common_subdivision`
-/

open Set Filter Geometry Function
open scoped Topology

namespace Canon

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
  {𝔄 : Set (OpenPartialHomeomorph M F)}

/-- Charts restricted to an open set. -/
theorem IsC1Atlas.restr (hat : IsC1Atlas 𝔄) (O : Set M) :
    IsC1Atlas ((fun φ : OpenPartialHomeomorph M F => φ.restr O) '' 𝔄) where
  strict_change := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ p hp hp'
    exact hat.strict_change φ hφ ψ hψ p hp.1 hp'.1

/-- A complex of class `C¹` in restricted charts. -/
theorem IsC1Complex.restr {K : SimplicialComplex ℝ E} {f : E → M} (hf : IsC1Complex 𝔄 K f)
    (O : Set M) : IsC1Complex ((fun φ : OpenPartialHomeomorph M F => φ.restr O) '' 𝔄) K f where
  finite := hf.finite
  injOn := hf.injOn
  continuousOn := hf.continuousOn
  strict := by
    rintro _ ⟨φ, hφ, rfl⟩ s hs x hx hxφ
    exact hf.strict φ hφ s hs x hx hxφ.1

/-- **Common subdivisions of two complexes of class `C¹`.** Two complexes on one compact space have
finite subdivisions whose faces correspond under a map `τ` that is affine on them, such that the two
maps are the ends of isotopies of class `C¹`, up to `τ`. If the change from the one complex to the
other is the affine map `ℓ` over an open set that contains all points outside the charts, a full
subcomplex `Q` over this set is not divided, `τ` is `ℓ` on it, and nothing moves over it. -/
theorem IsC1Complex.exists_common_subdivision [DecidableEq E] [DecidableEq E₂]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂]
    [FiniteDimensional ℝ F] [T2Space M] [CompactSpace M] (hat : IsC1Atlas 𝔄)
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ E₂} {f : E → M} {g : E₂ → M}
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfs : f '' K.space = univ)
    (hgs : g '' L.space = univ)
    (hL : ∀ C ⊆ L.space, Convex ℝ C → C.Nonempty → ∃ u ∈ L.faces, C ⊆ convexHull ℝ (u : Set E₂))
    {U : Set M} (hU : IsOpen U) (hcover : Uᶜ ⊆ ⋃ φ ∈ 𝔄, φ.source) {ℓ : E →ᴬ[ℝ] E₂}
    (hℓ : ∀ z ∈ K.space, f z ∈ U → ℓ z ∈ L.space ∧ g (ℓ z) = f z) {Q : Set E}
    (hQ : GluingSpines.fullSet K Q = Q) (hQU : MapsTo f Q U) :
    ∃ (S : SimplicialComplex ℝ E) (S' : SimplicialComplex ℝ E₂) (τ : E → E₂) (Φ Γ : M ≃ₜ M)
      (A : Set M), S.faces.Finite ∧ IsSubdivision S K ∧
        (∀ s ∈ K.faces, (s : Set E) ⊆ Q → s ∈ S.faces) ∧ S'.faces = Finset.image τ '' S.faces ∧
        (∀ s ∈ S.faces, ∃ a : E →ᴬ[ℝ] E₂, EqOn τ a (convexHull ℝ (s : Set E))) ∧
        (∀ z ∈ K.space, τ z ∈ L.space ∧ Γ (g (τ z)) = Φ (f z)) ∧ EqOn τ ℓ Q ∧
        IsClosed A ∧ A ⊆ ⋃ φ ∈ 𝔄, φ.source ∧ (∀ z ∈ Q, f z ∉ A) ∧
        IsC1Isotopic 𝔄 S A f (Φ ∘ f) ∧ IsC1Isotopic 𝔄 S' A g (Γ ∘ g) := by
  have hQK : Q ⊆ K.space := fun z hz => by
    rw [← hQ] at hz
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
    exact K.convexHull_subset_space ht.1 hzt
  -- nothing moves over the given set
  have hC : IsClosed (f '' Q) := by
    refine (IsCompact.image_of_continuousOn ?_ (hf.continuousOn.mono hQK)).isClosed
    rw [← hQ]
    exact (hf.finite.subset fun t ht => ht.1).isCompact_biUnion fun t _ =>
      t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  set 𝔅 : Set (OpenPartialHomeomorph M F) :=
    (fun φ : OpenPartialHomeomorph M F => φ.restr (f '' Q)ᶜ) '' 𝔄
  have hsrc : ∀ φ : OpenPartialHomeomorph M F,
      (φ.restr (f '' Q)ᶜ).source = φ.source ∩ (f '' Q)ᶜ := fun φ => by
    rw [OpenPartialHomeomorph.restr_source, hC.isOpen_compl.interior_eq]
  have hcompat : IsCompatibleOn K f L g U := by
    refine IsPiecewiseAffineOn.congr (f := ℓ) ⟨ℓ.continuous.continuousOn, fun z _ =>
      ⟨univ, univ_mem, {ℓ}, finite_singleton ℓ, fun y _ => ⟨ℓ, rfl, rfl⟩⟩⟩ fun z hz => ?_
    obtain ⟨h1, h2⟩ := hℓ z hz.1 hz.2
    show invFunOn g L.space (f z) = ℓ z
    rw [← h2]
    exact hg.injOn.leftInvOn_invFunOn h1
  obtain ⟨K₁, L₁, Φ, Γ, A, hf₁, hg₁, hK₁, hL₁, hA, hAG, hΦ, hΓ, hc, hfi, hgi⟩ :=
    (hf.restr (f '' Q)ᶜ).exists_compatible_rel (hat.restr _) (hg.restr _) hfs hgs hU hcompat
      fun p hp => by
        by_contra hpU
        obtain ⟨φ, hφ, hpφ⟩ := mem_iUnion₂.1 (hcover hpU)
        refine hp.2 ⟨by simp, mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hφ, ?_⟩⟩
        rw [hsrc]
        refine ⟨hpφ, ?_⟩
        rintro ⟨z, hz, rfl⟩
        exact hpU (hQU hz)
  have hAQ : ∀ p ∈ A, p ∉ f '' Q := fun p hp => by
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hpφ⟩ := mem_iUnion₂.1 (hAG hp).2
    exact ((hsrc φ).subset hpφ).2
  have hchart : ∀ φ ∈ 𝔄, ∀ p ∈ φ.source ∩ A, ∃ ψ ∈ 𝔅, p ∈ ψ.source ∧ (ψ : M → F) = φ :=
    fun φ hφ p hp => ⟨_, mem_image_of_mem _ hφ, by rw [hsrc]; exact ⟨hp.1, hAQ p hp.2⟩, rfl⟩
  have hoff : ∀ {Ψ : M ≃ₜ M}, ContinuousMap.HomotopicWith (Ψ : C(M, M)) (ContinuousMap.id M)
      (IsSupportedOn A) → ∀ p ∉ A, Ψ p = p := fun {Ψ} ⟨H⟩ =>
    (show IsSupportedOn A (Ψ : C(M, M)) by simpa using H.prop 0).1
  have hΦA := hoff hΦ
  have hΓA := hoff hΓ
  -- the change from the one map to the other
  have hsurj : (Γ ∘ g) '' L₁.space = univ := by
    rw [image_comp, hL₁.space_eq, hgs, image_univ, Γ.range_coe]
  set τ : E → E₂ := fun z => invFunOn (Γ ∘ g) L₁.space (Φ (f z)) with hτdef
  have hτ : ∀ z, τ z ∈ L₁.space ∧ Γ (g (τ z)) = Φ (f z) := fun z =>
    have h : Φ (f z) ∈ (Γ ∘ g) '' L₁.space := hsurj ▸ mem_univ _
    ⟨invFunOn_mem h, invFunOn_eq h⟩
  have hτa : IsPiecewiseAffineOn τ K₁.space := hc.mono fun z hz => ⟨hz, mem_univ _⟩
  have hinj : InjOn τ K₁.space := fun a ha b hb hab => hf₁.injOn ha hb <| by
    simp only [comp_apply, ← (hτ a).2, ← (hτ b).2, hab]
  have hbij : BijOn τ K₁.space L₁.space := ⟨fun z _ => (hτ z).1, hinj, fun y hy => by
    obtain ⟨z, hz, hzy⟩ : Φ.symm (Γ (g y)) ∈ f '' K.space := hfs ▸ mem_univ _
    refine ⟨z, hK₁.space_eq.symm ▸ hz, hg₁.injOn (hτ z).1 hy ((hτ z).2.trans ?_)⟩
    rw [hzy, Homeomorph.apply_symm_apply]
    rfl⟩
  obtain ⟨R, R', hR, -, hRK, hRL, hRR, haff⟩ :=
    GluingSpines.exists_common_subdivisions hf₁.finite hg₁.finite ⟨hτa, hbij⟩
  -- where nothing moves it is the given affine map
  obtain ⟨W, hW, hWK⟩ := continuousOn_iff'.1 hf.continuousOn _ (hU.sdiff hA.isClosed)
  have hWτ : ∀ z ∈ K.space ∩ W, f z ∉ A ∧ τ z = ℓ z ∧ g (ℓ z) = f z := fun z hz => by
    have h1 : f z ∈ U \ A := (hWK.symm.subset ⟨hz.2, hz.1⟩).1
    obtain ⟨h2, h3⟩ := hℓ z hz.1 h1.1
    refine ⟨h1.2, hg₁.injOn (hτ z).1 (hL₁.space_eq.symm ▸ h2) ((hτ z).2.trans ?_), h3⟩
    rw [comp_apply, h3, hΦA _ h1.2, hΓA _ h1.2]
  obtain ⟨S, hS, hSK, hkeep, hSf⟩ := GluingSpines.exists_subdivision_keeping hf.finite hR
    (hRK.trans hK₁) hQ hW fun z hz =>
      (hWK.subset ⟨⟨hQU hz, fun h => hAQ _ h (mem_image_of_mem f hz)⟩, hQK hz⟩).1
  have hS₁ : ∀ s ∈ S.faces, convexHull ℝ (s : Set E) ⊆ K.space := fun s hs =>
    hSK.space_eq ▸ S.convexHull_subset_space hs
  have hSa : ∀ s ∈ S.faces, ∃ a : E →ᴬ[ℝ] E₂, EqOn τ a (convexHull ℝ (s : Set E)) :=
    fun s hs => (hSf s hs).elim (fun h => ⟨ℓ, fun z hz => (hWτ z ⟨hS₁ s hs hz, h hz⟩).2.1⟩)
      fun ⟨r, hr, hsr⟩ => (haff r hr).imp fun a ha =>
        ha.mono (convexHull_min hsr (convex_convexHull ℝ _))
  have hinjK : InjOn τ K.space := hK₁.space_eq ▸ hinj
  obtain ⟨S', hS'f, hS', hS's⟩ := exists_imageComplex hS hSa (fun s hs => hinjK.mono (hS₁ s hs))
    fun s hs t ht x hx y hy h => ⟨t, ht, rfl, hinjK (hS₁ s hs hx) (hS₁ t ht hy) h ▸ hy⟩
  -- the hull of the image of a face
  have himg : ∀ s : Finset E, (∃ a : E →ᴬ[ℝ] E₂, EqOn τ a (convexHull ℝ (s : Set E))) →
      τ '' convexHull ℝ (s : Set E) = convexHull ℝ ((s.image τ : Finset E₂) : Set E₂) := by
    rintro s ⟨a, ha⟩
    rw [ha.image_eq, Finset.coe_image, image_congr fun v hv => ha (subset_convexHull ℝ _ hv),
      show (a : E → E₂) = (a : E →ᵃ[ℝ] E₂) from rfl, AffineMap.image_convexHull]
  have hin : ∀ z ∈ K.space, τ z ∈ L.space := fun z _ => hL₁.space_eq ▸ (hτ z).1
  have hS'L : IsSubdivision S' L := by
    refine ⟨hS's.trans ?_, fun u hu => ?_⟩
    · rw [hSK.space_eq, ← hK₁.space_eq, hbij.image_eq, hL₁.space_eq]
    · obtain ⟨s, hs, rfl⟩ := hS'f.subset hu
      obtain ⟨v, hv, hsv⟩ := hL _
        (himg s (hSa s hs) ▸ image_subset_iff.2 fun z hz => hin z (hS₁ s hs hz))
        (convex_convexHull ℝ ((s.image τ : Finset E₂) : Set E₂))
        (convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 (S'.nonempty_of_mem_faces hu)))
      exact ⟨v, hv, (subset_convexHull ℝ _).trans hsv⟩
  refine ⟨S, S', τ, Φ, Γ, A, hS, hSK, hkeep, hS'f, hSa, fun z hz => ⟨hin z hz, (hτ z).2⟩,
    fun z hz => (hWτ z ⟨hQK hz, (hWK.subset ⟨⟨hQU hz, fun h => hAQ _ h (mem_image_of_mem f hz)⟩,
      hQK hz⟩).1⟩).2.1, hA.isClosed, fun p hp => ?_,
    fun z hz h => hAQ _ h (mem_image_of_mem f hz),
    hfi.transfer hA.isClosed (hf.of_isSubdivision hS hSK) (fun s hs x hx hxA => ?_) hchart,
    hgi.transfer hA.isClosed (hg.of_isSubdivision hS' hS'L) (fun u hu y hy hyA => ?_) hchart⟩
  · obtain ⟨_, ⟨φ, hφ, rfl⟩, hpφ⟩ := mem_iUnion₂.1 (hAG hp).2
    exact mem_iUnion₂.2 ⟨φ, hφ, ((hsrc φ).subset hpφ).1⟩
  · rcases hSf s hs with h | ⟨r, hr, hsr⟩
    · exact absurd hxA (hWτ x ⟨hS₁ s hs hx, h hx⟩).1
    obtain ⟨r₁, hr₁, hrr⟩ := hRK.exists_face r hr
    exact ⟨r₁, hr₁, hsr.trans (convexHull_min hrr (convex_convexHull ℝ _))⟩
  · obtain ⟨s, hs, rfl⟩ := hS'f.subset hu
    rw [← himg s (hSa s hs)] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rcases hSf s hs with h | ⟨r, hr, hsr⟩
    · obtain ⟨h1, h2, h3⟩ := hWτ x ⟨hS₁ s hs hx, h hx⟩
      exact absurd (by rwa [h2, h3] at hyA) h1
    obtain ⟨r₁, hr₁, hrr⟩ := hRL.exists_face _ (hRR.superset (mem_image_of_mem _ hr))
    refine ⟨r₁, hr₁, ?_⟩
    rw [Finset.coe_image]
    exact (image_mono hsr).trans ((himg r (haff r hr)).subset.trans
      (convexHull_min hrr (convex_convexHull ℝ _)))

end Canon
