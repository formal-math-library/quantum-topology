import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Basic
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.CutAlong
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Merge

/-!
# Merging smooth complexes

If coordinates on the manifold are piecewise affine on two smooth complexes and injective on the
union of their images, a common triangulation of the two image polyhedra is a smooth complex on
that union.

## Main results

* `Canon.IsSmoothComplexIn.exists_merge`
-/

open Set Geometry
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K : SimplicialComplex ℝ E} {h : E → M} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] in
/-- Two finite smooth complexes under one map, injective on both spaces, are triangulated by one. -/
theorem IsSmoothComplexIn.exists_union {K₁ K₂ : SimplicialComplex ℝ G}
    {ψ : G → M} (h₁ : IsSmoothComplexIn I K₁ ψ) (h₂ : IsSmoothComplexIn I K₂ ψ)
    (hinj : InjOn ψ (K₁.space ∪ K₂.space)) :
    ∃ K₃ : SimplicialComplex ℝ G, IsSmoothComplexIn I K₃ ψ ∧ K₃.space = K₁.space ∪ K₂.space ∧
      ∀ A : Set M, IsCutAlong K₁ ψ A → IsCutAlong K₂ ψ A → IsCutAlong K₃ ψ A := by
  classical
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull (h₁.finite.union h₂.finite)
  have hU : IsSignClosed L (K₁.space ∪ K₂.space) := by
    intro y hy z hz
    rcases hy with hy | hy <;> obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    · exact .inl (K₁.convexHull_subset_space ht (hL t (.inl ht) y hyt z hz))
    · exact .inr (K₂.convexHull_subset_space ht (hL t (.inr ht) y hyt z hz))
  have hsp := hU.space_signComplex ((isBounded_space h₁.finite).union (isBounded_space h₂.finite))
  refine ⟨_, ⟨finite_faces_signComplex L _, hsp.symm ▸ hinj, fun s hs ↦ ?_⟩, hsp,
    fun A hA₁ hA₂ x hx hxA ↦ ?_⟩
  · obtain ⟨v, hv, htop⟩ := exists_top_signComplex hs
    have hmem : ∀ t, (t ∈ K₁.faces ∨ t ∈ K₂.faces) → v ∈ convexHull ℝ (t : Set G) →
        (s : Set G) ⊆ convexHull ℝ (t : Set G) := fun t ht hvt w hw ↦
      hL t ht v hvt w (htop w (subset_convexHull ℝ _ hw))
    rcases (hs.2.1 v hv).1 with h | h <;> obtain ⟨t, ht, hvt⟩ := SimplicialComplex.mem_space_iff.1 h
    · exact h₁.exists_smooth_of_subset ht (hmem t (.inl ht) hvt)
    · exact h₂.exists_smooth_of_subset ht (hmem t (.inr ht) hvt)
  obtain ⟨t, ht, hxt, htA⟩ : ∃ t, (t ∈ K₁.faces ∨ t ∈ K₂.faces) ∧ x ∈ convexHull ℝ (t : Set G) ∧
      MapsTo ψ (convexHull ℝ (t : Set G)) A := by
    rcases hsp.subset hx with h | h
    · exact (hA₁ x h hxA).imp fun t ht ↦ ⟨.inl ht.1, ht.2⟩
    · exact (hA₂ x h hxA).imp fun t ht ↦ ⟨.inr ht.1, ht.2⟩
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace _ hx
  exact ⟨u, hu, openFace_subset_convexHull u hxu,
    htA.mono_left (convexHull_subset_of_openFace_inter (hL t ht) hu ⟨x, hxu, hxt⟩)⟩

/-- Coordinates which are piecewise affine on a smooth complex and injective around its image
carry it to a smooth complex under their inverse. -/
theorem IsSmoothComplexIn.exists_image [Nonempty M] (hh : IsSmoothComplexIn I K h) {Φ : M → G}
    (hΦ : IsPiecewiseAffineOn (Φ ∘ h) K.space) {S : Set M} (hS : h '' K.space ⊆ S)
    (hinj : InjOn Φ S) :
    ∃ K₁ : SimplicialComplex ℝ G, IsSmoothComplexIn I K₁ (Function.invFunOn Φ S) ∧
      K₁.space = Φ '' (h '' K.space) ∧
      ∀ A : Set M, IsCutAlong K h A → IsCutAlong K₁ (Function.invFunOn Φ S) A := by
  classical
  obtain ⟨K', hfin, hsub, haff⟩ := exists_isSubdivision_eqOn_vertexMap hh.finite hΦ
  have hh' := hh.of_isSubdivision hfin hsub
  set f := Φ ∘ h
  have hfinj : InjOn f K'.space := hsub.space_eq ▸ hinj.comp hh.injOn fun x hx ↦ hS ⟨x, hx, rfl⟩
  have hface : ∀ s ∈ K'.faces, ∃ a : E →ᴬ[ℝ] G, EqOn f a (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨a, ha⟩ := exists_affine_interpolation (K'.indep hs) f
    refine ⟨a, fun x hx ↦ ?_⟩
    rw [← haff (hsub.space_eq ▸ K'.convexHull_subset_space hs hx), vertexMap_eq_affine hs hx ha]
  obtain ⟨K₁, hfaces, hfin₁, hspace⟩ := exists_imageComplex hfin hface
    (fun s hs ↦ hfinj.mono (K'.convexHull_subset_space hs))
    fun s hs t ht x hx y hy hxy ↦ ⟨t, ht, rfl, hfinj (K'.convexHull_subset_space hs hx)
      (K'.convexHull_subset_space ht hy) hxy ▸ hy⟩
  have himg : K₁.space = Φ '' (h '' K.space) := by
    rw [hspace, hsub.space_eq, image_image]; rfl
  have hcut : ∀ A : Set M, IsCutAlong K h A → IsCutAlong K₁ (Function.invFunOn Φ S) A := by
    intro A hA y hy hyA
    obtain ⟨x, hx, rfl⟩ := hspace.subset hy
    have hback : ∀ z ∈ K'.space, Function.invFunOn Φ S (f z) = h z := fun z hz ↦
      hinj.leftInvOn_invFunOn (hS ⟨z, hsub.space_eq ▸ hz, rfl⟩)
    obtain ⟨t, ht, hxt, htA⟩ := hA.of_exists_face hsub.exists_face x hx (hback x hx ▸ hyA)
    obtain ⟨a, ha⟩ := hface t ht
    have himt : f '' convexHull ℝ (t : Set E) =
        convexHull ℝ ((t.image f : Finset G) : Set G) := by
      rw [ha.image_eq, Finset.coe_image,
        image_congr (fun v hv ↦ ha (subset_convexHull ℝ _ hv) : ∀ v ∈ (t : Set E), f v = a v)]
      exact (a : E →ᵃ[ℝ] G).image_convexHull _
    refine ⟨t.image f, hfaces ▸ mem_image_of_mem _ ht, himt.subset (mem_image_of_mem f hxt), ?_⟩
    rw [← himt]
    rintro _ ⟨z, hz, rfl⟩
    rw [hback z (K'.convexHull_subset_space ht hz)]
    exact htA hz
  refine ⟨K₁, ⟨hfin₁, ?_, fun s₁ hs₁ ↦ ?_⟩, himg, hcut⟩
  · rw [himg]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hinj.leftInvOn_invFunOn (hS hp), hinj.leftInvOn_invFunOn (hS hq)] at hpq
    rw [hpq]
  obtain ⟨s, hs, rfl⟩ : s₁ ∈ Finset.image f '' K'.faces := hfaces ▸ hs₁
  obtain ⟨a, ha⟩ := hface s hs
  obtain ⟨g, O, hO, hsO, hg, heq, hdiff⟩ := hh'.smooth s hs
  obtain ⟨b, hb⟩ := exists_affine_interpolation (K₁.indep hs₁) (Function.invFunOn f K'.space)
  have hbf : ∀ v ∈ s, b (f v) = v := fun v hv ↦ by
    rw [hb _ (Finset.mem_image_of_mem f hv)]
    exact hfinj.leftInvOn_invFunOn (K'.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
  have hbs : (b : G → E) '' (s.image f : Finset G) = (s : Set E) := by
    rw [Finset.coe_image, image_image]
    exact (image_congr fun v hv ↦ hbf v hv).trans (image_id _)
  -- on the image face the inverse is the affine map `b`
  have hhull : ∀ y ∈ convexHull ℝ ((s.image f : Finset G) : Set G),
      b y ∈ convexHull ℝ (s : Set E) ∧ f (b y) = y := by
    intro y hy
    have hby : b y ∈ convexHull ℝ (s : Set E) := by
      rw [← hbs]
      exact ((b : G →ᵃ[ℝ] E).image_convexHull _).subset (mem_image_of_mem b hy)
    refine ⟨hby, ?_⟩
    rw [ha hby]
    obtain ⟨w, hw₀, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hy
    rw [← ContinuousAffineMap.comp_apply, affine_sum_smul (a.comp b) hw₁]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    rw [ContinuousAffineMap.comp_apply, hbf v hv, ← ha (subset_convexHull ℝ _ hv)]
  refine ⟨g ∘ b, b ⁻¹' O, hO.preimage b.continuous, fun y hy ↦ hsO (hhull y hy).1,
    hg.comp b.contDiff.contMDiff.contMDiffOn fun y hy ↦ hy, fun y hy ↦ ?_, fun y hy w hw h0 ↦ ?_⟩
  · obtain ⟨hby, hfb⟩ := hhull y hy
    have hsp : b y ∈ K.space := hsub.space_eq ▸ K'.convexHull_subset_space hs hby
    conv_lhs => rw [← hfb]
    rw [Function.comp_apply, ← heq hby]
    exact hinj.leftInvOn_invFunOn (hS ⟨_, hsp, rfl⟩)
  have hbd : HasFDerivAt (b : G → E) b.contLinear y := by
    rw [b.decomp]; exact b.contLinear.hasFDerivAt.add_const _
  have hbw : b.contLinear w ∈ vectorSpan ℝ (s : Set E) := by
    rw [← hbs]
    exact ((b : G →ᵃ[ℝ] E).map_vectorSpan (s := ((s.image f : Finset G) : Set G))) ▸
      Submodule.mem_map_of_mem hw
  have hb0 : b.contLinear w = 0 := by
    refine hdiff _ (hhull y hy).1 _ hbw ?_
    rw [mfderiv_comp y ((hg.contMDiffAt (hO.mem_nhds (hsO (hhull y hy).1))).mdifferentiableAt
      (by simp)) hbd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hbd.fderiv] at h0
    exact h0
  -- the affine map on the face undoes `b`
  have hid : EqOn ((a.contLinear : E →ₗ[ℝ] G).comp (b.contLinear : G →ₗ[ℝ] E))
      (LinearMap.id : G →ₗ[ℝ] G)
      (((s.image f : Finset G) : Set G) -ᵥ ((s.image f : Finset G) : Set G)) := by
    rintro _ ⟨p, hp, q, hq, rfl⟩
    have hp' := hhull p (subset_convexHull ℝ _ hp)
    have hq' := hhull q (subset_convexHull ℝ _ hq)
    rw [ha hp'.1] at hp'
    rw [ha hq'.1] at hq'
    change a.contLinear (b.contLinear (p -ᵥ q)) = p -ᵥ q
    rw [show b.contLinear (p -ᵥ q) = b p -ᵥ b q from (b : G →ᵃ[ℝ] E).linearMap_vsub p q,
      show a.contLinear (b p -ᵥ b q) = a (b p) -ᵥ a (b q) from
        (a : E →ᵃ[ℝ] G).linearMap_vsub _ _, hp'.2, hq'.2]
  have hab : a.contLinear (b.contLinear w) = w := LinearMap.eqOn_span hid hw
  rw [← hab, hb0, map_zero]

/-- Coordinates piecewise affine on two smooth complexes and injective on the union of their
images give a smooth complex on that union, cut along every set along which both are. -/
theorem IsSmoothComplexIn.exists_merge [Nonempty M] {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {K₂ : SimplicialComplex ℝ E₂} {h₂ : E₂ → M}
    (hh : IsSmoothComplexIn I K h) (hh₂ : IsSmoothComplexIn I K₂ h₂) {Φ : M → G}
    (hΦ : IsPiecewiseAffineOn (Φ ∘ h) K.space) (hΦ₂ : IsPiecewiseAffineOn (Φ ∘ h₂) K₂.space)
    (hinj : InjOn Φ (h '' K.space ∪ h₂ '' K₂.space)) :
    ∃ K₃ : SimplicialComplex ℝ G,
      IsSmoothComplexIn I K₃ (Function.invFunOn Φ (h '' K.space ∪ h₂ '' K₂.space)) ∧
      K₃.space = Φ '' (h '' K.space ∪ h₂ '' K₂.space) ∧
      ∀ A : Set M, IsCutAlong K h A → IsCutAlong K₂ h₂ A →
        IsCutAlong K₃ (Function.invFunOn Φ (h '' K.space ∪ h₂ '' K₂.space)) A := by
  set S := h '' K.space ∪ h₂ '' K₂.space
  obtain ⟨A, hA, hAs, hAc⟩ := hh.exists_image hΦ subset_union_left hinj
  obtain ⟨B, hB, hBs, hBc⟩ := hh₂.exists_image hΦ₂ subset_union_right hinj
  have hu : A.space ∪ B.space = Φ '' S := by rw [hAs, hBs, ← image_union]
  obtain ⟨K₃, hK₃, hs₃, hc₃⟩ := hA.exists_union hB (by
    rw [hu]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hinj.leftInvOn_invFunOn hp, hinj.leftInvOn_invFunOn hq] at hpq
    rw [hpq])
  exact ⟨K₃, hK₃, hs₃.trans hu, fun T hT hT₂ ↦ hc₃ T (hAc T hT) (hBc T hT₂)⟩

end Canon
