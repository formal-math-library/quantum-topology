/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.CutAlong
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Step

/-!
# Merging complexes of class `C¹`

If coordinates on the space are piecewise affine on two complexes of class `C¹` and injective on
the union of their images, then a common triangulation of the two image polyhedra is a complex
of class `C¹` on that union, cut along every set along which both are.

## Main results

* `Canon.IsC1Complex.exists_merge`
-/

open Set Filter Geometry Metric Function
open scoped Topology

namespace Canon

variable {E E₂ G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]

/-- Strict differentiability within a set is kept by an affine map into it. -/
theorem StrictWithin.comp_affine {u : E → F} {A : E →L[ℝ] F} {S : Set E} {S' : Set G}
    (a : G →ᴬ[ℝ] E) {x : G} (hmaps : MapsTo a S' S) (h : StrictWithin u A S (a x)) :
    StrictWithin (u ∘ a) (A.comp a.contLinear) S' x := by
  refine of_approx fun η hη => ?_
  set K := ‖a.contLinear‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨r, hr, happ⟩ := h.approx (η := η / K) (by positivity)
  obtain ⟨r', hr', hmem⟩ := Metric.continuous_iff.1 a.continuous x r hr
  refine ⟨r', hr', fun p hp q hq => ?_⟩
  have hlin : a.contLinear (p - q) = a p - a q := (a : G →ᵃ[ℝ] E).linearMap_vsub p q
  have hb := happ (a p) ⟨hmaps hp.1, mem_ball.2 (hmem p hp.2)⟩ (a q)
    ⟨hmaps hq.1, mem_ball.2 (hmem q hq.2)⟩
  simp only [comp_apply, ContinuousLinearMap.coe_comp, hlin]
  refine hb.trans ?_
  calc η / K * ‖a p - a q‖ ≤ η / K * (K * ‖p - q‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hlin]
        exact (a.contLinear.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (by simp [K]) (norm_nonneg _))
    _ = η * ‖p - q‖ := by field_simp

namespace IsC1Complex

variable {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E} {h : E → M}

/-- A finite complex each face of which lies in a face of a complex of class `C¹` is one. -/
theorem of_exists_face {K' : SimplicialComplex ℝ E} (hh : IsC1Complex 𝔄 K h)
    (hfin : K'.faces.Finite)
    (hface : ∀ s ∈ K'.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    IsC1Complex 𝔄 K' h := by
  have hsub : K'.space ⊆ K.space := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, hst⟩ := hface s hs
    exact K.convexHull_subset_space ht (convexHull_min hst (convex_convexHull ℝ _) hxs)
  refine ⟨hfin, hh.injOn.mono hsub, hh.continuousOn.mono hsub, fun φ hφ s hs x hx hxφ => ?_⟩
  obtain ⟨t, ht, hst⟩ := hface s hs
  have hst' : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    convexHull_min hst (convex_convexHull ℝ _)
  obtain ⟨A, hA, hinj⟩ := hh.strict φ hφ t ht x (hst' hx) hxφ
  exact ⟨A, hA.mono hst', fun w hw => hinj w
    (vectorSpan_convexHull (t : Set E) ▸ vectorSpan_mono ℝ hst hw)⟩

/-- Two complexes of class `C¹` under one map, injective on both spaces, are triangulated by
one, cut along every set along which both are. -/
theorem exists_union [FiniteDimensional ℝ G] {K₁ K₂ : SimplicialComplex ℝ G} {ψ : G → M}
    (h₁ : IsC1Complex 𝔄 K₁ ψ) (h₂ : IsC1Complex 𝔄 K₂ ψ)
    (hinj : InjOn ψ (K₁.space ∪ K₂.space)) :
    ∃ K₃ : SimplicialComplex ℝ G, IsC1Complex 𝔄 K₃ ψ ∧ K₃.space = K₁.space ∪ K₂.space ∧
      ∀ A : Set M, IsCutAlong K₁ ψ A → IsCutAlong K₂ ψ A → IsCutAlong K₃ ψ A := by
  classical
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull (h₁.finite.union h₂.finite)
  have hU : IsSignClosed L (K₁.space ∪ K₂.space) := by
    intro y hy z hz
    rcases hy with hy | hy <;> obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    · exact .inl (K₁.convexHull_subset_space ht (hL t (.inl ht) y hyt z hz))
    · exact .inr (K₂.convexHull_subset_space ht (hL t (.inr ht) y hyt z hz))
  have hsp := hU.space_signComplex ((isBounded_space h₁.finite).union (isBounded_space h₂.finite))
  refine ⟨_, ⟨finite_faces_signComplex L _, hsp.symm ▸ hinj, hsp.symm ▸
    h₁.continuousOn.union_of_isClosed h₂.continuousOn h₁.isCompact_space.isClosed
      h₂.isCompact_space.isClosed, fun φ hφ s hs x hx hxφ => ?_⟩, hsp,
    fun A hA₁ hA₂ x hx hxA => ?_⟩
  · obtain ⟨v, hv, htop⟩ := exists_top_signComplex hs
    have hmem : ∀ t, (t ∈ K₁.faces ∨ t ∈ K₂.faces) → v ∈ convexHull ℝ (t : Set G) →
        convexHull ℝ (s : Set G) ⊆ convexHull ℝ (t : Set G) := fun t ht hvt w hw =>
      hL t ht v hvt w (htop w hw)
    rcases (hs.2.1 v hv).1 with h | h <;>
      obtain ⟨t, ht, hvt⟩ := SimplicialComplex.mem_space_iff.1 h
    · obtain ⟨A, hA, hAi⟩ := h₁.strict φ hφ t ht x (hmem t (.inl ht) hvt hx) hxφ
      exact ⟨A, hA.mono (hmem t (.inl ht) hvt), fun w hw => hAi w (vectorSpan_convexHull
        (t : Set G) ▸ vectorSpan_mono ℝ
          ((subset_convexHull ℝ _).trans (hmem t (.inl ht) hvt)) hw)⟩
    · obtain ⟨A, hA, hAi⟩ := h₂.strict φ hφ t ht x (hmem t (.inr ht) hvt hx) hxφ
      exact ⟨A, hA.mono (hmem t (.inr ht) hvt), fun w hw => hAi w (vectorSpan_convexHull
        (t : Set G) ▸ vectorSpan_mono ℝ
          ((subset_convexHull ℝ _).trans (hmem t (.inr ht) hvt)) hw)⟩
  obtain ⟨t, ht, hxt, htA⟩ : ∃ t, (t ∈ K₁.faces ∨ t ∈ K₂.faces) ∧ x ∈ convexHull ℝ (t : Set G) ∧
      MapsTo ψ (convexHull ℝ (t : Set G)) A := by
    rcases hsp.subset hx with h | h
    · exact (hA₁ x h hxA).imp fun t ht => ⟨.inl ht.1, ht.2⟩
    · exact (hA₂ x h hxA).imp fun t ht => ⟨.inr ht.1, ht.2⟩
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace _ hx
  exact ⟨u, hu, openFace_subset_convexHull u hxu,
    htA.mono_left (convexHull_subset_of_openFace_inter (hL t ht) hu ⟨x, hxu, hxt⟩)⟩

/-- Coordinates which are piecewise affine on a complex of class `C¹` and injective around its
image carry it to a complex of class `C¹` under their inverse. -/
theorem exists_image [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [Nonempty M]
    (hh : IsC1Complex 𝔄 K h) {Φ : M → G} (hΦ : IsPiecewiseAffineOn (Φ ∘ h) K.space) {S : Set M}
    (hS : h '' K.space ⊆ S) (hinj : InjOn Φ S) :
    ∃ K₁ : SimplicialComplex ℝ G, IsC1Complex 𝔄 K₁ (invFunOn Φ S) ∧
      K₁.space = Φ '' (h '' K.space) ∧
      ∀ A : Set M, IsCutAlong K h A → IsCutAlong K₁ (invFunOn Φ S) A := by
  classical
  obtain ⟨K', hfin, hsub, haff⟩ := exists_isSubdivision_eqOn_vertexMap hh.finite hΦ
  have hh' := hh.of_isSubdivision hfin hsub
  set f := Φ ∘ h
  have hfinj : InjOn f K'.space :=
    hsub.space_eq ▸ hinj.comp hh.injOn fun x hx => hS ⟨x, hx, rfl⟩
  have hface : ∀ s ∈ K'.faces, ∃ a : E →ᴬ[ℝ] G, EqOn f a (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨a, ha⟩ := exists_affine_interpolation (K'.indep hs) f
    refine ⟨a, fun x hx => ?_⟩
    rw [← haff (hsub.space_eq ▸ K'.convexHull_subset_space hs hx), vertexMap_eq_affine hs hx ha]
  obtain ⟨K₁, hfaces, hfin₁, hspace⟩ := exists_imageComplex hfin hface
    (fun s hs => hfinj.mono (K'.convexHull_subset_space hs))
    fun s hs t ht x hx y hy hxy => ⟨t, ht, rfl, hfinj (K'.convexHull_subset_space hs hx)
      (K'.convexHull_subset_space ht hy) hxy ▸ hy⟩
  have himg : K₁.space = Φ '' (h '' K.space) := by
    rw [hspace, hsub.space_eq, image_image]; rfl
  have hback : ∀ z ∈ K'.space, invFunOn Φ S (f z) = h z := fun z hz =>
    hinj.leftInvOn_invFunOn (hS ⟨z, hsub.space_eq ▸ hz, rfl⟩)
  -- on each image face the map is the old one after an affine map
  have hchart : ∀ s₁ ∈ K₁.faces, ∃ s ∈ K'.faces, ∃ b : G →ᴬ[ℝ] E,
      MapsTo b (convexHull ℝ (s₁ : Set G)) (convexHull ℝ (s : Set E)) ∧
        InjOn b (convexHull ℝ (s₁ : Set G)) ∧
          EqOn (invFunOn Φ S) (h ∘ b) (convexHull ℝ (s₁ : Set G)) := by
    intro s₁ hs₁
    obtain ⟨s, hs, rfl⟩ : s₁ ∈ Finset.image f '' K'.faces := hfaces ▸ hs₁
    obtain ⟨a, ha⟩ := hface s hs
    obtain ⟨b, hb⟩ := exists_affine_interpolation (K₁.indep hs₁) (invFunOn f K'.space)
    have hbf : ∀ v ∈ s, b (f v) = v := fun v hv => by
      rw [hb _ (Finset.mem_image_of_mem f hv)]
      exact hfinj.leftInvOn_invFunOn (K'.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
    have hbs : (b : G → E) '' (s.image f : Finset G) = (s : Set E) := by
      rw [Finset.coe_image, image_image]
      exact (image_congr fun v hv => hbf v hv).trans (image_id _)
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
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      rw [ContinuousAffineMap.comp_apply, hbf v hv, ← ha (subset_convexHull ℝ _ hv)]
    refine ⟨s, hs, b, fun y hy => (hhull y hy).1, fun y hy z hz hyz => ?_, fun y hy => ?_⟩
    · rw [← (hhull y hy).2, hyz, (hhull z hz).2]
    · conv_lhs => rw [← (hhull y hy).2]
      exact hback _ (K'.convexHull_subset_space hs (hhull y hy).1)
  have hinj₁ : InjOn (invFunOn Φ S) K₁.space := by
    rw [himg]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hinj.leftInvOn_invFunOn (hS hp), hinj.leftInvOn_invFunOn (hS hq)] at hpq
    rw [hpq]
  refine ⟨K₁, ⟨hfin₁, hinj₁, ?_, fun φ hφ s₁ hs₁ y hy hyφ => ?_⟩, himg, fun A hA => ?_⟩
  · have := hfin₁.to_subtype
    have hlf : LocallyFinite fun t : K₁.faces => convexHull ℝ ((t : Finset G) : Set G) :=
      locallyFinite_of_finite _
    refine (hlf.continuousOn_iUnion (fun t => t.1.finite_toSet.isClosed_convexHull ℝ)
      fun t => ?_).mono fun x hx => ?_
    · obtain ⟨s, hs, b, hbm, -, hbeq⟩ := hchart t t.2
      exact ((hh'.continuousOn.mono (K'.convexHull_subset_space hs)).comp
        b.continuous.continuousOn hbm).congr hbeq
    · obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩
  · obtain ⟨s, hs, b, hbm, hbi, hbeq⟩ := hchart s₁ hs₁
    obtain ⟨A, hA, hAi⟩ := hh'.strict φ hφ s hs (b y) (hbm hy) (by rwa [← Function.comp_apply
      (f := h), ← hbeq hy])
    refine ⟨A.comp b.contLinear, (hA.comp_affine b hbm).congr_of_eqOn self_mem_nhdsWithin
      fun z hz => congrArg φ (hbeq hz), fun w hw h0 => ?_⟩
    obtain ⟨c, p, q, hp, hq, rfl⟩ := exists_smul_sub_of_mem_vectorSpan
      (K₁.nonempty_of_mem_faces hs₁) hw
    have hlin : b.contLinear (p - q) = b p - b q := (b : G →ᵃ[ℝ] E).linearMap_vsub p q
    have hmem : b.contLinear (c • (p - q)) ∈ vectorSpan ℝ (s : Set E) := by
      rw [map_smul, hlin, ← vectorSpan_convexHull]
      exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (hbm hp) (hbm hq))
    have := hAi _ hmem h0
    rw [map_smul, hlin, smul_eq_zero, sub_eq_zero] at this
    rcases this with hc0 | hpq
    · rw [hc0, zero_smul]
    · rw [hbi hp hq hpq, sub_self, smul_zero]
  · intro y hy hyA
    obtain ⟨x, hx, rfl⟩ := hspace.subset hy
    obtain ⟨t, ht, hxt, htA⟩ := hA.of_exists_face hsub.exists_face x hx (hback x hx ▸ hyA)
    obtain ⟨a, ha⟩ := hface t ht
    have himt : f '' convexHull ℝ (t : Set E) =
        convexHull ℝ ((t.image f : Finset G) : Set G) := by
      rw [ha.image_eq, Finset.coe_image,
        image_congr (fun v hv => ha (subset_convexHull ℝ _ hv) : ∀ v ∈ (t : Set E), f v = a v)]
      exact (a : E →ᵃ[ℝ] G).image_convexHull _
    refine ⟨t.image f, hfaces ▸ mem_image_of_mem _ ht, himt.subset (mem_image_of_mem f hxt), ?_⟩
    rw [← himt]
    rintro _ ⟨z, hz, rfl⟩
    rw [hback z (K'.convexHull_subset_space ht hz)]
    exact htA hz

/-- Coordinates piecewise affine on two complexes of class `C¹` and injective on the union of
their images give a complex of class `C¹` on that union, cut along every set along which both
are. -/
theorem exists_merge [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ G]
    [Nonempty M] {K₂ : SimplicialComplex ℝ E₂} {h₂ : E₂ → M} (hh : IsC1Complex 𝔄 K h)
    (hh₂ : IsC1Complex 𝔄 K₂ h₂) {Φ : M → G} (hΦ : IsPiecewiseAffineOn (Φ ∘ h) K.space)
    (hΦ₂ : IsPiecewiseAffineOn (Φ ∘ h₂) K₂.space)
    (hinj : InjOn Φ (h '' K.space ∪ h₂ '' K₂.space)) :
    ∃ K₃ : SimplicialComplex ℝ G,
      IsC1Complex 𝔄 K₃ (invFunOn Φ (h '' K.space ∪ h₂ '' K₂.space)) ∧
      K₃.space = Φ '' (h '' K.space ∪ h₂ '' K₂.space) ∧
      ∀ A : Set M, IsCutAlong K h A → IsCutAlong K₂ h₂ A →
        IsCutAlong K₃ (invFunOn Φ (h '' K.space ∪ h₂ '' K₂.space)) A := by
  set S := h '' K.space ∪ h₂ '' K₂.space
  obtain ⟨A, hA, hAs, hAc⟩ := hh.exists_image hΦ subset_union_left hinj
  obtain ⟨B, hB, hBs, hBc⟩ := hh₂.exists_image hΦ₂ subset_union_right hinj
  have hu : A.space ∪ B.space = Φ '' S := by rw [hAs, hBs, ← image_union]
  obtain ⟨K₃, hK₃, hs₃, hc₃⟩ := hA.exists_union hB (by
    rw [hu]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hinj.leftInvOn_invFunOn hp, hinj.leftInvOn_invFunOn hq] at hpq
    rw [hpq])
  exact ⟨K₃, hK₃, hs₃.trans hu, fun T hT hT₂ => hc₃ T (hAc T hT) (hBc T hT₂)⟩

end IsC1Complex

end Canon
