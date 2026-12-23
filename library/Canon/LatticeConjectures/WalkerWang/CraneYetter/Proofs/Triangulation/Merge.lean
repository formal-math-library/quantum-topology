import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Triangulation.Basic
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Merge

/-!
# Merging complexes of class `C¹`

If coordinates on the manifold are piecewise affine on two complexes of class `C¹` and injective
on the union of their images, a common triangulation of the two image polyhedra is a complex of
class `C¹` on that union.

This generalises `Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Merge`, which is smooth and over
three-space, to one derivative and any model with corners: the arguments are the same.

## Main results

* `LatticeConjectures.IsC1ComplexIn.exists_merge`
-/

open Set Geometry
open scoped Manifold ContDiff Topology

namespace LatticeConjectures

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K : SimplicialComplex ℝ E} {h : E → M} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] in
/-- Two finite complexes of class `C¹` under one map, injective on both spaces, are triangulated
by one. -/
theorem IsC1ComplexIn.exists_union {K₁ K₂ : SimplicialComplex ℝ G}
    {ψ : G → M} (h₁ : IsC1ComplexIn I K₁ ψ) (h₂ : IsC1ComplexIn I K₂ ψ)
    (hinj : InjOn ψ (K₁.space ∪ K₂.space)) :
    ∃ K₃ : SimplicialComplex ℝ G, IsC1ComplexIn I K₃ ψ ∧ K₃.space = K₁.space ∪ K₂.space := by
  classical
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull (h₁.finite.union h₂.finite)
  have hU : IsSignClosed L (K₁.space ∪ K₂.space) := by
    intro y hy z hz
    rcases hy with hy | hy <;> obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    · exact .inl (K₁.convexHull_subset_space ht (hL t (.inl ht) y hyt z hz))
    · exact .inr (K₂.convexHull_subset_space ht (hL t (.inr ht) y hyt z hz))
  have hsp := hU.space_signComplex ((isBounded_space h₁.finite).union (isBounded_space h₂.finite))
  refine ⟨_, ⟨finite_faces_signComplex L _, hsp.symm ▸ hinj, fun s hs ↦ ?_⟩, hsp⟩
  obtain ⟨v, hv, htop⟩ := exists_top_signComplex hs
  have hmem : ∀ t, (t ∈ K₁.faces ∨ t ∈ K₂.faces) → v ∈ convexHull ℝ (t : Set G) →
      (s : Set G) ⊆ convexHull ℝ (t : Set G) := fun t ht hvt w hw ↦
    hL t ht v hvt w (htop w (subset_convexHull ℝ _ hw))
  rcases (hs.2.1 v hv).1 with h | h <;> obtain ⟨t, ht, hvt⟩ := SimplicialComplex.mem_space_iff.1 h
  · exact h₁.exists_smooth_of_subset ht (hmem t (.inl ht) hvt)
  · exact h₂.exists_smooth_of_subset ht (hmem t (.inr ht) hvt)

/-- Coordinates which are piecewise affine on a complex of class `C¹` and injective around its image
carry it to a complex of class `C¹` under their inverse. -/
theorem IsC1ComplexIn.exists_image [Nonempty M] (hh : IsC1ComplexIn I K h) {Φ : M → G}
    (hΦ : IsPiecewiseAffineOn (Φ ∘ h) K.space) {S : Set M} (hS : h '' K.space ⊆ S)
    (hinj : InjOn Φ S) :
    ∃ K₁ : SimplicialComplex ℝ G, IsC1ComplexIn I K₁ (Function.invFunOn Φ S) ∧
      K₁.space = Φ '' (h '' K.space) := by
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
  refine ⟨K₁, ⟨hfin₁, ?_, fun s₁ hs₁ ↦ ?_⟩, himg⟩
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

/-- Coordinates piecewise affine on two complexes of class `C¹` and injective on the union of their
images give a complex of class `C¹` on that union. -/
theorem IsC1ComplexIn.exists_merge [Nonempty M] {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {K₂ : SimplicialComplex ℝ E₂} {h₂ : E₂ → M}
    (hh : IsC1ComplexIn I K h) (hh₂ : IsC1ComplexIn I K₂ h₂) {Φ : M → G}
    (hΦ : IsPiecewiseAffineOn (Φ ∘ h) K.space) (hΦ₂ : IsPiecewiseAffineOn (Φ ∘ h₂) K₂.space)
    (hinj : InjOn Φ (h '' K.space ∪ h₂ '' K₂.space)) :
    ∃ (K₃ : SimplicialComplex ℝ G) (h₃ : G → M), IsC1ComplexIn I K₃ h₃ ∧
      h₃ '' K₃.space = h '' K.space ∪ h₂ '' K₂.space := by
  set S := h '' K.space ∪ h₂ '' K₂.space
  obtain ⟨A, hA, hAs⟩ := hh.exists_image hΦ subset_union_left hinj
  obtain ⟨B, hB, hBs⟩ := hh₂.exists_image hΦ₂ subset_union_right hinj
  have hu : A.space ∪ B.space = Φ '' S := by rw [hAs, hBs, ← image_union]
  obtain ⟨K₃, hK₃, hs₃⟩ := hA.exists_union hB (by
    rw [hu]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hinj.leftInvOn_invFunOn hp, hinj.leftInvOn_invFunOn hq] at hpq
    rw [hpq])
  refine ⟨K₃, _, hK₃, ?_⟩
  rw [hs₃, hu, image_image]
  exact (image_congr fun p hp ↦ hinj.leftInvOn_invFunOn hp).trans (image_id _)

end LatticeConjectures
