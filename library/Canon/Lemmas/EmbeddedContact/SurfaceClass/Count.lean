/-
The number of points of a surface over a point depends on the class of the surface.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Representative.Family
import Canon.Lemmas.EmbeddedContact.SurfaceClass.Collapse
import Canon.Lemmas.EmbeddedContact.SurfaceClass.Degree

/-!
# The points of a surface over a regular value

A complex function on an open part of the manifold is restricted to surfaces.  If the points of the
manifold where its values are near a number form a compact set off the orbits at the ends, then the
points of a surface over this number, counted with signs, depend on the class of the surface
relative to these orbits only: their number is the degree of a map to the sphere.  It is additive in
the class, so that the surface may be replaced by a family of surfaces with multiplicities.

## Main results

* `EmbeddedContact.homologousRel_count`: the degree.
* `EmbeddedContact.ae_regular_surface`: almost all numbers are regular values along a surface.
* `EmbeddedContact.HasFamilyClass.count_eq`: the number of points depends on the class only.
-/

open AlgebraicTopology Metric Set SignedZeros Topology TransverseCount
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Chains

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The image of a chain under a composition. -/
theorem singularChainTransport_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (c : singularChain X n) :
    singularChainTransport (g.comp f) n c =
      singularChainTransport g n (singularChainTransport f n c) := by
  simp only [singularChainTransport, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

end Chains

/-- Positive factors do not change the sign of the Jacobian determinant. -/
theorem jacobianSign_ofReal_mul {X : Type*} [TopologicalSpace X] (κ : X → OpenPartialHomeomorph X ℂ)
    {c : ℝ} (hc : 0 < c) (f : X → ℂ) (x : X) :
    jacobianSign κ (fun x => c * f x) x = jacobianSign κ f x := by
  have h1 : (fun x => (c : ℂ) * f x) ∘ (κ x).symm = c • (f ∘ (κ x).symm) :=
    funext fun y => (Complex.real_smul).symm
  rw [jacobianSign, jacobianSign, h1, fderiv_const_smul_field, Pi.smul_apply]
  have h2 (A : ℂ →L[ℝ] ℂ) : (c • A).det = c ^ 2 * A.det := by
    rw [← Complex.finrank_real_complex]
    exact LinearMap.det_smul c A.toLinearMap
  rw [h2, sign_mul, sign_pos (pow_pos hc 2), one_mul]

/-- The points of the surface that the collapse takes to a point off `L`. -/
theorem collapse_eq_coe_iff {M : Type*} {L : Set M} {u : Parametrisation M} {x : u.Domain}
    {y : ↥Lᶜ} : collapse L u x = (y : OnePoint ↥Lᶜ) ↔ x ∈ u.interior ∧ (u.map x).2 = y := by
  rw [collapse]
  split_ifs with h
  · rw [OnePoint.coe_eq_coe, Subtype.ext_iff]
    exact ⟨fun h' => ⟨h.1, h'⟩, fun h' => h'.2⟩
  · exact ⟨fun h' => absurd h' (OnePoint.infty_ne_coe _), fun h' => absurd ⟨h'.1, h'.2 ▸ y.2⟩ h⟩

variable {M : Type*} [TopologicalSpace M] {N L : Set M} {η : M → ℂ} {w₀ : ℂ} {r : ℝ}
  {u v : Parametrisation M}

section

variable [IsManifold 𝓘(ℂ) ω u.Domain] [CompactSpace u.Domain]

/-- **The points over a value** are the degree of a map to the sphere. -/
theorem homologousRel_count [T2Space u.Domain] (hN : IsOpen N) (hη : ContinuousOn η N)
    (hr : 0 < r) (hKL : {y ∈ N | η y ∈ closedBall w₀ r} ⊆ Lᶜ) {g : C(OnePoint ↥Lᶜ, Lasagna.S2)}
    (hg : g OnePoint.infty = Lasagna.northPole)
    (hgN : ∀ y : ↥Lᶜ, (y : M) ∈ N → g y = diskCollapse
      (Complex.orthonormalBasisOneI.repr ((r⁻¹ : ℝ) * (η y - w₀))))
    (hgN' : ∀ y : ↥Lᶜ, (y : M) ∉ N → g y = Lasagna.northPole) (hu : ContinuousOn u.map u.interior)
    (hs : ∀ x ∈ u.interior, (u.map x).2 ∈ N → η (u.map x).2 ∈ closedBall w₀ r →
      SmoothAt (fun x => chartAt ℂ x) (fun x => η (u.map x).2) x)
    (hreg : ∀ x ∈ u.interior, (u.map x).2 ∈ N → η (u.map x).2 = w₀ →
      jacobianSign (fun x => chartAt ℂ x) (fun x => η (u.map x).2 - w₀) x ≠ 0)
    {f : C(u.Domain, OnePoint ↥Lᶜ)} (hf : ⇑f = collapse L u) {z : singularChain u.Domain 2}
    (hz : Manifold.IsFundamentalCycle (complexOrientation u.Domain) z)
    {oS : Manifold.Orientation (𝓡 2) Lasagna.S2}
    (hoS : (Manifold.Orientation.euclidean 2).PreservesAt oS diskCollapse 0)
    {μ : singularChain Lasagna.S2 2} (hμ : Manifold.IsLocalCycleAt oS μ (diskCollapse 0)) :
    HomologousRel {diskCollapse 0}ᶜ (singularChainTransport (g.comp f) 2 z)
      (count (fun x => chartAt ℂ x) (fun x => η (u.map x).2 - w₀)
        {x ∈ u.interior | (u.map x).2 ∈ N} • μ) := by
  have hn : Lasagna.northPole ≠ diskCollapse 0 := fun h0 => by
    have h1 : diskCollapse (Complex.orthonormalBasisOneI.repr 1) = Lasagna.northPole :=
      diskCollapse_of_le (by rw [LinearIsometryEquiv.norm_map, norm_one]; norm_num)
    have h2 := eq_zero_of_diskCollapse_eq (h1.trans h0)
    exact one_ne_zero ((map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.injective).1 h2)
  let N' : Set M := N ∩ η ⁻¹' ball w₀ r
  have hN' : IsOpen N' := hη.isOpen_inter_preimage hN isOpen_ball
  let V : Set u.Domain := u.interior ∩ (fun x => (u.map x).2) ⁻¹' N'
  have hV : IsOpen V := hu.snd.isOpen_inter_preimage u.isOpen_interior hN'
  let F (x : u.Domain) : ℂ := (r⁻¹ : ℝ) * (η (u.map x).2 - w₀)
  have hF0 {x : u.Domain} : F x = 0 ↔ η (u.map x).2 = w₀ := by
    rw [← sub_eq_zero (b := w₀)]
    exact mul_eq_zero_iff_left (Complex.ofReal_ne_zero.2 (inv_pos.2 hr).ne')
  have hfV (x) (hx : x ∈ V) :
      g.comp f x = diskCollapse (Complex.orthonormalBasisOneI.repr (F x)) := by
    have h1 : f x = ((⟨(u.map x).2, hKL ⟨hx.2.1, ball_subset_closedBall hx.2.2⟩⟩ : ↥Lᶜ) :
        OnePoint ↥Lᶜ) := (congrFun hf x).trans (collapse_eq_coe_iff.2 ⟨hx.1, rfl⟩)
    exact (congrArg g h1).trans (hgN _ hx.2.1)
  have hVf (x) (hx : g.comp f x = diskCollapse 0) : x ∈ V := by
    rcases h0 : f x with _ | y
    · exact absurd (hg.symm.trans ((congrArg g h0).symm.trans hx)) hn
    · obtain ⟨h1, h2⟩ := collapse_eq_coe_iff.1 ((congrFun hf x).symm.trans h0)
      have h3 : g y = diskCollapse 0 := (congrArg g h0).symm.trans hx
      by_cases h4 : (y : M) ∈ N
      · have h5 := eq_zero_of_diskCollapse_eq ((hgN y h4).symm.trans h3)
        have h6 := hF0.1
          ((map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.injective).1 (h2 ▸ h5))
        exact ⟨h1, (congrArg (· ∈ N) h2).mpr h4, by rw [mem_preimage, h6]; exact mem_ball_self hr⟩
      · exact absurd ((hgN' y h4).symm.trans h3) hn
  have hF (x) (hx : x ∈ V) : SmoothAt (fun x : u.Domain => chartAt ℂ x) F x := by
    have h1 : ContDiffAt ℝ ∞ _ _ := hs x hx.1 hx.2.1 (ball_subset_closedBall hx.2.2)
    exact contDiffAt_const.mul (h1.sub contDiffAt_const)
  have hc : IsCompact (V ∩ F ⁻¹' {0}) := by
    convert ((isClosed_singleton (x := diskCollapse 0)).preimage (g.comp f).continuous).isCompact
      using 1
    ext x
    refine ⟨fun hx => (hfV x hx.1).trans ?_, fun hx => ⟨hVf x hx, ?_⟩⟩
    · rw [show F x = 0 from hx.2, map_zero]
    · have h1 := eq_zero_of_diskCollapse_eq ((hfV x (hVf x hx)).symm.trans hx)
      exact (map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.injective).1 h1
  have hcount : count (fun x => chartAt ℂ x) (fun x => η (u.map x).2 - w₀)
      {x ∈ u.interior | (u.map x).2 ∈ N} = count (fun x => chartAt ℂ x) F V := by
    refine finsum_mem_congr (ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩) fun x _ =>
      (jacobianSign_ofReal_mul _ (inv_pos.2 hr) _ x).symm
    · have h1 : η (u.map x).2 = w₀ := sub_eq_zero.1 hx.2
      exact ⟨⟨hx.1.1, hx.1.2, by rw [mem_preimage, h1]; exact mem_ball_self hr⟩, hF0.2 h1⟩
    · exact ⟨⟨hx.1.1, hx.1.2.1⟩, sub_eq_zero.2 (hF0.1 hx.2)⟩
  rw [hcount]
  refine homologousRel_push_count (complexOrientation_toFun (D := u.Domain)) hV hF hc
    (fun x hx h0 => ?_) hfV hVf ?_ (fun x _ _ => hz.2.2 x BoundarylessManifold.isInteriorPoint)
      hoS hμ
  · rw [jacobianSign_ofReal_mul _ (inv_pos.2 hr)]
    exact hreg x hx.1 hx.2.1 (hF0.1 h0)
  · have h1 : singularChainBoundary u.Domain 2 z = 0 :=
      eq_zero_of_mem_singularChainsIn_of_disjoint (by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
        exact disjoint_empty _) hz.2.1 hz.2.1
    rw [h1]
    exact Submodule.zero_mem _

/-- **Almost all numbers near a value** are regular values of the function along a surface. -/
theorem ae_regular_surface [T2Space M] (hK : IsCompact {y ∈ N | η y ∈ closedBall w₀ r})
    (hKL : {y ∈ N | η y ∈ closedBall w₀ r} ⊆ Lᶜ)
    (hs : ∀ x ∈ u.interior, (u.map x).2 ∈ N → η (u.map x).2 ∈ closedBall w₀ r →
      SmoothAt (fun x => chartAt ℂ x) (fun x => η (u.map x).2) x)
    {f : C(u.Domain, OnePoint ↥Lᶜ)} (hf : ⇑f = collapse L u) :
    ∀ᵐ w : ℂ, w ∈ closedBall w₀ r → ∀ x ∈ u.interior, (u.map x).2 ∈ N → η (u.map x).2 = w →
      jacobianSign (fun x => chartAt ℂ x) (fun x => η (u.map x).2 - w) x ≠ 0 := by
  let K : Set M := {y ∈ N | η y ∈ closedBall w₀ r}
  have hC : IsCompact {x ∈ u.interior | (u.map x).2 ∈ K} := by
    have h1 : IsCompact ((↑) ⁻¹' K : Set ↥Lᶜ) := by
      rwa [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKL]
    have h2 := (OnePoint.isClosed_image_coe.2
      ⟨hK.isClosed.preimage continuous_subtype_val, h1⟩).preimage f.continuous
    convert h2.isCompact using 1
    ext x
    rw [mem_preimage, hf]
    refine ⟨fun hx => ⟨⟨_, hKL hx.2⟩, hx.2, (collapse_eq_coe_iff.2 ⟨hx.1, rfl⟩).symm⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    obtain ⟨h3, h4⟩ := collapse_eq_coe_iff.1 hyx.symm
    exact ⟨h3, h4 ▸ hy⟩
  filter_upwards [isOrientedAtlas_chartAt.ae_regular (f := fun x => η (u.map x).2)
    MeasureTheory.volume hC fun x hx => hs x hx.1 hx.2.1 hx.2.2] with w hw hwr x hx hxN hxw
  rw [jacobianSign_sub_const]
  exact hw x ⟨hx, hxN, by rwa [hxw]⟩ hxw

end

/-- **The number of points over a regular value depends on the class** only: a surface with the class
of a family of surfaces with multiplicities has as many points over the value as these together. -/
theorem HasFamilyClass.count_eq [T2Space M] {K : Type*} [Fintype K] {v : K → Parametrisation M}
    {d : K → ℕ} (h : HasFamilyClass L u v d) (hN : IsOpen N) (hη : ContinuousOn η N) (hr : 0 < r)
    (hK : IsCompact {y ∈ N | η y ∈ closedBall w₀ r})
    (hKL : {y ∈ N | η y ∈ closedBall w₀ r} ⊆ Lᶜ) [CompactSpace u.Domain] [T2Space u.Domain]
    [∀ k, CompactSpace (v k).Domain] [∀ k, T2Space (v k).Domain] (hu : ContinuousOn u.map u.interior)
    (hv : ∀ k, ContinuousOn (v k).map (v k).interior)
    (hus : ∀ x ∈ u.interior, (u.map x).2 ∈ N → η (u.map x).2 ∈ closedBall w₀ r →
      SmoothAt (fun x => chartAt ℂ x) (fun x => η (u.map x).2) x)
    (hvs : ∀ k, ∀ x ∈ (v k).interior, ((v k).map x).2 ∈ N → η ((v k).map x).2 ∈ closedBall w₀ r →
      SmoothAt (fun x => chartAt ℂ x) (fun x => η ((v k).map x).2) x)
    (hur : ∀ x ∈ u.interior, (u.map x).2 ∈ N → η (u.map x).2 = w₀ →
      jacobianSign (fun x => chartAt ℂ x) (fun x => η (u.map x).2 - w₀) x ≠ 0)
    (hvr : ∀ k, ∀ x ∈ (v k).interior, ((v k).map x).2 ∈ N → η ((v k).map x).2 = w₀ →
      jacobianSign (fun x => chartAt ℂ x) (fun x => η ((v k).map x).2 - w₀) x ≠ 0) :
    count (fun x => chartAt ℂ x) (fun x => η (u.map x).2 - w₀)
        {x ∈ u.interior | (u.map x).2 ∈ N} =
      ∑ k, d k * count (fun x => chartAt ℂ x) (fun x => η ((v k).map x).2 - w₀)
        {x ∈ (v k).interior | ((v k).map x).2 ∈ N} := by
  obtain ⟨_, _, f, f', z, z', c, hf, hf', hz, hz', hc⟩ := h
  obtain ⟨g, hg, hgN, hgN'⟩ := exists_collapse hN hη hr hK hKL
  obtain ⟨oS, hoS⟩ := exists_preservesAt_diskCollapse
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oS finrank_euclideanSpace_fin
  have hμ0 : Manifold.IsLocalCycleAt oS μ (diskCollapse 0) :=
    hμ.2.2 _ BoundarylessManifold.isInteriorPoint
  have h1 := homologousRel_count hN hη hr hKL hg hgN hgN' hu hus hur hf hz hoS hμ0
  have h2 (k) := homologousRel_count hN hη hr hKL hg hgN hgN' (hv k) (hvs k) (hvr k) (hf' k) (hz' k)
    hoS hμ0
  have h3 : HomologousRel {diskCollapse 0}ᶜ
      (∑ k, (d k : ℤ) • singularChainTransport (g.comp (f' k)) 2 (z' k))
      (singularChainTransport (g.comp f) 2 z) :=
    ⟨singularChainTransport g 3 c, 0, Submodule.zero_mem _, by
      simp only [singularChainBoundary_transport, hc, map_sub, map_sum, map_nsmul, sub_zero,
        singularChainTransport_comp, natCast_zsmul]⟩
  have h4 : HomologousRel {diskCollapse 0}ᶜ
      (∑ k, (d k : ℤ) • singularChainTransport (g.comp (f' k)) 2 (z' k))
      ((∑ k, d k * count (fun x => chartAt ℂ x) (fun x => η ((v k).map x).2 - w₀)
        {x ∈ (v k).interior | ((v k).map x).2 ∈ N}) • μ) := by
    choose a b hb ha using fun k => (h2 k).zsmul (d k)
    exact ⟨∑ k, a k, ∑ k, b k, sum_mem fun k _ => hb k, by
      simp only [map_sum, ha, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul]⟩
  exact (Manifold.isOrientation_isLocalCycleAt oS finrank_euclideanSpace_fin two_ne_zero
    fun _ => BoundarylessManifold.isInteriorPoint).eq_of_homologousRel_zsmul two_ne_zero hμ0
      ((h1.symm.trans h3.symm).trans h4)

/-- Surfaces with the same class have as many points over a regular value as each other. -/
theorem HasSameClass.count_eq [T2Space M] (h : HasSameClass L u v) (hN : IsOpen N)
    (hη : ContinuousOn η N) (hr : 0 < r) (hK : IsCompact {y ∈ N | η y ∈ closedBall w₀ r})
    (hKL : {y ∈ N | η y ∈ closedBall w₀ r} ⊆ Lᶜ) [CompactSpace u.Domain] [T2Space u.Domain]
    [CompactSpace v.Domain] [T2Space v.Domain] (hu : ContinuousOn u.map u.interior)
    (hv : ContinuousOn v.map v.interior)
    (hus : ∀ x ∈ u.interior, (u.map x).2 ∈ N → η (u.map x).2 ∈ closedBall w₀ r →
      SmoothAt (fun x => chartAt ℂ x) (fun x => η (u.map x).2) x)
    (hvs : ∀ x ∈ v.interior, (v.map x).2 ∈ N → η (v.map x).2 ∈ closedBall w₀ r →
      SmoothAt (fun x => chartAt ℂ x) (fun x => η (v.map x).2) x)
    (hur : ∀ x ∈ u.interior, (u.map x).2 ∈ N → η (u.map x).2 = w₀ →
      jacobianSign (fun x => chartAt ℂ x) (fun x => η (u.map x).2 - w₀) x ≠ 0)
    (hvr : ∀ x ∈ v.interior, (v.map x).2 ∈ N → η (v.map x).2 = w₀ →
      jacobianSign (fun x => chartAt ℂ x) (fun x => η (v.map x).2 - w₀) x ≠ 0) :
    count (fun x => chartAt ℂ x) (fun x => η (u.map x).2 - w₀)
        {x ∈ u.interior | (u.map x).2 ∈ N} =
      count (fun x => chartAt ℂ x) (fun x => η (v.map x).2 - w₀)
        {x ∈ v.interior | (v.map x).2 ∈ N} := by
  simpa using (hasFamilyClass_const_iff.2 h).count_eq hN hη hr hK hKL hu (fun _ => hv) hus
    (fun _ => hvs) hur fun _ => hvr

end EmbeddedContact
