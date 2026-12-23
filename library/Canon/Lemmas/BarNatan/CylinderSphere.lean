/-
Spheres in the solid cylinder.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.CylinderModels
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Spheres in the solid cylinder

## Main results

* `BarNatan.EmbeddedCob3.subset_interior_of_homeomorph_sphere`: a part of a surface in the
  cylinder that is homeomorphic to the two-sphere has no point on the boundary of the cylinder.
* `BarNatan.EmbeddedCob3.connectedComponentIn_union_eq`: a component of a compact set that misses
  a closed set is a component of their union.
* `BarNatan.EmbeddedCob3.nonempty_homeomorph_sphere_of_rays`: a compact set that every ray from a
  point meets exactly once is a sphere.
-/

open Set Metric
open scoped ContDiff

namespace BarNatan

namespace EmbeddedCob3

open CylinderCobordism

/-! ### No boundary points on a sphere -/

/-- Along a vector on which the differential of `g` has a constant sign over a convex set, `g`
takes each value at most once. -/
theorem eq_zero_of_fderiv_ne_zero {g : ℂ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {W : Set (ℂ × ℝ)}
    (hW : Convex ℝ W) {v : ℂ × ℝ} (hv : ∀ q ∈ W, fderiv ℝ g q v ≠ 0) {q : ℂ × ℝ} (hq : q ∈ W)
    {s : ℝ} (hqs : q + s • v ∈ W) (h : g q = g (q + s • v)) : s = 0 := by
  by_contra hs
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => g (q + (x * s) • v))
      (fderiv ℝ g (q + (x * s) • v) (s • v)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => q + (x * s) • v) ((1 * s) • v) x :=
      (((hasDerivAt_id x).mul_const s).smul_const v).const_add q
    rw [one_mul] at h1
    exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h1
  obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero (zero_lt_one' ℝ)
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (show g (q + ((0 : ℝ) * s) • v) = g (q + ((1 : ℝ) * s) • v) by simpa using h)
    fun y _ => hd y
  have hmem : q + (x * s) • v ∈ W := by
    have := hW.add_smul_mem hq hqs ⟨hx.1.le, hx.2.le⟩
    rwa [smul_smul] at this
  rw [map_smul, smul_eq_mul] at hx0
  exact hv _ hmem ((mul_eq_zero.1 hx0).resolve_left hs)

/-- A subset of a smooth surface in the solid cylinder, transverse to its boundary, that is
homeomorphic to the two-sphere has no point in the boundary of the cylinder. -/
theorem subset_interior_of_homeomorph_sphere {C K : Set (ℂ × ℝ)} (hC : IsNeatSurface C)
    (hsub : C ⊆ solidCylinder) (hK : K ⊆ C)
    (e : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    K ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  intro p hp
  by_contra hout
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hC p (hK hp)
  obtain ⟨v, hvt, hne⟩ := hv p hpU
  obtain ⟨hp1, hp20, hp21⟩ := mem_solidCylinder'.1 (hsub (hK hp))
  obtain ⟨l, hl, hlv, hle⟩ : ∃ l : ℂ × ℝ →L[ℝ] ℝ,
      l ≠ 0 ∧ l v = 0 ∧ ∀ q ∈ solidCylinder, l q ≤ l p := by
    by_cases hw : ‖p.1‖ = 1
    · refine ⟨(p.1.re • Complex.reCLM + p.1.im • Complex.imCLM).comp
        (ContinuousLinearMap.fst ℝ ℂ ℝ), fun h => ?_, ?_, fun q hq => ?_⟩
      · have h1 := DFunLike.congr_fun h (p.1, (0 : ℝ))
        have h2 := CylinderModels.re_mul_re_add_im_mul_im p.1
        simp at h1
        rw [hw] at h2
        linarith
      · simpa using hvt.1 hw
      · have h1 : ‖q.1‖ ≤ 1 := (mem_solidCylinder'.1 hq).1
        have h2 := CylinderModels.re_mul_re_add_im_mul_im p.1
        have h3 := CylinderModels.re_mul_re_add_im_mul_im q.1
        rw [hw] at h2
        have h4 : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1]
        have h5 := sq_nonneg (p.1.re - q.1.re)
        have h6 := sq_nonneg (p.1.im - q.1.im)
        simp
        nlinarith
    · have hball : ‖p.1‖ < 1 := lt_of_le_of_ne hp1 hw
      have hlev : p.2 = 0 ∨ p.2 = 1 := by
        by_contra hcon
        obtain ⟨h0, h1⟩ := not_or.1 hcon
        exact hout ⟨mem_ball_zero_iff.2 hball, lt_of_le_of_ne hp20 (Ne.symm h0),
          lt_of_le_of_ne hp21 h1⟩
      have hv2 : v.2 = 0 := hvt.2 hlev
      rcases hlev with h | h
      · refine ⟨-ContinuousLinearMap.snd ℝ ℂ ℝ, fun h' => ?_, by simp [hv2], fun q hq => ?_⟩
        · simpa using DFunLike.congr_fun h' ((0 : ℂ), (1 : ℝ))
        · simpa [h] using (mem_solidCylinder'.1 hq).2.1
      · refine ⟨ContinuousLinearMap.snd ℝ ℂ ℝ, fun h' => ?_, by simp [hv2], fun q hq => ?_⟩
        · simpa using DFunLike.congr_fun h' ((0 : ℂ), (1 : ℝ))
        · simpa [h] using (mem_solidCylinder'.1 hq).2.2
  have hDc : Continuous fun q => fderiv ℝ g q v :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (hU.inter (isOpen_ne_fun hDc continuous_const)) p ⟨hpU, hne⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := e ⟨p, hp⟩
  let σ := stereographic' 2 (-x)
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ × ℝ := fun w => (e.symm (σ.symm w) : ℂ × ℝ)
  have htar : σ.target = univ := stereographic'_target _
  have hσc : Continuous σ.symm := by
    rw [← continuousOn_univ, ← htar]
    exact σ.continuousOn_symm
  have hφc : Continuous φ := continuous_subtype_val.comp (e.symm.continuous.comp hσc)
  have hφi : Function.Injective φ := fun w w' h => by
    have h1 : σ.symm w = σ.symm w' := e.symm.injective (Subtype.ext h)
    exact σ.symm.injOn (by simp [htar]) (by simp [htar]) h1
  have hφK : ∀ w, φ w ∈ K := fun w => (e.symm (σ.symm w)).2
  have hxs : x ∈ σ.source := by
    rw [stereographic'_source]
    exact ne_neg_of_mem_unit_sphere ℝ x
  have hφp : φ (σ x) = p := by
    show (e.symm (σ.symm (σ x)) : ℂ × ℝ) = p
    rw [σ.left_inv hxs]
    simp [x]
  let Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℂ × ℝ := fun y => φ y.1 + y.2 • v
  let O : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {y | φ y.1 ∈ Metric.ball p r}
  have hO : IsOpen O := Metric.isOpen_ball.preimage (hφc.comp continuous_fst)
  have hzero : ∀ y ∈ O, g (φ y.1) = 0 := fun y hy => by
    have : φ y.1 ∈ {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} :=
      heq ▸ (⟨hK (hφK y.1), (hball hy).1⟩ : φ y.1 ∈ C ∩ U)
    exact this.2.2
  have hinj : InjOn Ψ O := fun y hy y' hy' h => by
    have h1 : φ y.1 = φ y'.1 + (y'.2 - y.2) • v := by
      have h' : φ y.1 + y.2 • v = φ y'.1 + y'.2 • v := h
      rw [sub_smul, ← add_sub_assoc, eq_sub_iff_add_eq]
      exact h'
    have h2 : y'.2 - y.2 = 0 := eq_zero_of_fderiv_ne_zero hg (convex_ball p r)
      (fun q hq => (hball hq).2) hy' (h1 ▸ hy) (by rw [← h1, hzero y hy, hzero y' hy'])
    rw [h2, zero_smul, add_zero] at h1
    exact Prod.ext (hφi h1) (sub_eq_zero.1 h2).symm
  have hopen : IsOpen (Ψ '' O) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hO
      ((hφc.comp continuous_fst).add (continuous_snd.smul continuous_const)).continuousOn hinj
  have hlin : IsOpen (l '' (Ψ '' O)) := l.isOpenMap_of_ne_zero hl _ hopen
  have hmem : l p ∈ l '' (Ψ '' O) :=
    ⟨p, ⟨(σ x, 0), show φ (σ x) ∈ Metric.ball p r by rw [hφp]; exact mem_ball_self hr,
      by simp [Ψ, hφp]⟩, rfl⟩
  have hIic : l '' (Ψ '' O) ⊆ Iic (l p) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show l (φ y.1 + y.2 • v) ≤ l p
    rw [map_add, map_smul, hlv, smul_zero, add_zero]
    exact hle _ (hsub (hK (hφK y.1)))
  have hcon := interior_maximal hIic hlin hmem
  rw [interior_Iic] at hcon
  exact lt_irrefl _ (mem_Iio.1 hcon)

/-! ### Components -/

/-- The component of a point of a compact set that does not meet a closed set is the component of
the point in the union of the two sets. -/
theorem connectedComponentIn_union_eq {X : Type*} [TopologicalSpace X] [T2Space X] {A A' : Set X}
    (hA : IsCompact A) (hA' : IsClosed A') {p : X} (hp : p ∈ A)
    (h : Disjoint (connectedComponentIn A p) A') :
    connectedComponentIn (A ∪ A') p = connectedComponentIn A p := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono p subset_union_left)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  obtain ⟨Z, hZ, hpZ, hZA'⟩ : ∃ Z : Set A, IsClopen Z ∧ (⟨p, hp⟩ : A) ∈ Z ∧
      ∀ a ∈ Z, (a : X) ∉ A' := by
    have H1 := (hA'.preimage (continuous_subtype_val : Continuous ((↑) : A → X))).isCompact
      |>.inter_iInter_nonempty
        (fun s : { s : Set A // IsClopen s ∧ (⟨p, hp⟩ : A) ∈ s } => (s : Set A))
        fun s => s.2.1.1
    rw [← not_disjoint_iff_nonempty_inter, imp_not_comm, not_forall] at H1
    have hdis : Disjoint (((↑) : A → X) ⁻¹' A')
        (⋂ s : { s : Set A // IsClopen s ∧ (⟨p, hp⟩ : A) ∈ s }, (s : Set A)) := by
      rw [← connectedComponent_eq_iInter_isClopen, disjoint_left]
      intro a ha ha'
      rw [connectedComponentIn_eq_image hp] at h
      exact disjoint_left.1 h ⟨a, ha', rfl⟩ ha
    obtain ⟨si, H2⟩ := H1 hdis
    refine ⟨⋂ s ∈ si, (s : Set A), isClopen_biInter_finset fun s _ => s.2.1,
      mem_iInter₂.2 fun s _ => s.2.2, fun a ha ha' => ?_⟩
    exact H2 ⟨a, ha', ha⟩
  have hZc : IsClosed (((↑) : A → X) '' Z) :=
    (hZ.1.isCompact.image continuous_subtype_val).isClosed
  have hWc : IsClosed (((↑) : A → X) '' Zᶜ ∪ A') :=
    (hZ.2.isClosed_compl.isCompact.image continuous_subtype_val).isClosed.union hA'
  have hcover : A ∪ A' ⊆ ((↑) : A → X) '' Z ∪ (((↑) : A → X) '' Zᶜ ∪ A') := by
    rintro q (hq | hq)
    · by_cases hqZ : (⟨q, hq⟩ : A) ∈ Z
      · exact Or.inl ⟨_, hqZ, rfl⟩
      · exact Or.inr (Or.inl ⟨_, hqZ, rfl⟩)
    · exact Or.inr (Or.inr hq)
  have hdisj : Disjoint (((↑) : A → X) '' Z) (((↑) : A → X) '' Zᶜ ∪ A') := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ (⟨b, hb, hba⟩ | h')
    · exact hb (Subtype.ext hba ▸ ha)
    · exact hZA' a ha h'
  have hsub : connectedComponentIn (A ∪ A') p ⊆ ((↑) : A → X) '' Z :=
    ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn) _ _
      hZc hWc ((connectedComponentIn_subset _ _).trans hcover)
      (by rw [hdisj.inter_eq, inter_empty])).resolve_right fun h' =>
        disjoint_left.1 hdisj ⟨_, hpZ, rfl⟩ (h' (mem_connectedComponentIn (Or.inl hp)))
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (Or.inl hp)) fun q hq => by
      obtain ⟨a, -, rfl⟩ := hsub hq
      exact a.2

/-! ### Spheres -/

/-- A set that is homeomorphic to the two-sphere is preconnected. -/
theorem isPreconnected_of_homeomorph_sphere {K : Set (ℂ × ℝ)}
    (e : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : IsPreconnected K := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  have h := (isPreconnected_range (e.symm.continuous.subtype_val) :
    IsPreconnected (range fun x => (e.symm x : ℂ × ℝ)))
  rwa [show (range fun x => (e.symm x : ℂ × ℝ)) = K by
    rw [show (fun x => (e.symm x : ℂ × ℝ)) = Subtype.val ∘ e.symm from rfl, range_comp,
      e.symm.surjective.range_eq, image_univ, Subtype.range_coe]] at h

/-- A compact set that every ray from a point outside it meets exactly once is homeomorphic to
the two-sphere. -/
theorem nonempty_homeomorph_sphere_of_rays {K : Set (ℂ × ℝ)} (hK : IsCompact K) {c : ℂ × ℝ}
    (hc : c ∉ K) (hex : ∀ u : ℂ × ℝ, u ≠ 0 → ∃ r : ℝ, 0 < r ∧ c + r • u ∈ K)
    (huniq : ∀ (u : ℂ × ℝ) (r r' : ℝ), u ≠ 0 → 0 < r → r < r' → c + r • u ∈ K →
      c + r' • u ∉ K) :
    Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hpos : ∀ q : K, (0 : ℝ) < ‖L ((q : ℂ × ℝ) - c)‖ := fun q => norm_pos_iff.2 fun h =>
    hc (sub_eq_zero.1 ((map_eq_zero_iff L L.injective).1 h) ▸ q.2)
  let f : K → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q =>
    ⟨‖L ((q : ℂ × ℝ) - c)‖⁻¹ • L ((q : ℂ × ℝ) - c), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hpos q).ne']⟩
  have hf : Continuous f :=
    ((Continuous.inv₀ (by fun_prop) fun q => (hpos q).ne').smul (by fun_prop)).subtype_mk _
  have hinj : Function.Injective f := fun q q' h => by
    set a := ‖L ((q : ℂ × ℝ) - c)‖ with ha
    set a' := ‖L ((q' : ℂ × ℝ) - c)‖ with ha'
    have h1 : a⁻¹ • L ((q : ℂ × ℝ) - c) = a'⁻¹ • L ((q' : ℂ × ℝ) - c) := congrArg Subtype.val h
    have h2 : a⁻¹ • ((q : ℂ × ℝ) - c) = a'⁻¹ • ((q' : ℂ × ℝ) - c) :=
      L.injective (by rw [map_smul, map_smul]; exact h1)
    set u := a⁻¹ • ((q : ℂ × ℝ) - c) with hu
    have e1 : c + a • u = q := by
      rw [hu, smul_inv_smul₀ (hpos q).ne', add_sub_cancel]
    have e2 : c + a' • u = q' := by
      rw [h2, smul_inv_smul₀ (hpos q').ne', add_sub_cancel]
    have hu0 : u ≠ 0 := fun h0 => hc (by rw [← add_zero c, ← smul_zero a, ← h0, e1]; exact q.2)
    rcases lt_trichotomy a a' with hlt | heq | hgt
    · exact absurd (e2.symm ▸ q'.2) (huniq u a a' hu0 (hpos q) hlt (e1.symm ▸ q.2))
    · exact Subtype.ext (by rw [← e1, ← e2, heq])
    · exact absurd (e1.symm ▸ q.2) (huniq u a' a hu0 (hpos q') hgt (e2.symm ▸ q'.2))
  have hsurj : Function.Surjective f := fun y => by
    have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere y
    have hu : L.symm y ≠ 0 := fun h => by
      rw [map_eq_zero_iff _ L.symm.injective] at h
      simp [h] at hy
    obtain ⟨r, hr, hmem⟩ := hex _ hu
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    show ‖L (c + r • L.symm y - c)‖⁻¹ • L (c + r • L.symm y - c) = y
    rw [add_sub_cancel_left, map_smul, L.apply_symm_apply, norm_smul, hy, mul_one,
      Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)⟩

end EmbeddedCob3

end BarNatan
