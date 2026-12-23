import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.NormalVector
import Canon.Lemmas.InstantonFloer.ArcLinkTube
import Canon.Lemmas.InstantonFloer.MeridianExists
import Canon.Lemmas.Knot.TubeExistenceCompact

/-!
# Standard discs of based links

A based link is a link in a closed oriented 3-manifold with a base point on it and a vector at the
base point that is normal to the link.  There is a smoothly embedded plane through the base point
which meets the link only there and leaves it with the given vector.  The link together with the
unit circle of the plane is a link again, and the radius along the real axis is a curve that ends on
it and satisfies the non-integral condition.

## Main results

* `AdditionalLemmas.exists_meridianDisk_isSmoothEmbedding`: a link in a 3-manifold has meridian disks
  that are embedded planes.
* `AdditionalLemmas.isNaturalDisc_of_meridianDisk`: such a disk at the base point is a standard disc.
* `AdditionalLemmas.exists_naturalDisc`: every based link has a standard disc.
-/

open Set Topology InstantonFloer SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

/-- The radial squeeze of the plane into a disc is an embedding. -/
theorem isEmbedding_radialSqueeze {m : ℝ} (hm : 0 < m) : IsEmbedding (radialSqueeze m) := by
  have h : radialSqueeze m = (Homeomorph.smulOfNeZero m⁻¹ (inv_ne_zero hm.ne')) ∘
      OpenPartialHomeomorph.univUnitBall (E := ℂ) ∘ Homeomorph.smulOfNeZero m hm.ne' := by
    funext w
    simp only [radialSqueeze, Function.comp_apply, Homeomorph.smulOfNeZero_apply,
      OpenPartialHomeomorph.univUnitBall_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [smul_comm m⁻¹, inv_smul_smul₀ hm.ne']
  rw [h]
  exact (Homeomorph.isEmbedding _).comp
    ((OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl).isEmbedding.comp
      (Homeomorph.isEmbedding _))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- Every point of a link in a 3-manifold has, for every transverse vector, meridian disks that are
smoothly embedded planes, meet the link only at their centre and lie in a given neighbourhood of
it. -/
theorem exists_meridianDisk_isSmoothEmbedding (K : Knot.Link (𝓡 3) M n) (i : Fin n) (t : ℝ)
    (v : TangentSpace (𝓡 3) (K i t))
    (hv : ∀ c : ℝ, v ≠ c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)) {U : Set M}
    (hU : U ∈ 𝓝 (K i t)) :
    ∃ D : MeridianDisk K i t v, Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ D ∧
      D ⁻¹' K.carrier = {0} ∧ range D ⊆ U := by
  have := K.isManifold
  have := K.t2Space
  obtain ⟨D⟩ := nonempty_meridianDisk K i t v hv
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ∀ w : ℂ, ‖w‖ < r → D w ∈ U := by
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1
      (D.contMDiff.continuous.continuousAt (x := 0) (by rwa [D.apply_zero]))
    exact ⟨r, hr, fun w hw => h (mem_ball_zero_iff.2 hw)⟩
  obtain ⟨m, hm, hm1, hmr⟩ : ∃ m > 0, m⁻¹ ≤ 1 ∧ m⁻¹ ≤ r :=
    ⟨max 1 r⁻¹, by positivity, inv_le_one_of_one_le₀ (le_max_left _ _),
      inv_le_of_inv_le₀ hr (le_max_right _ _)⟩
  have hq (w : ℂ) : ‖radialSqueeze m w‖ ≤ 1 := (norm_radialSqueeze_lt hm w).le.trans hm1
  have hd (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => D (radialSqueeze m w)) w =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D (radialSqueeze m w)).comp (fderiv ℝ (radialSqueeze m) w) :=
    Knot.Link.mfderiv_comp_map (D.mdifferentiableAt _)
      ((contDiff_radialSqueeze m).differentiable (by simp) w)
  have hinj (w : ℂ) : Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => D (radialSqueeze m w)) w) := by
    rw [hd w]
    exact (D.mfderiv_injective (hq w)).comp (fderiv_radialSqueeze_injective m w)
  have hd0 (w : ℂ) : (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => D (radialSqueeze m w)) 0 w :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 w := by
    have key (p : ℂ) (hp : p = 0) : (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D p w : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 w := by
      subst hp
      rfl
    have e : fderiv ℝ (radialSqueeze m) 0 w = w := by
      rw [fderiv_radialSqueeze_zero]
      rfl
    exact ((congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ w) (hd 0)).trans
      (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D (radialSqueeze m 0)) e)).trans
        (key _ (radialSqueeze_zero m))
  have hc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w => D (radialSqueeze m w) :=
    D.contMDiff.comp (contDiff_radialSqueeze m).contMDiff
  have h0 (w : ℂ) (j : Fin n) (s : ℝ) (h : D (radialSqueeze m w) = K j s) : w = 0 :=
    radialSqueeze_injective m ((D.eq_zero_of_apply_eq (hq w) h).trans (radialSqueeze_zero m).symm)
  refine ⟨{ toFun := fun w => D (radialSqueeze m w), contMDiff' := hc,
            mfderiv_injective' := fun w _ => hinj w,
            injOn' := fun a _ b _ h => radialSqueeze_injective m (D.injOn
              (mem_closedBall_zero_iff.2 (hq a)) (mem_closedBall_zero_iff.2 (hq b)) h),
            apply_zero' := by rw [radialSqueeze_zero, D.apply_zero],
            eq_zero_of_apply_eq' := fun w _ j s h => h0 w j s h,
            mfderiv_ne' := fun w h => D.mfderiv_ne w ((hd0 w).symm.trans h),
            mfderiv_one' := (hd0 1).trans D.mfderiv_one },
    ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hc hinj, ?_⟩, ?_,
    range_subset_iff.2 fun w => hrU _ ((norm_radialSqueeze_lt hm w).trans_le hmr)⟩
  · have he : IsEmbedding fun z : Metric.closedBall (0 : ℂ) 1 => D z :=
      ((D.contMDiff.continuous.comp continuous_subtype_val).isClosedEmbedding
        fun a b h => Subtype.ext (D.injOn a.2 b.2 h)).isEmbedding
    exact he.comp (IsEmbedding.of_comp (f := fun w => (⟨radialSqueeze m w,
      mem_closedBall_zero_iff.2 (hq w)⟩ : Metric.closedBall (0 : ℂ) 1)) (g := Subtype.val)
      ((contDiff_radialSqueeze m).continuous.subtype_mk _) continuous_subtype_val
      (isEmbedding_radialSqueeze hm))
  · ext w
    constructor
    · intro hw
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hw
      exact h0 w j s hs.symm
    · rintro rfl
      refine mem_iUnion.2 ⟨i, t, ?_⟩
      show K i t = D (radialSqueeze m 0)
      rw [radialSqueeze_zero, D.apply_zero]

/-- The link of a based link has a parametrisation, and the normal vector at the base point is no
multiple of its velocity. -/
theorem exists_link_eq (X : BasedLink) : ∃ (n : ℕ) (K : Knot.Link (𝓡 3) X.Y n) (i : Fin n) (t : ℝ),
    K.carrier = X.link ∧ K i t = X.basepoint ∧ ∀ c : ℝ, (X.normal : EuclideanSpace ℝ (Fin 3)) ≠
      (c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ) : TangentSpace (𝓡 3) (K i t)) := by
  obtain ⟨n, e, he, hdisj, hL⟩ := X.isSmoothLink
  let K : Knot.Link (𝓡 3) X.Y n := .ofCircle e he hdisj
  have hK : K.carrier = X.link := (Knot.Link.carrier_ofCircle e he hdisj).trans hL
  obtain ⟨i, t, ht⟩ : ∃ i t, K i t = X.basepoint := by
    simpa [Knot.Link.carrier] using hK.symm.subset X.basepoint_mem
  refine ⟨n, K, i, t, hK, ht, (isNormalVector_link_iff K i t).1 ?_⟩
  have h : ∀ y (v : EuclideanSpace ℝ (Fin 3)), y = X.basepoint →
      (IsNormalVector (𝓡 3) X.link X.basepoint v ↔ IsNormalVector (𝓡 3) K.carrier y v) := by
    rintro _ v rfl
    rw [hK]
  exact (h _ _ ht).1 X.isNormal

/-- **Embedded meridian disks are standard discs.**  With the unit circle of such a disk the link is
a link again, and the radius along the real axis is a curve ending on it that satisfies the
non-integral condition. -/
theorem isNaturalDisc_of_meridianDisk (X : BasedLink) {K : Knot.Link (𝓡 3) X.Y n} {i : Fin n}
    {t : ℝ} (hK : K.carrier = X.link) (ht : K i t = X.basepoint) {v : TangentSpace (𝓡 3) (K i t)}
    (hv : (v : EuclideanSpace ℝ (Fin 3)) = X.normal) (D : MeridianDisk K i t v)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ D) (hDK : D ⁻¹' K.carrier = {0}) :
    IsNaturalDisc X D ∧ IsSmoothLink (X.link ∪ D '' Metric.sphere 0 1) ∧
      IsLinkCurve (X.link ∪ D '' Metric.sphere 0 1) (D '' (Complex.ofReal '' Icc 0 1)) := by
  have hnormal (v : EuclideanSpace ℝ (Fin 3)) : IsNormalVector (𝓡 3) X.link X.basepoint v ↔
      IsNormalVector (𝓡 3) K.carrier (K i t) v := by
    rw [hK, ht]
  have hlink : D.arcLink.link.carrier = X.link ∪ D '' Metric.sphere (0 : ℂ) 1 := by
    rw [← hK]
    ext y
    constructor
    · intro hy
      obtain ⟨j, s, rfl⟩ := by simpa [Knot.Link.carrier] using hy
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [D.arcLink_link_last]
        exact Or.inr ⟨_, by simp [Complex.norm_exp_ofReal_mul_I], rfl⟩
      · rw [D.arcLink_link_castSucc]
        exact Or.inl (mem_iUnion.2 ⟨j, mem_range_self s⟩)
    · rintro (hy | ⟨z, hz, rfl⟩)
      · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨j.castSucc, s, by rw [D.arcLink_link_castSucc]⟩
      · refine mem_iUnion.2 ⟨Fin.last n, Complex.arg z, ?_⟩
        rw [D.arcLink_link_last, D.circle_apply]
        have h := Complex.norm_mul_exp_arg_mul_I z
        rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h
        rw [h]
  have harc : D.arcLink.arc '' Icc (0 : ℝ) 1 = D '' (Complex.ofReal '' Icc (0 : ℝ) 1) := by
    rw [image_image]
    rfl
  obtain ⟨N⟩ := D.arcLink.link.nonempty_tube_of_compactSpace X.orientation.toOrientation
  refine ⟨⟨hD, D.apply_zero.trans ht, hK ▸ hDK, D.mfderiv_one.trans hv, fun z hz => ?_⟩, ?_, ?_⟩
  · refine (hnormal _).2 ((isNormalVector_link_iff K i t).2 fun c h => ?_)
    let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0
    let u : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)
    have h1 : A z = c • u := h
    have hA : Function.Injective A := D.mfderiv_injective (by simp)
    rcases eq_or_ne c 0 with rfl | hc
    · exact hz (hA (by rw [h1, zero_smul, map_zero]))
    · refine D.mfderiv_ne (c⁻¹ • z) ?_
      show A (c⁻¹ • z) = u
      rw [map_smul, h1, inv_smul_smul₀ hc]
  · rw [← hlink]
    exact D.arcLink.isSmoothLink_carrier
  · rw [← hlink, ← harc]
    exact D.arcLink.isLinkCurve_of_tube N

/-- **Every based link has a standard disc**, in every neighbourhood of its base point.  It is an
embedded plane through the base point that meets the link only there and leaves it with the given
normal vector.  With the unit circle of the plane the link is a link again, and the radius along the
real axis is a curve ending on it that satisfies the non-integral condition. -/
theorem exists_naturalDisc (X : BasedLink) {U : Set X.Y} (hU : U ∈ 𝓝 X.basepoint) :
    ∃ d : ℂ → X.Y, IsNaturalDisc X d ∧ range d ⊆ U ∧
      IsSmoothLink (X.link ∪ d '' Metric.sphere 0 1) ∧
      IsLinkCurve (X.link ∪ d '' Metric.sphere 0 1) (d '' (Complex.ofReal '' Icc 0 1)) := by
  obtain ⟨n, K, i, t, hK, ht, hv⟩ := exists_link_eq X
  let v : TangentSpace (𝓡 3) (K i t) := (X.normal : EuclideanSpace ℝ (Fin 3))
  obtain ⟨D, hD, hDK, hDU⟩ := exists_meridianDisk_isSmoothEmbedding K i t v hv (ht ▸ hU)
  obtain ⟨h1, h2, h3⟩ := isNaturalDisc_of_meridianDisk X hK ht rfl D hD hDK
  exact ⟨D, h1, hDU, h2, h3⟩

end AdditionalLemmas
