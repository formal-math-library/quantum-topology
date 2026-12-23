import Canon.Lemmas.AdditionalLemmas.InstantonFloer.NaturalDisc

/-!
# Standard discs that are straight in a chart

Round the base point of a based link there is a chart in which the link is the first axis and the
normal vector is the second coordinate vector.  Discs in the plane of the last two coordinates are
standard discs of the based link.

## Main results

* `AdditionalLemmas.exists_chart_link`: the chart.
* `AdditionalLemmas.exists_straightDisc`: the discs.
-/

open Set Topology InstantonFloer SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- Round every point of a link there is a chart in which the link is the first axis and a given
vector transverse to the link is the second coordinate vector. -/
theorem exists_chart_link (K : Knot.Link (𝓡 3) M n) (i : Fin n) (t : ℝ)
    (v : TangentSpace (𝓡 3) (K i t))
    (hv : ∀ c : ℝ, v ≠ c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, K i t ∈ ψ.source ∧ ψ (K i t) = 0 ∧
      (∀ y ∈ ψ.source, y ∈ K.carrier ↔ ψ y 1 = 0 ∧ ψ y 2 = 0) ∧
      mfderiv (𝓡 3) (𝓡 3) ψ (K i t) v = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  have := K.isManifold
  have := K.t2Space
  obtain ⟨D⟩ := nonempty_meridianDisk K i t v hv
  let b : ℝ → M := fun s => D s
  have hb : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ b :=
    D.contMDiff.comp Complex.ofRealCLM.contDiff.contMDiff
  have hb0 : b 0 = K i t := by simpa [b] using D.apply_zero
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0
  have hA : A 1 = v := D.mfderiv_one
  have hbd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) b 0 (A.comp Complex.ofRealCLM) :=
    HasMFDerivAt.comp (f := fun s : ℝ => (s : ℂ)) 0 (by
      have h := (D.mdifferentiableAt 0).hasMFDerivAt
      rwa [← Complex.ofReal_zero] at h) Complex.ofRealCLM.hasMFDerivAt
  let vel : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)
  have hind : LinearIndependent ℝ (![vel, (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) b 0 :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)] : Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) b 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) = A 1 :=
      (DFunLike.congr_fun hbd.mfderiv (1 : ℝ)).trans (congrArg A Complex.ofReal_one)
    rw [h1]
    exact (LinearIndependent.pair_iff' (x := vel) fun h => K.mfderiv_ne_zero i t
      (ContinuousLinearMap.ext_ring h)).2 fun a h => hv a (hA.symm.trans h.symm)
  obtain ⟨φ, hφ, hx, hx0, δ, hδ, hline⟩ := Manifold.exists_chart_curve_pair (K.contMDiff i) hb
    one_ne_zero (t₀ := t) (s₀ := 0) hb0 hind
  obtain ⟨B, hB, hxB, hB'⟩ := ArcLink.exists_isClosed_link_sdiff K i t hδ
  let S : Set M := Bᶜ ∩ (φ.source ∩ φ ⁻¹' {r : EuclideanSpace ℝ (Fin 3) | |r 0| < δ})
  have hS : IsOpen S := hB.isOpen_compl.inter (φ.isOpen_inter_preimage
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 3)).continuous)
      continuous_const))
  refine ⟨φ.restrOpen S hS, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((contMDiffOn_of_mem_maximalAtlas hφ).mono inter_subset_left)
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono inter_subset_left),
    ⟨hx, hxB, hx, by simpa [hx0] using hδ⟩, hx0, fun y hy => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hB' y h hy.2.1
    have h1 : φ (K i (t + r)) = _ := (hline r hr).1.2
    exact ⟨by simp [h1], by simp [h1]⟩
  · have h1 : φ y 1 = 0 ∧ φ y 2 = 0 := h
    have h0 : |φ y 0| < δ := hy.2.2.2
    have heq : φ (K i (t + φ y 0)) = φ y := by
      rw [(hline _ h0).1.2]
      ext k
      fin_cases k <;> simp [h1]
    rw [← φ.injOn (hline _ h0).1.1 hy.1 heq]
    exact mem_iUnion.2 ⟨i, mem_range_self _⟩
  · let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) φ (K i t)
    have hT : HasMFDerivAt (𝓡 3) (𝓡 3) φ (b 0) T := by
      rw [hb0]
      exact ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have h1 : HasFDerivAt (fun s => φ (b s)) (T.comp (A.comp Complex.ofRealCLM)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hT.comp 0 hbd)
    have h2 : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single 1 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    have h3 := h1.hasDerivAt.unique (h2.congr_of_eventuallyEq (by
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
      have h4 := (hline s (by simpa using hs)).2.2
      rw [zero_add, one_mul] at h4
      rw [h4]
      ext k
      simp))
    rw [← h3]
    change T v = T (A (1 : ℝ))
    rw [← hA, Complex.ofReal_one]

namespace StraightDisc

/-- The plane of the last two coordinates as a linear map of the complex plane. -/
def planeMap : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (EuclideanSpace.single 1 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 2 1)

/-- The coordinates of the points of the plane. -/
theorem planeMap_apply (z : ℂ) : planeMap z = !₂[0, z.re, z.im] := by
  ext k
  fin_cases k <;> simp [planeMap]

/-- The plane is parametrised injectively. -/
theorem planeMap_injective : Function.Injective planeMap := fun z w h => by
  rw [planeMap_apply, planeMap_apply] at h
  exact Complex.ext (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h)
    (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h)

end StraightDisc

open StraightDisc

/-- **The plane across a link in a chart is a meridian disk**, if the link is the first axis of the
chart and the given vector its second coordinate vector. -/
theorem exists_meridianDisk_eq (K : Knot.Link (𝓡 3) M n) (i : Fin n) (t : ℝ)
    {v : TangentSpace (𝓡 3) (K i t)} {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hx : K i t ∈ ψ.source) (hx0 : ψ (K i t) = 0)
    (hK : ∀ y ∈ ψ.source, y ∈ K.carrier ↔ ψ y 1 = 0 ∧ ψ y 2 = 0)
    (hv : mfderiv (𝓡 3) (𝓡 3) ψ (K i t) v = EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) {m : ℝ}
    (hm : 0 < m) (ht : ∀ z : ℂ, ‖z‖ ≤ m⁻¹ → !₂[0, z.re, z.im] ∈ ψ.target) {d : ℂ → M}
    (hd : ∀ z, d z = ψ.symm !₂[0, (radialSqueeze m z).re, (radialSqueeze m z).im]) :
    ∃ D : MeridianDisk K i t v, (D : ℂ → M) = d ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ D ∧ D ⁻¹' K.carrier = {0} := by
  have := K.isManifold
  have := K.t2Space
  let g : ℂ → EuclideanSpace ℝ (Fin 3) := fun w => planeMap (radialSqueeze m w)
  have hg : ContDiff ℝ ∞ g := planeMap.contDiff.comp (contDiff_radialSqueeze m)
  have hgt (w : ℂ) : g w ∈ ψ.target := by
    change planeMap _ ∈ _
    rw [planeMap_apply]
    exact ht _ (norm_radialSqueeze_lt hm w).le
  have hdg (w : ℂ) : d w = ψ.symm (g w) := by
    change _ = ψ.symm (planeMap _)
    rw [hd, planeMap_apply]
  have hds (w : ℂ) : d w ∈ ψ.source := hdg w ▸ ψ.map_target (hgt w)
  have hψd (w : ℂ) : ψ (d w) = g w := by rw [hdg, ψ.right_inv (hgt w)]
  have hdc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d := by
    rw [funext hdg]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp_contMDiff hg.contMDiff hgt
  let T (w : ℂ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) ψ (d w)
  let d' (w : ℂ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d w
  have hTd (w : ℂ) : (T w).comp (d' w) = planeMap.comp (fderiv ℝ (radialSqueeze m) w) := by
    have h1 : HasFDerivAt (fun w => ψ (d w)) ((T w).comp (d' w)) w :=
      hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp w
        (((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
          (ψ.open_source.mem_nhds (hds w))).mdifferentiableAt (by simp)).hasMFDerivAt
        (hdc.mdifferentiable (by simp) w).hasMFDerivAt)
    rw [funext hψd] at h1
    exact h1.unique (planeMap.hasFDerivAt.comp w
      ((contDiff_radialSqueeze m).differentiable (by simp) w).hasFDerivAt)
  have hd'i (w : ℂ) : Function.Injective (d' w) := by
    have h1 : Function.Injective ((T w).comp (d' w)) := by
      rw [hTd]
      exact planeMap_injective.comp (fderiv_radialSqueeze_injective m w)
    exact Function.Injective.of_comp h1
  have hd0 : d 0 = K i t := by
    rw [← ψ.left_inv hx, hx0, hdg]
    congr 1
    change planeMap _ = 0
    rw [radialSqueeze_zero, map_zero]
  have hT0 (z : ℂ) : T 0 (d' 0 z) = planeMap z := by
    have h1 := DFunLike.congr_fun (hTd 0) z
    rw [fderiv_radialSqueeze_zero] at h1
    exact h1
  let T' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) ψ (K i t)
  have hT' : T 0 = T' := by
    have h1 : ∀ p, p = K i t → (mfderiv (𝓡 3) (𝓡 3) ψ p :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = T' := by
      rintro _ rfl
      rfl
    exact h1 _ hd0
  have hT'i : Function.Injective T' := OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
    ⟨(contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)⟩ hx
  have hz {z : ℂ} (h : planeMap z 1 = 0 ∧ planeMap z 2 = 0) : z = 0 := by
    rw [planeMap_apply] at h
    exact Complex.ext (by simpa using h.1) (by simpa using h.2)
  have h0 {w : ℂ} (h : d w ∈ K.carrier) : w = 0 := by
    have h1 := (hK _ (hds w)).1 h
    rw [hψd] at h1
    exact radialSqueeze_injective m ((hz h1).trans (radialSqueeze_zero m).symm)
  let u : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)
  have hu : T' u 1 = 0 ∧ T' u 2 = 0 := by
    have h1 : HasFDerivAt (fun s => ψ (K i s)) (T'.comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp t
        (((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
          (ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
        ((K.contMDiff i).mdifferentiable (by simp) t).hasMFDerivAt)
    have h2 : ∀ᶠ s in 𝓝 t, ψ (K i s) 1 = 0 ∧ ψ (K i s) 2 = 0 := by
      filter_upwards [(K.contMDiff i).continuous.continuousAt.preimage_mem_nhds
        (ψ.open_source.mem_nhds hx)] with s hs
      exact (hK _ hs).1 (mem_iUnion.2 ⟨i, mem_range_self s⟩)
    have h3 (k : Fin 3) (h : ∀ᶠ s in 𝓝 t, ψ (K i s) k = 0) : T' u k = 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp t h1).hasDerivAt.unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h)
    exact ⟨h3 1 (h2.mono fun _ h => h.1), h3 2 (h2.mono fun _ h => h.2)⟩
  have he : IsEmbedding d := by
    have h1 : d = Subtype.val ∘ ψ.toHomeomorphSourceTarget.symm ∘ codRestrict g ψ.target hgt :=
      funext hdg
    rw [h1]
    exact IsEmbedding.subtypeVal.comp (ψ.toHomeomorphSourceTarget.symm.isEmbedding.comp
      (IsEmbedding.codRestrict ((planeMap.toLinearMap.isClosedEmbedding_of_injective
        (LinearMap.ker_eq_bot.2 planeMap_injective)).isEmbedding.comp
          (isEmbedding_radialSqueeze hm)) _ _))
  refine ⟨{ toFun := d, contMDiff' := hdc, mfderiv_injective' := fun w _ => hd'i w,
            injOn' := fun a _ b _ h => ?_, apply_zero' := hd0,
            eq_zero_of_apply_eq' := fun w _ j s h =>
              h0 (h ▸ mem_iUnion.2 ⟨j, mem_range_self s⟩),
            mfderiv_ne' := fun w h => ?_, mfderiv_one' := ?_ }, rfl,
    ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hdc hd'i, he⟩, ?_⟩
  · have h1 := congrArg ψ h
    rw [hψd, hψd] at h1
    exact radialSqueeze_injective m (planeMap_injective h1)
  · have h1 : d' 0 w = u := h
    have h2 : w = 0 := by
      refine hz ?_
      rw [← hT0, hT', h1]
      exact hu
    refine K.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring ?_)
    change u = 0
    rw [← h1, h2, map_zero]
  · refine hT'i (Eq.trans ?_ hv.symm)
    change T' (d' 0 1) = _
    rw [← hT', hT0]
    simp [planeMap]
  · refine Subset.antisymm (fun w hw => h0 hw) (singleton_subset_iff.2 ?_)
    exact mem_iUnion.2 ⟨i, t, hd0.symm⟩

/-- **Every based link has standard discs that are straight in a chart.** -/
theorem exists_straightDisc (X : BasedLink) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.Y, ∃ m : ℝ, 0 < m ∧ X.basepoint ∈ ψ.source ∧
      ψ X.basepoint = 0 ∧ (∀ y ∈ ψ.source, y ∈ X.link ↔ ψ y 1 = 0 ∧ ψ y 2 = 0) ∧
      mfderiv (𝓡 3) (𝓡 3) ψ X.basepoint X.normal = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∧
      (∀ z : ℂ, ‖z‖ ≤ m⁻¹ → !₂[0, z.re, z.im] ∈ ψ.target) ∧
      ∀ d : ℂ → X.Y, (∀ z, d z = ψ.symm !₂[0, (radialSqueeze m z).re, (radialSqueeze m z).im]) →
        IsNaturalDisc X d ∧ IsSmoothLink (X.link ∪ d '' Metric.sphere 0 1) ∧
          IsLinkCurve (X.link ∪ d '' Metric.sphere 0 1) (d '' (Complex.ofReal '' Icc 0 1)) := by
  obtain ⟨n, K, i, t, hK, ht, hv⟩ := exists_link_eq X
  let v : TangentSpace (𝓡 3) (K i t) := (X.normal : EuclideanSpace ℝ (Fin 3))
  obtain ⟨ψ, hψ, hx, hx0, hψK, hψv⟩ := exists_chart_link K i t v hv
  obtain ⟨r, hr, hrψ⟩ : ∃ r > 0, ∀ z : ℂ, ‖z‖ ≤ r → !₂[0, z.re, z.im] ∈ ψ.target := by
    have h0 : planeMap 0 ∈ ψ.target := by
      rw [map_zero, ← hx0]
      exact ψ.map_source hx
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (planeMap.continuous.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds h0))
    exact ⟨r, hr, fun z hz => planeMap_apply z ▸ h (mem_closedBall_zero_iff.2 hz)⟩
  have hψn : ∀ y (w : EuclideanSpace ℝ (Fin 3)), y = X.basepoint →
      (mfderiv (𝓡 3) (𝓡 3) ψ y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w =
        EuclideanSpace.single 1 1 → (mfderiv (𝓡 3) (𝓡 3) ψ X.basepoint :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w =
            EuclideanSpace.single 1 1 := by
    rintro _ w rfl h
    exact h
  refine ⟨ψ, hψ, r⁻¹, inv_pos.2 hr, ht ▸ hx, ht ▸ hx0, hK ▸ hψK, hψn _ _ ht hψv,
    by rwa [inv_inv], fun d hd => ?_⟩
  obtain ⟨D, rfl, hD, hDK⟩ := exists_meridianDisk_eq K i t hψ hx hx0 hψK hψv (inv_pos.2 hr)
    (by rwa [inv_inv]) hd
  exact isNaturalDisc_of_meridianDisk X hK ht rfl D hD hDK

end AdditionalLemmas
