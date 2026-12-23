/-
Charts of a surface that depend smoothly on a real parameter.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Charts with a parameter

A chart with a parameter on a Riemann surface `S` is a family `φ t` of complex valued functions
on an open set `U`, for `t` in an open set `I` of parameters, which is smooth in `(t, p)`
together, with each `φ t` injective with injective differential.  Here the smooth structure of `S`
is the underlying real one.  Such families are the charts of a family of complex structures on
the smooth surface.

## Main results

* `FloerAnalysis.SymFamily.IsFamilyChart.toFibred`: the map `(t, p) ↦ (t, φ t p)` as an open
  partial homeomorphism of `ℝ × S` with `ℝ × ℂ`.
* `FloerAnalysis.SymFamily.IsFamilyChart.contMDiffOn_inv`: the inverse charts are smooth in the
  parameter and the coordinate together.
* `FloerAnalysis.SymFamily.IsFamilyChart.contDiffOn_transition`: so are the changes of
  coordinates.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SymFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A family `φ t` of coordinates on the open set `U`, depending smoothly on `t ∈ I`. -/
structure IsFamilyChart (I : Set ℝ) (U : Set S) (φ : ℝ → S → ℂ) : Prop where
  isOpen_times : IsOpen I
  isOpen_domain : IsOpen U
  injOn : ∀ t ∈ I, InjOn (φ t) U
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (uncurry φ) (I ×ˢ U)
  injective_mfderiv : ∀ t ∈ I, ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ t) p)

namespace IsFamilyChart

variable {I : Set ℝ} {U : Set S} {φ : ℝ → S → ℂ}

theorem mono (h : IsFamilyChart I U φ) {I' : Set ℝ} {U' : Set S} (hI : IsOpen I')
    (hU : IsOpen U') (hII : I' ⊆ I) (hUU : U' ⊆ U) : IsFamilyChart I' U' φ where
  isOpen_times := hI
  isOpen_domain := hU
  injOn t ht := (h.injOn t (hII ht)).mono hUU
  contMDiffOn := h.contMDiffOn.mono (prod_mono hII hUU)
  injective_mfderiv t ht p hp := h.injective_mfderiv t (hII ht) p (hUU hp)

variable [RiemannSurface S]

theorem isLocalDiffeomorphAt (h : IsFamilyChart I U φ) {q : ℝ × S} (hq : q ∈ I ×ˢ U) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × S => (q.1, φ q.1 q.2)) q := by
  have hopen : IsOpen (I ×ˢ U) := h.isOpen_times.prod h.isOpen_domain
  have hsm : ∀ x ∈ I ×ˢ U, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × S => (q.1, φ q.1 q.2)) x := fun x hx =>
    contMDiffAt_fst.prodMk_space (h.contMDiffOn.contMDiffAt (hopen.mem_nhds hx))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ((hopen.eventually_mem hq).mono hsm) ?_
  have hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (uncurry φ) q :=
    (h.contMDiffOn.contMDiffAt (hopen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hD : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ)
      (fun q : ℝ × S => (q.1, φ q.1 q.2)) q
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (uncurry φ) q : ℝ × ℂ →L[ℝ] ℂ)) :=
    (hasMFDerivAt_fst q).prodMk hφ.hasMFDerivAt
  rw [hD.mfderiv]
  set D : ℝ × ℂ →L[ℝ] ℂ := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (uncurry φ) q with hDdef
  have hinj : Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod D) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : D v = 0 := congrArg Prod.snd hv
    have hincl : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun y : S => (q.1, y)) q.2
        (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
      (hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2)
    have hslice : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ q.1) q.2
        (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) :=
      HasMFDerivAt.comp (g := uncurry φ) (f := fun y : S => (q.1, y)) q.2
        hφ.hasMFDerivAt hincl
    have hkey := h.injective_mfderiv q.1 hq.1 q.2 hq.2
    rw [hslice.mfderiv] at hkey
    have hv' : ((0 : ℝ), v.2) = v := Prod.ext hv1.symm rfl
    have h0 : (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) v.2 =
        (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 := by
      rw [map_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hv', hv2]
    exact Prod.ext hv1 (hkey h0)
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod D
  have hL : Injective L := hinj
  have hLs : Surjective (L : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) := LinearMap.injective_iff_surjective.1 hL
  exact ⟨hinj, hLs⟩

theorem isOpen_image (h : IsFamilyChart I U φ) {W : Set (ℝ × S)} (hW : IsOpen W)
    (hWs : W ⊆ I ×ˢ U) : IsOpen ((fun q : ℝ × S => (q.1, φ q.1 q.2)) '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  have hld := h.isLocalDiffeomorphAt (hWs hq)
  have hc : ContinuousAt hld.localInverse (q.1, φ q.1 q.2) :=
    (hld.contmdiffOn_localInverse.continuousOn).continuousAt
      (hld.localInverse_open_source.mem_nhds hld.localInverse_mem_source)
  have hleft : hld.localInverse (q.1, φ q.1 q.2) = q :=
    hld.localInverse_left_inv hld.localInverse_mem_target
  filter_upwards [hld.localInverse_open_source.mem_nhds hld.localInverse_mem_source,
    hc.preimage_mem_nhds (hW.mem_nhds (hleft.symm ▸ hq))] with y hy hyW
  exact ⟨_, hyW, hld.localInverse_right_inv hy⟩

omit [RiemannSurface S] in
theorem injOn_fibred (h : IsFamilyChart I U φ) :
    InjOn (fun q : ℝ × S => (q.1, φ q.1 q.2)) (I ×ˢ U) := fun a ha b hb hab => by
  have h1 : a.1 = b.1 := congrArg (Prod.fst (α := ℝ) (β := ℂ)) hab
  have h2 : φ a.1 a.2 = φ b.1 b.2 := congrArg (Prod.snd (α := ℝ) (β := ℂ)) hab
  rw [← h1] at h2
  exact Prod.ext h1 (h.injOn a.1 ha.1 ha.2 hb.2 h2)

/-- The map `(t, p) ↦ (t, φ t p)` as an open partial homeomorphism. -/
noncomputable def toFibred [Nonempty S] (h : IsFamilyChart I U φ) :
    OpenPartialHomeomorph (ℝ × S) (ℝ × ℂ) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (InjOn.toPartialEquiv (fun q : ℝ × S => (q.1, φ q.1 q.2)) (I ×ˢ U) h.injOn_fibred)
    (fun q hq => (h.isLocalDiffeomorphAt hq).contMDiffAt.continuousAt.continuousWithinAt)
    (fun W hW => by
      have h' := h.isOpen_image
        ((h.isOpen_times.prod h.isOpen_domain).isOpenEmbedding_subtypeVal.isOpenMap W hW)
        (Subtype.coe_image_subset _ W)
      refine Eq.subst (motive := IsOpen) ?_ h'
      exact (image_comp _ _ W).symm)
    (h.isOpen_times.prod h.isOpen_domain)

variable [Nonempty S]

@[simp]
theorem toFibred_apply (h : IsFamilyChart I U φ) (q : ℝ × S) :
    h.toFibred q = (q.1, φ q.1 q.2) := rfl

@[simp]
theorem toFibred_source (h : IsFamilyChart I U φ) : h.toFibred.source = I ×ˢ U := rfl

/-- The coordinates of the family at the parameter `t` lie in this set. -/
theorem mem_toFibred_target (h : IsFamilyChart I U φ) {t : ℝ} (ht : t ∈ I) {p : S} (hp : p ∈ U) :
    (t, φ t p) ∈ h.toFibred.target :=
  h.toFibred.map_source (x := (t, p)) ⟨ht, hp⟩

/-- The inverse of the chart at the parameter `t`. -/
noncomputable def inv (h : IsFamilyChart I U φ) (t : ℝ) (z : ℂ) : S :=
  (h.toFibred.symm (t, z)).2

theorem symm_toFibred (h : IsFamilyChart I U φ) {y : ℝ × ℂ} (hy : y ∈ h.toFibred.target) :
    h.toFibred.symm y = (y.1, h.inv y.1 y.2) := by
  have h1 := congrArg Prod.fst (h.toFibred.right_inv hy)
  exact Prod.ext (by simpa using h1) rfl

theorem mem_times (h : IsFamilyChart I U φ) {y : ℝ × ℂ} (hy : y ∈ h.toFibred.target) :
    y.1 ∈ I := by
  have h1 := h.toFibred.map_target hy
  rw [h.symm_toFibred hy, toFibred_source] at h1
  exact h1.1

theorem inv_mem (h : IsFamilyChart I U φ) {y : ℝ × ℂ} (hy : y ∈ h.toFibred.target) :
    h.inv y.1 y.2 ∈ U :=
  (h.toFibred.map_target hy).2

theorem apply_inv (h : IsFamilyChart I U φ) {y : ℝ × ℂ} (hy : y ∈ h.toFibred.target) :
    φ y.1 (h.inv y.1 y.2) = y.2 := by
  have h1 := h.toFibred.right_inv hy
  rw [h.symm_toFibred hy] at h1
  exact congrArg Prod.snd h1

theorem inv_apply (h : IsFamilyChart I U φ) {t : ℝ} (ht : t ∈ I) {p : S} (hp : p ∈ U) :
    h.inv t (φ t p) = p :=
  congrArg Prod.snd (h.toFibred.left_inv (x := (t, p)) ⟨ht, hp⟩)

/-- The inverse charts are smooth in the parameter and the coordinate together. -/
theorem contMDiffOn_inv (h : IsFamilyChart I U φ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : ℝ × ℂ => h.inv y.1 y.2) h.toFibred.target := by
  intro y hy
  have hld := h.isLocalDiffeomorphAt (h.toFibred.map_target hy)
  have hfy : (fun q : ℝ × S => (q.1, φ q.1 q.2)) (h.toFibred.symm y) = y :=
    h.toFibred.right_inv hy
  have hmem : y ∈ hld.localInverse.source := by
    have h0 := hld.localInverse_mem_source
    exact Eq.subst (motive := fun w => w ∈ hld.localInverse.source) hfy h0
  have hli : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ hld.localInverse y :=
    hld.contmdiffOn_localInverse.contMDiffAt (hld.localInverse_open_source.mem_nhds hmem)
  refine ((contMDiffAt_snd.comp y hli).congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hc : Tendsto hld.localInverse (𝓝 y) (𝓝 (h.toFibred.symm y)) := by
    have h1 := hli.continuousAt.tendsto
    rwa [show hld.localInverse y = h.toFibred.symm y from
      (congrArg hld.localInverse hfy).symm.trans
        (hld.localInverse_left_inv hld.localInverse_mem_target)] at h1
  filter_upwards [hld.localInverse_open_source.mem_nhds hmem,
    hc.eventually (h.toFibred.open_source.eventually_mem (h.toFibred.map_target hy))] with w hw hwU
  have h2 : h.toFibred (hld.localInverse w) = w := hld.localInverse_right_inv hw
  show (h.toFibred.symm w).2 = (hld.localInverse w).2
  conv_lhs => rw [← h2, h.toFibred.left_inv hwU]

variable {I' : Set ℝ} {U' : Set S} {ψ : ℝ → S → ℂ}

/-- The domain of the change of coordinates from `φ` to `ψ`. -/
def transitionDomain (h : IsFamilyChart I U φ) (I' : Set ℝ) (U' : Set S) : Set (ℝ × ℂ) :=
  h.toFibred.target ∩ h.toFibred.symm ⁻¹' (I' ×ˢ U')

theorem isOpen_transitionDomain (h : IsFamilyChart I U φ) (h' : IsFamilyChart I' U' ψ) :
    IsOpen (h.transitionDomain I' U') :=
  h.toFibred.isOpen_inter_preimage_symm (h'.isOpen_times.prod h'.isOpen_domain)

/-- The changes of coordinates are smooth in the parameter and the coordinate together. -/
theorem contDiffOn_transition (h : IsFamilyChart I U φ) (h' : IsFamilyChart I' U' ψ) :
    ContDiffOn ℝ ∞ (fun y : ℝ × ℂ => ψ y.1 (h.inv y.1 y.2)) (h.transitionDomain I' U') := by
  rw [← contMDiffOn_iff_contDiffOn]
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ fun y : ℝ × ℂ => y.1 :=
    contDiff_fst.contMDiff
  refine h'.contMDiffOn.comp
    (hfst.contMDiffOn.prodMk (h.contMDiffOn_inv.mono inter_subset_left)) fun y hy => ?_
  have := hy.2
  rw [mem_preimage, h.symm_toFibred hy.1] at this
  exact this

end IsFamilyChart

end FloerAnalysis.SymFamily
