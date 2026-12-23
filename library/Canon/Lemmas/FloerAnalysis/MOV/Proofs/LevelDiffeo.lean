/-
Maps of surfaces read through embeddings into a three-manifold.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedPair
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian

/-!
# Maps of surfaces read through embeddings

Two surfaces embedded in a manifold are identified off closed sets by maps of the manifold
between their images. The identification is smooth both ways; where the two surfaces agree and
bound the same set it preserves the orientation, and then it does so on every connected open set
that contains such a point.

## Main results

* `FloerAnalysis.MOV.exists_homeomorph_of_maps`: the identification.
* `FloerAnalysis.MOV.det_mfderiv_pos_of_eventuallyEq`: where the surfaces agree it preserves
  orientation.
* `FloerAnalysis.MOV.isOrientationPreservingOn_of_isPreconnected`: the sign spreads.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

omit [RiemannSurface S] [RiemannSurface S'] in
/-- A map of an open set of a surface is smooth when its composite with a smooth embedding of
the target is. -/
theorem contMDiffOn_of_comp_embedding {e' : S' → M.carrier}
    (he' : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e') {O : Set S} (hO : IsOpen O)
    {f : S → S'} (h : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (e' ∘ f) O) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f O := by
  have hsub : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun x : (⟨O, hO⟩ : TopologicalSpace.Opens S) => f x) :=
    contMDiff_of_smoothEmbedding_comp he' fun x => contMDiffAt_subtype_iff.2
      (h.contMDiffAt (hO.mem_nhds x.2))
  intro x hx
  exact ((contMDiffAt_subtype_iff (U := (⟨O, hO⟩ : TopologicalSpace.Opens S)) (f := f)
    (x := ⟨x, hx⟩)).1 (hsub ⟨x, hx⟩)).contMDiffWithinAt

omit [RiemannSurface S] [RiemannSurface S'] in
/-- Two surfaces in a manifold are identified off closed sets by mutually inverse maps between
their images which are smooth along them. -/
theorem exists_homeomorph_of_maps [Nonempty S] [Nonempty S'] {e : S → M.carrier}
    {e' : S' → M.carrier} (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (he' : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e') {A : Set S} {A' : Set S'}
    (hA : IsClosed A) (hA' : IsClosed A') {F G : M.carrier → M.carrier}
    (hF : ∀ x ∉ A, ∃ y ∉ A', e' y = F (e x)) (hG : ∀ y ∉ A', ∃ x ∉ A, e x = G (e' y))
    (hGF : ∀ x ∉ A, G (F (e x)) = e x) (hFG : ∀ y ∉ A', F (G (e' y)) = e' y)
    (hFs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (F ∘ e) Aᶜ)
    (hGs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (G ∘ e') A'ᶜ) :
    ∃ f : OpenPartialHomeomorph S S', f.source = Aᶜ ∧ f.target = A'ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧ ∀ x ∉ A, e' (f x) = F (e x) := by
  classical
  have hF' : ∀ x, ∃ y, x ∉ A → y ∉ A' ∧ e' y = F (e x) := fun x => by
    by_cases hx : x ∈ A
    · exact ⟨Classical.arbitrary S', fun h => absurd hx h⟩
    · obtain ⟨y, hy⟩ := hF x hx; exact ⟨y, fun _ => hy⟩
  have hG' : ∀ y, ∃ x, y ∉ A' → x ∉ A ∧ e x = G (e' y) := fun y => by
    by_cases hy : y ∈ A'
    · exact ⟨Classical.arbitrary S, fun h => absurd hy h⟩
    · obtain ⟨x, hx⟩ := hG y hy; exact ⟨x, fun _ => hx⟩
  choose p hp using hF'
  choose q hq using hG'
  have hps : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p Aᶜ :=
    contMDiffOn_of_comp_embedding he' hA.isOpen_compl
      (hFs.congr fun x hx => (hp x hx).2)
  have hqs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q A'ᶜ :=
    contMDiffOn_of_comp_embedding he hA'.isOpen_compl
      (hGs.congr fun y hy => (hq y hy).2)
  refine ⟨{
    toFun := p
    invFun := q
    source := Aᶜ
    target := A'ᶜ
    map_source' := fun x hx => (hp x hx).1
    map_target' := fun y hy => (hq y hy).1
    left_inv' := fun x hx => he.isEmbedding.injective (by
      rw [(hq _ (hp x hx).1).2, (hp x hx).2, hGF x hx])
    right_inv' := fun y hy => he'.isEmbedding.injective (by
      rw [(hp _ (hq y hy).1).2, (hq y hy).2, hFG y hy])
    open_source := hA.isOpen_compl
    open_target := hA'.isOpen_compl
    continuousOn_toFun := hps.continuousOn
    continuousOn_invFun := hqs.continuousOn }, rfl, rfl, hps, hqs, fun x hx => (hp x hx).2⟩

/-- At each point of the frontier of a flat side a function with the side at its negative values
increases along some vector. -/
theorem exists_outward {U : Set M.carrier} (hU : Bridge.Stable.IsFlatSide U) {p : M.carrier}
    (hp : p ∈ frontier U) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ∃ h : M.carrier → ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h p ∧ (∀ᶠ y in 𝓝 p, y ∈ U ↔ h y < 0) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h p v := by
  obtain ⟨c, hc, hpc, -, hside⟩ := hU.2 p hp
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) c p :=
    (contMDiffAt_of_mem_maximalAtlas hc hpc).mdifferentiableAt (by simp)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hL : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) L (c p) := L.differentiableAt.mdifferentiableAt
  have hi : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c p :=
    ⟨{ toPartialEquiv := c.toPartialEquiv
       open_source := c.open_source
       open_target := c.open_target
       contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
       contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc },
      hpc, fun _ _ => rfl⟩
  obtain ⟨v, hv⟩ := (bijective_differential hi (by simp)).2 (EuclideanSpace.single (0 : Fin 3) 1)
  refine ⟨v, L ∘ c, hL.comp p hd,
    eventually_of_mem (c.open_source.mem_nhds hpc) fun y hy => hside y hy, ?_⟩
  rw [differential_comp hL hd, ContinuousLinearMap.comp_apply, hv]
  have : differential (𝓡 3) 𝓘(ℝ, ℝ) L (c p) = L := by simp [differential]
  rw [this]
  simp [L]

omit [RiemannSurface S] [RiemannSurface S'] in
/-- Where two surfaces agree, and bound the same set with the normal out of it last, their
identification preserves orientation. -/
theorem det_mfderiv_pos_of_eventuallyEq {U V : Set M.carrier} {e : S → M.carrier}
    {e' : S' → M.carrier} (he' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e') {f : S → S'} {x : S}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) (hef : e' ∘ f =ᶠ[𝓝 x] e)
    (hUV : ∀ᶠ y in 𝓝 (e x), y ∈ V ↔ y ∈ U)
    (hor : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∃ h : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (e x) ∧
        (∀ᶠ y in 𝓝 (e x), y ∈ U ↔ h y < 0) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (e x) v) →
      IsPositiveFrame (M.orientation.orient (e x)) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) e x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) e x Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i))
    (hor' : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∃ h : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (e' (f x)) ∧
        (∀ᶠ y in 𝓝 (e' (f x)), y ∈ V ↔ h y < 0) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (e' (f x)) v) →
      IsPositiveFrame (M.orientation.orient (e' (f x))) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) e' (f x) 1,
          differential 𝓘(ℝ, ℂ) (𝓡 3) e' (f x) Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i))
    (hv : ∃ (v : EuclideanSpace ℝ (Fin 3)) (h : M.carrier → ℝ),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (e x) ∧ (∀ᶠ y in 𝓝 (e x), y ∈ U ↔ h y < 0) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (e x) v) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨v, g, hg, hside, hpos⟩ := hv
  have hex : e' (f x) = e x := hef.eq_of_nhds
  have f1 := hor v ⟨g, hg, hside, hpos⟩
  have f2 := hor' v (by
    rw [hex]; exact ⟨g, hg, (hUV.and hside).mono fun y hy => hy.1.trans hy.2, hpos⟩)
  rw [hex] at f2
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := differential 𝓘(ℝ, ℂ) (𝓡 3) e' (f x)
  have hde : differential 𝓘(ℝ, ℂ) (𝓡 3) e x = A.comp L := by
    rw [show differential 𝓘(ℝ, ℂ) (𝓡 3) e x = differential 𝓘(ℝ, ℂ) (𝓡 3) (e' ∘ f) x from
      hef.symm.mfderiv_eq]
    exact differential_comp (he'.mdifferentiable (by simp) _) hf
  have hsplit : ∀ w : ℂ, A w = w.re • A 1 + w.im • A Complex.I := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg A (Complex.ext (by simp) (by simp))
  rw [hde] at f1
  simp only [ContinuousLinearMap.comp_apply] at f1
  rw [hsplit (L 1), hsplit (L Complex.I)] at f1
  obtain ⟨φ, hφ, ho, hf1⟩ := f1
  have hf2 : 0 < φ fun i => ![A 1, A Complex.I, v] (Fin.cast finrank_euclideanSpace_fin i) :=
    (isPositiveFrame_rayOfNeZero hφ).1 (ho.symm ▸ f2)
  rw [alternating_pair_eq] at hf1
  refine lt_of_lt_of_eq ?_ (det_eq_im_conj_mul L).symm
  have : ((starRingEnd ℂ) (L 1) * L Complex.I).im =
      (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
    simp [Complex.mul_im]; ring
  rw [this]
  exact pos_of_mul_pos_left hf1 hf2.le

omit [RiemannSurface S] in
/-- Reversing orientation is an open condition. -/
theorem eventually_det_mfderiv_neg [RiemannSurface S] {f : S → S'} {x : S}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f y)
    (hd : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det < 0) :
    ∀ᶠ y in 𝓝 x, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y : ℂ →L[ℝ] ℂ).det < 0 := by
  set φ := chartAt ℂ (f x)
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  set g : S' → ℂ := c ∘ φ
  have hc : (c : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ φ.source :=
    hf.self_of_nhds.continuousAt.eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ _))
  have hgs : ∀ p ∈ φ.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g p := fun p hp =>
    c.contDiff.contMDiff.contMDiffAt.comp p
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ))).contMDiffAt (φ.open_source.mem_nhds hp))
  have hsign : ∀ᶠ y in 𝓝 x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ f) y : ℂ →L[ℝ] ℂ).det ↔
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y : ℂ →L[ℝ] ℂ).det < 0 := by
    filter_upwards [hsrc, hf] with y hy hfy
    have hφd := mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ (f x)) hy
    rw [det_mfderiv_comp ((hgs _ hy).mdifferentiableAt (by simp))
        (hfy.mdifferentiableAt (by simp)),
      det_mfderiv_comp c.differentiableAt.mdifferentiableAt hφd, mfderiv_eq_fderiv, c.fderiv]
    erw [hc]
    have := det_mfderiv_chartAt_pos hy
    constructor <;> intro <;> nlinarith
  have h := eventually_det_mfderiv_pos (f := g ∘ f) ((hsrc.eventually_nhds.and hf).mono
    fun y hy => (hgs _ hy.1.self_of_nhds).comp y hy.2) (hsign.self_of_nhds.2 hd)
  filter_upwards [h, hsign] with y hy hs using hs.1 hy

/-- On a connected open set a diffeomorphism which preserves orientation at one point preserves
it everywhere. -/
theorem isOrientationPreservingOn_of_isPreconnected (f : OpenPartialHomeomorph S S')
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source)
    (hf' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target) (hconn : IsPreconnected f.source)
    {x : S} (hx : x ∈ f.source) (hpos : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det) :
    IsOrientationPreservingOn f f.source := by
  have hsm : ∀ y ∈ f.source, ∀ᶠ u in 𝓝 y, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f u := fun y hy =>
    (f.open_source.eventually_mem hy).mono fun u hu => hf.contMDiffAt (f.open_source.mem_nhds hu)
  set J : S → ℝ := fun y => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y : ℂ →L[ℝ] ℂ).det
  have hne : ∀ y ∈ f.source, J y ≠ 0 := fun y hy h0 => by
    have h := det_mfderiv_comp (g := f.symm) (f := f) (x := y)
      ((hf'.contMDiffAt (f.open_target.mem_nhds (f.map_source hy))).mdifferentiableAt (by simp))
      ((hsm y hy).self_of_nhds.mdifferentiableAt (by simp))
    have he : f.symm ∘ f =ᶠ[𝓝 y] id :=
      eventually_of_mem (f.open_source.mem_nhds hy) fun u hu => f.left_inv hu
    rw [he.mfderiv_eq, mfderiv_id, show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y : ℂ →L[ℝ] ℂ).det = 0 from h0,
      mul_zero] at h
    have h1 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by simp [ContinuousLinearMap.det]
    exact one_ne_zero (h1.symm.trans h)
  have hP : IsOpen {y | y ∈ f.source ∧ 0 < J y} := isOpen_iff_mem_nhds.2 fun y hy =>
    inter_mem (f.open_source.mem_nhds hy.1) (eventually_det_mfderiv_pos (hsm y hy.1) hy.2)
  have hN : IsOpen {y | y ∈ f.source ∧ J y < 0} := isOpen_iff_mem_nhds.2 fun y hy =>
    inter_mem (f.open_source.mem_nhds hy.1) (eventually_det_mfderiv_neg (hsm y hy.1) hy.2)
  have hsub : f.source ⊆ {y | y ∈ f.source ∧ 0 < J y} ∪ {y | y ∈ f.source ∧ J y < 0} :=
    fun y hy => (hne y hy).lt_or_gt.symm.imp (⟨hy, ·⟩) (⟨hy, ·⟩)
  rcases hconn.subset_or_subset hP hN (disjoint_left.2 fun y h h' => h.2.asymm h'.2) hsub
    with h | h
  · exact fun y hy => (h hy).2
  · exact absurd (h hx).2 hpos.asymm

end FloerAnalysis.MOV

end
