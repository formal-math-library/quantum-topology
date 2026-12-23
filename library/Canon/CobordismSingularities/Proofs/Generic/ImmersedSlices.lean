import Canon.CobordismSingularities.Proofs.Generic.MemberPieces
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Immersed slices of submanifolds

Where a linear map is submersive on a submanifold its levels are submanifolds.  Let a linear map
`π` have on a part of a submanifold fibres that hold manifolds of the dimension of the kernels of
`π` on the tangent spaces.  Then countably many levels meet all these fibres and are transverse to
the kernels, so they see of the submanifold exactly what `π` sees.

## Main definitions

* `CobordismSingularities.Generic.submersiveLevel A ψ c`: the submersive part of a level.

## Main results

* `CobordismSingularities.Generic.isSubmanifold_submersiveLevel`.
* `CobordismSingularities.Generic.exists_slices`.
-/

open Set Filter Module Canon
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Generic

variable {N n m r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Set ((Fin N → ℝ) × (Fin n → ℝ))}

/-- The tangent vectors at a point of a submanifold form a space of its dimension. -/
theorem finrank_tangentSpan (hA : IsSubmanifold m A) {z : (Fin N → ℝ) × (Fin n → ℝ)} (hz : z ∈ A) :
    finrank ℝ (tangentSpan A z) = m := by
  obtain ⟨C, hzs⟩ := hA z hz
  have hv := C.coord_mem z hzs
  rw [show tangentSpan A z = LinearMap.range (fderiv ℝ C.param (C.coord z)).toLinearMap from
    le_antisymm (fun u hu ↦ ⟨_, C.fderiv_param_coord ⟨hz, hzs⟩ hu⟩)
      (by
        rintro _ ⟨v, rfl⟩
        exact C.fderiv_param_mem_span ⟨hz, hzs⟩ v),
    LinearMap.finrank_range_of_inj (injective_fderiv_param hv)]
  simp

/-- The points of a set over a level of a linear map at which this is onto on tangent vectors. -/
def submersiveLevel (A : Set ((Fin N → ℝ) × (Fin n → ℝ)))
    (ψ : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] Fin r → ℝ) (c : Fin r → ℝ) :
    Set ((Fin N → ℝ) × (Fin n → ℝ)) :=
  {z | z ∈ A ∧ ψ z = c ∧ ∀ w, ∃ u ∈ tangentSpan A z, ψ u = w}

/-- Tangent vectors of a level are tangent to the set and killed by the map. -/
theorem mem_tangentSpan_of_submersiveLevel
    {ψ : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] Fin r → ℝ} {c : Fin r → ℝ}
    {z u : (Fin N → ℝ) × (Fin n → ℝ)} (hz : z ∈ submersiveLevel A ψ c)
    (hu : u ∈ tangentSpan (submersiveLevel A ψ c) z) : u ∈ tangentSpan A z ∧ ψ u = 0 := by
  refine ⟨Submodule.span_mono (tangentConeAt_mono fun _ h ↦ h.1) hu, ?_⟩
  have h : EqOn ψ (0 : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] Fin r → ℝ)
      (tangentConeAt ℝ (submersiveLevel A ψ c) z) :=
    (ψ.hasFDerivWithinAt).unique_on
      ((hasFDerivWithinAt_const c z _).congr (fun y hy ↦ hy.2.1) hz.2.1)
  exact (Submodule.span_le (p := LinearMap.ker ψ.toLinearMap)).2 (fun v hv ↦ h hv) hu

/-- **Submersive levels are submanifolds.** -/
theorem isSubmanifold_submersiveLevel (hA : IsSubmanifold m A)
    (ψ : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] Fin r → ℝ) (c : Fin r → ℝ) :
    IsSubmanifold (m - r) (submersiveLevel A ψ c) := by
  rintro z₀ ⟨hz₀, hc₀, hsurj⟩
  obtain ⟨C, hz₀s⟩ := hA z₀ hz₀
  set v₀ := C.coord z₀
  have hv₀ : v₀ ∈ C.domain := C.coord_mem z₀ hz₀s
  have hpv₀ : C.param v₀ = z₀ := C.param_coord z₀ ⟨hz₀, hz₀s⟩
  let g : (Fin m → ℝ) → Fin r → ℝ := fun v ↦ ψ (C.param v)
  have hdg : ∀ v ∈ C.domain, HasFDerivAt g (ψ.comp (fderiv ℝ C.param v)) v := fun v hv ↦
    ψ.hasFDerivAt.comp v ((C.contDiffOn_param.contDiffAt
      (C.isOpen_domain.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  let T : (Fin m → ℝ) →ₗ[ℝ] Fin r → ℝ := (ψ.comp (fderiv ℝ C.param v₀)).toLinearMap
  have hT : Function.Surjective T := fun w ↦ by
    obtain ⟨u, hu, rfl⟩ := hsurj w
    refine ⟨fderiv ℝ C.coord z₀ u, ?_⟩
    show ψ (fderiv ℝ C.param v₀ _) = ψ u
    rw [C.fderiv_param_coord ⟨hz₀, hz₀s⟩ hu]
  have hker : finrank ℝ (LinearMap.ker T) = m - r := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.range_eq_top.2 hT, finrank_top] at h
    simp only [finrank_fin_fun] at h
    omega
  obtain ⟨p, hp⟩ := (LinearMap.ker T).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let L : (Fin m → ℝ) →ₗ[ℝ] Fin (m - r) → ℝ :=
    (LinearEquiv.ofFinrankEq (R := ℝ) (LinearMap.ker T) (Fin (m - r) → ℝ)
      (by simpa using hker)).toLinearMap ∘ₗ p
  let Le : (Fin m → ℝ) →L[ℝ] Fin (m - r) → ℝ := LinearMap.toContinuousLinearMap L
  let G : (Fin m → ℝ) → (Fin r → ℝ) × (Fin (m - r) → ℝ) := fun v ↦ (g v, Le v)
  have hrank : r + (m - r) = m := by
    have h : finrank ℝ (Fin r → ℝ) ≤ finrank ℝ (Fin m → ℝ) :=
      LinearMap.finrank_le_finrank_of_surjective hT
    simp only [finrank_fin_fun] at h
    omega
  let J : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin (m - r) → ℝ) :=
    fun v ↦ (ψ.comp (fderiv ℝ C.param v)).prod Le
  have hGd : ∀ v ∈ C.domain, HasFDerivAt G (J v) v := fun v hv ↦
    (hdg v hv).prodMk Le.hasFDerivAt
  have hJ₀ : Function.Injective (J v₀) := (injective_iff_map_eq_zero _).2 fun u hu ↦ by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hu
    let u' : LinearMap.ker T := ⟨u, h₁⟩
    have hp' : p u = u' := LinearMap.congr_fun hp u'
    have h₃ : (LinearEquiv.ofFinrankEq (R := ℝ) (LinearMap.ker T) (Fin (m - r) → ℝ)
        (by simpa using hker)) (p u) = 0 := h₂
    rw [LinearEquiv.map_eq_zero_iff, hp'] at h₃
    exact congrArg Subtype.val h₃
  have hfr : finrank ℝ (Fin m → ℝ) = finrank ℝ ((Fin r → ℝ) × (Fin (m - r) → ℝ)) := by
    simp [hrank]
  let equiv : ∀ v, Function.Injective (J v) →
      (Fin m → ℝ) ≃L[ℝ] (Fin r → ℝ) × (Fin (m - r) → ℝ) := fun v hv ↦
    (LinearEquiv.ofBijective (J v).toLinearMap
      ⟨hv, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1
        hv⟩).toContinuousLinearEquiv
  have hGc : ∀ v ∈ C.domain, ContDiffAt ℝ ∞ G v := fun v hv ↦
    (ψ.contDiff.contDiffAt.comp v
      (C.contDiffOn_param.contDiffAt (C.isOpen_domain.mem_nhds hv))).prodMk
      Le.contDiff.contDiffAt
  have hG₀ : HasFDerivAt G
      ((equiv v₀ hJ₀ : (Fin m → ℝ) ≃L[ℝ] (Fin r → ℝ) × (Fin (m - r) → ℝ)) :
        (Fin m → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin (m - r) → ℝ)) v₀ :=
    hGd v₀ hv₀
  let Ω : Set (Fin m → ℝ) := C.domain ∩ {v | Function.Injective (J v)}
  have hΩ : IsOpen Ω := by
    have hcont : ContinuousOn J C.domain := continuousOn_clm_apply.2 fun u ↦
      (ψ.continuous.comp_continuousOn (continuousOn_clm_apply.1
        (C.contDiffOn_param.continuousOn_fderiv_of_isOpen C.isOpen_domain (by simp)) u)).prodMk
          continuousOn_const
    exact hcont.isOpen_inter_preimage C.isOpen_domain ContinuousLinearMap.isOpen_injective
  let P := ((hGc v₀ hv₀).toOpenPartialHomeomorph G hG₀ (by simp)).restrOpen Ω hΩ
  have hPcoe : (P : (Fin m → ℝ) → _) = G := rfl
  have hv₀P : v₀ ∈ P.source :=
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source (hGc v₀ hv₀) hG₀ _, hv₀, hJ₀⟩
  have hPΩ : P.source ⊆ Ω := fun v hv ↦ hv.2
  have hsymm : ∀ a ∈ P.target, ContDiffAt ℝ ∞ P.symm a := fun a ha ↦ by
    have hv := hPΩ (P.map_target ha)
    exact P.contDiffAt_symm (f₀' := equiv _ hv.2) ha (hGd _ hv.1) (hGc _ hv.1)
  have hι : Continuous fun w : Fin (m - r) → ℝ ↦ ((c, w) : (Fin r → ℝ) × (Fin (m - r) → ℝ)) :=
    continuous_const.prodMk continuous_id
  let K : SubmanifoldChart (m - r) (submersiveLevel A ψ c) :=
    { domain := (fun w ↦ ((c, w) : (Fin r → ℝ) × (Fin (m - r) → ℝ))) ⁻¹' P.target
      source := C.source ∩ C.coord ⁻¹' (P.source ∩
        (fun v ↦ ((c, Le v) : (Fin r → ℝ) × (Fin (m - r) → ℝ))) ⁻¹' P.target)
      param := fun w ↦ C.param (P.symm (c, w))
      coord := fun z ↦ Le (C.coord z)
      isOpen_domain := P.open_target.preimage hι
      isOpen_source := C.contDiffOn_coord.continuousOn.isOpen_inter_preimage C.isOpen_source
        (P.open_source.inter (P.open_target.preimage (hι.comp Le.continuous)))
      contDiffOn_param := fun w hw ↦ ((C.contDiffOn_param.contDiffAt
        (C.isOpen_domain.mem_nhds (hPΩ (P.map_target hw)).1)).comp w
          ((hsymm _ hw).comp w (contDiffAt_const.prodMk contDiffAt_id))).contDiffWithinAt
      contDiffOn_coord := Le.contDiff.comp_contDiffOn (C.contDiffOn_coord.mono inter_subset_left)
      param_mem := fun w hw ↦ by
        have hv := hPΩ (P.map_target hw)
        obtain ⟨hpA, hps⟩ := C.param_mem _ hv.1
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (show G (P.symm (c, w)) = (c, w) from P.right_inv hw)
        refine ⟨⟨hpA, h₁, fun a ↦ ?_⟩, hps, ?_⟩
        · obtain ⟨u, hu⟩ := (equiv _ hv.2).surjective (a, 0)
          exact ⟨_, fderiv_param_mem hv.1 u, congrArg Prod.fst hu⟩
        · show C.coord _ ∈ P.source ∩ _
          rw [C.coord_param _ hv.1]
          refine ⟨P.map_target hw, ?_⟩
          show ((c, Le _) : (Fin r → ℝ) × (Fin (m - r) → ℝ)) ∈ P.target
          rw [show Le (P.symm (c, w)) = w from h₂]
          exact hw
      coord_mem := fun z hz ↦ hz.2.2
      coord_param := fun w hw ↦ by
        rw [C.coord_param _ (hPΩ (P.map_target hw)).1]
        exact congrArg Prod.snd (P.right_inv hw : G _ = _)
      param_coord := fun z hz ↦ by
        obtain ⟨⟨hzA, hzc, -⟩, hzs, hzP, -⟩ := hz
        have hpz := C.param_coord z ⟨hzA, hzs⟩
        have hG : P (C.coord z) = (c, Le (C.coord z)) :=
          Prod.ext (show ψ (C.param (C.coord z)) = c by rw [hpz, hzc]) rfl
        show C.param (P.symm (c, Le (C.coord z))) = z
        rw [← hG, P.left_inv hzP, hpz] }
  refine ⟨K, hz₀s, hv₀P, ?_⟩
  show ((c, Le v₀) : (Fin r → ℝ) × (Fin (m - r) → ℝ)) ∈ P.target
  rw [show ((c, Le v₀) : (Fin r → ℝ) × (Fin (m - r) → ℝ)) = P v₀ from
    Prod.ext (show c = ψ (C.param v₀) by rw [hpv₀, hc₀]) rfl]
  exact P.map_source hv₀P

/-- **Slices.** Let a linear map have on tangent spaces at the points of a part of a submanifold,
closed under its fibres, kernels of dimension `r`, and let each of these fibres hold a manifold of
dimension `r`.  Then countably many submersive levels meet all these fibres, and see all
directions of the kernel there. -/
theorem exists_slices (hA : IsSubmanifold m A)
    (π : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ))
    {B : Set ((Fin N → ℝ) × (Fin n → ℝ))} (hBA : B ⊆ A)
    (hB : ∀ z ∈ B, ∀ y ∈ A, π y = π z → y ∈ B)
    (hdim : ∀ z ∈ B, finrank ℝ (tangentSpan A z ⊓ LinearMap.ker π.toLinearMap :
      Submodule ℝ ((Fin N → ℝ) × (Fin n → ℝ))) = r)
    (hfib : ∀ z ∈ B, ∃ (γ : (Fin r → ℝ) → (Fin N → ℝ) × (Fin n → ℝ))
      (γ' : (Fin r → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ)), Function.Injective γ' ∧
        HasStrictFDerivAt γ γ' 0 ∧ ∀ᶠ u in 𝓝 0, γ u ∈ A ∧ π (γ u) = π z) :
    ∃ S : Set ((((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] Fin r → ℝ) × (Fin r → ℝ)),
      S.Countable ∧ ∀ z ∈ B, ∃ q ∈ S, ∃ y ∈ submersiveLevel A q.1 q.2, π y = π z ∧
        ∀ u ∈ tangentSpan A y, π u = 0 → q.1 u = 0 → u = 0 := by
  -- near each point one map sees the kernels
  have local_map : ∀ x ∈ B, ∃ (φ : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] Fin r → ℝ)
      (U : Set ((Fin N → ℝ) × (Fin n → ℝ))), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ A, y ∈ U →
        ∀ u ∈ tangentSpan A y, π u = 0 → φ u = 0 → u = 0 := by
    intro x hx
    obtain ⟨C, hxs⟩ := hA x (hBA hx)
    set v₀ := C.coord x
    have hpv₀ : C.param v₀ = x := C.param_coord x ⟨hBA hx, hxs⟩
    let K : Submodule ℝ ((Fin N → ℝ) × (Fin n → ℝ)) :=
      tangentSpan A x ⊓ LinearMap.ker π.toLinearMap
    obtain ⟨pK, hpK⟩ := K.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    let eK : K ≃ₗ[ℝ] Fin r → ℝ :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun]; exact hdim x hx)
    let φ : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] Fin r → ℝ :=
      LinearMap.toContinuousLinearMap (eK.toLinearMap ∘ₗ pK)
    let J : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ) :=
      fun v ↦ (π.prod φ).comp (fderiv ℝ C.param v)
    let Ω : Set (Fin m → ℝ) := C.domain ∩ {v | Function.Injective (J v)}
    have hΩ : IsOpen Ω :=
      (continuousOn_const.clm_comp (C.contDiffOn_param.continuousOn_fderiv_of_isOpen
        C.isOpen_domain (by simp))).isOpen_inter_preimage C.isOpen_domain
          ContinuousLinearMap.isOpen_injective
    have hJ₀ : Function.Injective (J v₀) := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
      have hmem : fderiv ℝ C.param v₀ v ∈ K :=
        ⟨hpv₀ ▸ fderiv_param_mem (C.coord_mem x hxs) v, h₁⟩
      have h₂' : eK (pK (fderiv ℝ C.param v₀ v)) = 0 := h₂
      rw [LinearEquiv.map_eq_zero_iff] at h₂'
      have h := LinearMap.congr_fun hpK ⟨_, hmem⟩
      exact injective_fderiv_param (C.coord_mem x hxs)
        ((congrArg Subtype.val (h.symm.trans h₂' :)).trans (map_zero _).symm)
    refine ⟨φ, C.source ∩ C.coord ⁻¹' Ω, C.contDiffOn_coord.continuousOn.isOpen_inter_preimage
      C.isOpen_source hΩ, ⟨hxs, C.coord_mem x hxs, hJ₀⟩, fun y hy hyU u hu hu₁ hu₂ ↦ ?_⟩
    have hd := C.fderiv_param_coord ⟨hy, hyU.1⟩ hu
    have hJ : J (C.coord y) (fderiv ℝ C.coord y u) = 0 := by
      show (π.prod φ) (fderiv ℝ C.param _ _) = 0
      rw [hd]
      exact Prod.ext hu₁ hu₂
    rw [hyU.2.2 (hJ.trans (map_zero _).symm), map_zero] at hd
    exact hd.symm
  choose φ U hU hxU hsee using local_map
  obtain ⟨T, hT, hTU⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : B ↦ U x.1 x.2) fun x ↦ hU x.1 x.2
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Fin r → ℝ)
  refine ⟨((fun x : B ↦ φ x.1 x.2) '' T) ×ˢ D, (hT.image _).prod hD, fun z hz ↦ ?_⟩
  obtain ⟨γ, γ', hγ'inj, hγ, hγA⟩ := hfib z hz
  obtain ⟨hy, hyz⟩ := hγA.self_of_nhds
  have hyB : γ 0 ∈ B := hB z hz _ hy hyz
  have hyU : γ 0 ∈ ⋃ x ∈ T, U x.1 x.2 := hTU ▸ mem_iUnion.2 ⟨⟨_, hyB⟩, hxU _ hyB⟩
  obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 hyU
  -- the manifold in the fibre fills a neighbourhood of its value
  have hker : ∀ u, γ' u ∈ tangentSpan A (γ 0) ∧ π (γ' u) = 0 := fun u ↦ by
    refine ⟨?_, ?_⟩
    · obtain ⟨O, hO, hOo, hO₀⟩ := eventually_nhds_iff.1 hγA
      have h := hγ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := O)
        (show u ∈ tangentConeAt ℝ O 0 by rw [tangentConeAt_of_mem_nhds (hOo.mem_nhds hO₀)]
                                         trivial)
      exact Submodule.subset_span (tangentConeAt_mono
        (image_subset_iff.2 fun q hq ↦ (hO q hq).1) h)
    · have hc : HasFDerivAt (fun q ↦ π (γ q)) (0 : (Fin r → ℝ) →L[ℝ] _) 0 :=
        (hasFDerivAt_const (π z) 0).congr_of_eventuallyEq (hγA.mono fun q hq ↦ hq.2)
      exact DFunLike.congr_fun ((π.hasFDerivAt.comp 0 hγ.hasFDerivAt).unique hc) u
  have hφγ : Function.Injective ((φ x.1 x.2).comp γ') :=
    (injective_iff_map_eq_zero _).2 fun u hu ↦ hγ'inj
      ((hsee x.1 x.2 _ hy hyx _ (hker u).1 (hker u).2 hu).trans (map_zero γ').symm)
  have hsurj : ((φ x.1 x.2).comp γ').range = ⊤ := LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hφγ)
  have hmap := ((φ x.1 x.2).hasStrictFDerivAt.comp 0 hγ).map_nhds_eq_of_surj hsurj
  have hnear : ∀ᶠ u in 𝓝 0, γ u ∈ A ∧ π (γ u) = π z ∧ γ u ∈ U x.1 x.2 := by
    filter_upwards [hγA, hγ.continuousAt.eventually_mem ((hU x.1 x.2).mem_nhds hyx)] with u h h'
    exact ⟨h.1, h.2, h'⟩
  have himage : (fun u ↦ φ x.1 x.2 (γ u)) '' {u | γ u ∈ A ∧ π (γ u) = π z ∧ γ u ∈ U x.1 x.2} ∈
      𝓝 (φ x.1 x.2 (γ 0)) :=
    hmap ▸ image_mem_map hnear
  obtain ⟨_, hcD, u, ⟨huA, huπ, huU⟩, rfl⟩ : ∃ c ∈ D, c ∈ (fun u ↦ φ x.1 x.2 (γ u)) ''
      {u | γ u ∈ A ∧ π (γ u) = π z ∧ γ u ∈ U x.1 x.2} := by
    obtain ⟨c, hc, hc'⟩ := hDd.inter_nhds_nonempty himage
    exact ⟨c, hc, hc'⟩
  refine ⟨(φ x.1 x.2, _), ⟨mem_image_of_mem _ hxT, hcD⟩, γ u, ⟨huA, rfl, fun w ↦ ?_⟩, huπ,
    hsee x.1 x.2 _ huA huU⟩
  -- on the kernel at the chosen point the map is onto
  set K : Submodule ℝ ((Fin N → ℝ) × (Fin n → ℝ)) :=
    tangentSpan A (γ u) ⊓ LinearMap.ker π.toLinearMap
  have hinj : Function.Injective ((φ x.1 x.2).toLinearMap ∘ₗ K.subtype) :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦
      Subtype.ext (hsee x.1 x.2 _ huA huU v.1 v.2.1 v.2.2 hv)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((hdim _ (hB z hz _ huA huπ)).trans (finrank_fin_fun ℝ).symm)).1 hinj w
  exact ⟨v.1, v.2.1, hv⟩

end CobordismSingularities.Generic
