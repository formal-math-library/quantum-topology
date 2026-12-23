import Canon.Bridge.Proofs.HigherBord.Smoothing.DefectMap

/-!
# Normal defects of fibrewise submanifolds

With a positive bilinear form on the fibre space, a fibrewise submanifold has near itself a defect
whose value at a point is normal to it and leads from a foot in it to the point.  Two normal
defects agree near the common part of their families.  Thus the defect of a product is the product
of the defects, and that of a symmetric family is symmetric, with no choice to be made.

## Main definitions

* `CobordismSingularities.Product.IsNormalDefect`
* `CobordismSingularities.Product.normalProj`: the projection onto the normals of an image.

## Main results

* `CobordismSingularities.Product.exists_normalDefect`
* `CobordismSingularities.Product.IsNormalDefect.eventuallyEq`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.Product

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The vector `w` is normal, for the form `β`, to the member over `q.2` at the point `q.1`. -/
def IsNormalAt (β : E →L[ℝ] E →L[ℝ] ℝ) (S : Set (E × V)) (q : E × V) (w : E) : Prop :=
  ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1), β v w = 0

/-- A map smooth along fibres near `S` which vanishes on `S` and leads from a foot in `S` to the
point along a normal. -/
structure IsNormalDefect (β : E →L[ℝ] E →L[ℝ] ℝ) (S : Set (E × V)) (g : E × V → E)
    (W : Set (E × V)) : Prop where
  isOpen : IsOpen W
  subset : S ⊆ W
  isSmoothAlongFibres : IsSmoothAlongFibres g W
  eq_zero : ∀ q ∈ S, g q = 0
  foot_mem : ∀ q ∈ W, (q.1 - g q, q.2) ∈ S
  isNormalAt : ∀ q ∈ W, IsNormalAt β S (q.1 - g q, q.2) (g q)

section Forms

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The pairing of the vectors with the image of a map. -/
noncomputable def normalPairing (β : E →L[ℝ] E →L[ℝ] ℝ) (D : T →L[ℝ] E) :
    E →L[ℝ] T →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ T E ℝ).flip D).comp β.flip

/-- The projection onto the normals of the image of a map, along the image. -/
noncomputable def normalProj (β : E →L[ℝ] E →L[ℝ] ℝ) (D : T →L[ℝ] E) : E →L[ℝ] E :=
  1 - D.comp (((normalPairing β D).comp D).inverse.comp (normalPairing β D))

variable {β : E →L[ℝ] E →L[ℝ] ℝ} {D : T →L[ℝ] E}

variable [FiniteDimensional ℝ T]

/-- The pairing is invertible on the image of an injective map, for a positive form. -/
theorem isInvertible_normalPairing (hβ : ∀ v, v ≠ 0 → 0 < β v v) (hD : Function.Injective D) :
    ((normalPairing β D).comp D).IsInvertible := by
  have hinj : Function.Injective ((normalPairing β D).comp D).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ hD ?_
    rw [map_zero]
    by_contra h
    exact (hβ _ h).ne' (DFunLike.congr_fun ha a)
  have hdim : Module.finrank ℝ T = Module.finrank ℝ (T →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := T)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := T) (F' := ℝ)).finrank_eq
  exact ⟨(LinearEquiv.ofBijective _ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩)
      |>.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩

variable (h : ((normalPairing β D).comp D).IsInvertible)
include h

omit [FiniteDimensional ℝ T] in
/-- The projection kills the image. -/
theorem normalProj_image (a : T) : normalProj β D (D a) = 0 := by
  obtain ⟨M, hM⟩ := h
  show D a - D (((normalPairing β D).comp D).inverse (normalPairing β D (D a))) = 0
  rw [← hM, ContinuousLinearMap.inverse_equiv,
    show normalPairing β D (D a) = M a from (DFunLike.congr_fun hM a).symm]
  simp

omit [FiniteDimensional ℝ T] in
/-- The values of the projection are normal to the image. -/
theorem pairing_normalProj (w : E) : normalPairing β D (normalProj β D w) = 0 := by
  obtain ⟨M, hM⟩ := h
  show normalPairing β D (w - D (((normalPairing β D).comp D).inverse (normalPairing β D w))) = 0
  rw [map_sub, ← hM, ContinuousLinearMap.inverse_equiv, sub_eq_zero]
  exact (M.apply_symm_apply _).symm.trans (DFunLike.congr_fun hM _)

omit h [FiniteDimensional ℝ T] in
/-- The projection fixes the normals. -/
theorem normalProj_of_pairing_eq_zero {w : E} (hw : normalPairing β D w = 0) :
    normalProj β D w = w := by
  show w - D (((normalPairing β D).comp D).inverse (normalPairing β D w)) = w
  rw [hw]
  simp

omit h in
/-- The projection is smooth in the map where the pairing is invertible. -/
theorem contDiffOn_normalProj :
    ContDiffOn ℝ ∞ (normalProj (T := T) β)
      {D | ((normalPairing β D).comp D).IsInvertible} := by
  have hp : ContDiff ℝ ∞ (normalPairing (T := T) β) :=
    ((ContinuousLinearMap.compL ℝ T E ℝ).flip).contDiff.clm_comp contDiff_const
  intro D hD
  refine (contDiffAt_const.sub (contDiffAt_id.clm_comp
    (ContDiffAt.clm_comp ?_ hp.contDiffAt))).contDiffWithinAt
  exact ContDiffAt.comp (g := ContinuousLinearMap.inverse) D
    (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hD)
        (hp.clm_comp contDiff_id).contDiffAt

omit h in
/-- The maps with invertible pairing form an open set. -/
theorem isOpen_setOf_isInvertible_normalPairing :
    IsOpen {D : T →L[ℝ] E | ((normalPairing β D).comp D).IsInvertible} :=
  ContinuousLinearEquiv.isOpen.preimage (Continuous.clm_comp
    ((((ContinuousLinearMap.compL ℝ T E ℝ).flip).continuous).clm_comp continuous_const)
      continuous_id)

end Forms

variable [FiniteDimensional ℝ E] {n : ℕ} {S : Set (E × V)} {β : E →L[ℝ] E →L[ℝ] ℝ}

omit [NormedSpace ℝ V] in
/-- The derivative of a section at a point of the family spans the tangent space. -/
theorem span_tangentConeAt_eq_range {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] (hT : Module.finrank ℝ T = n) (hS : IsFibrewiseSubmanifold n S)
    {π : E →L[ℝ] T} {σ : T × V → E} {O : Set (T × V)} {W : Set (E × V)} (hW : IsOpen W)
    (hσ : IsSmoothAlongFibres σ O)
    (huniq : ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1) {q : E × V} (hqW : q ∈ W)
    (hq : q ∈ S) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) =
      LinearMap.range (fibreDeriv σ (π q.1, q.2)).toLinearMap := by
  obtain ⟨hO, -⟩ := huniq q hqW hq
  set D := fibreDeriv σ (π q.1, q.2)
  have hd : HasFDerivAt (fun e ↦ e - σ (π e, q.2)) (ContinuousLinearMap.id ℝ E - D.comp π) q.1 :=
    (hasFDerivAt_id q.1).sub ((hσ.hasFDerivAt hO).comp q.1 π.hasFDerivAt)
  have hle : LinearMap.ker (ContinuousLinearMap.id ℝ E - D.comp π).toLinearMap ≤
      LinearMap.range D.toLinearMap :=
    fun v hv ↦ ⟨π v, (sub_eq_zero.1 (show v - D (π v) = 0 from hv)).symm⟩
  have hn : Module.finrank ℝ (LinearMap.range D.toLinearMap) ≤ n :=
    (LinearMap.finrank_range_le _).trans hT.le
  refine Submodule.eq_of_le_of_finrank_le ?_ (hn.trans (hS.finrank_span_tangentConeAt hq).ge)
  rw [span_tangentConeAt_eq_ker hS hq (f := fun y ↦ y.1 - σ (π y.1, y.2)) hd
    (eventually_of_mem (hW.mem_nhds hqW) fun y hy hyS ↦ by simp [(huniq y hy hyS).2])
    ((Submodule.finrank_mono hle).trans hn)]
  exact hle

/-- Along a reparametrisation along which the family is smooth the section is jointly smooth. -/
theorem contDiffAt_section [FiniteDimensional ℝ V] {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [FiniteDimensional ℝ T] (hT : Module.finrank ℝ T = n)
    (hS : IsFibrewiseSubmanifold n S) {π : E →L[ℝ] T} {σ : T × V → E} {O : Set (T × V)}
    {W : Set (E × V)} (hO : IsOpen O) (hW : IsOpen W) (hσ : IsSmoothAlongFibres σ O)
    (hval : ∀ x ∈ O, (σ x, x.2) ∈ S ∧ π (σ x) = x.1)
    (huniq : ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1)
    {ψ : V → V} (hψ : ContDiff ℝ ∞ ψ)
    (hsm : IsSmoothFamilyOn n ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S) univ) {x : T × V}
    (hx : (x.1, ψ x.2) ∈ O) (hxW : (σ (x.1, ψ x.2), ψ x.2) ∈ W) :
    ContDiffAt ℝ ∞ (fun z : T × V ↦ σ (z.1, ψ z.2)) x := by
  set y₀ := σ (x.1, ψ x.2)
  obtain ⟨hy₀, hπy₀⟩ := hval _ hx
  obtain ⟨c, f, Wf, hWf, hpWf, hcn, hf, hsurj, hzero⟩ := hsm (y₀, x.2) hy₀ trivial
  have hfat : ContDiffAt ℝ ∞ f (y₀, x.2) := hf.contDiffAt (hWf.mem_nhds hpWf)
  set A := fderiv ℝ f (y₀, x.2)
  have hAd : HasFDerivAt (fun e ↦ f (e, x.2)) (A.comp (ContinuousLinearMap.inl ℝ E V)) y₀ :=
    HasFDerivAt.comp (g := f) y₀ (hfat.differentiableAt (by simp)).hasFDerivAt
      ((hasFDerivAt_id y₀).prodMk (hasFDerivAt_const x.2 y₀))
  have hker : Module.finrank ℝ
      (LinearMap.ker (A.comp (ContinuousLinearMap.inl ℝ E V)).toLinearMap) = n := by
    have hsur : Function.Surjective (A.comp (ContinuousLinearMap.inl ℝ E V)) := by
      have := hsurj _ hpWf
      rwa [show fibreDeriv f (y₀, x.2) = _ from hAd.fderiv] at this
    have h := LinearMap.finrank_range_add_finrank_ker
      (A.comp (ContinuousLinearMap.inl ℝ E V)).toLinearMap
    rw [LinearMap.range_eq_top.2 hsur, finrank_top, Module.finrank_fin_fun] at h
    omega
  let L : E × V →L[ℝ] (T × (Fin c → ℝ)) × V :=
    ((π.comp (ContinuousLinearMap.fst ℝ E V)).prod A).prod (ContinuousLinearMap.snd ℝ E V)
  have hLinj : Function.Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero L.toLinearMap).2 fun w h ↦ ?_
    obtain ⟨a, b⟩ := w
    obtain rfl : b = 0 := congrArg Prod.snd h
    have hπa : π a = 0 := congrArg (fun z ↦ z.1.1) h
    have hAa : A (a, 0) = 0 := congrArg (fun z ↦ z.1.2) h
    -- a vector killed by the equation is tangent, so an image of the derivative of the section
    have htan : a ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, ψ x.2) ∈ S} y₀) := by
      have h := span_tangentConeAt_eq_ker (S := (fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S)
        (hS.preimage hψ.continuous) (q := (y₀, x.2)) hy₀ hAd
        (eventually_of_mem (hWf.mem_nhds hpWf) fun z hz hzS ↦ (hzero z hz).1 hzS) hker.le
      exact h ▸ hAa
    rw [span_tangentConeAt_eq_range hT hS hW hσ huniq (q := (y₀, ψ x.2)) hxW hy₀] at htan
    obtain ⟨v, rfl⟩ := htan
    have hd : HasFDerivAt (fun z ↦ π (σ (z, ψ x.2))) (π.comp (fibreDeriv σ (x.1, ψ x.2))) x.1 :=
      π.hasFDerivAt.comp x.1 (hσ.hasFDerivAt hx)
    have hev : (fun z ↦ π (σ (z, ψ x.2))) =ᶠ[𝓝 x.1] id :=
      eventuallyEq_slice_of_eqOn (f := fun x : T × V ↦ π (σ x)) (f' := fun x ↦ x.1) hO
        (fun x hx ↦ (hval x hx).2) (q := (x.1, ψ x.2)) hx
    have hv := DFunLike.congr_fun ((hev.hasFDerivAt_iff.1 hd).unique (hasFDerivAt_id _)) v
    rw [show fibreDeriv σ (π y₀, ψ x.2) = fibreDeriv σ (x.1, ψ x.2) by rw [hπy₀]] at hπa ⊢
    obtain rfl : v = 0 := hv.symm.trans hπa
    exact Prod.ext (map_zero _) rfl
  let Le : (E × V) ≃L[ℝ] (T × (Fin c → ℝ)) × V :=
    (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hLinj (by
      simp only [Module.finrank_prod, Module.finrank_fin_fun, hT]
      omega)).toContinuousLinearEquiv
  let Θ : E × V → (T × (Fin c → ℝ)) × V := fun z ↦ ((π z.1, f z), z.2)
  have hΘ : ContDiffAt ℝ ∞ Θ (y₀, x.2) :=
    ((π.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk hfat).prodMk contDiffAt_snd
  have hΘd : HasFDerivAt Θ (Le : E × V →L[ℝ] _) (y₀, x.2) := by
    refine (((π.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk
      (hfat.differentiableAt (by simp)).hasFDerivAt).prodMk hasFDerivAt_snd).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun z ↦ rfl
  let G := hΘ.toOpenPartialHomeomorph Θ hΘd (by simp)
  have hsrc : (y₀, x.2) ∈ G.source := hΘ.mem_toOpenPartialHomeomorph_source hΘd (by simp)
  have himage : G (y₀, x.2) = ((x.1, 0), x.2) := by
    show Θ (y₀, x.2) = _
    simp only [Θ]
    rw [hπy₀, (hzero _ hpWf).1 hy₀]
  have hinv : ContDiffAt ℝ ∞ G.symm ((x.1, 0), x.2) := by
    rw [← himage]
    refine G.contDiffAt_symm (f₀' := Le) (G.map_source hsrc) ?_ ?_
    · rwa [G.left_inv hsrc]
    · rwa [G.left_inv hsrc]
  have hsmooth : ContDiffAt ℝ ∞ (fun z : T × V ↦ (G.symm ((z.1, 0), z.2)).1) x :=
    contDiffAt_fst.comp x (ContDiffAt.comp (g := fun w ↦ G.symm w) x hinv
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd))
  refine hsmooth.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun z : T × V ↦ (z.1, ψ z.2)) x :=
    (continuous_fst.prodMk (hψ.continuous.comp continuous_snd)).continuousAt
  filter_upwards [hc.eventually_mem (hO.mem_nhds hx),
    ((((hσ.continuousOn.continuousAt (hO.mem_nhds hx)).comp_of_eq hc rfl)).prodMk
      continuousAt_snd).eventually_mem ((G.open_source.inter hWf).mem_nhds ⟨hsrc, hpWf⟩)]
    with z hz hz'
  simp only [Function.comp_apply] at hz'
  have hGz : G (σ (z.1, ψ z.2), z.2) = ((z.1, 0), z.2) := by
    show Θ _ = _
    have h1 := (hval _ hz).2
    have h2 := (hzero (σ (z.1, ψ z.2), z.2) hz'.2).1 (hval _ hz).1
    simp only [Θ]
    rw [h1, h2]
  show σ (z.1, ψ z.2) = (G.symm ((z.1, 0), z.2)).1
  rw [← hGz, G.left_inv hz'.1]

/-- Near each point a fibrewise submanifold has normals with unique feet, smooth along fibres and
jointly smooth along every reparametrisation along which the family is smooth. -/
theorem exists_localNormalDefect [FiniteDimensional ℝ V] (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    (hS : IsFibrewiseSubmanifold n S) {p : E × V} (hp : p ∈ S) :
    ∃ (g : E × V → E) (W : Set (E × V)), IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres g W ∧
      (∀ q ∈ W, (q.1 - g q, q.2) ∈ S ∧ IsNormalAt β S (q.1 - g q, q.2) (g q)) ∧
      (∀ q ∈ W, ∀ y, (y, q.2) ∈ W → (y, q.2) ∈ S → IsNormalAt β S (y, q.2) (q.1 - y) →
        g q = q.1 - y) ∧
      ∀ ψ : V → V, ContDiff ℝ ∞ ψ →
        IsSmoothFamilyOn n ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S) univ →
        ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ x.2))
          ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' W) := by
  set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) with hT
  have hTn : Module.finrank ℝ T = n := hS.finrank_span_tangentConeAt hp
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  set π : E →L[ℝ] T := LinearMap.toContinuousLinearMap π₀
  obtain ⟨O, W₀, σ, hO, hW₀, hpW, hσ, hval, huniq⟩ :=
    hS.exists_graph hp hT π fun y ↦ DFunLike.congr_fun hπ₀ y
  have hright : ∀ y ∈ O, ∀ v, π (fibreDeriv σ y v) = v := fun y hy v ↦ by
    have h : HasFDerivAt (fun z ↦ π (σ (z, y.2))) (π.comp (fibreDeriv σ y)) y.1 :=
      π.hasFDerivAt.comp y.1 (hσ.hasFDerivAt hy)
    have hev : (fun z ↦ π (σ (z, y.2))) =ᶠ[𝓝 y.1] id :=
      eventuallyEq_slice_of_eqOn (f := fun x : T × V ↦ π (σ x)) (f' := fun x ↦ x.1) hO
        (fun x hx ↦ (hval x hx).2) hy
    exact DFunLike.congr_fun ((hev.hasFDerivAt_iff.1 h).unique (hasFDerivAt_id _)) v
  have hM : ∀ y ∈ O, ((normalPairing β (fibreDeriv σ y)).comp (fibreDeriv σ y)).IsInvertible :=
    fun y hy ↦ isInvertible_normalPairing hβ (Function.LeftInverse.injective (hright y hy))
  -- the point with a given component along the tangent space and a normal one
  let u : E × V → T × V := fun z ↦ (π z.1, z.2)
  let U : Set (E × V) := u ⁻¹' O
  have hU : IsOpen U := hO.preimage ((π.continuous.comp continuous_fst).prodMk continuous_snd)
  let h : E × V → E := fun z ↦
    σ (u z) + normalProj β (fibreDeriv σ (u z)) (z.1 - σ (u z))
  have hσu : IsSmoothAlongFibres (fun z : E × V ↦ σ (u z)) U := hσ.comp_right hO π
  have hNu : IsSmoothAlongFibres (fun z : E × V ↦ normalProj β (fibreDeriv σ (u z))) U :=
    (IsSmoothAlongFibres.of_contDiffOn_fst (P := V)
      (W := {D : T →L[ℝ] E | ((normalPairing β D).comp D).IsInvertible} ×ˢ univ)
      isOpen_setOf_isInvertible_normalPairing contDiffOn_normalProj fun z hz ↦ hz.1).comp
      ((hσ.fibreDeriv hO).comp_right hO π) hU
      (isOpen_setOf_isInvertible_normalPairing.prod isOpen_univ)
      fun z hz ↦ ⟨hM _ hz, trivial⟩
  have hdiff : IsSmoothAlongFibres (fun z : E × V ↦ z.1 - σ (u z)) U :=
    ((IsSmoothAlongFibres.of_contDiff (g := fun e : E ↦ e) contDiff_id).add
      (hσu.comp_left (-ContinuousLinearMap.id ℝ E))).congr hU fun z _ ↦ by simp [sub_eq_add_neg]
  have hh : IsSmoothAlongFibres h U :=
    hσu.add ((IsSmoothAlongFibres.of_contDiff (P := V) (U := univ)
      (g := fun x : (E →L[ℝ] E) × E ↦ x.1 x.2) (contDiff_fst.clm_apply contDiff_snd)).comp
        (isSmoothAlongFibres_iff_forall.2 fun k ↦
          (hNu.contDiffAlongFibres k).prodMk (hdiff.contDiffAlongFibres k))
        hU isOpen_univ fun _ _ ↦ trivial)
  obtain ⟨hpO, hσp⟩ := huniq p hpW hp
  set D := fibreDeriv σ (π p.1, p.2)
  have hd : HasFDerivAt (fun e ↦ h (e, p.2)) (D.comp π + normalProj β D) p.1 := by
    have h1 : HasFDerivAt (fun e ↦ σ (π e, p.2)) (D.comp π) p.1 :=
      (hσ.hasFDerivAt hpO).comp p.1 π.hasFDerivAt
    refine (h1.add ((hNu.hasFDerivAt (q := p) hpO).clm_apply
      ((hasFDerivAt_id p.1).sub h1))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [u, hσp, normalProj_image (hM _ hpO), D]
  have hinj : Function.Injective (D.comp π + normalProj β D).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have hv' : D (π v) + normalProj β D v = 0 := hv
    have h1 : π v = 0 := by
      obtain ⟨M, hM'⟩ := hM _ hpO
      refine M.injective (Eq.trans ?_ (map_zero M).symm)
      have := congrArg (normalPairing β D) hv'
      rw [map_add, pairing_normalProj (hM _ hpO), add_zero, map_zero] at this
      exact (DFunLike.congr_fun hM' (π v)).trans this
    rw [h1, map_zero, zero_add] at hv'
    have h2 : v = D (((normalPairing β D).comp D).inverse (normalPairing β D v)) :=
      sub_eq_zero.1 hv'
    have h3 := congrArg π h2
    rw [h1, hright _ hpO] at h3
    rw [h2, ← h3, map_zero]
  let A : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  obtain ⟨G, hpG, hGU, hG, hGs⟩ := hh.exists_openPartialHomeomorph hU (q := p) hpO A
    ((ContinuousLinearMap.ext fun v ↦ rfl).trans hd.fderiv.symm)
  have hGp : G p = p := by
    rw [hG p hpG]
    simp [h, u, hσp]
  have hsymm2 : ∀ q ∈ G.target, (G.symm q).2 = q.2 := fun q hq ↦ by
    have := (hG _ (G.map_target hq)).symm.trans (G.right_inv hq)
    exact (congrArg Prod.snd this :)
  have hsymm1 : ∀ q ∈ G.target,
      ((G.symm q).1, q.2) ∈ G.source ∧ h ((G.symm q).1, q.2) = q.1 := fun q hq ↦ by
    have he : G.symm q = ((G.symm q).1, q.2) := Prod.ext rfl (hsymm2 q hq)
    have := G.right_inv hq
    rw [hG _ (G.map_target hq), he] at this
    exact ⟨he ▸ G.map_target hq, (congrArg Prod.fst this :)⟩
  -- a neighbourhood in which the feet are unique
  let c : (E × V) × E → E × V :=
    fun x ↦ (x.1.1 - fibreDeriv σ (π x.2, x.1.2) (π (x.1.1 - x.2)), x.1.2)
  have hev : ∀ᶠ x in 𝓝 (p, p.1), (π x.2, x.1.2) ∈ O ∧ c x ∈ G.source ∧ (x.2, x.1.2) ∈ W₀ := by
    have h1 : Continuous fun x : (E × V) × E ↦ (π x.2, x.1.2) := by fun_prop
    refine (h1.continuousAt.eventually_mem (hO.mem_nhds hpO)).and (Eventually.and ?_ ?_)
    · refine ContinuousAt.eventually_mem (f := c) ?_
        (G.open_source.mem_nhds (by simpa [c] using hpG))
      refine (continuous_fst.fst.continuousAt.sub (ContinuousAt.clm_apply ?_ ?_)).prodMk
        continuous_fst.snd.continuousAt
      · exact ((hσ.fibreDeriv hO).continuousOn.continuousAt (hO.mem_nhds hpO)).comp_of_eq
          h1.continuousAt rfl
      · exact (π.continuous.comp (continuous_fst.fst.sub continuous_snd)).continuousAt
    · exact (continuous_snd.prodMk continuous_fst.snd).continuousAt.eventually_mem
        (hW₀.mem_nhds hpW)
  rw [nhds_prod_eq] at hev
  obtain ⟨P₁, hP₁, P₂, hP₂, hP⟩ := eventually_prod_iff.1 hev
  obtain ⟨A₁, hA₁, hA₁o, hpA₁⟩ := eventually_nhds_iff.1 hP₁
  obtain ⟨A₂, hA₂, hA₂o, hpA₂⟩ := eventually_nhds_iff.1 hP₂
  let W₁ : Set (E × V) := A₁ ∩ Prod.fst ⁻¹' A₂
  let g : E × V → E := fun q ↦ q.1 - σ (π (G.symm q).1, q.2)
  let foot : E × V → E × V := fun q ↦ (σ (π (G.symm q).1, q.2), q.2)
  have hdom : ∀ q ∈ G.target, (π (G.symm q).1, q.2) ∈ O := fun q hq ↦ by
    rw [← hsymm2 q hq]
    exact hGU (G.map_target hq)
  have hzc : IsSmoothAlongFibres (fun q : E × V ↦ σ (π (G.symm q).1, q.2)) G.target :=
    hσ.comp (hGs.comp_left π) G.open_target hO hdom
  let W : Set (E × V) := (G.target ∩ foot ⁻¹' W₁) ∩ W₁
  have hW₁ : IsOpen W₁ := hA₁o.inter (hA₂o.preimage continuous_fst)
  have hW : IsOpen W :=
    ((hzc.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage G.open_target
      hW₁).inter hW₁
  have hfoot : ∀ q ∈ W, ((σ (π (G.symm q).1, q.2), q.2) : E × V) ∈ W₀ := fun q hq ↦
    (hP (hA₁ q hq.2.1) (hA₂ _ hq.1.2.2)).2.2
  have hsymmp : G.symm p = p :=
    (congrArg G.symm hGp.symm).trans (G.left_inv hpG)
  refine ⟨g, W, hW, ⟨⟨hGp ▸ G.map_source hpG, ?_⟩, hpA₁, hpA₂⟩, ?_, fun q hq ↦ ?_,
    fun q hq y hyW hyS hn ↦ ?_, fun ψ hψ hsm x hx ↦ ?_⟩
  · show (σ (π (G.symm p).1, p.2), p.2) ∈ W₁
    rw [hsymmp, hσp]
    exact ⟨hpA₁, hpA₂⟩
  · refine IsSmoothAlongFibres.congr (((IsSmoothAlongFibres.of_contDiff (g := fun e : E ↦ e)
      contDiff_id).add (hzc.comp_left (-ContinuousLinearMap.id ℝ E))).mono
        fun q hq ↦ hq.1.1) hW fun q _ ↦ ?_
    simp [g, sub_eq_add_neg]
  · -- the foot is in the family and the value is normal there
    have hq' := hdom q hq.1.1
    obtain ⟨hmem, hπ'⟩ := hval _ hq'
    have hy : q.1 - g q = σ (π (G.symm q).1, q.2) := sub_sub_cancel _ _
    rw [hy]
    refine ⟨hmem, fun v hv ↦ ?_⟩
    rw [span_tangentConeAt_eq_range hTn hS hW₀ hσ huniq
      (q := (σ (π (G.symm q).1, q.2), q.2)) (hfoot q hq) hmem, hπ'] at hv
    obtain ⟨a, rfl⟩ := hv
    have hz := congrArg Prod.fst ((hG _ (G.map_target hq.1.1)).symm.trans (G.right_inv hq.1.1))
    have hgq : g q = normalProj β (fibreDeriv σ (π (G.symm q).1, q.2))
        ((G.symm q).1 - σ (π (G.symm q).1, q.2)) := by
      show q.1 - σ (π (G.symm q).1, q.2) = _
      rw [← show h (G.symm q) = q.1 from hz]
      simp [h, u, hsymm2 q hq.1.1]
    rw [hgq]
    exact DFunLike.congr_fun (pairing_normalProj (hM _ hq') _) a
  · -- another foot gives the same value
    obtain ⟨hyO, hcs, hyW₀⟩ := hP (hA₁ q hq.2.1) (hA₂ y hyW.2.2)
    obtain ⟨-, hσy⟩ := huniq (y, q.2) hyW₀ hyS
    have hpair : normalPairing β (fibreDeriv σ (π y, q.2)) (q.1 - y) = 0 :=
      ContinuousLinearMap.ext fun a ↦ hn _ (by
        rw [span_tangentConeAt_eq_range hTn hS hW₀ hσ huniq (q := (y, q.2)) hyW₀ hyS]
        exact ⟨a, rfl⟩)
    have hπc : π (q.1 - fibreDeriv σ (π y, q.2) (π (q.1 - y))) = π y := by
      rw [map_sub, hright _ hyO, map_sub, sub_sub_cancel]
    have hGc : G (c (q, y)) = q := by
      rw [hG _ hcs]
      refine Prod.ext ?_ rfl
      show σ (π (q.1 - fibreDeriv σ (π y, q.2) (π (q.1 - y))), q.2) +
        normalProj β (fibreDeriv σ (π (q.1 - fibreDeriv σ (π y, q.2) (π (q.1 - y))), q.2))
          (q.1 - fibreDeriv σ (π y, q.2) (π (q.1 - y)) -
            σ (π (q.1 - fibreDeriv σ (π y, q.2) (π (q.1 - y))), q.2)) = q.1
      rw [hπc, show σ (π y, q.2) = y from hσy, sub_right_comm, map_sub,
        normalProj_of_pairing_eq_zero hpair, normalProj_image (hM _ hyO), sub_zero]
      exact add_sub_cancel _ _
    have hsy : G.symm q = c (q, y) := (congrArg G.symm hGc.symm).trans (G.left_inv hcs)
    show q.1 - σ (π (G.symm q).1, q.2) = q.1 - y
    rw [hsy]
    show q.1 - σ (π (q.1 - fibreDeriv σ (π y, q.2) (π (q.1 - y))), q.2) = q.1 - y
    rw [hπc, show σ (π y, q.2) = y from hσy]
  · -- the inverse of the jointly smooth map is jointly smooth
    have hxG : (x.1, ψ x.2) ∈ G.target := hx.1.1
    set z := G.symm (x.1, ψ x.2)
    have hz2 : z.2 = ψ x.2 := hsymm2 _ hxG
    have hzs : (z.1, ψ x.2) ∈ G.source := (hsymm1 _ hxG).1
    have hzO : (π z.1, ψ x.2) ∈ O := hGU hzs
    have hs1 : ∀ a : T × V, (a.1, ψ a.2) ∈ O → (σ (a.1, ψ a.2), ψ a.2) ∈ W₀ →
        ContDiffAt ℝ ∞ (fun a : T × V ↦ σ (a.1, ψ a.2)) a :=
      fun a ha ha' ↦ contDiffAt_section hTn hS hO hW₀ hσ hval huniq hψ hsm ha ha'
    let pr : E × V → T × V := fun w ↦ (π w.1, w.2)
    have hpr : ContDiff ℝ ∞ pr := (π.contDiff.comp contDiff_fst).prodMk contDiff_snd
    let O' : Set (T × V) := {a | (a.1, ψ a.2) ∈ O ∧ (σ (a.1, ψ a.2), ψ a.2) ∈ W₀}
    have hO' : IsOpen O' := by
      have hc : Continuous fun a : T × V ↦ (a.1, ψ a.2) :=
        continuous_fst.prodMk (hψ.continuous.comp continuous_snd)
      exact ((hσ.continuousOn.comp hc.continuousOn fun a ha ↦ ha).prodMk
        (hψ.continuous.comp continuous_snd).continuousOn).isOpen_inter_preimage
          (hO.preimage hc) hW₀
    have hsec : ContDiffOn ℝ ∞ (fun a : T × V ↦ σ (a.1, ψ a.2)) O' :=
      fun a ha ↦ (hs1 a ha.1 ha.2).contDiffWithinAt
    have hsecd : ContDiffOn ℝ ∞ (fun a : T × V ↦ fibreDeriv σ (a.1, ψ a.2)) O' := by
      refine (((hsec.fderiv_of_isOpen hO' (by simp)).clm_comp
        (contDiffOn_const (c := ContinuousLinearMap.inl ℝ T V))).congr fun a ha ↦ ?_)
      exact (HasFDerivAt.comp (g := fun b : T × V ↦ σ (b.1, ψ b.2)) (f := fun e ↦ (e, a.2)) a.1
        ((hs1 a ha.1 ha.2).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_left a.1 a.2)).fderiv
    have hzO' : pr (z.1, x.2) ∈ O' := ⟨hzO, hfoot _ hx⟩
    let K : E × V → E × V := fun w ↦ (σ (π w.1, ψ w.2) +
      normalProj β (fibreDeriv σ (π w.1, ψ w.2)) (w.1 - σ (π w.1, ψ w.2)), w.2)
    have hK : ContDiffAt ℝ ∞ K (z.1, x.2) := by
      have h1 : ContDiffAt ℝ ∞ (fun w : E × V ↦ σ (π w.1, ψ w.2)) (z.1, x.2) :=
        (hsec.contDiffAt (hO'.mem_nhds hzO')).comp (z.1, x.2) hpr.contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun w : E × V ↦ fibreDeriv σ (π w.1, ψ w.2)) (z.1, x.2) :=
        (hsecd.contDiffAt (hO'.mem_nhds hzO')).comp (z.1, x.2) hpr.contDiffAt
      exact (h1.add (((contDiffOn_normalProj.contDiffAt
        (isOpen_setOf_isInvertible_normalPairing.mem_nhds (hM _ hzO))).comp (z.1, x.2) h2).clm_apply
          (contDiffAt_fst.sub h1))).prodMk contDiffAt_snd
    -- its derivative is invertible, as that along the fibre is
    have hinv : Function.Injective (fibreDeriv h (z.1, ψ x.2)) := by
      have h1 : HasFDerivAt (fun e ↦ h (e, ψ x.2)) (fibreDeriv h (z.1, ψ x.2)) z.1 :=
        hh.hasFDerivAt (q := (z.1, ψ x.2)) hzO
      have hz1 : h (z.1, ψ x.2) = x.1 := (hsymm1 _ hxG).2
      have h2 : HasFDerivAt (fun e ↦ (G.symm (e, ψ x.2)).1)
          (fibreDeriv (fun q ↦ (G.symm q).1) (x.1, ψ x.2)) (h (z.1, ψ x.2)) :=
        hz1 ▸ hGs.hasFDerivAt hxG
      have hev : (fun e ↦ (G.symm (h (e, ψ x.2), ψ x.2)).1) =ᶠ[𝓝 z.1] id :=
        eventually_of_mem
          ((G.open_source.preimage (Continuous.prodMk_left (ψ x.2))).mem_nhds hzs) fun e he ↦ by
          show (G.symm (h (e, ψ x.2), ψ x.2)).1 = e
          rw [← hG (e, ψ x.2) he, G.left_inv he]
      have h3 : HasFDerivAt (fun e ↦ (G.symm (h (e, ψ x.2), ψ x.2)).1) _ z.1 :=
        HasFDerivAt.comp (g := fun e ↦ (G.symm (e, ψ x.2)).1) (f := fun e ↦ h (e, ψ x.2)) z.1 h2 h1
      have hid := (hev.hasFDerivAt_iff.1 h3).unique (hasFDerivAt_id _)
      exact Function.LeftInverse.injective fun v ↦ DFunLike.congr_fun hid v
    have hKinj : Function.Injective (fderiv ℝ K (z.1, x.2)).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
      have hd := (hK.differentiableAt (by simp)).hasFDerivAt
      have h2 := (hasFDerivAt_snd.comp (z.1, x.2) hd).unique hasFDerivAt_snd
      have hw2 : w.2 = 0 := by
        have := DFunLike.congr_fun h2 w
        simpa [show fderiv ℝ K (z.1, x.2) w = 0 from hw] using this.symm
      have hd1 : HasFDerivAt (fun e ↦ (K (e, x.2)).1) _ z.1 :=
        hasFDerivAt_fst.comp z.1 (HasFDerivAt.comp (g := K) z.1 hd
          (hasFDerivAt_prodMk_left z.1 x.2))
      have h1 := hd1.unique (hh.hasFDerivAt (q := (z.1, ψ x.2)) hzO)
      have hw1 : w.1 = 0 := hinv (((DFunLike.congr_fun h1 w.1).symm.trans (by
        show (fderiv ℝ K (z.1, x.2) (w.1, 0)).1 = 0
        rw [show (w.1, (0 : V)) = w from Prod.ext rfl hw2.symm,
          show fderiv ℝ K (z.1, x.2) w = 0 from hw]
        rfl)).trans (map_zero _).symm)
      exact Prod.ext hw1 hw2
    let Ke : (E × V) ≃L[ℝ] E × V :=
      (LinearEquiv.ofInjectiveEndo _ hKinj).toContinuousLinearEquiv
    have hKd : HasFDerivAt K (Ke : E × V →L[ℝ] E × V) (z.1, x.2) :=
      (hK.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ rfl)
    let H := hK.toOpenPartialHomeomorph K hKd (by simp)
    have hzH : (z.1, x.2) ∈ H.source := hK.mem_toOpenPartialHomeomorph_source hKd (by simp)
    have hHz : H (z.1, x.2) = x := by
      exact Prod.ext (hsymm1 _ hxG).2 rfl
    have hHinv : ContDiffAt ℝ ∞ H.symm x := by
      rw [← hHz]
      refine H.contDiffAt_symm (f₀' := Ke) (H.map_source hzH) ?_ ?_
      · rwa [H.left_inv hzH]
      · rwa [H.left_inv hzH]
    have hsymmx : H.symm x = (z.1, x.2) := (congrArg H.symm hHz.symm).trans (H.left_inv hzH)
    have hσH : ContDiffAt ℝ ∞ (fun a : T × V ↦ σ (a.1, ψ a.2)) (π (H.symm x).1, x.2) := by
      rw [hsymmx]
      exact hsec.contDiffAt (hO'.mem_nhds hzO')
    refine ((contDiffAt_fst.sub (ContDiffAt.comp (f := fun y : E × V ↦ (π (H.symm y).1, y.2))
      (g := fun a : T × V ↦ σ (a.1, ψ a.2)) x hσH ?_)).congr_of_eventuallyEq ?_).contDiffWithinAt
        (f := fun x : E × V ↦ g (x.1, ψ x.2))
    · exact (π.contDiff.contDiffAt.comp x (contDiffAt_fst.comp x hHinv)).prodMk contDiffAt_snd
    · have hc : ContinuousAt (fun y : E × V ↦ (y.1, ψ y.2)) x :=
        (continuous_fst.prodMk (hψ.continuous.comp continuous_snd)).continuousAt
      have hc' : ContinuousAt (fun y : E × V ↦ ((G.symm (y.1, ψ y.2)).1, y.2)) x :=
        ((continuous_fst.continuousAt).comp
          ((G.continuousAt_symm hxG).comp_of_eq hc rfl)).prodMk continuousAt_snd
      filter_upwards [hc.eventually_mem (G.open_target.mem_nhds hxG),
        hc'.eventually_mem (H.open_source.mem_nhds hzH)] with y hy hy'
      have hHy : H ((G.symm (y.1, ψ y.2)).1, y.2) = y := Prod.ext (hsymm1 _ hy).2 rfl
      show y.1 - σ (π (G.symm (y.1, ψ y.2)).1, ψ y.2) = y.1 - σ (π (H.symm y).1, ψ y.2)
      rw [show H.symm y = ((G.symm (y.1, ψ y.2)).1, y.2) from
        (congrArg H.symm hHy.symm).trans (H.left_inv hy')]

namespace IsNormalDefect

variable {g g' : E × V → E} {W W' S' : Set (E × V)}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ V] in
/-- At a point of the family the foot is the point. -/
theorem tendsto_foot (h : IsNormalDefect β S g W) {p : E × V} (hp : p ∈ S) :
    Tendsto (fun q : E × V ↦ (q.1 - g q, q.2)) (𝓝 p) (𝓝 p) := by
  have hc : ContinuousAt (fun q : E × V ↦ (q.1 - g q, q.2)) p :=
    (continuousAt_fst.sub (h.isSmoothAlongFibres.continuousOn.continuousAt
      (h.isOpen.mem_nhds (h.subset hp)))).prodMk continuousAt_snd
  rwa [ContinuousAt, h.eq_zero p hp, sub_zero] at hc

/-- Normal defects of families which agree near a point agree near it. -/
theorem eventuallyEq [FiniteDimensional ℝ V] (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    (hS : IsFibrewiseSubmanifold n S) (h : IsNormalDefect β S g W)
    (h' : IsNormalDefect β S' g' W') {p : E × V} (hp : p ∈ S)
    (hSS' : ∀ᶠ q in 𝓝 p, (q ∈ S' ↔ q ∈ S)) : g' =ᶠ[𝓝 p] g := by
  obtain ⟨g₀, W₀, hW₀, hpW₀, -, -, huniq, -⟩ := exists_localNormalDefect hβ hS hp
  have hp' : p ∈ S' := hSS'.self_of_nhds.2 hp
  filter_upwards [hW₀.mem_nhds hpW₀, h.isOpen.mem_nhds (h.subset hp),
    h'.isOpen.mem_nhds (h'.subset hp'), (h.tendsto_foot hp).eventually (hW₀.mem_nhds hpW₀),
    (h'.tendsto_foot hp').eventually (hW₀.mem_nhds hpW₀),
    (h'.tendsto_foot hp').eventually hSS'.eventually_nhds] with q hq hqW hqW' hf hf' hev
  have hn : IsNormalAt β S (q.1 - g' q, q.2) (g' q) := fun v hv ↦ by
    refine h'.isNormalAt q hqW' v ?_
    have he : {e | (e, q.2) ∈ S'} =ᶠ[𝓝 (q.1 - g' q)] {e | (e, q.2) ∈ S} :=
      eventuallyEq_set.2
        ((Continuous.prodMk_left q.2).continuousAt.eventually hev)
    rw [tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 he)]
    exact hv
  have h1 := huniq q hq _ hf (h.foot_mem q hqW) (by rw [sub_sub_cancel]; exact h.isNormalAt q hqW)
  have h2 := huniq q hq _ hf' (hev.self_of_nhds.1 (h'.foot_mem q hqW')) (by
    rw [sub_sub_cancel]; exact hn)
  rw [sub_sub_cancel] at h1 h2
  exact h2.symm.trans h1

omit [FiniteDimensional ℝ E] [NormedSpace ℝ V] in
/-- On the family the derivative of a normal defect is a projection with the tangent space as
kernel. -/
theorem fibreDeriv_spec (h : IsNormalDefect β S g W) {q : E × V} (hq : q ∈ S) :
    IsIdempotentElem (fibreDeriv g q) ∧ LinearMap.ker (fibreDeriv g q).toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) := by
  set A := fibreDeriv g q
  set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)
  have hA : HasFDerivAt (fun e ↦ g (e, q.2)) A q.1 :=
    h.isSmoothAlongFibres.hasFDerivAt (h.subset hq)
  have hle : T ≤ LinearMap.ker A.toLinearMap := Submodule.span_le.2 fun v hv ↦ by
    refine tangentConeAt_subset_zero ?_ (hA.hasFDerivWithinAt.mapsTo_tangent_cone hv)
    intro hacc
    obtain ⟨z, ⟨-, ⟨e, he, rfl⟩⟩, hne⟩ := accPt_iff_nhds.1 hacc univ univ_mem
    exact hne ((h.eq_zero (e, q.2) he).trans (h.eq_zero q hq).symm)
  have hrange : ∀ v, v - A v ∈ T := fun v ↦ by
    have hd : HasFDerivAt (fun e ↦ e - g (e, q.2)) (ContinuousLinearMap.id ℝ E - A) q.1 :=
      (hasFDerivAt_id q.1).sub hA
    let N : Set E := {e | (e, q.2) ∈ W}
    have hN : N ∈ 𝓝 q.1 :=
      (h.isOpen.preimage (Continuous.prodMk_left q.2)).mem_nhds (h.subset hq)
    have hv : v ∈ tangentConeAt ℝ N q.1 := by
      rw [← univ_inter N, tangentConeAt_inter_nhds hN, tangentConeAt_univ]
      trivial
    have := hd.hasFDerivWithinAt.mapsTo_tangent_cone hv
    rw [show g (q.1, q.2) = 0 from h.eq_zero q hq, sub_zero] at this
    exact Submodule.subset_span (tangentConeAt_mono
      (by rintro _ ⟨e, he, rfl⟩; exact h.foot_mem (e, q.2) he) this)
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, le_antisymm (fun v hv ↦ ?_) hle⟩
  · have h0 : A (v - A v) = 0 := hle (hrange v)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  · have := hrange v
    rwa [show A v = 0 from hv, sub_zero] at this

end IsNormalDefect

/-- A fibrewise submanifold has a normal defect, which is jointly smooth along every
reparametrisation along which the family is smooth. -/
theorem exists_normalDefect [FiniteDimensional ℝ V] (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    (hS : IsFibrewiseSubmanifold n S) :
    ∃ (g : E × V → E) (W : Set (E × V)), IsNormalDefect β S g W ∧
      ∀ ψ : V → V, ContDiff ℝ ∞ ψ →
        IsSmoothFamilyOn n ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S) univ →
        ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ x.2))
          ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' W) := by
  classical
  choose g W hW hpW hg hfoot huniq hgψ using
    fun p : S ↦ exists_localNormalDefect hβ hS p.2
  let M : Set (E × V) := ⋃ p : S, W p
  have hM : IsOpen M := isOpen_iUnion hW
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hM W hW Subset.rfl
  let G : E × V → E := fun y ↦ ∑ᶠ i, ρ i y • g i y
  have hzero : ∀ i, ∀ q ∈ W i, q ∈ S → g i q = 0 := fun i q hq hqS ↦ by
    have := huniq i q hq q.1 hq hqS fun v _ ↦ by simp
    rwa [sub_self] at this
  have hnear : ∀ p : S, ∀ᶠ q in 𝓝 (p : E × V), q ∈ W p ∧ q ∈ M ∧ G q = g p q := by
    intro p
    have hpM : (p : E × V) ∈ M := mem_iUnion.2 ⟨p, hpW p⟩
    obtain ⟨t, N, hN, hpN, hNM, hNW, hsum, heq⟩ := hρ.exists_eqOn_sum g hpM
    have hall : ∀ᶠ q in 𝓝 (p : E × V), ∀ i ∈ t, g i q = g p q := by
      refine (eventually_all_finset t).2 fun i hi ↦ ?_
      have hc : ContinuousAt (fun q : E × V ↦ (q.1 - g i q, q.2)) p :=
        (continuousAt_fst.sub ((hg i).continuousOn.continuousAt
          ((hW i).mem_nhds (hNW i hi hpN)))).prodMk continuousAt_snd
      have hcp : ((p : E × V).1 - g i p, (p : E × V).2) = (p : E × V) := by
        rw [hzero i p (hNW i hi hpN) p.2, sub_zero]
      have hev : ∀ᶠ q in 𝓝 (p : E × V), (q.1 - g i q, q.2) ∈ W p :=
        hc.eventually_mem ((hW p).mem_nhds (hcp.symm ▸ hpW p))
      filter_upwards [(hW p).mem_nhds (hpW p), hN.mem_nhds hpN, hev] with q hq hqN hq'
      have h := huniq p q hq _ hq' (hfoot i q (hNW i hi hqN)).1
        (by rw [sub_sub_cancel]; exact (hfoot i q (hNW i hi hqN)).2)
      rw [sub_sub_cancel] at h
      exact h.symm
    filter_upwards [(hW p).mem_nhds (hpW p), hN.mem_nhds hpN, hall] with q hq hqN hqt
    refine ⟨hq, hNM hqN, ?_⟩
    refine (show G q = _ from heq hqN).trans ?_
    show ∑ i ∈ t, ρ i q • g i q = g p q
    rw [Finset.sum_congr rfl fun i hi ↦ show ρ i q • g i q = ρ i q • g p q by rw [hqt i hi],
      ← Finset.sum_smul, hsum q hqN, one_smul]
  let W' : Set (E × V) := interior
    {q | q ∈ M ∧ (q.1 - G q, q.2) ∈ S ∧ IsNormalAt β S (q.1 - G q, q.2) (G q)}
  refine ⟨G, W', ⟨isOpen_interior, fun p hp ↦ mem_interior_iff_mem_nhds.2 ?_,
    (hρ.isSmoothAlongFibres_glue hg).mono fun q hq ↦ (interior_subset hq).1, fun p hp ↦ ?_,
    fun q hq ↦ (interior_subset hq).2.1, fun q hq ↦ (interior_subset hq).2.2⟩,
    fun ψ hψ hsm x hx ↦ ?_⟩
  · filter_upwards [hnear ⟨p, hp⟩] with q hq
    refine ⟨hq.2.1, ?_⟩
    rw [hq.2.2]
    exact hfoot ⟨p, hp⟩ q hq.1
  · obtain ⟨h1, -, h2⟩ := (hnear ⟨p, hp⟩).self_of_nhds
    exact h2.trans (hzero ⟨p, hp⟩ p h1 hp)
  · obtain ⟨t, N, hN, hxN, hNM, hNW, -, heq⟩ := hρ.exists_eqOn_sum g (interior_subset hx).1
    let Ψ : E × V → E × V := fun z ↦ (z.1, ψ z.2)
    have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk (hψ.comp contDiff_snd)
    refine (ContDiffAt.congr_of_eventuallyEq
      (f := fun z ↦ ∑ i ∈ t, ρ i (Ψ z) • g i (Ψ z)) ?_ ?_).contDiffWithinAt
    · refine ContDiffAt.sum fun i hi ↦ ContDiffAt.smul ?_ ?_
      · exact ((((hρ.contDiffOn i).mono hNM).contDiffAt (hN.mem_nhds hxN))).comp x hΨ.contDiffAt
      · exact (hgψ i ψ hψ hsm).contDiffAt
          (((hW i).preimage hΨ.continuous).mem_nhds (hNW i hi hxN))
    · exact eventually_of_mem ((hN.preimage hΨ.continuous).mem_nhds hxN) fun z hz ↦ heq hz

end CobordismSingularities.Product
