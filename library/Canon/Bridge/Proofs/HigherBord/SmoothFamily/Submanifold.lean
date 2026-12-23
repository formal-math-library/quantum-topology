import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Bordism.Higher.VerticalSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse

/-!
# Smooth families over extended simplices are fibrewise submanifolds

A subset of `ℝ^r × ℝ^d × |Δ^l|_e` which is a submanifold of dimension `n + l` submersed onto the
extended simplex is, as a subset of the trivial bundle with fibre `ℝ^r × ℝ^d`, a fibrewise
`n`-dimensional submanifold, whose tangent spaces along the fibres are the vertical spaces.

## Main results

* `HigherBord.isFibrewiseSubmanifold_of_submersion`
* `HigherBord.span_tangentConeAt_eq_verticalSpace`
-/

open Set Filter
open scoped ContDiff Topology

namespace HigherBord

open Canon.Bordism

variable {r d l n : ℕ}

/-- A smooth map on a product, evaluated at a continuous function of the parameter, is smooth
along fibres. -/
theorem isSmoothAlongFibres_of_contDiff_prod {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Type} [TopologicalSpace P] {g : E × V → G} (hg : ContDiff ℝ ∞ g) {φ : P → V}
    (hφ : Continuous φ) : IsSmoothAlongFibres (fun q : E × P ↦ g (q.1, φ q.2)) univ := by
  refine isSmoothAlongFibres_iff_forall.2 fun k ↦ ?_
  induction k generalizing G with
  | zero =>
    exact (IsContDiffAlongFibres.zero_iff isOpen_univ).2
      (hg.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd))).continuousOn
  | succ k ih =>
    have hd : ∀ q : E × P, HasFDerivAt (fun e ↦ g (e, φ q.2))
        ((fderiv ℝ g (q.1, φ q.2)).comp (ContinuousLinearMap.inl ℝ E V)) q.1 := fun q ↦
      ((hg.differentiable (by simp)) _).hasFDerivAt.comp q.1
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (φ q.2) q.1))
    refine (IsContDiffAlongFibres.succ_iff isOpen_univ).2
      ⟨(hg.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd))).continuousOn,
        fun q _ ↦ (hd q).differentiableAt, ?_⟩
    have hg' : ContDiff ℝ ∞ fun a ↦ (fderiv ℝ g a).comp (ContinuousLinearMap.inl ℝ E V) :=
      (hg.fderiv_right (by simp)).clm_comp contDiff_const
    exact (ih hg').congr isOpen_univ fun q _ ↦ (hd q).fderiv

/-- The simplex coordinates of a point, moved to the directions of the simplex along the vertex
`0`. -/
noncomputable def simplexShift (l : ℕ) : (Fin (l + 1) → ℝ) →L[ℝ] simplexDirection l :=
  LinearMap.toContinuousLinearMap
    (LinearMap.codRestrict (simplexDirection l)
      (LinearMap.id - (LinearMap.single ℝ (fun _ ↦ ℝ) 0).comp
        (∑ i : Fin (l + 1), LinearMap.proj i))
      fun s ↦ by simp [mem_simplexDirection, Finset.sum_sub_distrib])

theorem simplexShift_coe (s : Fin (l + 1) → ℝ) :
    (simplexShift l s : Fin (l + 1) → ℝ) = s - Pi.single 0 (∑ i, s i) := by
  simp [simplexShift]

/-- A point of the extended simplex is determined by its shift. -/
theorem eq_of_simplexShift_eq {s s' : Fin (l + 1) → ℝ} (hs : ∑ i, s i = 1) (hs' : ∑ i, s' i = 1)
    (h : simplexShift l s = simplexShift l s') : s = s' := by
  have := congrArg Subtype.val h
  rw [simplexShift_coe, simplexShift_coe, hs, hs'] at this
  simpa using this

/-- The inclusion of `ℝ^r × ℝ^d` as the vectors with vanishing simplex coordinates. -/
noncomputable def fibreIncl (r d l : ℕ) : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] Ambient r d l :=
  (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin d → ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)).prod 0)

@[simp]
theorem fibreIncl_apply (e : (Fin r → ℝ) × (Fin d → ℝ)) :
    fibreIncl r d l e = (e.1, e.2, 0) := rfl

/-- The components in `ℝ^r × ℝ^d`. -/
noncomputable def fibrePart (r d l : ℕ) : Ambient r d l →L[ℝ] ((Fin r → ℝ) × (Fin d → ℝ)) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp]
theorem fibrePart_apply (a : Ambient r d l) : fibrePart r d l a = (a.1, a.2.1) := rfl

/-- A family regarded as a subset of the trivial bundle with fibre `ℝ^r × ℝ^d`. -/
def bundleSet (M : Set (Total r d l)) : Set (((Fin r → ℝ) × (Fin d → ℝ)) × ExtSimplex l) :=
  {q | (q.1.1, q.1.2, q.2) ∈ M}

/-- The derivative of a local equation along the fibres. -/
noncomputable def fibreEquation {c : ℕ} (F : Ambient r d l → Fin c → ℝ) (a : Ambient r d l) :
    ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin c → ℝ) :=
  (fderiv ℝ F a).comp (fibreIncl r d l)

/-- The straightening of a family near one of its points: a local diffeomorphism over the
parameters, with derivative the identity along the fibre at the point, carrying the family onto
the kernel of the derivative of a local equation along the fibre, a space of dimension `n`. -/
theorem exists_straightening {M : Set (Total r d l)} {x : Total r d l} (hx : x ∈ M)
    (h : IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l) (simplexDirection l)
      x.toAmbient) :
    ∃ (T : Submodule ℝ ((Fin r → ℝ) × (Fin d → ℝ)))
      (Φ : OpenPartialHomeomorph (((Fin r → ℝ) × (Fin d → ℝ)) × ExtSimplex l)
        (((Fin r → ℝ) × (Fin d → ℝ)) × ExtSimplex l)),
      Module.finrank ℝ T = n ∧ T = verticalSpace M x ∧ ((x.1, x.2.1), x.2.2) ∈ Φ.source ∧
      (∀ q ∈ Φ.source, (Φ q).2 = q.2) ∧
      IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source ∧
      IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target ∧
      fibreDeriv (fun q ↦ (Φ q).1) ((x.1, x.2.1), x.2.2) = ContinuousLinearMap.id ℝ _ ∧
      ∀ q ∈ Φ.source, (q ∈ bundleSet M ↔ (Φ q).1 ∈ T) := by
  obtain ⟨-, c, F, hc, hF, -, hsub⟩ := h
  have hxA : x.toAmbient ∈ Total.toAmbient '' M := mem_image_of_mem _ hx
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := id hF
  set a₀ := x.toAmbient with ha₀
  set DF := fderiv ℝ F a₀ with hDF
  set A := fibreEquation F a₀ with hA
  set T : Submodule ℝ ((Fin r → ℝ) × (Fin d → ℝ)) := LinearMap.ker A.toLinearMap with hT
  -- membership in `M` near the point, through the equation
  have hmemU : ∀ a ∈ U, a ∈ Total.toAmbient '' M ↔ F a = 0 := by
    intro a ha
    constructor
    · intro haM
      exact (hMU ▸ (⟨haM, ha⟩ : a ∈ Total.toAmbient '' M ∩ U) : a ∈ F ⁻¹' {0} ∩ U).1
    · intro h0
      exact (hMU.symm ▸ (⟨h0, ha⟩ : a ∈ F ⁻¹' {0} ∩ U) : a ∈ Total.toAmbient '' M ∩ U).1
  -- the kernel of the derivative lies over the directions of the simplex
  have hkerdir : ∀ v, DF v = 0 → v.2.2 ∈ simplexDirection l := by
    intro v hv
    obtain ⟨γ, hγ, -, hγM⟩ := hF.exists_curve hxA hv
    have hsum : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ i, (γ t).2.2 i = 1 := by
      filter_upwards [hγM] with t ht
      obtain ⟨y, -, hy⟩ := ht
      rw [← hy]
      exact y.2.2.2
    let σ : Ambient r d l →L[ℝ] ℝ := ∑ i : Fin (l + 1), (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) _))
    have hσ : ∀ a, σ a = ∑ i, a.2.2 i := fun a ↦ by simp [σ]
    have h1 := σ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    have h2 : HasDerivAt (σ ∘ γ) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (hsum.mono fun t ht ↦ (hσ _).trans ht)
    rw [mem_simplexDirection, ← hσ]
    exact h1.unique h2
  -- the dimension of `T`
  let K : Submodule ℝ (Ambient r d l) := LinearMap.ker DF.toLinearMap
  let q₂ : K →ₗ[ℝ] (Fin (l + 1) → ℝ) := (simplexProj r d l).comp K.subtype
  have hK : Module.finrank ℝ K = n + l := by
    have := LinearMap.finrank_range_add_finrank_ker DF.toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at this
    show Module.finrank ℝ (LinearMap.ker DF.toLinearMap) = n + l
    omega
  have hq₂ : LinearMap.range q₂ = simplexDirection l := by
    refine le_antisymm ?_ fun w hw ↦ ?_
    · rintro _ ⟨v, rfl⟩
      exact hkerdir v.1 v.2
    · obtain ⟨e, he, hew⟩ := hsub w hw
      exact ⟨⟨e, he⟩, hew⟩
  let eT : T ≃ₗ[ℝ] LinearMap.ker q₂ :=
    { toFun := fun v ↦ ⟨⟨fibreIncl r d l v.1, v.2⟩, rfl⟩
      map_add' := fun u v ↦ Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun a v ↦ Subtype.ext (Subtype.ext (map_smul _ _ _))
      invFun := fun v ↦ ⟨fibrePart r d l v.1.1, by
        show DF (fibreIncl r d l (fibrePart r d l v.1.1)) = 0
        have hv : v.1.1.2.2 = 0 := v.2
        have : fibreIncl r d l (fibrePart r d l v.1.1) = v.1.1 := by simp [← hv]
        rw [this]
        exact v.1.2⟩
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ by
        have hv : v.1.1.2.2 = 0 := v.2
        exact Subtype.ext (Subtype.ext (by simp [← hv])) }
  have hTn : Module.finrank ℝ T = n := by
    have := LinearMap.finrank_range_add_finrank_ker q₂
    rw [hq₂, finrank_simplexDirection_eq, hK, ← eT.finrank_eq] at this
    omega
  -- `T` is the vertical space
  have hTvert : T = verticalSpace M x := by
    rw [verticalSpace, tangentSpace_eq_ker hF hxA]
    rfl
  -- a partial inverse `R` of `A`
  obtain ⟨s, hs⟩ := A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    A.toLinearMap.range_rangeRestrict
  obtain ⟨pr, hpr⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.range A.toLinearMap).subtype (Submodule.ker_subtype _)
  let R : (Fin c → ℝ) →L[ℝ] ((Fin r → ℝ) × (Fin d → ℝ)) :=
    LinearMap.toContinuousLinearMap (s.comp pr)
  have hAR : ∀ v, A (R v) = (pr v : Fin c → ℝ) := fun v ↦
    congrArg Subtype.val (LinearMap.congr_fun hs (pr v))
  have hARA : ∀ e, A (R (A e)) = A e := fun e ↦ by
    rw [hAR]
    exact congrArg Subtype.val (LinearMap.congr_fun hpr ⟨A e, LinearMap.mem_range_self _ e⟩)
  have hR0 : ∀ v, A (R v) = 0 → R v = 0 := fun v hv ↦ by
    rw [hAR] at hv
    have : pr v = 0 := Subtype.ext hv
    show s (pr v) = 0
    rw [this, map_zero]
  -- the straightening map
  let π : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin r → ℝ) × (Fin d → ℝ)) :=
    ContinuousLinearMap.id ℝ _ - R.comp A
  have hπT : ∀ e, π e ∈ T := fun e ↦ by
    show A (π e) = 0
    simp [π, hARA]
  have hπid : ∀ v ∈ T, π v = v := fun v hv ↦ by
    have : A v = 0 := hv
    simp [π, this]
  let h : ((Fin r → ℝ) × (Fin d → ℝ)) × ExtSimplex l → (Fin r → ℝ) × (Fin d → ℝ) :=
    fun q ↦ π q.1 + R (F (q.1.1, q.1.2, q.2.1))
  have hh : IsSmoothAlongFibres h univ :=
    isSmoothAlongFibres_of_contDiff_prod
      (g := fun a : ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ) ↦
        π a.1 + R (F (a.1.1, a.1.2, a.2)))
      ((π.contDiff.comp contDiff_fst).add (R.contDiff.comp (hFs.comp
        ((contDiff_fst.comp contDiff_fst).prodMk
          ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))))
      continuous_subtype_val
  set p₀ : ((Fin r → ℝ) × (Fin d → ℝ)) × ExtSimplex l := ((x.1, x.2.1), x.2.2) with hp₀
  have hderiv : fibreDeriv h p₀ = ContinuousLinearMap.id ℝ _ := by
    have hin : HasFDerivAt (fun e : (Fin r → ℝ) × (Fin d → ℝ) ↦
        ((e.1, e.2, x.2.2.1) : Ambient r d l)) (fibreIncl r d l) (x.1, x.2.1) :=
      (hasFDerivAt_fst).prodMk ((hasFDerivAt_snd).prodMk (hasFDerivAt_const _ _))
    have h1 : HasFDerivAt (fun e ↦ h (e, x.2.2)) (π + R.comp A) (x.1, x.2.1) :=
      π.hasFDerivAt.add (R.hasFDerivAt.comp _
        (HasFDerivAt.comp (g := F) (f := fun e : (Fin r → ℝ) × (Fin d → ℝ) ↦
          ((e.1, e.2, x.2.2.1) : Ambient r d l)) (x.1, x.2.1)
          ((hFs.differentiable (by simp)) a₀).hasFDerivAt hin))
    exact h1.fderiv.trans (sub_add_cancel _ _)
  obtain ⟨G, hp₀G, -, hG, hGs⟩ := hh.exists_openPartialHomeomorph isOpen_univ (mem_univ p₀)
    (ContinuousLinearEquiv.refl ℝ _) hderiv.symm
  -- over every parameter and every value of the projection near the point there is a point of
  -- the family
  have hstrict : HasStrictFDerivAt F DF a₀ := hFs.contDiffAt.hasStrictFDerivAt (by simp)
  have hrange : DF.range = ⊤ := LinearMap.range_eq_top.2 hsurj
  let φ : DF.ker → Ambient r d l := hstrict.implicitFunction F DF hrange (F a₀)
  have hφ : HasStrictFDerivAt φ DF.ker.subtypeL 0 := hstrict.to_implicitFunction hrange
  have hφ0 : φ 0 = a₀ := hstrict.implicitFunction_apply_image hrange
  let Q : Ambient r d l →L[ℝ] T × simplexDirection l :=
    ((π.comp (fibrePart r d l)).codRestrict T fun a ↦ hπT _).prod
      ((simplexShift l).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)))
  have hΨ : HasStrictFDerivAt (fun k ↦ Q (φ k)) (Q.comp DF.ker.subtypeL) 0 :=
    Q.hasStrictFDerivAt.comp 0 hφ
  have hΨsurj : (Q.comp DF.ker.subtypeL).range = ⊤ := by
    refine LinearMap.range_eq_top.2 ?_
    rintro ⟨t, w⟩
    obtain ⟨k, hk, hkw⟩ := hsub w.1 w.2
    let v : (Fin r → ℝ) × (Fin d → ℝ) := t.1 - π (fibrePart r d l k)
    have hv : v ∈ T := T.sub_mem t.2 (hπT _)
    refine ⟨⟨k + fibreIncl r d l v, ?_⟩, ?_⟩
    · show DF (k + fibreIncl r d l v) = 0
      have hv0 : DF (fibreIncl r d l v) = 0 := hv
      rw [map_add, hk, hv0, add_zero]
    · have hkw' : k.2.2 = w.1 := hkw
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show π (fibrePart r d l (k + fibreIncl r d l v)) = t.1
        have hfv : fibrePart r d l (fibreIncl r d l v) = v := rfl
        rw [map_add, map_add, hfv, hπid v hv, add_sub_cancel]
      · show (simplexShift l (k.2.2 + 0) : Fin (l + 1) → ℝ) = w.1
        rw [add_zero, simplexShift_coe, hkw', (mem_simplexDirection _).1 w.2]
        simp
  have hmap : Filter.map (fun k ↦ Q (φ k)) (𝓝 0) = 𝓝 (Q a₀) := by
    rw [hΨ.map_nhds_eq_of_surj hΨsurj, hφ0]
  have hsum : ∀ a ∈ Total.toAmbient '' M, ∑ i, a.2.2 i = 1 := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2.2.2
  -- near `0` the implicit function takes values in `M`
  have hφev : ∀ᶠ k in 𝓝 (0 : DF.ker), φ k ∈ Total.toAmbient '' M := by
    have htend : Tendsto (fun k : DF.ker ↦ (F a₀, k)) (𝓝 0) (𝓝 (F a₀, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hFφ : ∀ᶠ k in 𝓝 (0 : DF.ker), F (φ k) = F a₀ :=
      htend.eventually (hstrict.map_implicitFunction_eq hrange)
    have hc0 : Tendsto φ (𝓝 0) (𝓝 a₀) := hφ0 ▸ hφ.continuousAt.tendsto
    filter_upwards [hFφ, hc0 (hU.mem_nhds hxU)] with k hk hkU
    exact (hmemU _ hkU).2 (hk.trans ((hmemU _ hxU).1 hxA))
  obtain ⟨W₀, hW₀, hxW₀, hW₀G⟩ : ∃ W₀ : Set (Ambient r d l), IsOpen W₀ ∧ a₀ ∈ W₀ ∧
      ∀ y : Total r d l, y.toAmbient ∈ W₀ → ((y.1, y.2.1), y.2.2) ∈ G.source := by
    obtain ⟨u, ⟨v, hv, hvs⟩, w, hw, hxu, hxw, hsubset⟩ :
        ∃ u, (∃ v : Set (Fin (l + 1) → ℝ), IsOpen v ∧ Subtype.val ⁻¹' v = u) ∧
          ∃ w, IsOpen w ∧ x.2.2 ∈ u ∧ (x.1, x.2.1) ∈ w ∧ w ×ˢ u ⊆ G.source := by
      obtain ⟨w, u, hw, hu, hxw, hxu, hsubset⟩ := isOpen_prod_iff.1 G.open_source _ _ hp₀G
      exact ⟨u, isOpen_induced_iff.1 hu, w, hw, hxu, hxw, hsubset⟩
    refine ⟨fibrePart r d l ⁻¹' w ∩ (fun a ↦ a.2.2) ⁻¹' v,
      (hw.preimage (fibrePart r d l).continuous).inter (hv.preimage (by fun_prop)),
      ⟨hxw, show x.2.2 ∈ Subtype.val ⁻¹' v from hvs ▸ hxu⟩, fun y hy ↦ hsubset ⟨hy.1, ?_⟩⟩
    rw [← hvs]
    exact hy.2
  have hexist : ∀ᶠ q in 𝓝 p₀, ∃ y : Total r d l, y ∈ M ∧ y.2.2 = q.2 ∧
      π (y.1, y.2.1) = π q.1 ∧ y.toAmbient ∈ U ∩ W₀ := by
    have hev : ∀ᶠ k in 𝓝 (0 : DF.ker), φ k ∈ Total.toAmbient '' M ∧ φ k ∈ U ∩ W₀ :=
      hφev.and ((hφ0 ▸ hφ.continuousAt.tendsto : Tendsto φ (𝓝 0) (𝓝 a₀))
        ((hU.inter hW₀).mem_nhds ⟨hxU, hxW₀⟩))
    have himg : ∀ᶠ z in 𝓝 (Q a₀), ∃ k, (φ k ∈ Total.toAmbient '' M ∧ φ k ∈ U ∩ W₀) ∧
        Q (φ k) = z := by
      rw [← hmap, eventually_map]
      exact hev.mono fun k hk ↦ ⟨k, hk, rfl⟩
    have hcont : Tendsto (fun q : ((Fin r → ℝ) × (Fin d → ℝ)) × ExtSimplex l ↦
        Q (q.1.1, q.1.2, q.2.1)) (𝓝 p₀) (𝓝 (Q a₀)) :=
      (Q.continuous.comp (by fun_prop)).tendsto p₀
    filter_upwards [hcont.eventually himg] with q hq
    obtain ⟨k, ⟨⟨y, hy, hyk⟩, hkU⟩, hkq⟩ := hq
    rw [← hyk] at hkU hkq
    refine ⟨y, hy, Subtype.ext ?_, congrArg
      (fun z : T × simplexDirection l ↦ (z.1 : (Fin r → ℝ) × (Fin d → ℝ))) hkq, hkU⟩
    exact eq_of_simplexShift_eq y.2.2.2 q.2.2 (congrArg Prod.snd hkq)
  obtain ⟨W₁, hW₁, hW₁o, hpW₁⟩ := eventually_nhds_iff.1 hexist
  have htoA : Continuous fun q : ((Fin r → ℝ) × (Fin d → ℝ)) × ExtSimplex l ↦
      ((q.1.1, q.1.2, q.2.1) : Ambient r d l) := by fun_prop
  refine ⟨T, G.restrOpen (W₁ ∩ (fun q ↦ ((q.1.1, q.1.2, q.2.1) : Ambient r d l)) ⁻¹' U)
    (hW₁o.inter (hU.preimage htoA)), hTn, hTvert, ⟨hp₀G, hpW₁, hxU⟩,
    fun q hq ↦ (congrArg Prod.snd (hG q hq.1)).trans rfl, ?_, hGs.mono fun q hq ↦ hq.1,
      ?_, fun q hq ↦ ?_⟩
  · exact ((hh.mono (subset_univ _)).congr G.open_source
      fun q hq ↦ congrArg Prod.fst (hG q hq)).mono fun q hq ↦ hq.1
  · refine (Filter.EventuallyEq.fderiv_eq ?_).trans hderiv
    filter_upwards [(G.open_source.preimage (Continuous.prodMk_left p₀.2)).mem_nhds hp₀G]
      with e he using congrArg Prod.fst (hG (e, p₀.2) he)
  · obtain ⟨hqG, hqW, hqU⟩ := hq
    have hval : ((G.restrOpen (W₁ ∩ (fun q ↦ ((q.1.1, q.1.2, q.2.1) : Ambient r d l)) ⁻¹' U)
        (hW₁o.inter (hU.preimage htoA))) q).1 = h q := congrArg Prod.fst (hG q hqG)
    rw [hval]
    constructor
    · intro hqM
      have h0 : F (q.1.1, q.1.2, q.2.1) = 0 :=
        (hmemU _ hqU).1 ⟨(q.1.1, q.1.2, q.2), hqM, rfl⟩
      show π q.1 + R (F (q.1.1, q.1.2, q.2.1)) ∈ T
      rw [h0, map_zero, add_zero]
      exact hπT _
    · intro hqT
      have hRF : R (F (q.1.1, q.1.2, q.2.1)) = 0 := by
        refine hR0 _ ?_
        have h1 : A (π q.1) + A (R (F (q.1.1, q.1.2, q.2.1))) = 0 := (map_add A _ _).symm.trans hqT
        rwa [show A (π q.1) = 0 from hπT _, zero_add] at h1
      obtain ⟨y, hy, hys, hyπ, hyU⟩ := hW₁ q hqW
      let q' : ((Fin r → ℝ) × (Fin d → ℝ)) × ExtSimplex l := ((y.1, y.2.1), y.2.2)
      have hq'G : q' ∈ G.source := hW₀G y hyU.2
      have hF0 : F y.toAmbient = 0 := (hmemU _ hyU.1).1 ⟨y, hy, rfl⟩
      have heq : G q' = G q := by
        rw [hG q' hq'G, hG q hqG]
        refine Prod.ext ?_ hys
        show π (y.1, y.2.1) + R (F y.toAmbient) = π q.1 + R (F (q.1.1, q.1.2, q.2.1))
        rw [hF0, map_zero, hRF, hyπ]
      have hqq : q' = q := G.injOn hq'G hqG heq
      show (q.1.1, q.1.2, q.2) ∈ M
      rw [← hqq]
      exact hy

/-- A submanifold of `ℝ^r × ℝ^d × |Δ^l|_e` submersed onto the extended simplex is a fibrewise
submanifold of the trivial bundle with fibre `ℝ^r × ℝ^d`. -/
theorem isFibrewiseSubmanifold_of_submersion {M : Set (Total r d l)}
    (h : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
      (simplexDirection l) x.toAmbient) :
    IsFibrewiseSubmanifold n (bundleSet M) := by
  intro q hq
  obtain ⟨T, Φ, hTn, -, hsrc, hsnd, hs, hs', -, hmem⟩ := exists_straightening hq (h _ hq)
  exact ⟨Φ, T, hsrc, hTn, hsnd, hs, hs', hmem⟩

/-- The tangent space of a member of the family is the vertical space of the family. -/
theorem span_tangentConeAt_eq_verticalSpace {M : Set (Total r d l)} {x : Total r d l} (hx : x ∈ M)
    (h : IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l) (simplexDirection l)
      x.toAmbient) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2.2) ∈ bundleSet M} (x.1, x.2.1)) =
      verticalSpace M x := by
  obtain ⟨T, Φ, -, hT, hsrc, hsnd, hs, hs', hd, hmem⟩ := exists_straightening hx h
  obtain ⟨hspan, hAB⟩ := span_tangentConeAt_eq_map
    (p := (((x.1, x.2.1), x.2.2) : ((Fin r → ℝ) × (Fin d → ℝ)) × ExtSimplex l))
    (S := bundleSet M) hx hsrc hsnd hs hs' hmem
  rw [hd, ContinuousLinearMap.id_comp] at hAB
  rw [hspan, hAB, ← hT]
  exact Submodule.map_id T

end HigherBord
