/-
Hermitian metrics that agree with a given one through a local biholomorphism.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HermitianMetric
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Transported Hermitian metrics

A Hermitian metric of a surface `S` read through a holomorphic identification `f` of an open set of
`S` with an open set of a surface `S'` is extended from the image of a compact set to all of `S'`.

## Main results

* `FloerAnalysis.Stab.exists_hermitianMetric_agreeing`: the extended metric.
-/

open Bundle Set Topology

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis
namespace Stab

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- The derivative of a map of surfaces, as a map of the plane. -/
abbrev planeDeriv (φ : S → S') (x : S) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x

/-- The pullback of a metric by a map of surfaces, as a field of forms of the plane. -/
def pullbackForm (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (φ : S' → S) (y : S') : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (show ℂ →L[ℝ] ℂ →L[ℝ] ℝ from g.inner (φ y)).bilinearComp (planeDeriv φ y) (planeDeriv φ y)

omit [RiemannSurface S'] in
/-- The value of a pulled back metric. -/
theorem pullbackForm_apply
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (φ : S' → S) (y : S') (v w : ℂ) :
    pullbackForm g φ y v w = g.inner (φ y) (planeDeriv φ y v) (planeDeriv φ y w) :=
  rfl

set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a smooth metric by a smooth map is a smooth field of forms. -/
theorem contMDiffAt_pullbackForm
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    {φ : S' → S} {y₀ : S'} (hφ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ y₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) ∞
      (fun y : S' => TotalSpace.mk' (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
        (E := fun x : S' => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ) y
        (pullbackForm g φ y)) y₀ := by
  rw [contMDiffAt_section]
  set e' := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) (M := S')) y₀ with he'
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) (M := S)) (φ y₀) with he
  let G : S → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun x =>
    (trivializationAt (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
      (fun p : S => TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] ℝ) (φ y₀)
      ⟨x, g.inner x⟩).2
  have hG : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ∞ G (φ y₀) :=
    (contMDiffAt_section (φ y₀)).1 g.contMDiff.contMDiffAt
  let A : S' → (ℂ →L[ℝ] ℂ) :=
    inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id φ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ) y₀
  have hA : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ A y₀ := hφ.mfderiv_const le_rfl
  have hF : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ∞
      (fun y => (((G (φ y)).comp (A y)).flip.comp (A y)).flip) y₀ := by
    have hflip : ContDiff ℝ ∞ (fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => B.flip) := by
      show ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℝ)
      exact LinearIsometryEquiv.contDiff _
    exact hflip.contMDiff.contMDiffAt.comp y₀
      ((hflip.contMDiff.contMDiffAt.comp y₀ ((hG.comp y₀ hφ).clm_comp hA)).clm_comp hA)
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀),
    hφ.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (φ y₀)).open_source.mem_nhds (mem_chart_source ℂ (φ y₀)))] with y hy hy'
  have hyb : y ∈ e'.baseSet := hy
  have hyb' : φ y ∈ e.baseSet := hy'
  ext v w
  have key : ∀ z : ℂ, e.symmL ℝ (φ y) (A y z) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y (e'.symmL ℝ y z) := fun z =>
    e.symmL_continuousLinearMapAt hyb' _
  simp [G, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hy, ← he, ← he',
    pullbackForm, ContinuousLinearMap.bilinearComp_apply]
  rw [if_pos ⟨hy', mem_univ _⟩]
  exact (congrArg₂ (fun a b => g.inner (φ y) a b) (key v) (key w)).symm

/-- Symmetric positive forms of the plane with bounded unit disc for which multiplication by `i`
is an isometry. -/
private def hermitianForms : Set (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  {B | (∀ v w : ℂ, B v w = B w v) ∧ (∀ v : ℂ, v ≠ 0 → 0 < B v v) ∧
    Bornology.IsVonNBounded ℝ {v : ℂ | B v v < 1} ∧
    ∀ v w : ℂ, B (Complex.I * v) (Complex.I * w) = B v w}

/-- These forms are a convex set. -/
private theorem convex_hermitianForms : Convex ℝ hermitianForms := by
  intro B ⟨hs, hp, hb, hi⟩ B' ⟨hs', hp', hb', hi'⟩ a b ha hb₀ hab
  refine ⟨fun v w => ?_, fun v hv => ?_, (hb.union hb').subset fun v hv => ?_, fun v w => ?_⟩
  · simp [hs v w, hs' v w]
  · have h1 := hp v hv
    have h2 := hp' v hv
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp_all
    · positivity
  · simp only [mem_ofPred_eq, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hv
    simp only [mem_union, mem_ofPred_eq]
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h.1 ha, mul_le_mul_of_nonneg_left h.2 hb₀]
  · simp [hi v w, hi' v w]

variable (f : OpenPartialHomeomorph S S') (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
  (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)

/-- The forms at `y` that agree with `g` through `f` over `K`. -/
private def agreeingForms
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (K : Set S) (y : S') : Set (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  hermitianForms ∩ {B | ∀ x ∈ K, f x = y → ∀ v w : ℂ,
    B (planeDeriv f x v) (planeDeriv f x w) = g.inner x v w}

omit [RiemannSurface S'] in
/-- These forms are a convex set. -/
private theorem convex_agreeingForms
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (K : Set S) (y : S') : Convex ℝ (agreeingForms f g K y) := by
  refine convex_hermitianForms.inter fun B hB B' hB' a b _ _ hab x hx he v w => ?_
  show a * B (planeDeriv f x v) (planeDeriv f x w) + b * B' (planeDeriv f x v) (planeDeriv f x w) = _
  rw [hB x hx he v w, hB' x hx he v w, ← add_mul, hab, one_mul]

omit [RiemannSurface S] [RiemannSurface S'] in
include hf hf' in
/-- The derivative of `f⁻¹` is a bijection that commutes with `i` and undoes that of `f`. -/
private theorem symm_derivative :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
      ∀ y ∈ f.target, Function.Bijective (planeDeriv f.symm y) ∧
        (∀ v : ℂ, planeDeriv f.symm y (Complex.I * v) = Complex.I * planeDeriv f.symm y v) ∧
        ∀ x ∈ f.source, f x = y → ∀ v : ℂ, planeDeriv f.symm y (planeDeriv f x v) = v := by
  have hr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source := fun x hx =>
    ⟨(hf x hx).1, ((hf x hx).2.restrict_scalars ℝ).of_le le_top⟩
  have hr' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target := fun x hx =>
    ⟨(hf' x hx).1, ((hf' x hx).2.restrict_scalars ℝ).of_le le_top⟩
  have hmd : f.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hr.mdifferentiableOn (by simp), hr'.mdifferentiableOn (by simp)⟩
  refine ⟨hr', fun y hy => ⟨hmd.symm.mfderiv_bijective hy, fun v =>
    HeegaardFloer.ModuliTransport.mfderiv_real_smul_I
      ((hf'.mdifferentiableOn (by simp)).mdifferentiableAt (f.open_target.mem_nhds hy)) v, ?_⟩⟩
  rintro x hx rfl v
  exact ContinuousLinearMap.ext_iff.1 (hmd.symm_comp_deriv hx) v

omit [RiemannSurface S'] in
include hf hf' in
/-- The transported form agrees with `g`. -/
private theorem pullbackForm_mem
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {K : Set S} (hKf : K ⊆ f.source) {y : S'} (hy : y ∈ f.target) :
    pullbackForm g f.symm y ∈ agreeingForms f g K y := by
  obtain ⟨hb, hI, hc⟩ := (symm_derivative f hf hf').2 y hy
  set D : ℂ →L[ℝ] ℂ := planeDeriv f.symm y with hD
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, ∀ v, L (D v) = v :=
    ⟨(LinearEquiv.ofBijective (D : ℂ →ₗ[ℝ] ℂ) hb).symm.toContinuousLinearEquiv,
      (LinearEquiv.ofBijective (D : ℂ →ₗ[ℝ] ℂ) hb).symm_apply_apply⟩
  refine ⟨⟨fun v w => g.symm _ _ _, fun v hv => g.pos _ _ fun h => hv (hb.1 ?_), ?_,
    fun v w => ?_⟩, ?_⟩
  · exact h.trans (map_zero D).symm
  · exact Bornology.IsVonNBounded.subset
      (show {v : ℂ | pullbackForm g f.symm y v v < 1} ⊆
        L '' {v : ℂ | g.inner (f.symm y) v v < 1} from fun v hv => ⟨D v, hv, hL v⟩)
      (Bornology.IsVonNBounded.image (g.isVonNBounded (f.symm y)) L)
  · rw [pullbackForm_apply, pullbackForm_apply]
    exact (congrArg₂ (fun a b => g.inner (f.symm y) a b) (hI v) (hI w)).trans (hg _ _ _)
  · rintro x hx rfl v w
    rw [pullbackForm_apply]
    refine (congrArg₂ (fun a b => g.inner (f.symm (f x)) a b) (hc x (hKf hx) rfl v)
      (hc x (hKf hx) rfl w)).trans ?_
    rw [f.left_inv (hKf hx)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
include hf hf' in
/-- **A Hermitian metric of `S` extends from a compact subset of the domain of `f` to a Hermitian
metric of `S'`.** -/
theorem exists_hermitianMetric_agreeing [SigmaCompactSpace S']
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {K : Set S} (hK : IsCompact K) (hKf : K ⊆ f.source) :
    ∃ g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p,
      (∀ (p : S') (v w : ℂ), g'.inner p (Complex.I * v) (Complex.I * w) = g'.inner p v w) ∧
        ∀ x ∈ K, ∀ v w : ℂ, g'.inner (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w) = g.inner x v w := by
  obtain ⟨g₀, hg₀⟩ := Diag.exists_hermitianMetric (S := S')
  have hKc : IsClosed (f '' K) := (hK.image_of_continuousOn (f.continuousOn.mono hKf)).isClosed
  have hloc : ∀ y₀ : S', ∃ U ∈ 𝓝 y₀, ∃ B : S' → ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) ∞
        (fun y : S' => TotalSpace.mk' (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
          (E := fun x : S' => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ) y
          (B y)) U ∧ ∀ y ∈ U, B y ∈ agreeingForms f g K y := by
    intro y₀
    by_cases hy₀ : y₀ ∈ f.target
    · exact ⟨f.target, f.open_target.mem_nhds hy₀, pullbackForm g f.symm,
        fun y hy => (contMDiffAt_pullbackForm g ((symm_derivative f hf hf').1.contMDiffAt
          (f.open_target.mem_nhds hy))).contMDiffWithinAt,
        fun y hy => pullbackForm_mem f hf hf' g hg hKf hy⟩
    · refine ⟨(f '' K)ᶜ, hKc.isOpen_compl.mem_nhds ?_, fun y => g₀.inner y,
        g₀.contMDiff.contMDiffOn, fun y hy => ⟨⟨fun v w => g₀.symm y v w,
          fun v hv => g₀.pos y v hv, g₀.isVonNBounded y, fun v w => hg₀ y v w⟩,
          fun x hx he => absurd ⟨x, hx, he⟩ hy⟩⟩
      rintro ⟨x, hx, rfl⟩
      exact hy₀ (f.map_source (hKf hx))
  obtain ⟨σ, hσ⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℂ) (n := ⊤)
    (fun y : S' => TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] ℝ)
    (fun y => agreeingForms f g K y) (fun y => convex_agreeingForms f g K y) hloc
  exact ⟨⟨fun y => σ y, fun y v w => (hσ y).1.1 v w, fun y v hv => (hσ y).1.2.1 v hv,
    fun y => (hσ y).1.2.2.1, σ.contMDiff⟩, fun y v w => (hσ y).1.2.2.2 v w,
    fun x hx v w => (hσ (f x)).2 x hx rfl v w⟩

end Stab
end FloerAnalysis
