/-
Functions that are smooth along a family of submanifolds, with their derivatives along the fibres.
-/
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth functions on a family of bordisms

A function on a family of submanifolds over an extended simplex is smooth when near each point of
the family it is the restriction of a smooth function of the ambient space.  Its derivative along
the fibres is a function on the vertical tangent vectors.

## Main definitions

* `HigherBord.IsSmoothAlong M g g'`: the function `g` is smooth on the family `M`, and `g'` is its
  derivative along the fibres.
-/

open Filter Topology
open scoped ContDiff

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The function `g` is smooth on the family `M`, with the derivative `g'` along the fibres: near
each point of `M` it is the restriction of a smooth function of the ambient space, whose derivative
at the vertical tangent vectors is `g'`. -/
def IsSmoothAlong (M : Set (Total r d l)) (g : Total r d l → ℝ)
    (g' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x ∈ M, ∃ G : Ambient r d l → ℝ, ContDiff ℝ ∞ G ∧ ∀ᶠ e in 𝓝 x.toAmbient, ∀ y ∈ M,
    y.toAmbient = e → g y = G e ∧ ∀ v ∈ verticalSpace M y, g' y v = fderiv ℝ G e (v.1, v.2, 0)

namespace IsSmoothAlong

variable {M : Set (Total r d l)} {g h : Total r d l → ℝ}
  {g' h' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → ℝ}

/-- Smoothness depends only on the values. -/
theorem congr (hg : IsSmoothAlong M g g') (h₀ : ∀ x ∈ M, h x = g x)
    (h₁ : ∀ x ∈ M, ∀ v ∈ verticalSpace M x, h' x v = g' x v) : IsSmoothAlong M h h' := by
  intro x hx
  obtain ⟨G, hG, hGg⟩ := hg x hx
  refine ⟨G, hG, hGg.mono fun e he y hy hye => ⟨(h₀ y hy).trans (he y hy hye).1, fun v hv => ?_⟩⟩
  exact (h₁ y hy v hv).trans ((he y hy hye).2 v hv)

/-- Restrictions of smooth functions of the ambient space are smooth. -/
theorem of_contDiff (M : Set (Total r d l)) {G : Ambient r d l → ℝ} (hG : ContDiff ℝ ∞ G) :
    IsSmoothAlong M (fun x => G x.toAmbient)
      fun x v => fderiv ℝ G x.toAmbient (v.1, v.2, 0) := by
  refine fun x _ => ⟨G, hG, Eventually.of_forall ?_⟩
  rintro _ y - rfl
  exact ⟨rfl, fun v _ => rfl⟩

/-- Constants are smooth. -/
theorem const (M : Set (Total r d l)) (c : ℝ) :
    IsSmoothAlong M (fun _ => c) fun _ _ => 0 :=
  (of_contDiff M (contDiff_const (c := c))).congr (fun _ _ => rfl) fun x _ v _ => by simp

/-- The coordinates in `ℝ^r` are smooth. -/
theorem coord_fst (M : Set (Total r d l)) (i : Fin r) :
    IsSmoothAlong M (fun x => x.1 i) fun _ v => v.1 i := by
  let L : Ambient r d l →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  exact (of_contDiff M L.contDiff).congr (fun _ _ => rfl) fun x _ v _ => by
    rw [L.fderiv]
    rfl

/-- The coordinates in `ℝ^d` are smooth. -/
theorem coord_snd (M : Set (Total r d l)) (i : Fin d) :
    IsSmoothAlong M (fun x => x.2.1 i) fun _ v => v.2 i := by
  let L : Ambient r d l →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  exact (of_contDiff M L.contDiff).congr (fun _ _ => rfl) fun x _ v _ => by
    rw [L.fderiv]
    rfl

/-- Smooth functions of the parameter are smooth; they are constant on the fibres. -/
theorem of_param (M : Set (Total r d l)) {c : (Fin (l + 1) → ℝ) → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsSmoothAlong M (fun x => c x.2.2.1) fun _ _ => 0 := by
  let L : Ambient r d l →L[ℝ] (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  refine (of_contDiff M (hc.comp L.contDiff)).congr (fun _ _ => rfl) fun x _ v _ => ?_
  rw [fderiv_comp _ (hc.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  exact ((fderiv ℝ c _).map_zero).symm

/-- A smooth function of a smooth function is smooth. -/
theorem comp (hg : IsSmoothAlong M g g') {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    IsSmoothAlong M (fun x => β (g x)) fun x v => deriv β (g x) * g' x v := by
  intro x hx
  obtain ⟨G, hG, hGg⟩ := hg x hx
  refine ⟨β ∘ G, hβ.comp hG, hGg.mono fun e he y hy hye => ?_⟩
  obtain ⟨h₀, h₁⟩ := he y hy hye
  refine ⟨congrArg β h₀, fun v hv => ?_⟩
  have hd := (hβ.differentiable (by simp) (G e)).hasDerivAt.comp_hasFDerivAt e
    (hG.differentiable (by simp) e).hasFDerivAt
  rw [hd.fderiv]
  exact congrArg₂ (fun a b => deriv β a * b) h₀ (h₁ v hv)

/-- Sums of smooth functions are smooth. -/
theorem add (hg : IsSmoothAlong M g g') (hh : IsSmoothAlong M h h') :
    IsSmoothAlong M (fun x => g x + h x) fun x v => g' x v + h' x v := by
  intro x hx
  obtain ⟨G, hG, hGg⟩ := hg x hx
  obtain ⟨H, hH, hHh⟩ := hh x hx
  refine ⟨fun e => G e + H e, hG.add hH, ?_⟩
  filter_upwards [hGg, hHh] with e he he' y hy hye
  refine ⟨congrArg₂ _ (he y hy hye).1 (he' y hy hye).1, fun v hv => ?_⟩
  rw [fderiv_fun_add (hG.differentiable (by simp) e) (hH.differentiable (by simp) e),
    (he y hy hye).2 v hv, (he' y hy hye).2 v hv]
  rfl

/-- A smooth function times a smooth function of the parameter is smooth. -/
theorem param_mul {c : (Fin (l + 1) → ℝ) → ℝ} (hc : ContDiff ℝ ∞ c) (hg : IsSmoothAlong M g g') :
    IsSmoothAlong M (fun x => c x.2.2.1 * g x) fun x v => c x.2.2.1 * g' x v := by
  intro x hx
  obtain ⟨G, hG, hGg⟩ := hg x hx
  obtain ⟨C, hC, hCc⟩ := of_param M hc x hx
  refine ⟨fun e => C e * G e, hC.mul hG, ?_⟩
  filter_upwards [hGg, hCc] with e he he' y hy hye
  refine ⟨congrArg₂ _ (he' y hy hye).1 (he y hy hye).1, fun v hv => ?_⟩
  rw [fderiv_fun_mul (hC.differentiable (by simp) e) (hG.differentiable (by simp) e),
    (he y hy hye).2 v hv, (he' y hy hye).1]
  simp [← (he' y hy hye).2 v hv]

/-- Smooth functions pull back along the maps of extended simplices. -/
theorem spatial {σ : PBordSimplex r n d k l} {g : Total r d l → ℝ}
    {g' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → ℝ} (hg : IsSmoothAlong σ.M g g')
    (f : Fin (m + 1) → Fin (l + 1)) :
    IsSmoothAlong (Total.map f ⁻¹' σ.M) (fun x => g (Total.map f x))
      fun x => g' (Total.map f x) := by
  intro x hx
  obtain ⟨G, hG, hGg⟩ := hg (Total.map f x) hx
  refine ⟨G ∘ Ambient.map r d f, hG.comp (Ambient.map r d f).contDiff, ?_⟩
  filter_upwards [(Ambient.map r d f).continuous.continuousAt.eventually hGg] with e he y hy hye
  obtain ⟨h₀, h₁⟩ := he (Total.map f y) hy (hye ▸ rfl)
  refine ⟨h₀, fun v hv => ?_⟩
  have hv' : v ∈ verticalSpace σ.M (Total.map f y) := σ.verticalSpace_spatial f y hy ▸ hv
  rw [h₁ v hv', fderiv_comp _ (hG.differentiable (by simp) _)
    (Ambient.map r d f).differentiableAt, (Ambient.map r d f).fderiv]
  refine congrArg (fderiv ℝ G _) (Eq.symm ?_)
  exact Prod.ext rfl (Prod.ext rfl (map_zero (ExtSimplex.pushforward f)))

/-- A smooth function is continuous on the family. -/
theorem continuousOn (hg : IsSmoothAlong M g g') : ContinuousOn g M := by
  intro x hx
  obtain ⟨G, hG, hGg⟩ := hg x hx
  have h : ContinuousAt (fun y : Total r d l => G y.toAmbient) x :=
    hG.continuous.continuousAt.comp Total.continuous_toAmbient.continuousAt
  refine h.continuousWithinAt.congr_of_eventuallyEq ?_ (hGg.self_of_nhds x hx rfl).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Total.continuous_toAmbient.continuousAt.eventually hGg)] with y hy hy'
  exact (hy' y hy rfl).1

end IsSmoothAlong

end HigherBord
