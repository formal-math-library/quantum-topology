/-
Charts of a submanifold of a real vector space as graphs over a tangent space.
-/
import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.Bordism.Higher.Tangent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Graph charts of a submanifold

Near each of its points `p` a submanifold `M` of dimension `n` of a finite-dimensional real
normed space `E` is the graph of a smooth map over its tangent space at `p`: there are a linear
map `P` from `E` to Euclidean `n`-space and a smooth map `σ` back with `σ 0 = p` and
`P (σ u - p) = u`, such that `σ` maps a ball round the origin onto the part of `M` in an open
neighbourhood of `p`.

## Main definitions

* `HigherBord.GraphChart n M p`: such a chart.

## Main results

* `HigherBord.IsSubmanifold.exists_graphChart`: a submanifold has a graph chart at each point.
* `HigherBord.GraphChart.tangentSpace_eq_range`: in a chart the tangent space is the range of
  the derivative of the parametrization.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A chart of the set `M` at the point `p` as a graph: a linear map `proj` from `E` to Euclidean
`n`-space and a smooth right inverse `param` of `x ↦ proj (x - p)` through `p` which maps the ball
of radius `radius` onto the part of `M` in the open neighbourhood `nhd` of `p`. -/
structure GraphChart (n : ℕ) (M : Set E) (p : E) where
  /-- The linear coordinates. -/
  proj : E →L[ℝ] EuclideanSpace ℝ (Fin n)
  /-- The parametrization. -/
  param : EuclideanSpace ℝ (Fin n) → E
  /-- The radius of the ball that is parametrized. -/
  radius : ℝ
  /-- The neighbourhood in which the chart describes the set. -/
  nhd : Set E
  radius_pos : 0 < radius
  isOpen_nhd : IsOpen nhd
  contDiff_param : ContDiff ℝ ∞ param
  param_zero : param 0 = p
  proj_param : ∀ u, proj (param u - p) = u
  inter_nhd : M ∩ nhd = param '' ball 0 radius

namespace GraphChart

variable {n : ℕ} {M : Set E} {p : E} (C : GraphChart n M p)

/-- The parametrization maps the ball into the set and the neighbourhood. -/
theorem param_mem {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ ball 0 C.radius) :
    C.param u ∈ M ∩ C.nhd :=
  C.inter_nhd ▸ mem_image_of_mem _ hu

include C in
/-- The point of a chart lies in the set. -/
theorem mem : p ∈ M := by
  simpa [C.param_zero] using (C.param_mem (mem_ball_self C.radius_pos)).1

/-- The point of a chart lies in its neighbourhood. -/
theorem mem_nhd : p ∈ C.nhd := by
  simpa [C.param_zero] using (C.param_mem (mem_ball_self C.radius_pos)).2

/-- A point of the set in the neighbourhood of the chart is the image of its coordinates. -/
theorem param_proj {x : E} (hxM : x ∈ M) (hx : x ∈ C.nhd) :
    C.proj (x - p) ∈ ball 0 C.radius ∧ C.param (C.proj (x - p)) = x := by
  have h : x ∈ C.param '' ball 0 C.radius := C.inter_nhd ▸ (⟨hxM, hx⟩ : x ∈ M ∩ C.nhd)
  obtain ⟨u, hu, rfl⟩ := h
  rw [C.proj_param]
  exact ⟨hu, rfl⟩

/-- The derivative of the parametrization is a right inverse of the linear coordinates. -/
theorem proj_fderiv_param (u v : EuclideanSpace ℝ (Fin n)) :
    C.proj (fderiv ℝ C.param u v) = v := by
  have h : HasFDerivAt (fun w => C.proj (C.param w - p)) (C.proj.comp (fderiv ℝ C.param u)) u :=
    C.proj.hasFDerivAt.comp u
      (((C.contDiff_param.differentiable (by simp)) u).hasFDerivAt.sub_const p)
  rw [show (fun w => C.proj (C.param w - p)) = id from funext C.proj_param] at h
  exact congrArg (fun f => f v) (h.unique (hasFDerivAt_id u))

/-- The tangent space at a point of a chart is the range of the derivative of the
parametrization. -/
theorem tangentSpace_eq_range [FiniteDimensional ℝ E] {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ ball 0 C.radius) :
    tangentSpace M (C.param u) =
      LinearMap.range (fderiv ℝ C.param u : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hd : HasFDerivAt (C.param ∘ e.symm)
      ((fderiv ℝ C.param u).comp (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))) (e u) := by
    have h := (C.contDiff_param.differentiable (by simp) u).hasFDerivAt
    exact HasFDerivAt.comp (e u) (by rwa [e.symm_apply_apply]) e.symm.hasFDerivAt
  have h := tangentSpace_eq_range_fderiv_of_parametrization (M := M)
    (U := e.symm ⁻¹' ball 0 C.radius) (h := C.param ∘ e.symm) (u := e u)
    (isOpen_ball.preimage e.symm.continuous) (by simpa using hu)
    (C.contDiff_param.comp e.symm.contDiff).contDiffOn
    (by
      rw [hd.fderiv]
      intro a b hab
      have h := congrArg C.proj hab
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, C.proj_fderiv_param] at h
      exact e.symm.injective h)
    C.isOpen_nhd
    (by rw [C.inter_nhd, image_comp, image_preimage_eq _ e.symm.surjective])
    (g := fun x => e (C.proj (x - p)))
    (by fun_prop) (fun a _ => by simp [C.proj_param])
  rw [Function.comp_apply, e.symm_apply_apply, hd.fderiv] at h
  rw [h]
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  exact ⟨fun ⟨a, ha⟩ => ⟨e.symm a, ha⟩, fun ⟨b, hb⟩ => ⟨e b, by simpa using hb⟩⟩

/-- A function has a nonzero derivative along `M` at a point of a chart exactly when its
derivative in the chart is nonzero. -/
theorem exists_tangent_fderiv_ne_zero_iff [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : Differentiable ℝ f) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ ball 0 C.radius) :
    (∃ v ∈ tangentSpace M (C.param u), fderiv ℝ f (C.param u) v ≠ 0) ↔
      fderiv ℝ (f ∘ C.param) u ≠ 0 := by
  rw [C.tangentSpace_eq_range hu,
    fderiv_comp u (hf _) (C.contDiff_param.differentiable (by simp) u)]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩ h
    exact ha (by simpa using congrArg (fun g => g a) h)
  · intro h
    obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ f (C.param u) (fderiv ℝ C.param u a) ≠ 0 := by
      by_contra hall
      exact h (ContinuousLinearMap.ext fun a => by simpa using not_exists.1 hall a)
    exact ⟨_, ⟨a, rfl⟩, ha⟩

/-- A chart restricted to a smaller ball and to a neighbourhood containing the image of that
ball. -/
def restrict (r : ℝ) (hr : 0 < r) (hr' : r ≤ C.radius) (W : Set E) (hW : IsOpen W)
    (hrW : C.param '' ball 0 r ⊆ W) : GraphChart n M p where
  proj := C.proj
  param := C.param
  radius := r
  nhd := C.nhd ∩ W ∩ (fun x => C.proj (x - p)) ⁻¹' ball 0 r
  radius_pos := hr
  isOpen_nhd := (C.isOpen_nhd.inter hW).inter (isOpen_ball.preimage (by fun_prop))
  contDiff_param := C.contDiff_param
  param_zero := C.param_zero
  proj_param := C.proj_param
  inter_nhd := by
    ext x
    constructor
    · rintro ⟨hxM, ⟨hxC, -⟩, hxr⟩
      exact ⟨C.proj (x - p), hxr, (C.param_proj hxM hxC).2⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h₁, h₂⟩ := C.param_mem (ball_subset_ball hr' hu)
      exact ⟨h₁, ⟨h₂, hrW (mem_image_of_mem _ hu)⟩, by simpa [C.proj_param, ← map_sub] using hu⟩

/-- A chart can be moved to a point of its ball. -/
def recentre (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀ : u₀ ∈ ball 0 C.radius) :
    GraphChart n M (C.param u₀) where
  proj := C.proj
  param u := C.param (u₀ + u)
  radius := C.radius - ‖u₀‖
  nhd := C.nhd ∩ (fun x => C.proj (x - C.param u₀)) ⁻¹' ball 0 (C.radius - ‖u₀‖)
  radius_pos := sub_pos.2 (mem_ball_zero_iff.1 hu₀)
  isOpen_nhd := C.isOpen_nhd.inter (isOpen_ball.preimage (by fun_prop))
  contDiff_param := C.contDiff_param.comp (contDiff_const.add contDiff_id)
  param_zero := by simp
  proj_param u := by
    rw [show C.param (u₀ + u) - C.param u₀ = (C.param (u₀ + u) - p) - (C.param u₀ - p) by abel,
      map_sub, C.proj_param, C.proj_param, add_sub_cancel_left]
  inter_nhd := by
    have hball : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (C.radius - ‖u₀‖),
        u₀ + u ∈ ball 0 C.radius := fun u hu => by
      rw [mem_ball_zero_iff] at hu ⊢
      linarith [norm_add_le u₀ u]
    ext x
    constructor
    · rintro ⟨hxM, hxC, hxr⟩
      obtain ⟨-, hx⟩ := C.param_proj hxM hxC
      refine ⟨C.proj (x - C.param u₀), hxr, ?_⟩
      show C.param (u₀ + C.proj (x - C.param u₀)) = x
      have h : u₀ + C.proj (x - C.param u₀) = C.proj (x - p) := by
        rw [show x - C.param u₀ = (x - p) - (C.param u₀ - p) by abel, map_sub, C.proj_param]
        abel
      rw [h, hx]
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h₁, h₂⟩ := C.param_mem (hball u hu)
      refine ⟨h₁, h₂, ?_⟩
      show C.proj (C.param (u₀ + u) - C.param u₀) ∈
        ball (0 : EuclideanSpace ℝ (Fin n)) (C.radius - ‖u₀‖)
      rw [show C.param (u₀ + u) - C.param u₀ = (C.param (u₀ + u) - p) - (C.param u₀ - p) by abel,
        map_sub, C.proj_param, C.proj_param, add_sub_cancel_left]
      exact hu

@[simp]
theorem recentre_param (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀ : u₀ ∈ ball 0 C.radius) :
    (C.recentre u₀ hu₀).param = fun u => C.param (u₀ + u) :=
  rfl

end GraphChart

/-- A submanifold has a graph chart at each of its points. -/
theorem IsSubmanifold.exists_graphChart [FiniteDimensional ℝ E] {n : ℕ} {M : Set E}
    (hM : IsSubmanifold n M) {p : E} (hp : p ∈ M) : Nonempty (GraphChart n M p) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, hc, hF⟩ := hM p hp
  have hker := hF.finrank_ker_add
  have hF0 : F p = 0 := hF.apply_eq_zero hp
  obtain ⟨hFsm, hsurj, U, hU, hpU, hMU⟩ := hF
  let L : E →L[ℝ] Fin c → ℝ := fderiv ℝ F p
  obtain ⟨s₀, hs₀⟩ := (L : E →ₗ[ℝ] Fin c → ℝ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  let s : (Fin c → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap s₀
  have hs : ∀ z, L (s z) = z := fun z => congrArg (fun f => f z) hs₀
  have hfin : Module.finrank ℝ (LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp only [finrank_euclideanSpace_fin]
    show Module.finrank ℝ (LinearMap.ker (fderiv ℝ F p : E →ₗ[ℝ] Fin c → ℝ)) = n
    omega
  let e : LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq hfin
  let q : E →L[ℝ] LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ) :=
    (ContinuousLinearMap.id ℝ E - s.comp L).codRestrict _ fun x => by simp [hs]
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (e : LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp q
  let i : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    (LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ)).subtypeL.comp
      (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] LinearMap.ker (L : E →ₗ[ℝ] Fin c → ℝ))
  have hLi : ∀ u, L (i u) = 0 := fun u => (e.symm u).2
  have hPi : ∀ u, P (i u) = u := fun u => by
    have h : q (i u) = e.symm u := Subtype.ext (by simp [q, i])
    simp [P, h]
  have hPs : ∀ z, P (s z) = 0 := fun z => by
    have h : q (s z) = 0 := Subtype.ext (by simp [q, hs])
    simp [P, h]
  have hsplit : ∀ x, i (P x) + s (L x) = x := fun x => by simp [P, i, q]
  -- the straightening map and its derivative at `p`
  let D : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × (Fin c → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse (P.prod L) (i.coprod s)
      (fun x => by simp [hsplit])
      (fun z => by simp [hPi, hPs, hLi, hs])
  let Φ : E → EuclideanSpace ℝ (Fin n) × (Fin c → ℝ) := fun x => (P (x - p), F x)
  have hΦsm : ContDiff ℝ ∞ Φ := (P.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk hFsm
  have hΦ' : HasFDerivAt Φ (D : E →L[ℝ] EuclideanSpace ℝ (Fin n) × (Fin c → ℝ)) p := by
    have h₁ : HasFDerivAt (fun x => P (x - p)) P p :=
      P.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
    exact h₁.prodMk (hFsm.differentiable (by simp) p).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let T : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × (Fin c → ℝ)) :=
    hΦsm.contDiffAt.toOpenPartialHomeomorph Φ hΦ' hn
  have hTcoe : ∀ x, T x = Φ x := fun _ => rfl
  have hps : p ∈ T.source := hΦsm.contDiffAt.mem_toOpenPartialHomeomorph_source hΦ' hn
  have hΦp : Φ p = (0, 0) := by simp [Φ, hF0]
  have h0t : ((0, 0) : EuclideanSpace ℝ (Fin n) × (Fin c → ℝ)) ∈ T.target :=
    hΦp ▸ T.map_source hps
  have hT0 : T.symm (0, 0) = p := by rw [← hΦp, ← hTcoe]; exact T.left_inv hps
  let N : Set E := U ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × (Fin c → ℝ))
    → E →L[ℝ] EuclideanSpace ℝ (Fin n) × (Fin c → ℝ))
  have hN : IsOpen N :=
    hU.inter (ContinuousLinearEquiv.isOpen.preimage (hΦsm.continuous_fderiv (by simp)))
  have hpN : p ∈ N := ⟨hpU, D, hΦ'.fderiv.symm⟩
  let V : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun u => ((u, 0) : EuclideanSpace ℝ (Fin n) × (Fin c → ℝ))) ⁻¹' (T.target ∩ T.symm ⁻¹' N)
  have hV : IsOpen V := (T.isOpen_inter_preimage_symm hN).preimage (by fun_prop)
  have h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V := ⟨h0t, by simp [hT0, hpN]⟩
  let G : EuclideanSpace ℝ (Fin n) → E := fun u => T.symm (u, 0) - p - i u
  have hGsm : ∀ u ∈ V, ContDiffAt ℝ ∞ G u := by
    rintro u ⟨hut, -, f₀, hf₀⟩
    have h₁ : ContDiffAt ℝ ∞ T.symm (u, 0) := by
      refine T.contDiffAt_symm hut (f₀' := f₀) ?_ hΦsm.contDiffAt
      have := (hΦsm.differentiable (by simp) (T.symm (u, 0))).hasFDerivAt
      rw [← hf₀] at this
      exact this
    exact ((h₁.comp u (contDiffAt_id.prodMk contDiffAt_const)).sub contDiffAt_const).sub
      i.contDiff.contDiffAt
  obtain ⟨G', hG', V', hV', h0V', hV'V, hG'eq⟩ :=
    exists_contDiff_eventuallyEq_of_contDiffAt hV h0V hGsm
  have hPG : ∀ u ∈ V, P (G u) = 0 := fun u hu => by
    have h := congrArg Prod.fst (T.right_inv hu.1)
    simp only [hTcoe, Φ] at h
    simp [G, h, hPi]
  let σ : EuclideanSpace ℝ (Fin n) → E := fun u => p + i u + (G' u - i (P (G' u)))
  have hσ : ∀ u ∈ V', σ u = T.symm (u, 0) := fun u hu => by
    simp only [σ, hG'eq u hu, hPG u (hV'V hu), map_zero, sub_zero, G]
    abel
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 hV' 0 h0V'
  refine ⟨{
    proj := P
    param := σ
    radius := r
    nhd := T.source ∩ U ∩ (fun x => P (x - p)) ⁻¹' ball 0 r
    radius_pos := hr
    isOpen_nhd := (T.open_source.inter hU).inter (isOpen_ball.preimage (by fun_prop))
    contDiff_param :=
      (contDiff_const.add i.contDiff).add (hG'.sub ((i.comp P).contDiff.comp hG'))
    param_zero := by rw [hσ 0 h0V', hT0]
    proj_param := fun u => by simp [σ, add_sub_assoc, hPi]
    inter_nhd := ?_ }⟩
  ext x
  constructor
  · rintro ⟨hxM, ⟨hxs, hxU⟩, hxr⟩
    refine ⟨P (x - p), hxr, ?_⟩
    have hFx : F x = 0 := (hMU ▸ (⟨hxM, hxU⟩ : x ∈ M ∩ U) : x ∈ F ⁻¹' {0} ∩ U).1
    rw [hσ _ (hball hxr), show ((P (x - p), 0) : EuclideanSpace ℝ (Fin n) × (Fin c → ℝ)) = T x by
      rw [hTcoe]; simp [Φ, hFx]]
    exact T.left_inv hxs
  · rintro ⟨u, hu, rfl⟩
    rw [hσ u (hball hu)]
    obtain ⟨hut, huN⟩ := hV'V (hball hu)
    have h := T.right_inv hut
    simp only [hTcoe, Φ, Prod.mk.injEq] at h
    refine ⟨(hMU.symm ▸ (⟨h.2, huN.1⟩ : T.symm (u, 0) ∈ F ⁻¹' {0} ∩ U) :
      T.symm (u, 0) ∈ M ∩ U).1, ⟨T.map_target hut, huN.1⟩, ?_⟩
    simpa [h.1, ← map_sub] using hu

end HigherBord
