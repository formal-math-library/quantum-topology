import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisCurve
import Canon.CobordismGeneral.Generation.Proofs.Forms.Extension
import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseForms
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.PatchExtension
import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse

/-!
# A fold along an axis at the parameters nearby

A function smooth along fibres which at one parameter has a fold along an axis has, at the
parameters nearby and over each bounded part of the axis, a fold along a curve near it.  In
coordinates moved by this curve it agrees near a given compact set with a function on all fibres
with a fold along the axis: the part of first order across the axis is taken away, which leaves
the second derivatives across it, and the restriction is corrected to keep its third derivative
positive.

## Main definitions

* `CobordismGeneral.Generation.movedFold`: the function in the moved coordinates.

## Main results

* `CobordismGeneral.Generation.isAxisFunction_movedFold`, `exists_axisFunction_extension`.
-/

open Set Filter Metric Canon Canon.Bordism
open CobordismLow.Sites (exists_injOn_nhds)
open CobordismGeneral.Sites (IsAxisSigned)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {N : ℕ} {p : Fin N}

/-- The forms with the signs across an axis form a convex set. -/
theorem convex_setOf_isAxisSigned :
    Convex ℝ {B | IsAxisSigned p B} := fun _ hA _ hB _ _ ha hb hab ↦
  ⟨fun v hv h ↦ (convex_Iio (0 : ℝ)) (hA.1 v hv h) (hB.1 v hv h) ha hb hab,
    fun v hv h ↦ (convex_Ioi (0 : ℝ)) (hA.2 v hv h) (hB.2 v hv h) ha hb hab⟩

/-- The forms with the signs across an axis form an open set. -/
theorem isOpen_setOf_isAxisSigned : IsOpen {B | IsAxisSigned p B} := by
  have h : {B | IsAxisSigned p B} =
      (fun B ↦ -B) ⁻¹' {B | ∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) → 0 < B v v} ∩
        {B | ∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) → 0 < B v v} := by
    ext B
    simp [IsAxisSigned]
  rw [h]
  exact ((isOpen_setOf_pos_of_vanishing _).preimage continuous_neg).inter
    (isOpen_setOf_pos_of_vanishing _)

/-- At the points of the axis of a fold the coordinate along it and the derivatives across it
have injective derivative. -/
theorem injective_fderiv_axisMap {f₀ : (Fin N → ℝ) → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)
    (h₀ : IsAxisFunction f₀ p) (X : ℝ) :
    Function.Injective (fderiv ℝ (fun u i ↦ if i = p then u p else fderiv ℝ f₀ u (Pi.single i 1))
      (Pi.single p X)) := by
  classical
  let L : ((Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] ℝ)) →L[ℝ] Fin N → ℝ := ContinuousLinearMap.pi fun i ↦
    if i = p then (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℝ _ _)
    else (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp (ContinuousLinearMap.snd ℝ _ _)
  have hd : HasFDerivAt (fun u ↦ L (u, fderiv ℝ f₀ u))
      (L.comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ (fderiv ℝ f₀) (Pi.single p X))))
      (Pi.single p X) :=
    L.hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk
      (((hf₀.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
        one_ne_zero) _).hasFDerivAt)
  have e : (fun u i ↦ if i = p then u p else fderiv ℝ f₀ u (Pi.single i 1)) =
      fun u ↦ L (u, fderiv ℝ f₀ u) := funext fun u ↦ funext fun i ↦ by
    by_cases hi : i = p <;> simp [L, hi]
  rw [e, hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hvp : v p = 0 := by simpa [L] using congrFun hv p
  refine h₀.eq_zero_of_hessian (hf₀.of_le (WithTop.coe_le_coe.2 le_top)) X hvp fun w hw ↦ ?_
  rw [pi_eq_sum_univ' w, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_ne i p with rfl | hi
  · simp [hw]
  · rw [map_smul]
    have := congrFun hv i
    simp [L, hi] at this
    simp [this]

variable {P : Type} [MetricSpace P]

/-- The points of a curve at which a local homeomorphism can be inverted, fixing them at one
parameter at which it fixes the curve, form an open set. -/
theorem isOpen_setOf_symm_eq {E : Type*} [TopologicalSpace E]
    (H : OpenPartialHomeomorph (E × P) (E × P)) {γ : ℝ → E} (hγ : Continuous γ) (x : P)
    (hx : ∀ X, H (γ X, x) = (γ X, x)) :
    IsOpen {z : ℝ × P | (γ z.1, z.2) ∈ H.target ∧
      (z.2 = x → H.symm (γ z.1, z.2) = (γ z.1, z.2))} := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  have hcont : Continuous fun z : ℝ × P ↦ (γ z.1, z.2) :=
    (hγ.comp continuous_fst).prodMk continuous_snd
  by_cases hzx : z.2 = x
  · have hm : (γ z.1, z.2) ∈ H.source := hz.2 hzx ▸ H.map_target hz.1
    filter_upwards [(H.open_source.inter H.open_target).preimage hcont |>.mem_nhds ⟨hm, hz.1⟩]
      with z' hz'
    refine ⟨hz'.2, fun hx' ↦ ?_⟩
    have h : H.symm (H (γ z'.1, z'.2)) = (γ z'.1, z'.2) := H.left_inv hz'.1
    rw [hx', hx] at h
    rw [hx', h]
  · filter_upwards [(H.open_target.preimage hcont).mem_nhds hz.1,
      continuous_snd.continuousAt.eventually_ne hzx] with z' hz' hne
    exact ⟨hz', fun hx' ↦ absurd hx' hne⟩

/-- A linear function zero on the other unit vectors is zero across the axis. -/
theorem apply_eq_zero_of_forall_ne {Λ : (Fin N → ℝ) →L[ℝ] ℝ}
    (h : ∀ i, i ≠ p → Λ (Pi.single i 1) = 0) {v : Fin N → ℝ} (hv : v p = 0) : Λ v = 0 := by
  rw [pi_eq_sum_univ' v, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_ne i p with rfl | hi
  · simp [hv]
  · simp [h i hi]

/-- The coordinate along the axis with the derivatives across it is smooth along fibres. -/
theorem isSmoothAlongFibres_axisMap {G : (Fin N → ℝ) × P → ℝ} (hG : IsSmoothAlongFibres G univ) :
    IsSmoothAlongFibres (fun (q : (Fin N → ℝ) × P) i ↦
      if i = p then q.1 p else fibreDeriv G q (Pi.single i 1)) univ := by
  classical
  let L : ((Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] ℝ)) →L[ℝ] Fin N → ℝ := ContinuousLinearMap.pi fun i ↦
    if i = p then (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℝ _ _)
    else (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp (ContinuousLinearMap.snd ℝ _ _)
  refine (((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk
    (hG.fibreDeriv isOpen_univ)).comp_left L).congr isOpen_univ fun q _ ↦ funext fun i ↦ ?_
  by_cases hi : i = p <;> simp [L, hi]

/-- Near a bounded part of the axis of a fold at one parameter the derivative across the axis
vanishes on a curve, which is the axis at that parameter. -/
theorem exists_moved_axis {f₀ : (Fin N → ℝ) → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)
    (h₀ : IsAxisFunction f₀ p) {G : (Fin N → ℝ) × P → ℝ} (hG : IsSmoothAlongFibres G univ) {x : P}
    (hGx : ∀ u, G (u, x) = f₀ u) {J : Set ℝ} (hJ : IsCompact J) :
    ∃ (A : Set ℝ) (O : Set P) (c : ℝ × P → Fin N → ℝ), IsOpen A ∧ J ⊆ A ∧ IsOpen O ∧ x ∈ O ∧
      IsSmoothAlongFibres c (A ×ˢ O) ∧ ∀ X ∈ A, ∀ s ∈ O,
        c (X, s) p = 0 ∧ (s = x → c (X, s) = 0) ∧
          ∀ v, v p = 0 → fibreDeriv G (Pi.single p X + c (X, s), s) v = 0 := by
  classical
  let Ψ : (Fin N → ℝ) × P → Fin N → ℝ := fun q i ↦
    if i = p then q.1 p else fibreDeriv G q (Pi.single i 1)
  have hΨ : IsSmoothAlongFibres Ψ univ := isSmoothAlongFibres_axisMap hG
  have hΨx : ∀ X : ℝ, Ψ (Pi.single p X, x) = Pi.single p X := fun X ↦ funext fun i ↦ by
    by_cases hi : i = p
    · simp [Ψ, hi]
    · simp only [Ψ, if_neg hi, Pi.single_eq_of_ne hi]
      change fderiv ℝ (fun u ↦ G (u, x)) _ _ = 0
      simp only [hGx]
      exact h₀.axis X _ (by simp [Ne.symm hi])
  -- the derivative on the axis
  have hinj₀ : ∀ X : ℝ, Function.Injective (fibreDeriv Ψ (Pi.single p X, x)) := fun X ↦ by
    have e : (fun u ↦ Ψ (u, x)) = fun u i ↦
        if i = p then u p else fderiv ℝ f₀ u (Pi.single i 1) := funext fun u ↦ funext fun i ↦ by
      by_cases hi : i = p <;> simp [Ψ, hi, fibreDeriv, hGx]
    change Function.Injective (fderiv ℝ (fun u ↦ Ψ (u, x)) (Pi.single p X))
    rw [e]
    exact injective_fderiv_axisMap hf₀ h₀ X
  set U₁ := fibreDeriv Ψ ⁻¹' {A | Function.Injective A}
  have hU₁ : IsOpen U₁ := ContinuousLinearMap.isOpen_injective.preimage
    (continuousOn_univ.1 (hΨ.fibreDeriv isOpen_univ).continuousOn)
  let K : Set ((Fin N → ℝ) × P) := (fun X : ℝ ↦ (Pi.single p X, x)) '' J
  obtain ⟨T, hT, hKT, hTinj⟩ := Set.InjOn.exists_isOpen_superset
    (f := fun q ↦ (Ψ q, q.2)) (s := K) (by
      rintro _ ⟨X, -, rfl⟩ _ ⟨Y, -, rfl⟩ h
      have := (Prod.ext_iff.1 h).1
      simp only [hΨx] at this
      change ((Pi.single p X : Fin N → ℝ), x) = ((Pi.single p Y : Fin N → ℝ), x)
      rw [this])
    (hJ.image ((continuous_single (A := fun _ : Fin N ↦ ℝ) p).prodMk continuous_const))
    (fun q _ ↦ ((continuousOn_univ.1 hΨ.continuousOn).prodMk continuous_snd).continuousAt)
    (by
      rintro _ ⟨X, -, rfl⟩
      exact exists_injOn_nhds isOpen_univ hΨ trivial (hinj₀ X))
  have hne : Nonempty ((Fin N → ℝ) × P) := ⟨(0, x)⟩
  obtain ⟨H, hHs, hHf, hH⟩ :=
    (hΨ.mono (subset_univ (U₁ ∩ T))).exists_openPartialHomeomorph_of_injOn
      (hU₁.inter hT) (fun q hq ↦ ⟨(LinearEquiv.ofBijective (fibreDeriv Ψ q).toLinearMap
        ⟨hq.1, LinearMap.injective_iff_surjective.1 hq.1⟩).toContinuousLinearEquiv,
          ContinuousLinearMap.ext fun v ↦ rfl⟩) (hTinj.mono inter_subset_right)
  have hsrc : ∀ X ∈ J, H.symm (Pi.single p X, x) = (Pi.single p X, x) ∧
      (Pi.single p X, x) ∈ H.target := fun X hX ↦ by
    have hm : (Pi.single p X, x) ∈ H.source := hHs ▸ ⟨hinj₀ X, hKT ⟨X, hX, rfl⟩⟩
    have e : H (Pi.single p X, x) = (Pi.single p X, x) := by rw [hHf, hΨx]
    have h := H.left_inv hm
    rw [e] at h
    exact ⟨h, e ▸ H.map_source hm⟩
  let r : ℝ →L[ℝ] Fin N → ℝ := ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) p
  have hV := isOpen_setOf_symm_eq H (continuous_single (A := fun _ : Fin N ↦ ℝ) p) x
    fun X ↦ by rw [hHf, hΨx]
  obtain ⟨A, O, hA, hO, hJA, hxO, hAO⟩ := generalized_tube_lemma hJ (isCompact_singleton (x := x))
    hV fun z hz ↦ by
      obtain ⟨hX, hs⟩ := hz
      rw [show z = (z.1, x) from Prod.ext rfl hs]
      exact ⟨(hsrc _ hX).2, fun _ ↦ (hsrc _ hX).1⟩
  refine ⟨A, O, fun z ↦ (H.symm (Pi.single p z.1, z.2)).1 - Pi.single p z.1, hA, hJA, hO,
    hxO (mem_singleton x), ?_, fun X hX s hs ↦ ?_⟩
  · have h₁ := ((hH.comp_right H.open_target r).mono
      (V := A ×ˢ O) fun z hz ↦ (hAO hz).1)
    exact IsSmoothAlongFibres.comp_contDiff (g := fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ w.1 - w.2)
      (contDiff_fst.sub contDiff_snd)
      (h₁.prodMk (IsSmoothAlongFibres.of_contDiff (g := fun X : ℝ ↦ r X) r.contDiff))
      (hA.prod hO)
  · obtain ⟨hmem, hx'⟩ := hAO (show (X, s) ∈ A ×ˢ O from ⟨hX, hs⟩)
    set y := H.symm (Pi.single p X, s)
    have hy := (hHf y).symm.trans (H.right_inv hmem)
    have hys : y.2 = s := congrArg Prod.snd hy
    have hyp : ∀ i, (if i = p then y.1 p else fibreDeriv G y (Pi.single i 1)) =
        (Pi.single p X : Fin N → ℝ) i := fun i ↦ congrFun (congrArg Prod.fst hy) i
    refine ⟨by simpa [sub_eq_zero] using hyp p, fun h ↦ ?_, fun v hv ↦ ?_⟩
    · simp [y, hx' h]
    · rw [add_sub_cancel, show (y.1, s) = y from Prod.ext rfl hys.symm]
      exact apply_eq_zero_of_forall_ne (fun i hi ↦ by simpa [hi] using hyp i) hv

/-- Adding to a function with positive third derivative one smooth along fibres, zero off a
compact set and at one parameter keeps it positive at the parameters nearby. -/
theorem eventually_third_pos {g₀ : ℝ → ℝ} (hg₀ : ContDiff ℝ ∞ g₀)
    (h₀ : ∀ X, 0 < iteratedDeriv 3 g₀ X) {O : Set P} (hO : IsOpen O) {x : P} (hxO : x ∈ O)
    {Δ : ℝ × P → ℝ} (hΔ : IsSmoothAlongFibres Δ (univ ×ˢ O)) {K : Set ℝ} (hK : IsCompact K)
    (hout : ∀ X, X ∉ K → ∀ s, Δ (X, s) = 0) (hx : ∀ X, Δ (X, x) = 0) :
    ∀ᶠ s in 𝓝 x, ∀ X, 0 < iteratedDeriv 3 (fun X ↦ g₀ X + Δ (X, s)) X := by
  have hF : IsSmoothAlongFibres (fun z : ℝ × P ↦ g₀ z.1 + Δ z) (univ ×ˢ O) :=
    (IsSmoothAlongFibres.of_contDiff (g := g₀) hg₀).add hΔ
  have hev : ∀ᶠ s in 𝓝 x, ∀ X ∈ K, 0 < iteratedDeriv 3 (fun X ↦ g₀ X + Δ (X, s)) X := by
    refine hK.eventually_forall_of_forall_eventually fun X _ ↦ ?_
    have h₁ : ContinuousAt (fun w : P × ℝ ↦
        iteratedFDeriv ℝ 3 (fun X ↦ g₀ X + Δ (X, w.1)) w.2) (x, X) :=
      ContinuousAt.comp (f := fun w : P × ℝ ↦ (w.2, w.1))
        ((hF.2 3).continuousAt ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hxO⟩)) (by fun_prop)
    have h₂ := (continuous_eval_const (fun _ : Fin 3 ↦ (1 : ℝ))).continuousAt.comp h₁
    refine ((continuousAt_const (y := (0 : ℝ))).eventually_lt h₂ ?_).mono fun w hw ↦ ?_
    · change 0 < iteratedFDeriv ℝ 3 (fun X ↦ g₀ X + Δ (X, x)) X fun _ ↦ 1
      simp only [hx, add_zero]
      rw [← iteratedDeriv_eq_iteratedFDeriv]
      exact h₀ X
    · rw [iteratedDeriv_eq_iteratedFDeriv]
      exact hw
  filter_upwards [hev] with s hs X
  by_cases hX : X ∈ K
  · exact hs X hX
  · rw [(show (fun X ↦ g₀ X + Δ (X, s)) =ᶠ[𝓝 X] g₀ from
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hX)
        fun Y hY ↦ by simp [hout Y hY s]).iteratedDeriv_eq 3]
    exact h₀ X

/-- A function with positive third derivative plus a part of one keeping it positive has positive
third derivative. -/
theorem third_pos_add_smul {g₀ Δ : ℝ → ℝ} {X t : ℝ} (hg₀ : ContDiffAt ℝ 3 g₀ X)
    (hΔ : ContDiffAt ℝ 3 Δ X) (h₀ : 0 < iteratedDeriv 3 g₀ X)
    (h₁ : 0 < iteratedDeriv 3 (fun X ↦ g₀ X + Δ X) X) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < iteratedDeriv 3 (fun X ↦ g₀ X + t • Δ X) X := by
  rw [iteratedDeriv_fun_add hg₀ hΔ] at h₁
  rw [iteratedDeriv_fun_add hg₀ (hΔ.const_smul t), iteratedDeriv_fun_const_smul hΔ t, smul_eq_mul]
  rcases le_total 0 (iteratedDeriv 3 Δ X) with hd | hd
  · linarith [mul_nonneg ht.1 hd]
  · nlinarith [ht.2]

variable (p) in
/-- In coordinates moved along the axis by the curve `c`: the function less its part of first
order across the axis, plus `g` along it. -/
def movedFold (G : (Fin N → ℝ) × P → ℝ) (c : ℝ × P → Fin N → ℝ) (g : ℝ × P → ℝ)
    (q : (Fin N → ℝ) × P) : ℝ :=
  G (q.1 + c (q.1 p, q.2), q.2) - G (Pi.single p (q.1 p) + c (q.1 p, q.2), q.2) -
    fibreDeriv G (Pi.single p (q.1 p) + c (q.1 p, q.2), q.2) (q.1 - Pi.single p (q.1 p)) +
      g (q.1 p, q.2)

/-- The function in moved coordinates is smooth along fibres. -/
theorem isSmoothAlongFibres_movedFold {G : (Fin N → ℝ) × P → ℝ} (hG : IsSmoothAlongFibres G univ)
    {c : ℝ × P → Fin N → ℝ} (hc : IsSmoothAlongFibres c univ) {g : ℝ × P → ℝ}
    (hg : IsSmoothAlongFibres g univ) : IsSmoothAlongFibres (movedFold p G c g) univ := by
  let π : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj p
  let r : ℝ →L[ℝ] Fin N → ℝ := ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) p
  have hcp : IsSmoothAlongFibres (fun q : (Fin N → ℝ) × P ↦ c (q.1 p, q.2)) univ :=
    (hc.comp_right isOpen_univ π).mono fun _ _ ↦ trivial
  have hmv : IsSmoothAlongFibres (fun q : (Fin N → ℝ) × P ↦ q.1 + c (q.1 p, q.2)) univ :=
    (IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).add hcp
  have hft : IsSmoothAlongFibres
      (fun q : (Fin N → ℝ) × P ↦ Pi.single p (q.1 p) + c (q.1 p, q.2)) univ :=
    (IsSmoothAlongFibres.of_contDiff (g := fun v ↦ r (π v)) (r.comp π).contDiff).add hcp
  exact IsSmoothAlongFibres.comp_contDiff
    (g := fun w : (ℝ × ℝ) × (((Fin N → ℝ) →L[ℝ] ℝ) × (Fin N → ℝ)) × ℝ ↦
      w.1.1 - w.1.2 - w.2.1.1 w.2.1.2 + w.2.2)
    (((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst)).sub
      ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).clm_apply
        (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))) |>.add
      (contDiff_snd.comp contDiff_snd))
    (((hG.comp hmv isOpen_univ isOpen_univ fun _ _ ↦ trivial).prodMk
      (hG.comp hft isOpen_univ isOpen_univ fun _ _ ↦ trivial)).prodMk
      ((((hG.fibreDeriv isOpen_univ).comp hft isOpen_univ isOpen_univ fun _ _ ↦ trivial).prodMk
        (IsSmoothAlongFibres.of_contDiff (g := fun v ↦ v - r (π v))
          (contDiff_id.sub (r.comp π).contDiff))).prodMk
        ((hg.comp_right isOpen_univ π).mono fun _ _ ↦ trivial))) isOpen_univ

/-- When the second derivatives have the signs across the axis and `g` has positive third
derivative, the function in moved coordinates has a fold along the axis at every parameter. -/
theorem isAxisFunction_movedFold {G : (Fin N → ℝ) × P → ℝ} (hG : IsSmoothAlongFibres G univ)
    (hGR : ∀ q, IsAxisSigned p (fibreDeriv (fibreDeriv G) q)) {c : ℝ × P → Fin N → ℝ}
    (hc : IsSmoothAlongFibres c univ) {g : ℝ × P → ℝ} (hg : IsSmoothAlongFibres g univ)
    (hg3 : ∀ s X, 0 < iteratedDeriv 3 (fun X ↦ g (X, s)) X) (s : P) :
    IsAxisFunction (fun y ↦ movedFold p G c g (y, s)) p := by
  have hF := isSmoothAlongFibres_movedFold (p := p) hG hc hg
  have hl : ∀ v w : Fin N → ℝ, HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := fun v w ↦ by
    exact Sites.hasDerivAt_add_smul _ _ _
  have hFd : ∀ u v : Fin N → ℝ, v p = 0 → fibreDeriv (movedFold p G c g) (u, s) v =
      fibreDeriv G (u + c (u p, s), s) v -
        fibreDeriv G (Pi.single p (u p) + c (u p, s), s) v := fun u v hv ↦ by
    have h₁ : HasDerivAt (fun t : ℝ ↦ movedFold p G c g (u + t • v, s))
        (fibreDeriv (movedFold p G c g) (u, s) v) 0 :=
      (hF.hasFDerivAt (q := (u, s)) trivial).comp_hasDerivAt_of_eq (0 : ℝ) (hl v u) (by simp)
    have h₂ : HasDerivAt (fun t : ℝ ↦ G (u + c (u p, s) + t • v, s))
        (fibreDeriv G (u + c (u p, s), s) v) 0 :=
      (hG.hasFDerivAt (q := (u + c (u p, s), s)) trivial).comp_hasDerivAt_of_eq (0 : ℝ)
        (hl v _) (by simp)
    let a : Fin N → ℝ := Pi.single p (u p)
    have h₃ : HasDerivAt (fun t : ℝ ↦ fibreDeriv G (a + c (u p, s), s) (u - a + t • v))
        (fibreDeriv G (a + c (u p, s), s) v) 0 :=
      (fibreDeriv G (a + c (u p, s), s)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl v (u - a))
    have e : (fun t : ℝ ↦ movedFold p G c g (u + t • v, s)) = fun t ↦
        G (u + c (u p, s) + t • v, s) - G (Pi.single p (u p) + c (u p, s), s) -
          fibreDeriv G (Pi.single p (u p) + c (u p, s), s) (u - Pi.single p (u p) + t • v) +
            g (u p, s) := funext fun t ↦ by
      have hp : (u + t • v) p = u p := by simp [hv]
      simp [movedFold, hp, add_right_comm, add_sub_right_comm]
    rw [e] at h₁
    exact h₁.unique (((h₂.sub_const _).sub h₃).add_const _)
  have hFdd : ∀ u v : Fin N → ℝ, v p = 0 → fibreDeriv (fibreDeriv (movedFold p G c g)) (u, s) v v =
      fibreDeriv (fibreDeriv G) (u + c (u p, s), s) v v := fun u v hv ↦ by
    have h₁ : HasDerivAt (fun t : ℝ ↦ fibreDeriv (movedFold p G c g) (u + t • v, s) v)
        (fibreDeriv (fibreDeriv (movedFold p G c g)) (u, s) v v) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hF.fibreDeriv isOpen_univ).hasFDerivAt (q := (u, s)) trivial).comp_hasDerivAt_of_eq
          (0 : ℝ) (hl v u) (by simp))
    have h₂ : HasDerivAt (fun t : ℝ ↦ fibreDeriv G (u + c (u p, s) + t • v, s) v)
        (fibreDeriv (fibreDeriv G) (u + c (u p, s), s) v v) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hG.fibreDeriv isOpen_univ).hasFDerivAt (q := (u + c (u p, s), s)) trivial
          ).comp_hasDerivAt_of_eq (0 : ℝ) (hl v _) (by simp))
    have e : (fun t : ℝ ↦ fibreDeriv (movedFold p G c g) (u + t • v, s) v) = fun t ↦
        fibreDeriv G (u + c (u p, s) + t • v, s) v -
          fibreDeriv G (Pi.single p (u p) + c (u p, s), s) v := funext fun t ↦ by
      rw [hFd _ v hv]
      have hp : (u + t • v) p = u p := by simp [hv]
      simp [hp, add_right_comm]
    rw [e] at h₁
    exact h₁.unique (h₂.sub_const _)
  refine ⟨fun y v hv h ↦ ?_, fun y v hv h ↦ ?_, fun X v hv ↦ ?_, fun X ↦ ?_⟩
  · change fibreDeriv (fibreDeriv (movedFold p G c g)) (y, s) v v < 0
    rw [hFdd _ v (h p le_rfl)]
    exact (hGR _).1 v hv h
  · change 0 < fibreDeriv (fibreDeriv (movedFold p G c g)) (y, s) v v
    rw [hFdd _ v (h p le_rfl)]
    exact (hGR _).2 v hv h
  · change fibreDeriv (movedFold p G c g) (Pi.single p X, s) v = 0
    rw [hFd _ v hv]
    simp
  · have e : axisRestriction (fun y ↦ movedFold p G c g (y, s)) p = fun X ↦ g (X, s) :=
      funext fun Y ↦ by simp [axisRestriction, movedFold]
    rw [e]
    exact hg3 s X

/-- A curve smooth on an open part of the axis, cut off inside it, is smooth along the whole
axis. -/
theorem isSmoothAlongFibres_bump_smul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {A : Set ℝ} {O : Set P}
    (hA : IsOpen A) (hO : IsOpen O) (hχA : tsupport χ ⊆ A) {c₀ : ℝ × P → Fin N → ℝ}
    (hc₀ : IsSmoothAlongFibres c₀ (A ×ˢ O)) :
    IsSmoothAlongFibres (fun z ↦ χ z.1 • c₀ z) (univ ×ˢ O) :=
  IsSmoothAlongFibres.of_local fun z hz ↦ by
    by_cases hu : z.1 ∈ tsupport χ
    · exact ⟨A ×ˢ O, hA.prod hO, ⟨hχA hu, hz.2⟩, IsSmoothAlongFibres.comp_contDiff
        (g := fun w : ℝ × (Fin N → ℝ) ↦ w.1 • w.2) (contDiff_fst.smul contDiff_snd)
        ((IsSmoothAlongFibres.of_contDiff (g := χ) hχ).prodMk hc₀) (hA.prod hO)⟩
    · exact ⟨(tsupport χ)ᶜ ×ˢ univ, (isClosed_tsupport χ).isOpen_compl.prod isOpen_univ,
        ⟨hu, trivial⟩, (IsSmoothAlongFibres.of_contDiff (g := fun _ ↦ (0 : Fin N → ℝ))
          contDiff_const).congr ((isClosed_tsupport χ).isOpen_compl.prod isOpen_univ)
          fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport hw.1]⟩

/-- The difference of a function along a moved axis from one on the axis, cut off, is smooth. -/
theorem isSmoothAlongFibres_bump_mul_sub {χ g₀ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hg₀ : ContDiff ℝ ∞ g₀) {G₁ : (Fin N → ℝ) × P → ℝ} (hG₁ : IsSmoothAlongFibres G₁ univ)
    {O : Set P} (hO : IsOpen O) {c₁ : ℝ × P → Fin N → ℝ}
    (hc₁ : IsSmoothAlongFibres c₁ (univ ×ˢ O)) (r : ℝ →L[ℝ] Fin N → ℝ) :
    IsSmoothAlongFibres (fun z : ℝ × P ↦ χ z.1 * (G₁ (r z.1 + c₁ z, z.2) - g₀ z.1))
      (univ ×ˢ O) :=
  have hVo : IsOpen ((univ : Set ℝ) ×ˢ O) := isOpen_univ.prod hO
  IsSmoothAlongFibres.comp_contDiff (g := fun w : ℝ × ℝ × ℝ ↦ w.1 * (w.2.1 - w.2.2))
    (contDiff_fst.mul ((contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd)))
    ((IsSmoothAlongFibres.of_contDiff (g := χ) hχ).prodMk
      ((hG₁.comp ((IsSmoothAlongFibres.of_contDiff (g := fun X : ℝ ↦ r X) r.contDiff).add hc₁) hVo
        isOpen_univ fun _ _ ↦ trivial).prodMk
        (IsSmoothAlongFibres.of_contDiff (g := g₀) hg₀))) hVo

/-- A correction cut off in the parameter keeps the third derivative positive. -/
theorem third_pos_cutoff {g₀ : ℝ → ℝ} {Δ : ℝ × P → ℝ} {θ : P → ℝ} {O : Set P}
    (hg₀ : ContDiff ℝ ∞ g₀) (h₀ : ∀ X, 0 < iteratedDeriv 3 g₀ X)
    (hΔ : IsSmoothAlongFibres Δ (univ ×ˢ O)) (hθ : ∀ s, θ s ∈ Icc (0 : ℝ) 1)
    (hθO : ∀ s, θ s = 0 ∨ (∀ X, 0 < iteratedDeriv 3 (fun X ↦ g₀ X + Δ (X, s)) X) ∧ s ∈ O)
    (s : P) (X : ℝ) : 0 < iteratedDeriv 3 (fun X ↦ g₀ X + θ s • Δ (X, s)) X := by
  rcases hθO s with hs | ⟨hsX, hsO⟩
  · simpa [hs] using h₀ X
  · exact third_pos_add_smul (g₀ := g₀) (Δ := fun X ↦ Δ (X, s))
      (hg₀.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      ((hΔ.1 (X, s) ⟨trivial, hsO⟩).of_le (WithTop.coe_le_coe.2 le_top)) (h₀ X) (hsX X)
      ⟨(hθ s).1, (hθ s).2⟩

/-- **A fold along an axis at the parameters nearby.** Near a compact set of coordinates, in
coordinates moved along the axis by a curve, a function which at one parameter has a fold along
the axis agrees with a function on all fibres with one, which is the given function there. -/
theorem exists_axisFunction_extension {f₀ : (Fin N → ℝ) → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)
    (h₀ : IsAxisFunction f₀ p) {U : Set ((Fin N → ℝ) × P)} (hU : IsOpen U)
    {G : (Fin N → ℝ) × P → ℝ} (hG : IsSmoothAlongFibres G U) {x : P}
    (hGx : ∀ u, (u, x) ∈ U → G (u, x) = f₀ u) {C : Set (Fin N → ℝ)} (hC : IsCompact C)
    (hCU : ∀ u ∈ C, (u, x) ∈ U) :
    ∃ (F : (Fin N → ℝ) × P → ℝ) (c : ℝ × P → Fin N → ℝ) (B : Set ((Fin N → ℝ) × P)),
      IsSmoothAlongFibres F univ ∧ IsSmoothAlongFibres c univ ∧ (∀ z, c z p = 0) ∧
      (∀ X, c (X, x) = 0) ∧ (∀ u, F (u, x) = f₀ u) ∧
      (∀ s, IsAxisFunction (fun y ↦ F (y, s)) p) ∧ IsOpen B ∧ (∀ u ∈ C, (u, x) ∈ B) ∧
      ∀ q ∈ B, (q.1 + c (q.1 p, q.2), q.2) ∈ U ∧ F q = G (q.1 + c (q.1 p, q.2), q.2) := by
  classical
  obtain ⟨G₁, B₁, hG₁, hG₁R, hB₁, hB₁U, hCB₁, hG₁G, hG₁x⟩ := exists_extension_of_forms
    isOpen_setOf_isAxisSigned convex_setOf_isAxisSigned hf₀
    (fun u ↦ ⟨fun v hv h ↦ h₀.neg u v hv h, fun v hv h ↦ h₀.pos u v hv h⟩) hU hG hGx hC hCU
  obtain ⟨ρ, hρ⟩ := (hC.image (continuous_apply p)).isBounded.subset_closedBall 0
  obtain ⟨A, O, c₀, hA, hJA, hO, hxO, hc₀, hc₀A⟩ :=
    exists_moved_axis hf₀ h₀ hG₁ hG₁x (isCompact_closedBall (0 : ℝ) ρ)
  obtain ⟨χ, hχ, hχ1, hχc, hχA⟩ := exists_contDiff_bump (isCompact_closedBall (0 : ℝ) ρ) hA hJA
  obtain ⟨Jo, hJo, hJJo, hJoχ⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  -- the curve cut off along the axis, near the parameter
  let c₁ : ℝ × P → Fin N → ℝ := fun z ↦ χ z.1 • c₀ z
  have hc₁ : IsSmoothAlongFibres c₁ (univ ×ˢ O) :=
    isSmoothAlongFibres_bump_smul hχ hA hO hχA hc₀
  have hc₁p : ∀ X, ∀ s ∈ O, c₁ (X, s) p = 0 ∧ (s = x → c₁ (X, s) = 0) := fun X s hs ↦ by
    by_cases hu : X ∈ tsupport χ
    · exact ⟨by simp [c₁, (hc₀A X (hχA hu) s hs).1],
        fun h ↦ by simp [c₁, (hc₀A X (hχA hu) s hs).2.1 h]⟩
    · simp [c₁, image_eq_zero_of_notMem_tsupport hu]
  -- the restriction along the curve, corrected
  let r : ℝ →L[ℝ] Fin N → ℝ := ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) p
  let g₀ : ℝ → ℝ := axisRestriction f₀ p
  have hg₀ : ContDiff ℝ ∞ g₀ := contDiff_axisRestriction hf₀
  let Δ : ℝ × P → ℝ := fun z ↦ χ z.1 * (G₁ (r z.1 + c₁ z, z.2) - g₀ z.1)
  have hΔ : IsSmoothAlongFibres Δ (univ ×ˢ O) :=
    isSmoothAlongFibres_bump_mul_sub hχ hg₀ hG₁ hO hc₁ r
  have hΔout : ∀ X, X ∉ tsupport χ → ∀ s, Δ (X, s) = 0 := fun X hX s ↦ by
    simp [Δ, image_eq_zero_of_notMem_tsupport hX]
  have hΔx : ∀ X, Δ (X, x) = 0 := fun X ↦ by
    simp [Δ, (hc₁p X x hxO).2 rfl, hG₁x, g₀, axisRestriction, r]
  have hev : ∀ᶠ s in 𝓝 x, ∀ X, 0 < iteratedDeriv 3 (fun X ↦ g₀ X + Δ (X, s)) X :=
    eventually_third_pos hg₀ h₀.third hO hxO hΔ hχc hΔout hΔx
  -- cut off in the parameter
  obtain ⟨θ, δ, hδ, hθ, hθ1, hδO, hθO, hcut⟩ :=
    exists_parameter_cutoff (V := ℝ) (inter_mem hev (hO.mem_nhds hxO))
  set c : ℝ × P → Fin N → ℝ := fun z ↦ θ z.2 • c₁ z
  have hc : IsSmoothAlongFibres c univ := hcut (hc₁.mono fun z hz ↦ ⟨trivial, hz.2.2⟩)
  have hcp : ∀ z, c z p = 0 := fun z ↦ by
    rcases hθO z.2 with h | h
    · simp [c, h]
    · simp [c, (hc₁p z.1 z.2 h.2).1]
  set g : ℝ × P → ℝ := fun z ↦ g₀ z.1 + θ z.2 • Δ z
  have hg : IsSmoothAlongFibres g univ :=
    (IsSmoothAlongFibres.of_contDiff (g := g₀) hg₀).add
      (hcut (hΔ.mono fun z hz ↦ ⟨trivial, hz.2.2⟩))
  have hg3 : ∀ s X, 0 < iteratedDeriv 3 (fun X ↦ g (X, s)) X :=
    third_pos_cutoff hg₀ h₀.third hΔ hθ hθO
  -- the function
  have hmv : IsSmoothAlongFibres (fun q : (Fin N → ℝ) × P ↦ q.1 + c (q.1 p, q.2)) univ :=
    (IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).add ((hc.comp_right isOpen_univ
      (ContinuousLinearMap.proj p : (Fin N → ℝ) →L[ℝ] ℝ)).mono fun _ _ ↦ trivial)
  refine ⟨movedFold p G₁ c g, c,
    {q | q.2 ∈ ball x δ ∧ q.1 p ∈ Jo ∧ (q.1 + c (q.1 p, q.2), q.2) ∈ B₁},
    isSmoothAlongFibres_movedFold hG₁ hc hg, hc, hcp, ?_, fun u ↦ ?_,
    isAxisFunction_movedFold hG₁ hG₁R hc hg hg3, ?_, fun u hu ↦ ?_, fun q hq ↦ ?_⟩
  · exact fun X ↦ by simp [c, (hc₁p X x hxO).2 rfl]
  · have e : c (u p, x) = 0 := by simp [c, (hc₁p (u p) x hxO).2 rfl]
    have ex : fibreDeriv G₁ (Pi.single p (u p), x) (u - Pi.single p (u p)) = 0 := by
      change fderiv ℝ (fun w ↦ G₁ (w, x)) _ _ = 0
      simp only [hG₁x]
      exact h₀.axis _ _ (by simp)
    simp [movedFold, g, hΔx, e, hG₁x, ex, g₀, axisRestriction]
  · exact (isOpen_ball.preimage continuous_snd).inter ((hJo.preimage
      ((continuous_apply p).comp continuous_fst)).inter
        (hB₁.preimage ((continuousOn_univ.1 hmv.continuousOn).prodMk continuous_snd)))
  · refine ⟨mem_ball_self hδ, hJJo (hρ ⟨u, hu, rfl⟩), ?_⟩
    simpa [c, (hc₁p (u p) x hxO).2 rfl] using hCB₁ u hu
  · obtain ⟨hs, hX, hqB⟩ := hq
    have hsO : q.2 ∈ O := (hδO hs).2
    have hχ1' : χ (q.1 p) = 1 := hJoχ _ hX
    have hA' : q.1 p ∈ A := hχA (subset_tsupport χ (by simp [hχ1']))
    have hc' : c (q.1 p, q.2) = c₀ (q.1 p, q.2) := by simp [c, c₁, hθ1 _ hs, hχ1']
    have hzero : fibreDeriv G₁ (Pi.single p (q.1 p) + c₀ (q.1 p, q.2), q.2)
        (q.1 - Pi.single p (q.1 p)) = 0 :=
      (hc₀A _ hA' _ hsO).2.2 _ (by simp)
    refine ⟨hB₁U hqB, ?_⟩
    rw [← hG₁G hqB]
    simp [movedFold, hzero, g, Δ, c₁, r, g₀, hθ1 _ hs, hχ1', hc']

end CobordismGeneral.Generation
