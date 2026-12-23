/-
Changes of the flat coordinates at a node.
-/
import Canon.Lemmas.BareCurves.Node.ChartInverse
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Changes of flat coordinates

Two systems of coordinates near a point, which are holomorphic for one almost complex structure and
in which a threefold is `ℝ³`, differ by a holomorphic map that is real on `ℝ³`.

## Main definitions

* `BareCurves.coordDeriv`: the derivative of coordinates.
* `BareCurves.IsTransition`: changes of coordinates.

## Main results

* `BareCurves.exists_contDiffAt_sub`: a holomorphic map carries simple poles to simple poles.
* `BareCurves.IsFlatChart.exists_isTransition`: the change of two systems of flat coordinates.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Calculus

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The second derivative of a holomorphic map is complex bilinear. -/
theorem fderiv_fderiv_I_smul {Φ : V → F} {x : V} (hΦ : ContDiffAt ℝ ∞ Φ x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ Φ y (Complex.I • v) = Complex.I • fderiv ℝ Φ y v) (v w : V) :
    fderiv ℝ (fderiv ℝ Φ) x v (Complex.I • w) = Complex.I • fderiv ℝ (fderiv ℝ Φ) x v w := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 (w : V) : HasFDerivAt (fun y => fderiv ℝ Φ y w) ((fderiv ℝ (fderiv ℝ Φ) x).flip w) x := by
    simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  exact congrArg (fun L : V →L[ℝ] F => L v) ((h2 (Complex.I • w)).unique
    (((h2 w).const_smul Complex.I).congr_of_eventuallyEq (h.mono fun y hy => hy w)))

/-- A real linear map that commutes with `i` is complex linear. -/
theorem map_complex_smul {L : V →L[ℝ] F} (h : ∀ v, L (Complex.I • v) = Complex.I • L v)
    (z : ℂ) (v : V) : L (z • v) = z • L v := by
  rw [← Complex.re_add_im z, add_smul, add_smul, mul_smul, mul_smul, map_add]
  simp [h]

/-- Along complex lines, maps with complex linear derivatives are holomorphic. -/
theorem hasDerivAt_comp_smul {Φ : V → F} {e : V} {b : ℂ} {L : V →L[ℝ] F}
    (h : HasFDerivAt Φ L (b • e)) (hL : ∀ z : ℂ, L (z • e) = z • L e) :
    HasDerivAt (fun b : ℂ => Φ (b • e)) (L e) b := by
  have h1 : HasFDerivAt (fun b : ℂ => Φ (b • e)) (ContinuousLinearMap.toSpanSingleton ℂ (L e)) b :=
    hasFDerivAt_of_restrictScalars ℝ (h.comp b ((ContinuousLinearMap.id ℝ ℂ).smulRight
      e).hasFDerivAt) (by ext z; simpa using (hL z).symm)
  simpa using h1.hasDerivAt

/-- The derivative of a holomorphic map in a fixed direction is holomorphic along complex lines. -/
private theorem hasDerivAt_fderiv_apply {Φ : V → F} {e : V} {b : ℂ}
    (hΦ : ContDiffAt ℝ ∞ Φ (b • e)) (h : ∀ᶠ y in 𝓝 (b • e), ∀ v,
      fderiv ℝ Φ y (Complex.I • v) = Complex.I • fderiv ℝ Φ y v) (f : V) :
    HasDerivAt (fun b : ℂ => fderiv ℝ Φ (b • e) f) (fderiv ℝ (fderiv ℝ Φ) (b • e) e f) b := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Φ) (b • e) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : IsSymmSndFDerivAt ℝ Φ (b • e) := hΦ.isSymmSndFDerivAt (by simp [ENat.LEInfty.out])
  have h3 : HasFDerivAt (fun y => fderiv ℝ Φ y f) ((fderiv ℝ (fderiv ℝ Φ) (b • e)).flip f)
      (b • e) := by
    simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const f (b • e))
  refine hasDerivAt_comp_smul h3 fun z => ?_
  simpa [h2.eq f] using map_complex_smul (fderiv_fderiv_I_smul hΦ h f) z e

/-- The difference quotients of a holomorphic function are holomorphic. -/
private theorem eventually_differentiableAt_dslope [CompleteSpace F] {z : ℂ → F}
    (hz : ∀ᶠ b in 𝓝 0, DifferentiableAt ℂ z b) :
    ∀ᶠ b in 𝓝 0, DifferentiableAt ℂ (dslope z 0) b := by
  obtain ⟨O, hO, ho, h0⟩ := _root_.eventually_nhds_iff.1 hz
  filter_upwards [ho.mem_nhds h0] with b hb
  exact ((Complex.differentiableOn_dslope (ho.mem_nhds h0)).2 fun b hb =>
    (hO b hb).differentiableWithinAt).differentiableAt (ho.mem_nhds hb)

/-- Holomorphic functions are smooth. -/
private theorem contDiffAt_of_eventually [CompleteSpace F] {z : ℂ → F}
    (hz : ∀ᶠ b in 𝓝 0, DifferentiableAt ℂ z b) : ContDiffAt ℝ ∞ z 0 :=
  (DifferentiableOn.analyticAt (fun _ hb => hb.differentiableWithinAt)
    hz).contDiffAt.restrict_scalars ℝ

/-- **Cancellation of poles.** The derivative of a holomorphic map `Φ` in a direction `f`, divided
by the coordinate `b` of a complex line, has a simple pole, which is a multiple of the one in the
coordinate of the image of the line. -/
theorem exists_contDiffAt_sub [CompleteSpace F] {Φ : V → F}
    (hΦ : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ Φ y)
    (h : ∀ᶠ y in 𝓝 0, ∀ v, fderiv ℝ Φ y (Complex.I • v) = Complex.I • fderiv ℝ Φ y v)
    (h0 : Φ 0 = 0) {e f : V} {e' f' : F} {l : F →L[ℂ] ℂ} (hl : l e' = 1) {s t : ℂ} (hs : s ≠ 0)
    (he : fderiv ℝ Φ 0 e = s • e') (hf : fderiv ℝ Φ 0 f = t • f') :
    ∃ g : ℂ → F, ContDiffAt ℝ ∞ g 0 ∧ (∃ k : ℂ, g 0 = fderiv ℝ (fderiv ℝ Φ) 0 e f + k • f') ∧
      ∀ᶠ b in 𝓝 0, b ≠ 0 →
        b⁻¹ • fderiv ℝ Φ (b • e) f - (s * t * (l (Φ (b • e)))⁻¹) • f' = g b := by
  have hc : Tendsto (fun b : ℂ => b • e) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' (0 : ℂ) 0 (zero_smul ℂ e)
  have h1 := hc.eventually (hΦ.and (eventually_eventually_nhds.2 h))
  -- the derivative
  set D : ℂ → F := fun b => fderiv ℝ Φ (b • e) f with hDdef
  have hD : ∀ᶠ b in 𝓝 0, HasDerivAt D (fderiv ℝ (fderiv ℝ Φ) (b • e) e f) b := by
    filter_upwards [h1] with b hb using hasDerivAt_fderiv_apply hb.1 hb.2 f
  have hD0 : D 0 = t • f' := by simp [hDdef, hf]
  -- the coordinate
  set a : ℂ → ℂ := fun b => l (Φ (b • e)) with hadef
  have ha : ∀ᶠ b in 𝓝 0, HasDerivAt a (l (fderiv ℝ Φ (b • e) e)) b := by
    filter_upwards [h1] with b hb
    have h2 := (hasDerivAt_comp_smul (hb.1.differentiableAt (by simp)).hasFDerivAt
      fun z => map_complex_smul hb.2.self_of_nhds z e)
    exact l.hasFDerivAt.comp_hasDerivAt b h2
  have ha0 : a 0 = 0 := by simp [hadef, h0]
  have ha1 : dslope a 0 0 = s := by
    rw [dslope_same, ha.self_of_nhds.deriv]
    simp [he, hl]
  -- the quotients
  have hd1 := eventually_differentiableAt_dslope (hD.mono fun b hb => hb.differentiableAt)
  have hd2 := eventually_differentiableAt_dslope (ha.mono fun b hb => hb.differentiableAt)
  have hd3 := eventually_differentiableAt_dslope hd2
  refine ⟨fun b => dslope D 0 b + (t * dslope (dslope a 0) 0 b * (dslope a 0 b)⁻¹) • f', ?_,
    ⟨t * dslope (dslope a 0) 0 0 * (dslope a 0 0)⁻¹, ?_⟩, ?_⟩
  · exact (contDiffAt_of_eventually hd1).add (((contDiffAt_const.mul
      (contDiffAt_of_eventually hd3)).mul ((contDiffAt_of_eventually hd2).inv (ha1 ▸ hs))).smul
        contDiffAt_const)
  · beta_reduce
    rw [dslope_same D, hD.self_of_nhds.deriv, zero_smul]
  · filter_upwards [hd2.self_of_nhds.continuousAt.eventually_ne (ha1 ▸ hs)] with b hb hb0
    have h2 : D b = t • f' + b • dslope D 0 b := by
      rw [← hD0, ← sub_eq_iff_eq_add', ← sub_smul_dslope, sub_zero]
    have h3 : a b = b * dslope a 0 b := by
      simpa [ha0] using (sub_smul_dslope a 0 b).symm
    have h4 : dslope a 0 b = s + b * dslope (dslope a 0) 0 b := by
      rw [← ha1, ← sub_eq_iff_eq_add']
      simpa using (sub_smul_dslope (dslope a 0) 0 b).symm
    change b⁻¹ • D b - (s * t * (a b)⁻¹) • f' = _
    rw [h2, h3, smul_add, inv_smul_smul₀ hb0, smul_smul, add_comm, add_sub_assoc, ← sub_smul]
    congr 2
    field_simp
    rw [h4]
    ring

end Calculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The derivative of coordinates. -/
def coordDeriv (φ : X → Fin 3 → ℂ) (x : X) : E →L[ℝ] Fin 3 → ℂ :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) φ x

variable (E) in
/-- The map `Φ` changes the coordinates `ψ`, near a point where they vanish, to `φ`; it is
holomorphic and real. -/
structure IsTransition (φ ψ : X → Fin 3 → ℂ) (x₀ : X) (Φ : (Fin 3 → ℂ) → Fin 3 → ℂ) : Prop where
  zero : Φ 0 = 0
  contDiffAt : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ Φ y
  fderiv_I_smul : ∀ᶠ y in 𝓝 0, ∀ v, fderiv ℝ Φ y (Complex.I • v) = Complex.I • fderiv ℝ Φ y v
  injective : Function.Injective (fderiv ℝ Φ 0)
  im_eq_zero : ∀ᶠ y in 𝓝 0, (∀ j, (y j).im = 0) → ∀ j, (Φ y j).im = 0
  eq : ∀ᶠ x in 𝓝 x₀, φ x = Φ (ψ x) ∧
    ∀ v : E, coordDeriv φ x v = fderiv ℝ Φ (ψ x) (coordDeriv ψ x v)

variable {M : Type} {i : M → X} {J₁ J₂ : ℝ → EndoField E X} {φ ψ : ℝ → X → Fin 3 → ℂ}
  {U V : Set (ℝ × X)}

/-- Flat coordinates are smooth at each time. -/
theorem IsFlatChart.contMDiffAt_slice (h : IsFlatChart J₁ i φ U) {q : ℝ × X} (hq : q ∈ U) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (φ q.1) q.2 :=
  (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hq)).comp (f := Prod.mk q.1) q.2
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- Two systems of flat coordinates with one complex structure differ by a real holomorphic map. -/
theorem IsFlatChart.exists_isTransition [IsManifold 𝓘(ℝ, E) ∞ X] (hE : Module.finrank ℝ E = 6)
    (hφ : IsFlatChart J₁ i φ U) (hψ : IsFlatChart J₂ i ψ V) {x₀ : X} (hU : (0, x₀) ∈ U)
    (hV : (0, x₀) ∈ V) (hφ0 : φ 0 x₀ = 0) (hψ0 : ψ 0 x₀ = 0)
    (hJ : ∀ᶠ x in 𝓝 x₀, J₁ 0 x = J₂ 0 x) : ∃ Φ, IsTransition E (φ 0) (ψ 0) x₀ Φ := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨Z, G, hZ, hG, hGφ, hφG⟩ := hψ.exists_inverse hE
  have h0 : G 0 0 = x₀ := by simpa [hψ0] using (hφG (0, x₀) hV).2
  have h0Z : ((0 : ℝ), (0 : Fin 3 → ℂ)) ∈ Z := by simpa [hψ0] using (hφG (0, x₀) hV).1
  have hGs {y : Fin 3 → ℂ} (hy : ((0 : ℝ), y) ∈ Z) :
      ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) ∞ (G 0) y :=
    (hG.contMDiffAt (hZ.mem_nhds hy)).comp (f := Prod.mk 0) y
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  -- the coordinates at which all maps are defined
  have hW : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℂ),
      (0, y) ∈ Z ∧ (0, G 0 y) ∈ U ∧ J₁ 0 (G 0 y) = J₂ 0 (G 0 y) := by
    have h1 : Tendsto (G 0) (𝓝 0) (𝓝 x₀) := h0 ▸ (hGs h0Z).continuousAt
    have h2 : ∀ᶠ x in 𝓝 x₀, (0, x) ∈ U :=
      (hφ.isOpen.preimage (by fun_prop : Continuous fun x : X => ((0 : ℝ), x))).mem_nhds hU
    have h3 : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℂ), (0, y) ∈ Z :=
      (hZ.preimage (by fun_prop : Continuous fun y : Fin 3 → ℂ => ((0 : ℝ), y))).mem_nhds h0Z
    exact h3.and (h1.eventually (h2.and hJ))
  have hd {y : Fin 3 → ℂ} (hy : (0, y) ∈ Z) {χ : X → Fin 3 → ℂ}
      (hχ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ χ (G 0 y)) (v : Fin 3 → ℂ) :
      fderiv ℝ (χ ∘ G 0) y v =
        coordDeriv (E := E) χ (G 0 y) (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (G 0) y v) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (hχ.mdifferentiableAt (by simp))
      ((hGs hy).mdifferentiableAt (by simp))]
    rfl
  have hd' {y : Fin 3 → ℂ} (hy : (0, y) ∈ Z) (v : Fin 3 → ℂ) :
      coordDeriv (E := E) (ψ 0) (G 0 y) (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (G 0) y v) = v := by
    have h1 : ψ 0 ∘ G 0 =ᶠ[𝓝 y] id := by
      filter_upwards [(hZ.preimage (by fun_prop : Continuous fun y : Fin 3 → ℂ =>
        ((0 : ℝ), y))).mem_nhds hy] with y' hy' using (hGφ _ hy').2
    rw [← hd hy (hψ.contMDiffAt_slice (hGφ _ hy).1), h1.fderiv_eq, fderiv_id]
    rfl
  refine ⟨φ 0 ∘ G 0, by simp [h0, hφ0], ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hW] with y hy
    exact ((hφ.contMDiffAt_slice hy.2.1).comp y (hGs hy.1)).contDiffAt
  · filter_upwards [hW] with y hy v
    have h1 : mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (G 0) y (Complex.I • v) =
        J₁ 0 (G 0 y) (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (G 0) y v) := by
      refine hψ.injective_mfderiv _ (hGφ _ hy.1).1 ((hd' hy.1 _).trans ?_)
      rw [hy.2.2]
      exact ((hψ.mfderiv_structure _ (hGφ _ hy.1).1 _).trans
        (congrArg (Complex.I • ·) (hd' hy.1 v))).symm
    rw [hd hy.1 (hφ.contMDiffAt_slice hy.2.1), hd hy.1 (hφ.contMDiffAt_slice hy.2.1), h1]
    exact hφ.mfderiv_structure _ hy.2.1 _
  · intro v w hvw
    rw [hd h0Z (hφ.contMDiffAt_slice (h0.symm ▸ hU)),
      hd h0Z (hφ.contMDiffAt_slice (h0.symm ▸ hU))] at hvw
    rw [← hd' h0Z v, ← hd' h0Z w]
    exact congrArg _ (hφ.injective_mfderiv (0, G 0 0) (h0.symm ▸ hU) hvw)
  · filter_upwards [hW] with y hy hy0
    refine (hφ.mem_range_iff _ hy.2.1).1 ((hψ.mem_range_iff _ (hGφ _ hy.1).1).2 ?_)
    simpa [(hGφ _ hy.1).2] using hy0
  · filter_upwards [(hφ.isOpen.preimage (by fun_prop : Continuous fun x : X =>
      ((0 : ℝ), x))).mem_nhds hU, (hψ.isOpen.preimage (by fun_prop : Continuous fun x : X =>
        ((0 : ℝ), x))).mem_nhds hV] with x hx hx'
    obtain ⟨h1, h2⟩ := hφG _ hx'
    refine ⟨congrArg (φ 0) h2.symm, fun v => ?_⟩
    have h3 : G 0 (ψ 0 x) = x := h2
    have h4 := hd' h1 (coordDeriv (E := E) (ψ 0) x v)
    have h5 := hd h1 (hφ.contMDiffAt_slice (q := (0, G 0 (ψ 0 x))) (h3.symm ▸ hx))
      (coordDeriv (E := E) (ψ 0) x v)
    rw [h3] at h4 h5
    exact (h5.trans (congrArg (coordDeriv (E := E) (φ 0) x) (hψ.injective_mfderiv _ hx' h4))).symm

section Real

/-- The derivatives of a real map are real. -/
private theorem im_fderiv_apply_eq_zero {g : (Fin 3 → ℂ) → Fin 3 → ℂ} {y v : Fin 3 → ℂ}
    (hg : DifferentiableAt ℝ g y)
    (h : ∀ᶠ y' in 𝓝 y, (∀ j, (y' j).im = 0) → ∀ j, (g y' j).im = 0) (hy : ∀ j, (y j).im = 0)
    (hv : ∀ j, (v j).im = 0) (j : Fin 3) : (fderiv ℝ g y v j).im = 0 := by
  let A : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj j)
  have h1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h2 : HasDerivAt (fun t : ℝ => A (g (y + t • v))) (A (fderiv ℝ g y v)) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0
      (HasFDerivAt.comp_hasDerivAt_of_eq 0 hg.hasFDerivAt h1 (by simp))
  have h3 : (fun t : ℝ => A (g (y + t • v))) =ᶠ[𝓝 0] fun _ => 0 := by
    have h4 : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by simpa using h1.continuousAt.tendsto
    filter_upwards [h4.eventually h] with t ht using ht (fun j => by simp [hy j, hv j]) j
  exact h2.deriv.symm.trans (h3.deriv_eq.trans (deriv_const 0 0))

variable {φ ψ : X → Fin 3 → ℂ} {x₀ : X} {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ}
  (hT : IsTransition E φ ψ x₀ Φ) {v v' : Fin 3 → ℂ} (hv : ∀ j, (v j).im = 0)
  (hv' : ∀ j, (v' j).im = 0)
include hT hv

/-- The derivatives of a change of flat coordinates are real. -/
theorem IsTransition.eventually_im_fderiv_eq_zero :
    ∀ᶠ y in 𝓝 0, (∀ j, (y j).im = 0) → ∀ j, (fderiv ℝ Φ y v j).im = 0 := by
  filter_upwards [eventually_eventually_nhds.2 hT.im_eq_zero, hT.contDiffAt] with y hy hΦ hy'
    using im_fderiv_apply_eq_zero (hΦ.differentiableAt (by simp)) hy hy' hv

include hv' in
/-- The second derivatives of a change of flat coordinates are real. -/
theorem IsTransition.im_fderiv_fderiv_eq_zero (j : Fin 3) :
    (fderiv ℝ (fderiv ℝ Φ) 0 v' v j).im = 0 := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Φ) 0 :=
    (hT.contDiffAt.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun y => fderiv ℝ Φ y v) ((fderiv ℝ (fderiv ℝ Φ) 0).flip v) 0 := by
    simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)
  have h3 := im_fderiv_apply_eq_zero h2.differentiableAt (hT.eventually_im_fderiv_eq_zero hv)
    (by simp) hv' j
  rwa [h2.fderiv] at h3

end Real

end BareCurves
