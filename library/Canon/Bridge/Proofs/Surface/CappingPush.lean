/-
An isotopy of a capped surface that pushes a compact set off the closed discs.
-/
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Virtual.ThickenedBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing compact sets off the discs of a capping

A compact set of a capped surface missing the centres of the discs is pushed off the closed discs
by a radial stretch in each of the planes about them, joined to the identity by such stretches.

## Main results

* `QuantumRep.exists_radialStretch`: smooth injective maps of the plane, the identity outside a
  ball, from the identity to one sending everything outside a small ball outside the unit ball.
* `QuantumRep.Capping.exists_push`: the push.
-/

open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Bijective linear maps near a given one differ from it by a map of positive determinant. -/
private theorem eventually_exists_det_pos [FiniteDimensional ℝ E'] (L₀ : E →L[ℝ] E')
    (hL : Function.Bijective L₀) :
    ∀ᶠ T : E →L[ℝ] E' in 𝓝 L₀, Function.Bijective T →
      ∃ G : E' ≃ₗ[ℝ] E', 0 < LinearMap.det G.toLinearMap ∧ ∀ v, G (L₀ v) = T v := by
  let e : E ≃ₗ[ℝ] E' := LinearEquiv.ofBijective L₀.toLinearMap hL
  let S : E' →L[ℝ] E := LinearMap.toContinuousLinearMap e.symm.toLinearMap
  have hS : ∀ v, S (L₀ v) = v := fun v => e.symm_apply_apply v
  have hS' : ∀ w, L₀ (S w) = w := fun w => e.apply_symm_apply w
  have hc : Continuous fun T : E →L[ℝ] E' => (T.comp S).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp continuous_const)
  have h1 : L₀.comp S = ContinuousLinearMap.id ℝ E' := ContinuousLinearMap.ext hS'
  have h1' : (ContinuousLinearMap.id ℝ E').det = 1 := LinearMap.det_id
  have h2 : 0 < (L₀.comp S).det := by
    rw [h1, h1']
    exact one_pos
  have h3 : ∀ᶠ T : E →L[ℝ] E' in 𝓝 L₀, 0 < (T.comp S).det :=
    (hc.tendsto L₀).eventually (lt_mem_nhds h2)
  filter_upwards [h3] with T hpos hT
  let G : E' ≃ₗ[ℝ] E' := e.symm.trans (LinearEquiv.ofBijective T.toLinearMap hT)
  have hG : G.toLinearMap = (T.comp S).toLinearMap := LinearMap.ext fun _ => rfl
  refine ⟨G, ?_, fun v => congrArg T (hS v)⟩
  rw [hG]
  exact hpos

private theorem map_symm_eq {ι : Type*} {a a' : _root_.Orientation ℝ E' ι} {B : E' ≃ₗ[ℝ] E'}
    (h : _root_.Orientation.map ι B a' = a) : _root_.Orientation.map ι B.symm a = a' :=
  (Equiv.symm_apply_eq (_root_.Orientation.map ι B)).2 h.symm

/-- For a jointly `C¹` family of maps with bijective differentials at a point, preserving
orientation there is locally constant in the parameter. -/
private theorem eventually_preservesAt_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f t₀) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  let D : ℝ → E →L[ℝ] E' := fun t => inTangentCoordinates I I' (fun _ : ℝ => x₀)
    (fun t => f t x₀) (fun t => mfderiv I I' (f t) x₀) t₀ t
  let L : ℝ → E →L[ℝ] E' := fun t => mfderiv I I' (f t) x₀
  have hL : ∀ t, Function.Bijective (L t) := hbij
  have hDL : D t₀ = L t₀ := hD₀
  have hT : Filter.Tendsto D (𝓝 t₀) (𝓝 (L t₀)) := by
    rw [← hDL]
    exact hD
  have h3 := hT.eventually (eventually_exists_det_pos (L t₀) (hL t₀))
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, D t v = B' (L t v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    refine h9.trans ?_
    refine Eq.trans ?_ (hB' (mfderiv I I' (f t) x₀ v)).symm
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  have hDb : Function.Bijective (D t) := by
    have h : ⇑(D t) = ⇑B' ∘ ⇑(L t) := funext hDx
    rw [h]
    exact B'.bijective.comp (hL t)
  obtain ⟨G, hG, hGv⟩ := ht3 hDb
  let b : _root_.Orientation ℝ E' (Fin (Module.finrank ℝ E')) := o'.toFun (f t₀ x₀)
  have hGo : _root_.Orientation.map (Fin (Module.finrank ℝ E')) G b = b :=
    (_root_.Orientation.map_eq_iff_det_pos b G (Fintype.card_fin _)).2 hG
  have hLs : ∀ v : E, L t v = B'.symm (D t v) := fun v =>
    B'.eq_symm_apply.2 (hDx v).symm
  have hLs₀ : ∀ v : E, L t₀ v = G.symm (D t v) := fun v => by
    rw [← hGv v, LinearEquiv.symm_apply_apply]
  constructor
  · intro h
    have h1 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t x₀)) (L t) := h
    have h2 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) (D t) :=
      CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'.symm
        (by rw [_root_.Orientation.map_refl]; rfl) (map_symm_eq (E' := E') hB'o) h1 hLs
    have h4 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) (L t₀) :=
      CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) G
        (by rw [_root_.Orientation.map_refl]; rfl) hGo h2 (fun v => (hGv v).symm)
    exact h4
  · intro h
    have h1 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) (L t₀) := h
    have h2 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) (D t) :=
      CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) G.symm
        (by rw [_root_.Orientation.map_refl]; rfl) (map_symm_eq (E' := E') hGo) h1 hLs₀
    have h4 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t x₀)) (L t) :=
      CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
        (by rw [_root_.Orientation.map_refl]; rfl) hB'o h2 hDx
    exact h4

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem preservesAt_of_family [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have hev : ∀ s, ∀ᶠ r in 𝓝 s, (o.PreservesAt o' (f r) x₀ ↔ o.PreservesAt o' (f s) x₀) :=
    fun s => eventually_preservesAt_iff (hf s) hbij
  have hS : IsClopen {r : ℝ | o.PreservesAt o' (f r) x₀} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun s hs => ?_⟩, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
    · filter_upwards [hev s] with r hr using fun h => hs (hr.1 h)
    · filter_upwards [hev s] with r hr using hr.2 hs
  have ht : t ∈ {r : ℝ | o.PreservesAt o' (f r) x₀} := by
    rw [hS.eq_univ ⟨t₀, h₀⟩]
    exact Set.mem_univ t
  exact ht

end Manifold

namespace QuantumRep

/-- The derivative of the smooth transition is bounded on the half-line up to `2`. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ (2 : ℝ), |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, hM0, fun t ht => ?_⟩
  rcases lt_or_ge t 0 with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [this.deriv_eq, deriv_const, abs_zero]
    exact hM0
  · exact hM t ⟨h, ht⟩

/-- Radial stretches of the plane from the identity, the identity outside a ball, ending in one
that carries the outside of the `ε`-ball outside the unit ball. -/
theorem exists_radialStretch {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (k : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), ContDiff ℝ ∞
        (uncurry k) ∧ (∀ u, Injective (k u)) ∧
      (∀ u y, Bijective (fderiv ℝ (k u) y)) ∧ (∀ y, k 0 y = y) ∧
      (∀ u y, ρ < ‖y‖ → k u y = y) ∧ ∀ y, ε ≤ ‖y‖ → 1 < ‖k 1 y‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_deriv_smoothTransition_le
  set L : ℝ := Real.log (2 / ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set R : ℝ := 2 * L * M + 1 with hR
  have hR1 : 1 ≤ R := by nlinarith [mul_nonneg hL0 hM0]
  have hR0 : 0 < R := by linarith
  let v : ℝ → ℝ := Real.smoothTransition
  let a : ℝ → ℝ := fun s => L * Real.smoothTransition (2 - Real.log (1 + s) / R)
  let k : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u y => Real.exp
      (v u * a (‖y‖ ^ 2)) • y
  have hv : ∀ u, 0 ≤ v u ∧ v u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have ha0 : ∀ s, 0 ≤ a s := fun s => mul_nonneg hL0 (Real.smoothTransition.nonneg _)
  have hk : ContDiff ℝ ∞ (uncurry k) := by
    refine ((Real.contDiff_exp.comp ?_).smul contDiff_snd)
    refine (Real.smoothTransition.contDiff.comp contDiff_fst).mul ?_
    refine contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub ?_))
    refine ContDiff.div_const (ContDiff.log ?_ fun p => ?_) _
    · exact contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
    · positivity
  -- the derivative of the amount
  have hda : ∀ s, 0 ≤ s → ∃ a', HasDerivAt a a' s ∧ |2 * (a' * s)| < 1 := by
    intro s hs
    have h1 : HasDerivAt (fun s => 2 - Real.log (1 + s) / R) (-((1 / (1 + s)) / R)) s :=
      ((((hasDerivAt_id s).const_add 1).log (by simp; linarith)).div_const R).const_sub 2
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (2 - Real.log (1 + s) / R)) (2 - Real.log (1 + s) / R) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h3 : HasDerivAt (fun t => Real.smoothTransition (2 - Real.log (1 + t) / R))
        (deriv Real.smoothTransition (2 - Real.log (1 + s) / R) * -((1 / (1 + s)) / R)) s :=
      HasDerivAt.comp (h := fun t => 2 - Real.log (1 + t) / R) (h₂ := Real.smoothTransition) s h2 h1
    refine ⟨_, h3.const_mul L, ?_⟩
    set d := deriv Real.smoothTransition (2 - Real.log (1 + s) / R)
    have hd : |d| ≤ M := hM _ (by
      have : 0 ≤ Real.log (1 + s) / R := div_nonneg (Real.log_nonneg (by linarith)) hR0.le
      linarith)
    have h3 : 2 * (L * (d * -(1 / (1 + s) / R)) * s) = -(2 * L * d) / R * (s / (1 + s)) := by
      field_simp
    rw [h3, abs_mul, abs_div, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hL0),
      abs_of_pos hR0, abs_of_nonneg (by positivity : 0 ≤ s / (1 + s))]
    calc 2 * L * |d| / R * (s / (1 + s)) ≤ 2 * L * M / R * 1 := by
          refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ < 1 := by rw [mul_one, div_lt_one hR0]; linarith
  -- injectivity
  have hinj : ∀ u, Injective (k u) := by
    intro u y y' h
    let φ : ℝ → ℝ := fun s => s * Real.exp (2 * (v u * a s))
    have hφd : ∀ s, 0 ≤ s → ∃ φ', HasDerivAt φ φ' s ∧ 0 < φ' := by
      intro s hs
      obtain ⟨a', ha', hlt⟩ := hda s hs
      refine ⟨_, (hasDerivAt_id s).mul ((ha'.const_mul (v u)).const_mul 2).exp, ?_⟩
      have h1 : |v u * (2 * (a' * s))| < 1 := by
        rw [abs_mul, abs_of_nonneg (hv u).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hv u).2).trans_lt hlt
      have h2 := (abs_lt.1 h1).1
      simp only [id_eq, one_mul]
      nlinarith [Real.exp_pos (2 * (v u * a s))]
    have hmono : StrictMonoOn φ (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s hs => ?_) fun s hs => ?_
      · exact (hφd s hs).choose_spec.1.continuousAt.continuousWithinAt
      · rw [interior_Ici] at hs
        obtain ⟨φ', h1, h2⟩ := hφd s hs.le
        rwa [h1.deriv]
    have hsq : ∀ y, ‖k u y‖ ^ 2 = φ (‖y‖ ^ 2) := fun y => by
      simp only [k, φ, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
        ← Real.exp_nat_mul]
      push_cast
      ring
    have hn : ‖y‖ ^ 2 = ‖y'‖ ^ 2 :=
      hmono.injOn (sq_nonneg ‖y‖) (sq_nonneg ‖y'‖) (by rw [← hsq, ← hsq, h])
    simp only [k, hn] at h
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (Real.exp_ne_zero _) h
  -- injectivity of the differentials
  have hdinj : ∀ u y, Bijective (fderiv ℝ (k u) y) := by
    intro u y
    obtain ⟨a', ha', hlt⟩ := hda (‖y‖ ^ 2) (sq_nonneg _)
    have hsq : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 2)) => ‖y‖ ^ 2) (2 • (innerSL ℝ) y) y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have h1 := (((ha'.comp_hasFDerivAt y hsq).const_mul (v u)).exp).smul (hasFDerivAt_id y)
    have hk' : fderiv ℝ (k u) y = _ := h1.fderiv
    have hfd : ∀ w, fderiv ℝ (k u) y w = Real.exp (v u * a (‖y‖ ^ 2)) •
        (w + (2 * (v u * a') * ⟪y, w⟫) • y) := fun w => by
      rw [hk']
      simp only [comp_apply, id_eq, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, coe_innerSL_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, smul_add, smul_smul]
      congr 2
      ring
    have hi : Injective (fderiv ℝ (k u) y) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      rw [hfd, smul_eq_zero, or_iff_right (Real.exp_ne_zero _)] at hw
      have h2 : ⟪y, w⟫ * (1 + v u * (2 * (a' * ‖y‖ ^ 2))) = 0 := by
        have := congrArg (fun z => ⟪y, z⟫) hw
        simp only [inner_add_right, inner_smul_right, inner_zero_right,
          real_inner_self_eq_norm_sq] at this
        linear_combination this
      have h3 : 0 < 1 + v u * (2 * (a' * ‖y‖ ^ 2)) := by
        obtain ⟨h4, h5⟩ := abs_lt.1 hlt
        nlinarith [(hv u).1, (hv u).2]
      rw [mul_eq_zero, or_iff_left h3.ne'] at h2
      simpa [h2] using hw
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (k u) y).toLinearMap)).1 hi⟩
  refine ⟨k, Real.exp R, hk, hinj, hdinj, fun y => ?_, fun u y hy => ?_, fun y hy => ?_⟩
  · simp [k, v]
  · have h1 : 2 * R ≤ Real.log (1 + ‖y‖ ^ 2) := by
      rw [Real.le_log_iff_exp_le (by positivity), two_mul, Real.exp_add]
      nlinarith [Real.exp_pos R]
    have h2 : a (‖y‖ ^ 2) = 0 := by
      simp only [a]
      rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
      have : 2 ≤ Real.log (1 + ‖y‖ ^ 2) / R := by rw [le_div_iff₀ hR0]; linarith
      linarith
    simp [k, h2]
  · have hv1 : v 1 = 1 := Real.smoothTransition.one
    simp only [k, hv1, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases lt_or_ge 1 ‖y‖ with h | h
    · exact h.trans_le (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (ha0 _)))
    · have h1 : a (‖y‖ ^ 2) = L := by
        simp only [a]
        rw [Real.smoothTransition.one_of_one_le, mul_one]
        have h2 : Real.log (1 + ‖y‖ ^ 2) ≤ R := by
          have h3 : Real.log (1 + ‖y‖ ^ 2) ≤ (1 + ‖y‖ ^ 2) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          nlinarith [norm_nonneg y]
        have : Real.log (1 + ‖y‖ ^ 2) / R ≤ 1 := by rw [div_le_one hR0]; exact h2
        linarith
      rw [h1, hL, Real.exp_log (by positivity), div_mul_eq_mul_div, one_lt_div hε]
      linarith

variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
      [T2Space X] {n : ℕ}

/-- A compact set missing the centres is pushed into the interior of the bordered surface by a
smooth family of injective orientation-preserving maps starting at the identity. -/
theorem Capping.exists_push (c : Capping S X n) (o : Manifold.Orientation (𝓡 2) X) {Q : Set X}
    (hQ : IsCompact Q) (hQc : Disjoint Q c.centres) :
    ∃ Φ : ℝ → X → X, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (uncurry Φ) ∧
      (∀ u, Injective (Φ u)) ∧ (∀ u, o.Preserves o (Φ u)) ∧ Φ 0 = id ∧
      Φ 1 '' Q ⊆ c.map '' (𝓡∂ 2).interior S := by
  have hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ i, c.disc i z ∉ Q := by
    refine eventually_all.2 fun i => ?_
    exact (c.contMDiff_disc i).continuous.continuousAt.preimage_mem_nhds
      (hQ.isClosed.isOpen_compl.mem_nhds (disjoint_right.1 hQc ⟨i, rfl⟩))
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨k, ρ, hk, hkinj, hkd, hk0, hkid, hk1⟩ :=
    exists_radialStretch (lt_min hδ one_pos) (min_le_right δ 1)
  have hinj : ∀ j, InjOn (c.disc j) univ := fun j => (c.injective_disc j).injOn
  have hdisj : Pairwise fun i j => Disjoint (c.disc i '' univ) (c.disc j '' univ) := by
    simpa only [image_univ] using c.disjoint
  have hq : ∀ j, ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
      (c.disc j) z :=
    fun j z _ => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => c.contMDiff_disc j y)
      (c.bijective_mfderiv_disc j z)
  let C : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 ρ
  have hid : ∀ u, ∀ z ∉ C, k u z = z := fun u z hz => hkid u z (by simpa [C] using hz)
  have hC : IsClosed (⋃ j, c.disc j '' C) := isClosed_iUnion_of_finite fun j =>
    ((isCompact_closedBall _ _).image (c.contMDiff_disc j).continuous).isClosed
  have hku : ∀ u, ContDiff ℝ ∞ (k u) := fun u => hk.comp (contDiff_const.prodMk contDiff_id)
  have hkl : ∀ u, ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
      (k u) z :=
    fun u z _ => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => (hku u).contMDiff y)
      (by rw [mfderiv_eq_fderiv]; exact hkd u z)
  let Φ : ℝ → X → X := fun u => implantFamily c.disc univ (k u)
  have hΦ : ∀ u j z, Φ u (c.disc j z) = c.disc j (k u z) := fun u j z =>
    implantFamily_apply hinj hdisj _ j (mem_univ z)
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (uncurry Φ) := by
    rintro ⟨u, x⟩
    by_cases hx : ∃ j, x ∈ range (c.disc j)
    · obtain ⟨j, z, rfl⟩ := hx
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun p : ℝ × X => invFunOn (c.disc j) univ p.2) (u, c.disc j z) :=
        (isLocalDiffeomorphAt_invFunOn isOpen_univ (hinj j) (mem_univ z)
          (hq j z trivial)).contMDiffAt.comp (u, c.disc j z) contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun p : ℝ × X => c.disc j (k p.1 (invFunOn (c.disc j) univ p.2))) (u, c.disc j z) :=
        (c.contMDiff_disc j).contMDiffAt.comp _ (hk.contMDiff.contMDiffAt.comp _
          (contMDiffAt_fst.prodMk_space h1))
      refine h2.congr_of_eventuallyEq ?_
      have hopen : IsOpen (c.disc j '' univ) :=
        isOpen_image_of_forall_isLocalDiffeomorphAt isOpen_univ (hq j)
      filter_upwards [(hopen.preimage continuous_snd).mem_nhds
        (show (u, c.disc j z).2 ∈ c.disc j '' univ from mem_image_of_mem _ trivial)]
      rintro ⟨u', _⟩ ⟨z', -, rfl⟩
      show Φ u' (c.disc j z') = _
      rw [hΦ, (hinj j).leftInvOn_invFunOn (mem_univ z')]
    · have hx' : x ∈ (⋃ j, c.disc j '' C)ᶜ := fun h => by
        obtain ⟨j, z, -, rfl⟩ := mem_iUnion.1 h
        exact hx ⟨j, z, rfl⟩
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hC.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (u, x).2 ∈ (⋃ j, c.disc j '' C)ᶜ from hx')] with p hp
      exact implantFamily_of_notMem_image hinj hdisj (hid p.1)
        fun j hj => hp (mem_iUnion.2 ⟨j, hj⟩)
  have h0 : Φ 0 = id := funext fun x => by
    by_cases hx : ∃ j, x ∈ range (c.disc j)
    · obtain ⟨j, z, rfl⟩ := hx
      rw [hΦ, hk0]; rfl
    · exact implantFamily_of_notMem _ fun j hj => hx ⟨j, by simpa using hj⟩
  refine ⟨Φ, hsm,
    fun u => injective_implantFamily hinj hdisj (hkinj u).injOn (mapsTo_univ _ _),
    fun u x => ?_, h0, ?_⟩
  · refine Manifold.preservesAt_of_family (f := Φ) (t₀ := 0)
      (fun t => (hsm.contMDiffAt).of_le (by simp)) (fun t => ?_) ?_ u
    · exact (isLocalDiffeomorphAt_implantFamily isOpen_univ hq hinj hdisj (subset_univ C) hC
        (hkl t) (hid t) (mapsTo_univ _ _) x).bijective_mfderiv (by simp)
    · rw [h0]
      exact Manifold.Orientation.Preserves.id o x
  · rintro _ ⟨x, hx, rfl⟩
    have hout : ∀ i, ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 1 → c.disc i z ≠ Φ 1 x := by
      intro i z hz h
      by_cases hx' : ∃ j, x ∈ range (c.disc j)
      · obtain ⟨j, w, rfl⟩ := hx'
        rw [hΦ] at h
        obtain ⟨rfl, rfl⟩ := c.eq_of_disc_eq h
        refine (hk1 w ?_).not_ge hz
        by_contra hw
        exact hδQ (by simpa using (not_le.1 hw).trans_le (min_le_left δ 1)) i hx
      · refine hx' ⟨i, z, h.trans ?_⟩
        exact implantFamily_of_notMem _ fun j hj => hx' ⟨j, by simpa using hj⟩
    rcases c.exists_eq_map_or_disc (Φ 1 x) with ⟨s, hs⟩ | ⟨i, z, hz, hzx⟩
    · refine ⟨s, ?_, hs⟩
      by_contra hb
      have hsb : c.map s ∈ c.map '' (𝓡∂ 2).boundary S :=
        mem_image_of_mem _ ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint s).2 hb)
      rw [c.image_boundary, mem_iUnion] at hsb
      obtain ⟨i, z, hz, hzs⟩ := hsb
      exact hout i z (by simpa using hz.le) (hzs.trans hs)
    · exact absurd hzx (hout i z hz.le)

end QuantumRep
