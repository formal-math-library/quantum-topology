/-
The winding of the ends of holomorphic curves.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.GraphEnd
import Canon.Lemmas.EmbeddedContact.Adjunction.LogPoint
import Canon.Lemmas.EmbeddedContact.Adjunction.TubeFrame
import Canon.Lemmas.EmbeddedContact.Ends.Writhe

/-!
# The winding of the ends of curves

Near a puncture a holomorphic curve is the graph of a function over a cover of a closed orbit.  The
contact part of the radial derivative of the curve turns round the puncture as often as this
function turns round the orbit.

## Main results

* `EmbeddedContact.IsNormalPart.exists_eigenvector`: the winding of an end and an eigenvector.
* `EmbeddedContact.IsGraphEnd.exists_hasEndWinding`: the winding of an end.
-/

open Asymptotics Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

namespace Ends

/-- The leading term of the normal component of a half-cylinder. -/
theorem IsSheet.hasDecay_normal {u : ℝ × ℝ → ℝ × ℝ × ℂ} {h : ℝ × ℝ → ℂ} (hh : IsSheet u h)
    {δ a₀ ρ μ : ℝ} {e : loops} (hδ : 0 < δ) (hd : HasDecay δ fun z => u z - (z.1 + a₀, z.2, 0))
    (h1 : HasDecay (ρ - μ) fun z => h z - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2) :
    HasDecay (min ρ δ - μ) fun z =>
      (u z).2.2 - Real.exp (μ * (z.1 + a₀)) • (e : ℝ → ℂ) z.2 := by
  have hψ := hasDecay_planePart hd
  refine (((hψ.comp_translation h1 hδ.le).mono (sub_le_sub_right (min_le_left ρ δ) μ)).add
    ((hasDecay_exp_smul_comp hψ hδ.le μ e).mono
      (sub_le_sub_right (min_le_right ρ δ) μ))).congr ?_
  filter_upwards [hh.eventually_eq] with z hz
  rw [hz]
  simp only [planePart_apply]
  abel

end Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}
  {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

section Asymptotics

variable {X E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {l : Filter X}

/-- A periodic function near a circle on which it is continuous. -/
private theorem tendsto_sub_of_periodic {N : ℝ × ℂ → E} (hN : ∀ θ : ℝ, ContinuousAt N (θ, 0))
    (hp : ∀ θ w, N (θ + 1, w) = N (θ, w)) {q : X → ℝ × ℂ} {θ : X → ℝ}
    (hq : Tendsto (fun x => q x - (θ x, 0)) l (𝓝 0)) :
    Tendsto (fun x => N (q x) - N (θ x, 0)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : ∀ᶠ a in 𝓝 (0 : ℝ × ℂ), ∀ θ : ℝ, dist (N ((θ, 0) + a) - N (θ, 0)) 0 < ε := by
    refine Ends.eventually_forall_of_periodic (fun θ => ?_) fun a θ => ?_
    · have h2 : ContinuousAt (fun x : (ℝ × ℂ) × ℝ => N ((x.2, 0) + x.1) - N (x.2, 0)) (0, θ) :=
        ((hN θ).comp_of_eq (by fun_prop) (by simp)).sub ((hN θ).comp_of_eq (by fun_prop) rfl)
      exact Metric.tendsto_nhds.1 (by simpa [ContinuousAt] using h2) ε hε
    · have h2 : ((θ + 1, 0) + a : ℝ × ℂ) = (θ + a.1 + 1, 0 + a.2) := by
        ext <;> simp [add_right_comm]
      simp only [h2, hp]
      rfl
  exact (hq.eventually h1).mono fun x hx => by simpa using hx (θ x)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {A : X → E →L[ℝ] F} {v : X → E} {g : X → ℝ}

private theorem isBigO_apply (A : X → E →L[ℝ] F) (v : X → E) :
    (fun x => A x (v x)) =O[l] fun x => ‖A x‖ * ‖v x‖ :=
  .of_bound 1 (.of_forall fun x => by simpa using (A x).le_opNorm (v x))

private theorem isLittleO_apply (hA : A =O[l] fun _ => (1 : ℝ)) (hv : v =o[l] g) :
    (fun x => A x (v x)) =o[l] g := by
  simpa using (isBigO_apply A v).trans_isLittleO (hA.norm_left.mul_isLittleO hv.norm_left)

private theorem isLittleO_apply' (hA : A =o[l] fun _ => (1 : ℝ)) (hv : v =O[l] g) :
    (fun x => A x (v x)) =o[l] g := by
  simpa using (isBigO_apply A v).trans_isLittleO (hA.norm_left.mul_isBigO hv.norm_left)

end Asymptotics

/-- **The part of the derivative of an end across the orbit** in the direction of the line, to first
order: the eigenvector in the leading term of the end. -/
theorem IsNormalPart.isLittleO {N : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℂ} (hN : IsNormalPart K N)
    (hK : Ends.IsTubeStructure K) {w : ℝ × ℝ → ℝ × ℝ × ℂ} {δ a₀ ρ μ : ℝ} {e : Ends.loops}
    (hδ : 0 < δ) (hd : Ends.HasDecay δ fun z => w z - (z.1 + a₀, z.2, 0)) (hρ : 0 < ρ)
    (he : Ends.HasDecay (ρ - μ) fun z =>
      (w z).2.2 - Real.exp (μ * (z.1 + a₀)) • (e : ℝ → ℂ) z.2) (c : ℤ) :
    (fun z => N (c * (w z).2.1, (w z).2.2)
      (c * (fderiv ℝ w z (1, 0)).2.1, (fderiv ℝ w z (1, 0)).2.2) -
        (μ * Real.exp (μ * (z.1 + a₀))) • N (c * z.2, 0) (0, (e : ℝ → ℂ) z.2))
      =o[comap Prod.fst atTop] fun z => Real.exp (μ * z.1) := by
  have h1 : (fun z => N (c * (w z).2.1, (w z).2.2) - N (c * z.2, 0)) =o[comap Prod.fst atTop]
      fun _ => (1 : ℝ) := by
    refine (isLittleO_one_iff ℝ).2 (tendsto_sub_of_periodic
      (fun θ => (hN.eventually.self_of_nhds θ).1) hN.add_one ?_)
    refine (((hd.clm ((c : ℝ) • .fst ℝ ℝ ℂ ∘L .snd ℝ ℝ (ℝ × ℂ))).prodMk
      (hd.clm (.snd ℝ ℝ ℂ ∘L .snd ℝ ℝ (ℝ × ℂ)))).tendsto hδ).congr fun z => ?_
    simp [mul_sub]
  have h2 : (fun z : ℝ × ℝ => N (c * z.2, 0)) =O[comap Prod.fst atTop] fun _ => (1 : ℝ) := by
    obtain ⟨C, hC⟩ := Ends.exists_norm_le_of_periodic (A := fun θ => N (θ, 0))
      (continuous_iff_continuousAt.2 fun θ => (hN.eventually.self_of_nhds θ).1.comp
        (f := fun θ : ℝ => (θ, (0 : ℂ))) (by fun_prop))
      fun θ => hN.add_one θ 0
    exact .of_bound C (.of_forall fun z => by simpa using hC _)
  have h3 : (fun z => N (c * (w z).2.1, (w z).2.2)) =O[comap Prod.fst atTop] fun _ => (1 : ℝ) := by
    simpa using h1.isBigO.add h2
  have hL (z : ℝ × ℝ) := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const a₀).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk (hasFDerivAt_const (0 : ℂ) z))
  have hw : ∀ᶠ z in comap Prod.fst atTop, DifferentiableAt ℝ w z :=
    hd.eventually_contDiffAt.mono fun z hz => by
      simpa using (hz.differentiableAt (by simp)).fun_add (hL z).differentiableAt
  have h4 : (fun z => (fderiv ℝ w z (1, 0)).2.1) =o[comap Prod.fst atTop] fun _ => (1 : ℝ) := by
    refine (isLittleO_one_iff ℝ).2 (((hd.fderiv.clm (.fst ℝ ℝ ℂ ∘L .snd ℝ ℝ (ℝ × ℂ) ∘L
      .apply ℝ (ℝ × ℝ × ℂ) ((1, 0) : ℝ × ℝ))).tendsto hδ).congr' ?_)
    filter_upwards [hw] with z hz
    simp [(hz.hasFDerivAt.fun_sub (hL z)).fderiv]
  have h5 : (fun z => (fderiv ℝ w z (1, 0)).2.2 - (μ * Real.exp (μ * (z.1 + a₀))) •
      (e : ℝ → ℂ) z.2) =o[comap Prod.fst atTop] fun z => Real.exp (μ * z.1) := by
    refine ((he.fderiv.clm (.apply ℝ ℂ ((1, 0) : ℝ × ℝ))).isLittleO hρ).congr' ?_ .rfl
    filter_upwards [hw] with z hz
    have h1 := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const a₀).const_mul μ).exp).smul
      ((((Ends.contDiff_loop e).differentiable (by simp) z.2).hasFDerivAt).comp z
        (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
    refine (DFunLike.congr_fun (hz.hasFDerivAt.snd.snd.fun_sub h1).fderiv (1, 0)).trans ?_
    simp [mul_comm]
  have h6 : (fun z => Real.exp (μ * (z.1 + a₀)) • (e : ℝ → ℂ) z.2) =O[comap Prod.fst atTop]
      fun z => Real.exp (μ * z.1) := by
    obtain ⟨C, hC⟩ := Ends.exists_norm_le_of_periodic (Ends.contDiff_loop e).continuous
      (Ends.periodic_loop e)
    refine .of_bound (Real.exp (μ * a₀) * C) (.of_forall fun z => ?_)
    rw [norm_smul, mul_add, Real.exp_add, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.abs_exp, Real.abs_exp]
    have h7 := mul_le_mul_of_nonneg_left (hC z.2)
      (show 0 ≤ Real.exp (μ * a₀) * Real.exp (μ * z.1) by positivity)
    linarith
  have h7 : (fun z => N (c * (w z).2.1, (w z).2.2) (1, 0)) =O[comap Prod.fst atTop]
      fun z => Real.exp (μ * z.1) := by
    have h8 : Tendsto (fun z => (w z).2.2) (comap Prod.fst atTop) (𝓝 0) := by
      simpa using (hd.clm (.snd ℝ ℝ ℂ ∘L .snd ℝ ℝ (ℝ × ℂ))).tendsto hδ
    obtain ⟨ε, hε, C, -, hC⟩ := hK.exists_norm_sub_le_mul
    have h9 : (fun z => (K (c * (w z).2.1, (w z).2.2) (0, 1, 0)).2) =O[comap Prod.fst atTop]
        fun z => (w z).2.2 := by
      refine .of_bound C ?_
      filter_upwards [h8.norm.eventually_le_const (show ‖(0 : ℂ)‖ < ε by simpa)] with z hz
      have h10 := (K (c * (w z).2.1, (w z).2.2) - K (c * (w z).2.1, 0)).le_of_opNorm_le
        (hC (c * (w z).2.1) _ hz) (0, 1, 0)
      rw [sub_apply, hK.apply_angle] at h10
      simpa [Prod.norm_def] using (norm_snd_le _).trans h10
    have h10 := (isBigO_apply _ _).trans (h3.norm_left.mul (h9.trans
      (by simpa using (he.isLittleO hρ).isBigO.add h6)).norm_left)
    refine .trans (.of_bound 1 ?_) (h10.congr_right fun z => one_mul _)
    filter_upwards [h8.eventually hN.eventually] with z hz
    rw [(hz _).2, norm_mul, norm_I, one_mul, one_mul]
  have h8 := (h4.const_mul_left (c : ℝ)).smul_isBigO h7
  have h9 := isLittleO_apply h3 ((isLittleO_zero (E' := ℝ) _ _).prod_left h5)
  have h10 := isLittleO_apply' h1 ((isBigO_zero (E' := ℝ) _ _).prod_left (h6.const_smul_left μ))
  refine ((h8.congr_right fun z => by simp).add (h9.add h10)).congr_left fun z => ?_
  have h11 (A B : ℝ × ℂ →L[ℝ] ℂ) (x r : ℝ) (y v : ℂ) : x • A (1, 0) + (A (0, y - (μ * r) • v) +
      (A - B) (0, μ • r • v)) = A (x, y) - (μ * r) • B (0, v) := by
    have h1 : (x, y) = x • (1, 0) + (0, y) := by ext <;> simp
    have h2 : ((0 : ℝ), y - (μ * r) • v) = (0, y) - (μ * r) • (0, v) := by ext <;> simp
    have h3 : ((0 : ℝ), μ • r • v) = (μ * r) • (0, v) := by ext <;> simp [mul_assoc]
    rw [h1, h2, h3, map_add, map_sub, map_smul, map_smul, map_smul, sub_apply]
    module
  exact h11 _ _ _ _ _ _

/-- A function that is close to a multiple of a loop winds as often as the loop. -/
theorem eventually_hasWinding_of_isLittleO {F : ℝ × ℝ → ℂ} {g : ℝ → ℂ} {r : ℝ → ℝ} {s₀ : ℝ} {n : ℤ}
    (hg : Ends.HasWinding g 1 n) (hgc : Continuous g) (hgp : Function.Periodic g 1)
    (hF : ∀ z : ℝ × ℝ, s₀ < z.1 → ContinuousAt F z) (hp : ∀ s t, s₀ < s → F (s, t + 1) = F (s, t))
    (hr : ∀ s, 0 < r s)
    (h : (fun z : ℝ × ℝ => F z - r z.1 * g z.2) =o[comap Prod.fst atTop] fun z => r z.1) :
    ∀ᶠ s in atTop, Ends.HasWinding (fun t => F (s, t)) 1 n := by
  obtain ⟨C, hC⟩ := Ends.exists_norm_le_of_periodic (A := fun t => (g t)⁻¹) (hgc.inv₀ hg.1)
    fun t => congrArg _ (hgp t)
  have hC' (t : ℝ) : 1 ≤ C * ‖g t‖ := by
    have h1 := hC t
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (hg.1 t))] at h1
  have hC0 : 0 < C := pos_of_mul_pos_left (one_pos.trans_le (hC' 0)) (norm_nonneg _)
  filter_upwards [eventually_comap.1 (h.def (c := (2 * C)⁻¹) (by positivity)),
    eventually_gt_atTop s₀] with s hs h1
  refine hg.of_norm_sub_lt hgc (by simpa using hgp 0) (continuous_iff_continuousAt.2 fun t =>
    (hF (s, t) h1).comp (f := fun t => (s, t)) (by fun_prop)) (by simpa using hp s 0 h1)
    (r := r s) fun t => ?_
  refine (hs (s, t) rfl).trans_lt ?_
  rw [Real.norm_of_nonneg (hr s).le, mul_comm]
  refine mul_lt_mul_of_pos_left ?_ (hr s)
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
  linarith [hC' t]

variable {u : Parametrisation M} {p : u.Domain} {σ : ℤˣ} {a : ℕ} {h : ℝ × ℝ → ℂ} {s₀ t₀ : ℝ}
  {w : ℝ × ℝ → ℝ × ℝ × ℂ}

/-- **The contact part of the radial derivative** of an end in coordinates near the orbit. -/
theorem contactDeriv_polarPoint (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) {c : ℤ}
    (hu : ∀ z : ℝ × ℝ, s₀ < z.1 → (u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)),
      z.2 + t₀))).2 = Ψ (c * (w z).2.1, (w z).2.2))
    {z : ℝ × ℝ} (hz : s₀ < z.1) (hw : DifferentiableAt ℝ w z) :
    contactDeriv α J ψ u p (polarPoint (chartAt ℂ p p) t₀ z)
      (polarPoint (chartAt ℂ p p) t₀ z - chartAt ℂ p p) =
        (-(2 * Real.pi)⁻¹) • tubeCoord α J ψ Ψ (c * (w z).2.1, (w z).2.2)
          (c * (fderiv ℝ w z (1, 0)).2.1, (fderiv ℝ w z (1, 0)).2.2) := by
  let Q (z : ℝ × ℝ) : ℝ × ℂ := (c * (w z).2.1, (w z).2.2)
  let V (ζ : ℂ) : M := (u.map ((chartAt ℂ p).symm ζ)).2
  have hV : ∀ᶠ y in 𝓝 z, V (polarPoint (chartAt ℂ p p) t₀ y) = (Ψ ∘ Q) y := by
    filter_upwards [(Ends.isOpen_lt_fst s₀).mem_nhds hz] with y hy
    have h1 : (chartAt ℂ p).symm (polarPoint (chartAt ℂ p p) t₀ y) =
        u.endPoint p 1 (Real.exp (-(2 * Real.pi * y.1)), y.2 + t₀) := by
      refine congrArg (fun x => (chartAt ℂ p).symm (_ + x)) ?_
      rw [ofReal_exp, ← exp_add]
      congr 1
      push_cast
      ring
    exact (congrArg (fun x => (u.map x).2) h1).trans (hu y hy)
  have hQ := (hw.hasFDerivAt.snd.fst.const_mul (c : ℝ)).prodMk hw.hasFDerivAt.snd.snd
  have hg := (hΨ.mdifferentiable (by simp) (Q z)).hasMFDerivAt.comp z
    (HasFDerivAt.hasMFDerivAt (f := Q) hQ)
  have h1 : contactDeriv α J ψ u p (polarPoint (chartAt ℂ p p) t₀ z)
      (polarPoint (chartAt ℂ p p) t₀ z - chartAt ℂ p p) =
        frameCoord α J ψ (V (polarPoint (chartAt ℂ p p) t₀ z))
          (Ends.modelDeriv V (polarPoint (chartAt ℂ p p) t₀ z)
            (polarPoint (chartAt ℂ p p) t₀ z - chartAt ℂ p p)) := rfl
  rw [h1, modelDeriv_polarPoint hg.mdifferentiableAt hV, hV.self_of_nhds, frameCoord_eq, map_smul]
  exact congrArg (fun x => (-(2 * Real.pi)⁻¹) • planeCoord _ _ _ x)
    (DFunLike.congr_fun hg.mfderiv _)

/-- **The winding of an end** in coordinates near an orbit is that of an eigenvector of the operator
of the orbit for a negative eigenvalue. -/
theorem IsNormalPart.exists_eigenvector (hN : IsNormalPart K (tubeCoord α J ψ Ψ))
    (hK : Ends.IsTubeStructure K) (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    {K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK' : Ends.IsTubeStructure K')
    (hi : Function.Injective (Ends.loopOperator hK'.isSymmetricLoop))
    (hw : Ends.IsHalfCylinder K' s₀ w) (hh : Ends.IsSheet w h) {c : ℤ}
    (hu : ∀ z : ℝ × ℝ, s₀ < z.1 → (u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)),
      z.2 + t₀))).2 = Ψ (c * (w z).2.1, (w z).2.2)) (h0 : ¬ h =ᶠ[comap Prod.fst atTop] 0) :
    ∃ (e : Ends.loops) (μ : ℝ) (n : ℤ), μ < 0 ∧ e ≠ 0 ∧
      Ends.loopOperator hK'.isSymmetricLoop e = μ • e ∧ Ends.HasWinding (e : ℝ → ℂ) 1 n ∧
        HasEndWinding α J ψ u p n ∧ ∀ᶠ x in atTop, Ends.HasWinding (fun τ => h (x, τ)) 1 n := by
  obtain ⟨δ, hδ, a₀, hd⟩ := hw.exists_hasDecay hK' hi
  obtain h1 | ⟨μ, e, ρ, hμ, he0, hμe, hρ, h1⟩ := hw.exists_leading_term hK' hi
    (Ends.isHalfCylinder_cylinder hK') hh Ends.isSheet_cylinder
  · exact absurd h1 h0
  simp only [Pi.zero_apply, sub_zero] at h1
  obtain ⟨n, hn2⟩ := Ends.exists_hasWinding_eigenvector hK'.isSymmetricLoop he0 hμe
  obtain ⟨σ₀, hσ₀⟩ := hh.exists_periodic
  refine ⟨e, μ, n, hμ, he0, hμe, hn2, ?_, Ends.eventually_hasWinding hσ₀ hρ h1 hn2⟩
  have h3 := hN.isLittleO hK hδ hd (lt_min hρ hδ) (hh.hasDecay_normal hδ hd h1) c
  have hG (z : ℝ × ℝ) (hz : s₀ < z.1) :=
    contactDeriv_polarPoint (α := α) (J := J) (ψ := ψ) hΨ hu hz (hw.hasFDerivAt hz).differentiableAt
  set N := tubeCoord α J ψ Ψ
  let F (z : ℝ × ℝ) : ℂ := N (c * (w z).2.1, (w z).2.2)
    (c * (fderiv ℝ w z (1, 0)).2.1, (fderiv ℝ w z (1, 0)).2.2)
  have hc : ∀ᶠ z in comap Prod.fst atTop, ContinuousAt F z := by
    have h4 : Tendsto (fun z => (w z).2.2) (comap Prod.fst atTop) (𝓝 0) := by
      simpa using (hd.clm (.snd ℝ ℝ ℂ ∘L .snd ℝ ℝ (ℝ × ℂ))).tendsto hδ
    filter_upwards [h4.eventually hN.eventually, Ends.eventually_lt_fst s₀] with z hz hz0
    have h5 := hw.contDiffOn.contDiffAt ((Ends.isOpen_lt_fst s₀).mem_nhds hz0)
    have h6 := h5.continuousAt
    have h7 := (h5.fderiv_right (m := 0) (by simp)).continuousAt
    exact ((hz _).1.comp (f := fun z => ((c : ℝ) * (w z).2.1, (w z).2.2))
      (by fun_prop)).clm_apply (by fun_prop)
  obtain ⟨s₁, hs₁⟩ := Ends.eventually_comap_fst.1 (hc.and (Ends.eventually_lt_fst s₀))
  refine hasOrder_of_polarPoint (F := fun z => (-(2 * Real.pi)⁻¹) • F z) (s₀ := s₁)
    (t₀ := t₀) (fun z hz => ⟨(hs₁ z hz).1.fun_const_smul _, hG z (hs₁ z hz).2⟩) ?_
  let g (t : ℝ) : ℂ := N (c * t, 0) (0, (e : ℝ → ℂ) t)
  have hgw : Ends.HasWinding g 1 n := by
    choose κ hκ hκe using hN.exists_eq
    have h4 (t : ℝ) : g t = κ (c * t) * (e : ℝ → ℂ) t := hκe _ _
    obtain ⟨h5, φ, hφ, heφ, h6⟩ := hn2
    refine ⟨fun t => ?_, φ, hφ, fun t => ?_, h6⟩
    · rw [h4]
      exact mul_ne_zero (ofReal_ne_zero.2 (hκ _).ne') (h5 t)
    · rw [h4, norm_mul, norm_real, Real.norm_of_nonneg (hκ _).le, ofReal_mul, mul_assoc, ← heφ]
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun t => ((hN.eventually.self_of_nhds _).1.comp
      (f := fun t : ℝ => ((c * t, 0) : ℝ × ℂ)) (by fun_prop)).clm_apply ?_
    exact continuousAt_const.prodMk (Ends.contDiff_loop e).continuous.continuousAt
  have hgp : Function.Periodic g 1 := fun t => by
    have h4 : Function.Periodic (fun θ : ℝ => N (θ, 0)) 1 := fun θ => hN.add_one θ 0
    have h5 := h4.int_mul c (c * t)
    rw [← mul_add] at h5
    simp only [g, h5, Ends.periodic_loop e t]
  refine eventually_hasWinding_of_isLittleO (r := fun s => -μ * Real.exp (μ * (s + a₀)) /
    (2 * Real.pi)) hgw hgc hgp (fun z hz => (hs₁ z hz).1.fun_const_smul _) (fun s t hs => ?_)
    (fun s => div_pos (mul_pos (neg_pos.2 hμ) (Real.exp_pos _)) Real.two_pi_pos) ?_
  · rw [← hG (s, t) (hs₁ _ hs).2, ← hG (s, t + 1) (hs₁ _ hs).2, polarPoint_add_one]
  · refine ((h3.const_smul_left (-(2 * Real.pi)⁻¹)).congr_left fun z => ?_).trans_isBigO ?_
    · change (-(2 * Real.pi)⁻¹) • (F z - (μ * Real.exp (μ * (z.1 + a₀))) • g z.2) = _
      simp only [real_smul]
      push_cast
      ring
    · refine ((isBigO_refl _ _).const_mul_right (c := -μ * Real.exp (μ * a₀) / (2 * Real.pi))
        (div_pos (mul_pos (neg_pos.2 hμ) (Real.exp_pos _)) Real.two_pi_pos).ne').congr_right
          fun z => ?_
      rw [mul_add, Real.exp_add]
      ring

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The manifold component of an end that is a graph. -/
private theorem snd_map_endPoint (hu : ∀ z : ℝ × ℝ, s₀ < z.1 →
      u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀)) =
        ((σ : ℤ) * (a * T * (w z).1), Ψ ((σ : ℤ) * (a * (w z).2.1), (w z).2.2)))
    (z : ℝ × ℝ) (hz : s₀ < z.1) :
    (u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀))).2 =
      Ψ ((σ * a : ℤ) * (w z).2.1, (w z).2.2) := by
  rw [hu z hz]
  push_cast
  rw [mul_assoc]

/-- **The winding of an end** is that of an eigenvector of the operator of the orbit for a negative
eigenvalue. -/
theorem IsGraphEnd.exists_eigenvector [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hΨ : IsFramedTube α J ψ γ T Ψ K)
    (hu : IsGraphEnd T Ψ K u p σ a h) (h0 : ¬ h =ᶠ[comap Prod.fst atTop] 0) :
    ∃ (hK : Ends.IsTubeStructure (Ends.pulledBack a (Ends.pulledBack σ K))) (e : Ends.loops) (μ : ℝ)
      (n : ℤ), μ < 0 ∧ e ≠ 0 ∧ Ends.loopOperator hK.isSymmetricLoop e = μ • e ∧
        Ends.HasWinding (e : ℝ → ℂ) 1 n ∧ HasEndWinding α J ψ u p n ∧
          ∀ᶠ x in atTop, Ends.HasWinding (fun τ => h (x, τ)) 1 n := by
  obtain ⟨ha, -, s₀, t₀, w, hw, hh, hmap⟩ := hu
  have hK := Ends.isTubeStructure_pulledBack (Ends.isTubeStructure_pulledBack
    hΨ.isTube.isTubeStructure σ.ne_zero) (Nat.cast_ne_zero.2 ha.ne' : (a : ℤ) ≠ 0)
  rw [← Ends.pulledBack_pulledBack] at hw
  exact ⟨hK, (hΨ.isNormalPart hα hJ hψ hψα).exists_eigenvector hΨ.isTube.isTubeStructure
    hΨ.isTube.contMDiff hK (hΨ.injective_loopOperator hα hn σ ha hK) hw hh
    (snd_map_endPoint hmap) h0⟩

/-- **The winding of an end.**  The contact part of the radial derivative of a curve turns round a
puncture as often as the curve turns round the orbit. -/
theorem IsGraphEnd.exists_hasEndWinding [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hΨ : IsFramedTube α J ψ γ T Ψ K)
    (hu : IsGraphEnd T Ψ K u p σ a h) (h0 : ¬ h =ᶠ[comap Prod.fst atTop] 0) :
    ∃ w, HasEndWinding α J ψ u p w ∧ ∀ᶠ x in atTop, Ends.HasWinding (fun τ => h (x, τ)) 1 w := by
  obtain ⟨-, -, -, n, -, -, -, -, h1⟩ := hu.exists_eigenvector hα hn hJ hψ hψα hΨ h0
  exact ⟨n, h1⟩

/-- An end with a winding is not an end of the cylinder over the orbit. -/
theorem IsGraphEnd.not_eventuallyEq_zero [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hΨ : IsFramedTube α J ψ γ T Ψ K)
    (hu : IsGraphEnd T Ψ K u p σ a h) {n : ℤ} (hw : HasEndWinding α J ψ u p n) :
    ¬ h =ᶠ[comap Prod.fst atTop] 0 := by
  intro h0
  obtain ⟨ha, -, s₀, t₀, w, hw', hh, hmap⟩ := hu
  have hK := Ends.isTubeStructure_pulledBack (Ends.isTubeStructure_pulledBack
    hΨ.isTube.isTubeStructure σ.ne_zero) (Nat.cast_ne_zero.2 ha.ne' : (a : ℤ) ≠ 0)
  rw [← Ends.pulledBack_pulledBack] at hw'
  obtain ⟨δ, hδ, a₀, hd⟩ := hw'.exists_hasDecay hK (hΨ.injective_loopOperator hα hn σ ha hK)
  have h1 : ∀ᶠ z in comap Prod.fst atTop, (w z).2.2 = 0 := by
    filter_upwards [hh.eventually_eq,
      ((Ends.hasDecay_planePart hd).tendsto_comap_fst hδ).eventually h0] with z h1 h2
    rw [h1]
    exact h2
  obtain ⟨s₁, hs₁⟩ := Ends.eventually_comap_fst.1 (Ends.eventually_eventually_nhds h1)
  obtain ⟨R, L, -, hL⟩ := hw
  obtain ⟨s, h2, h3, h4⟩ := ((eventually_gt_atTop s₀).and ((eventually_gt_atTop s₁).and
    (eventually_gt_atTop (-R / (2 * Real.pi))))).exists
  have h5 := (hL (-(2 * Real.pi * (s + ((0 : ℝ) + t₀) * I))) (by
    rw [div_lt_iff₀ Real.two_pi_pos] at h4
    simp
    linarith)).1
  refine exp_ne_zero _ (h5.symm.trans ?_)
  refine (contactDeriv_polarPoint hΨ.isTube.contMDiff (snd_map_endPoint hmap) (z := (s, 0)) h2
    (hw'.hasFDerivAt h2).differentiableAt).trans ?_
  obtain ⟨κ, -, hκ⟩ := (hΨ.isNormalPart hα hJ hψ hψα).exists_eq ((σ * a : ℤ) * (w (s, 0)).2.1)
  have h6 := hs₁ (s, 0) h3
  have h7 : (fderiv ℝ w (s, 0) (1, 0)).2.2 = 0 := by
    have h7 := ((hw'.hasFDerivAt h2).snd.snd.congr_of_eventuallyEq
      (h6.mono fun y hy => hy.symm)).unique (hasFDerivAt_const (0 : ℂ) (s, (0 : ℝ)))
    exact DFunLike.congr_fun h7 (1, 0)
  rw [h6.self_of_nhds, hκ, h7, mul_zero, smul_zero]

end EmbeddedContact
