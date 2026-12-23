/-
The ends of holomorphic curves in a symplectisation as half-cylinders.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.ReebFlow
import Canon.Lemmas.EmbeddedContact.Stable.CurveEquation

/-!
# The ends of holomorphic curves

Near a puncture the logarithm is a coordinate on a holomorphic curve in the symplectisation of a
contact manifold.  In it the end of the curve is a holomorphic half-cylinder that tends to a cover
of a closed Reeb orbit.  The same is true for other almost complex structures on the product of the
line with the manifold.

## Main results

* `EmbeddedContact.Ends.exists_isEndMap_of_isEnd`: the half-cylinder of an end.
* `EmbeddedContact.Ends.exists_isEndMap_of_eventually`: with a given parametrisation of the orbit.
* `EmbeddedContact.Ends.exists_isEndMap`, `EmbeddedContact.Ends.exists_isEndMap_of_tendsto`: the
  same for curves in the symplectisation.
-/

open Filter Topology Set Function Manifold3
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

section Logarithm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (p : X)

/-- The point with the logarithm `-2 π ζ` in the chart at the puncture `p`. -/
private def ofLog (ζ : ℂ) : X :=
  (chartAt ℂ p).symm (chartAt ℂ p p + Complex.exp (-(2 * Real.pi * ζ)))

private theorem ofLog_add_I (ζ : ℂ) : ofLog p (ζ + Complex.I) = ofLog p ζ := by
  have h1 : -(2 * Real.pi * (ζ + Complex.I)) = -(2 * Real.pi * ζ) - 2 * Real.pi * Complex.I := by
    ring
  rw [ofLog, h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, ofLog]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
private theorem endPoint_eq {u : Parametrisation M} (p : u.Domain) (s t : ℝ) :
    u.endPoint p 1 (Real.exp (-(2 * Real.pi * s)), t) = ofLog p (s + t * Complex.I) := by
  have h1 : -(2 * Real.pi * (s + t * Complex.I)) =
      ((-(2 * Real.pi * s) : ℝ) : ℂ) + (-1) * ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [ofLog, h1, Complex.exp_add, Parametrisation.endPoint]
  simp

/-- The logarithm is a holomorphic coordinate near a puncture. -/
private theorem exists_hasMFDerivAt [IsManifold 𝓘(ℂ) ω X] {P : X → Prop}
    (hP : ∀ᶠ x in 𝓝[≠] p, P x) :
    ∃ s₀ : ℝ, ∀ ζ : ℂ, s₀ < ζ.re → P (ofLog p ζ) ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ofLog p) ζ ∧
      ∃ c : ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ofLog p) ζ (c • ContinuousLinearMap.id ℝ ℂ) := by
  have h1 : ∀ᶠ w in 𝓝 (chartAt ℂ p p), w ∈ (chartAt ℂ p).target ∧
      ((chartAt ℂ p).symm w ≠ p → P ((chartAt ℂ p).symm w)) := by
    refine ((chartAt ℂ p).open_target.eventually_mem (mem_chart_target ℂ p)).and
      (((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).eventually
        (p := fun x => x ≠ p → P x) ?_)
    rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    exact eventually_nhdsWithin_iff.1 hP
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨-Real.log ε / (2 * Real.pi), fun ζ hζ => ?_⟩
  set w := chartAt ℂ p p + Complex.exp (-(2 * Real.pi * ζ))
  obtain ⟨hw, hw'⟩ : w ∈ (chartAt ℂ p).target ∧
      ((chartAt ℂ p).symm w ≠ p → P ((chartAt ℂ p).symm w)) := h2 (by
    have h3 : (-(2 * Real.pi * ζ)).re = -(2 * Real.pi * ζ.re) := by simp
    rw [dist_self_add_left, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hε, h3]
    rw [div_lt_iff₀ Real.two_pi_pos] at hζ
    linarith)
  have h3 : (chartAt ℂ p).symm w ≠ p := fun h => by
    have h4 := (chartAt ℂ p).right_inv hw
    rw [h] at h4
    exact Complex.exp_ne_zero _ (left_eq_add.1 h4)
  have h4 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (ofLog p) ζ :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ))).contMDiffAt ((chartAt ℂ p).open_target.mem_nhds hw)).comp
      ζ (ContDiffAt.contMDiffAt (by fun_prop))
  refine ⟨hw' h3, ?_, ?_⟩
  · exact contMDiffAt_iff.2 ⟨(contMDiffAt_iff.1 h4).1,
      ((contMDiffAt_iff.1 h4).2.restrict_scalars ℝ).of_le le_top⟩
  · have h5 := (h4.mdifferentiableAt (by simp)).hasMFDerivAt
    let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (ofLog p) ζ
    have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ofLog p) ζ (L.restrictScalars ℝ) :=
      ⟨h5.1, HasFDerivWithinAt.restrictScalars ℝ (f' := L) h5.2⟩
    refine ⟨L 1, h6.congr_mfderiv (ContinuousLinearMap.ext fun e => ?_)⟩
    exact (congrArg L (mul_one e).symm).trans ((L.map_smul e 1).trans (mul_comm e (L 1)))

end Logarithm

section Structure

variable {X : M → ℝ × FarFloer.Taubes.Space →L[ℝ] ℝ × FarFloer.Taubes.Space}
  (hX : ∀ x v, X x (X x v) = -v) {u : Parametrisation M} [IsManifold 𝓘(ℂ) ω u.Domain]
  {p : u.Domain} {σ : ℤˣ}
  (hu : ∀ᶠ z in 𝓝[≠] p, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map z ∧
    ∀ h, FarFloer.Taubes.curveDeriv u z (Complex.I * h) =
      X (u.map z).2 (FarFloer.Taubes.curveDeriv u z h))
include hX hu

omit [IsManifold (𝓡 3) ∞ M] in
/-- A curve that is holomorphic near a puncture and converges to a closed curve is a half-cylinder
there. -/
theorem exists_isEndMap_of_eventually {γ : ℝ → M} {T t₀ : ℝ}
    (hW : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((u.map (u.endPoint p σ (r, (σ : ℤ) * (t + t₀)))).2, γ ((σ : ℤ) * (T * t))) ∈ W) :
    ∃ s₀ : ℝ, IsEndMap (turned σ X) (fun t => γ ((σ : ℤ) * t)) T s₀ fun z =>
      let q := u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀))
      ((σ : ℤ) * q.1, q.2) := by
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  obtain ⟨s₀, hs₀⟩ := exists_hasMFDerivAt p hu
  let L : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight 1 +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I
  let ζ (z : ℝ × ℝ) : ℂ := L z + t₀ * Complex.I
  have hζ (z : ℝ × ℝ) (hz : s₀ < z.1) := hs₀ (ζ z) (by simpa [ζ, L] using hz)
  refine ⟨s₀, ?_⟩
  have hE (z : ℝ × ℝ) : u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀) =
      ofLog p (ζ z) := by
    rw [endPoint_eq]
    congr 1
    simp [ζ, L]
    ring
  have hv : (fun z : ℝ × ℝ =>
      let q := u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀))
      ((((σ : ℤ) : ℝ) * q.1, q.2) : ℝ × M)) =
        fun z => ((σ : ℤ) * (u.map (ofLog p (ζ z))).1, (u.map (ofLog p (ζ z))).2) :=
    funext fun z => by simp only [hE]
  rw [hv]
  have hζ' (z : ℝ × ℝ) : HasFDerivAt ζ L z := L.hasFDerivAt.add_const _
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun s t hs => ?_, fun W hWd => ?_⟩
  · have h1 := (hζ z hz).1.1.comp z
      ((hζ z hz).2.1.comp z (L.contDiff.add contDiff_const).contMDiff.contMDiffAt)
    exact ((((contDiff_const (c := ((σ : ℤ) : ℝ))).mul contDiff_id).contMDiff.contMDiffAt.comp z
      h1.fst).prodMk h1.snd).contMDiffWithinAt
  · have hd := (hζ z hz).1.1.mdifferentiableAt (by simp)
    obtain ⟨c, hc⟩ := (hζ z hz).2.2
    have h1 := hc.comp z (hζ' z).hasMFDerivAt
    let F : ℝ × FarFloer.Taubes.Space →L[ℝ] ℝ × FarFloer.Taubes.Space :=
      (((σ : ℤ) : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap (.id ℝ _)
    have hF (w : ℝ × FarFloer.Taubes.Space) : F (F w) = w :=
      Prod.ext ((mul_assoc _ _ w.1).symm.trans (by rw [hσ, one_mul])) rfl
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (u.map y).1) (ofLog p (ζ z))
      (u.heightDeriv (ofLog p (ζ z))) := hd.fst.hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun y => (u.map y).2) (ofLog p (ζ z))
      (u.projDeriv (ofLog p (ζ z))) := hd.snd.hasMFDerivAt
    have h4 := (h2.comp z h1).hasFDerivAt.const_mul ((σ : ℤ) : ℝ)
    have h5 := (h3.comp z h1).mfderiv
    have h6 (e : ℝ × ℝ) : planeDeriv (fun z => (((σ : ℤ) : ℝ) * (u.map (ofLog p (ζ z))).1,
        (u.map (ofLog p (ζ z))).2)) z e =
          F (FarFloer.Taubes.curveDeriv u (ofLog p (ζ z)) (c * L e)) :=
      Prod.ext (DFunLike.congr_fun h4.fderiv e) (DFunLike.congr_fun h5 e)
    have h7 : L (1, 0) = 1 := by simp [L]
    have h8 : L (0, 1) = Complex.I := by simp [L]
    rw [h6, h6, h7, h8, mul_one, mul_comm c, (hζ z hz).1.2]
    change F _ + F (X _ (F (F _))) = 0
    rw [hF, hX, map_neg, add_neg_cancel]
  · have h1 : ζ (s, t + 1) = ζ (s, t) + Complex.I := by
      simp [ζ, L]
      ring
    simp only [h1, ofLog_add_I]
  · have h1 : Tendsto (fun s : ℝ => Real.exp (-(2 * Real.pi * s))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop Real.two_pi_pos), .of_forall fun s => Real.exp_pos _⟩
    filter_upwards [h1.eventually (hW W hWd)] with s hs t
    have h2 : u.endPoint p σ (Real.exp (-(2 * Real.pi * s)), (σ : ℤ) * (t + t₀)) =
        ofLog p (ζ (s, t)) := by
      rw [← hE]
      rcases Int.units_eq_one_or σ with h | h
      · simp [h]
      · rw [h, Parametrisation.endPoint_neg]
        simp
    exact h2 ▸ hs t

/-- **The ends of curves** that are holomorphic near a puncture are half-cylinders. -/
theorem exists_isEndMap_of_isEnd [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {C : Set M} {m : ℕ} (he : u.IsEnd α p σ C m) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) (hC : range γ = C) :
    ∃ s₀ t₀ : ℝ, IsEndMap (turned σ X) (fun t => γ ((σ : ℤ) * t)) (m * T) s₀ fun z =>
      let q := u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀))
      ((σ : ℤ) * q.1, q.2) := by
  obtain ⟨hm, γ', T', d, hγ', hC', -, hW⟩ := he
  obtain ⟨rfl, e, hγe⟩ := exists_shift hα hγ hγ' (hC'.trans hC.symm)
  have hm' : (m : ℝ) * T' ≠ 0 := (mul_pos (Nat.cast_pos.2 hm) hγ.1).ne'
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let t₀ := -((σ : ℤ) * (d + e) / (m * T'))
  obtain ⟨s₀, h⟩ := exists_isEndMap_of_eventually hX hu (γ := γ) (T := m * T') (t₀ := t₀)
    fun W hWd => (hW W hWd).mono fun r hr t => by
      have h3 : m * T' * ((σ : ℤ) * t₀) = -(d + e) := by
        rw [← neg_mul_comm, neg_mul, ← mul_div_assoc, ← mul_assoc, hσ, one_mul, mul_neg,
          mul_div_cancel₀ _ hm']
      have h4 : γ' (d + m * T' * ((σ : ℤ) * (t + t₀))) = γ ((σ : ℤ) * (m * T' * t)) := by
        rw [hγe, mul_add, mul_add, h3]
        congr 1
        ring
      exact h4 ▸ hr _
  exact ⟨s₀, t₀, h⟩

end Structure

section Curve

variable {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α)
  (hJ : IsCompatibleStructure α J) {u : Parametrisation M} [T2Space u.Domain]
  [IsManifold 𝓘(ℂ) ω u.Domain]
  (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
  (hJu : ∀ z ∈ u.interior, u.IsHolomorphicAt α J z) {p : u.Domain} {σ : ℤˣ}
include hα hJ hu hJu

omit [IsManifold 𝓘(ℂ) ω u.Domain] in
private theorem eventually_complexStructure : ∀ᶠ z in 𝓝[≠] p,
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map z ∧
      ∀ h, FarFloer.Taubes.curveDeriv u z (Complex.I * h) =
        FarFloer.Taubes.complexStructure α J (u.map z).2 (FarFloer.Taubes.curveDeriv u z h) := by
  have h1 : ((u.punctures : Set u.Domain) \ {p})ᶜ ∈ 𝓝 p :=
    (u.punctures.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z hz hzp
  replace hz : z ∈ u.interior := fun h => hz ⟨h, hzp⟩
  exact ⟨hu.contMDiffAt (u.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hz), fun h =>
    (complexStructure_curveDeriv (isStableStructure_of_isContactForm hα hJ) (hJu z hz) h).symm⟩

/-- A holomorphic curve that converges to a closed curve at a puncture is a half-cylinder there. -/
theorem exists_isEndMap_of_tendsto {γ : ℝ → M} {T t₀ : ℝ}
    (hW : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((u.map (u.endPoint p σ (r, (σ : ℤ) * (t + t₀)))).2, γ ((σ : ℤ) * (T * t))) ∈ W) :
    ∃ s₀ : ℝ, IsEndMap (turned σ (FarFloer.Taubes.complexStructure α J))
      (fun t => γ ((σ : ℤ) * t)) T s₀ fun z =>
        let q := u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀))
        ((σ : ℤ) * q.1, q.2) :=
  exists_isEndMap_of_eventually
    (complexStructure_apply_apply (isStableStructure_of_isContactForm hα hJ))
    (eventually_complexStructure hα hJ hu hJu) hW

/-- **The ends of holomorphic curves** are half-cylinders. -/
theorem exists_isEndMap [T2Space M] {C : Set M} {m : ℕ} (he : u.IsEnd α p σ C m) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) (hC : range γ = C) :
    ∃ s₀ t₀ : ℝ, IsEndMap (turned σ (FarFloer.Taubes.complexStructure α J))
      (fun t => γ ((σ : ℤ) * t)) (m * T) s₀ fun z =>
        let q := u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀))
        ((σ : ℤ) * q.1, q.2) :=
  exists_isEndMap_of_isEnd
    (complexStructure_apply_apply (isStableStructure_of_isContactForm hα hJ))
    (eventually_complexStructure hα hJ hu hJu) hα he hγ hC

end Curve

end EmbeddedContact.Ends
