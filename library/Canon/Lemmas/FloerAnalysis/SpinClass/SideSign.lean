/-
Orientation signs of loops of the plane and of vectors carried to the level.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerBand
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Orientation signs

A regular loop of the plane which moves to one side of the radius and meets every ray once turns
once to that side.  The vectors carried from a saddle to the level have with the field a
determinant of the sign of the orientation of the coordinates at the saddle.

## Main results

* `FloerAnalysis.SpinClass.winds_rounds`: the loop turns once.
* `FloerAnalysis.SpinClass.triple_cramer`: Cramer's rule.
* `FloerAnalysis.SpinClass.LowerFlow.exists_triple_levelVector`: the sign on the level.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function PoleDegree EulerVect ComplexConjugate
open scoped Real

noncomputable section

namespace FloerAnalysis.SpinClass

/-- A logarithm of a differentiable curve is differentiable. -/
theorem hasDerivAt_log {z l : ℝ → ℂ} {z' : ℂ} {θ : ℝ} (hz : HasDerivAt z z' θ)
    (hl : Continuous l) (he : ∀ θ, Complex.exp (l θ) = z θ) : HasDerivAt l (z' / z θ) θ := by
  have h0 : z θ ≠ 0 := he θ ▸ Complex.exp_ne_zero _
  have hs : z θ / z θ ∈ Complex.slitPlane := by
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  have h1 := ((hz.div_const (z θ)).clog_real hs).add_const (l θ)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by rw [div_self h0, div_one])
  have hev : ∀ᶠ θ' in 𝓝 θ, (l θ' - l θ).im ∈ Ioo (-π) π := by
    have hcc : Continuous fun θ' => (l θ' - l θ).im :=
      Complex.continuous_im.comp (hl.sub continuous_const)
    have hc : Tendsto (fun θ' => (l θ' - l θ).im) (𝓝 θ) (𝓝 0) := hcc.tendsto' θ 0 (by simp)
    exact hc.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)
  filter_upwards [hev] with θ' hθ'
  rw [← he θ', ← he θ, ← Complex.exp_sub, Complex.log_exp hθ'.1 hθ'.2.le, sub_add_cancel]

/-- A loop with positive angular speed which meets each ray once turns once. -/
theorem winds_rounds_pos {z U : ℝ → ℂ} (hd : ∀ θ, HasDerivAt z (U θ) θ)
    (hp : Periodic z (2 * π)) (hcross : ∀ θ, 0 < (conj (z θ) * U θ).im)
    (hinj : ∀ θ θ', ∀ c : ℝ, 0 < c → z θ = c * z θ' →
      Complex.exp (θ * Complex.I) = Complex.exp (θ' * Complex.I)) : Winds z 1 := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun θ => (hd θ).continuousAt
  have h0 : ∀ θ, z θ ≠ 0 := fun θ e => by simpa [e] using hcross θ
  obtain ⟨k, l, hl, he, hk⟩ := exists_winds hzc h0 hp
  have hdi : ∀ θ, HasDerivAt (fun θ => (l θ).im) (U θ / z θ).im θ := fun θ =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_log (hd θ) hl he)
  have hmono : StrictMono fun θ => (l θ).im := strictMono_of_hasDerivAt_pos hdi fun θ => by
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 (h0 θ))
    have := hcross θ
    simp [Complex.mul_im] at this
    linarith
  have hgap : (l (2 * π)).im - (l 0).im = 2 * π * k := by
    have := congrArg Complex.im hk
    simp at this
    linarith
  have hk0 : 0 < k := by
    have h := hmono Real.two_pi_pos
    simp only [] at h
    exact_mod_cast (pos_of_mul_pos_right (show 0 < 2 * π * (k : ℝ) by linarith)
      Real.two_pi_pos.le)
  refine (le_antisymm ?_ (Int.add_one_le_iff.2 hk0) : k = 1) ▸ ⟨l, hl, he, hk⟩
  by_contra hgt
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hgt)
  obtain ⟨θ, hθ, eθ⟩ := intermediate_value_Ioo Real.two_pi_pos.le
    (Complex.continuous_im.comp hl).continuousOn
    (show (l 0).im + 2 * π ∈ Ioo (l 0).im (l (2 * π)).im from
      ⟨by linarith [Real.two_pi_pos], by nlinarith [Real.two_pi_pos]⟩)
  have e := hinj θ 0 (Real.exp ((l θ).re - (l 0).re)) (Real.exp_pos _) (by
    rw [← he θ, ← he 0, Complex.ofReal_exp, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    simp only [Function.comp_apply] at eθ
    apply Complex.ext <;> simp
    linarith)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hθn : θ = 2 * π * n := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have a : (0 : ℝ) < n := pos_of_mul_pos_right (by linarith [hθ.1]) Real.two_pi_pos.le
  have b : (n : ℝ) < 1 := by nlinarith [hθ.2, Real.two_pi_pos]
  have a' : 0 < n := by exact_mod_cast a
  have b' : n < 1 := by exact_mod_cast b
  omega

/-- A loop which moves to one side of the radius and meets each ray once turns once to it. -/
theorem winds_rounds {z U : ℝ → ℂ} (hd : ∀ θ, HasDerivAt z (U θ) θ)
    (hp : Periodic z (2 * π)) {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1)
    (hcross : ∀ θ, 0 < (ρ : ℝ) * (conj (z θ) * U θ).im)
    (hinj : ∀ θ θ', ∀ c : ℝ, 0 < c → z θ = c * z θ' →
      Complex.exp (θ * Complex.I) = Complex.exp (θ' * Complex.I)) : Winds z ρ := by
  rcases hρ with rfl | rfl
  · exact winds_rounds_pos hd hp (fun θ => by simpa using hcross θ) hinj
  · have h := winds_rounds_pos (z := fun θ => conj (z θ)) (U := fun θ => conj (U θ))
      (fun θ => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (hd θ))
      (fun θ => congrArg conj (hp θ))
      (fun θ => by
        have := hcross θ
        simp at this ⊢
        linarith)
      (fun θ θ' c hc e => hinj θ θ' c hc (by simpa using congrArg conj e))
    simpa using h.conj

/-- Cramer's rule. -/
theorem triple_cramer (N A B N' : ℝ × ℂ) :
    triple N A B • N' = triple N' A B • N + (triple N N' B • A + triple N A N' • B) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [triple] <;> ring

/-- The first vector may be changed in the other two. -/
theorem triple_add_add (N A B : ℝ × ℂ) (α a b : ℝ) :
    triple (α • N + (a • A + b • B)) A B = α * triple N A B := by
  simp [triple]
  ring

/-- The other two may be changed in the first. -/
theorem triple_add_left (N A B : ℝ × ℂ) (a b : ℝ) :
    triple N (a • N + A) (b • N + B) = triple N A B := by
  simp [triple]
  ring

namespace LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)
  (i : Fin g) (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)

/-- A trivialisation carried back by the flow. -/
def carried (t : ℝ) (q : M) : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ :=
  (L (F.Θ t q)).comp (mfderiv (𝓡 3) (𝓡 3) (F.Θ t) q).toLinearMap

/-- **The sign on the level.**  The determinant of the field and two vectors carried to the level
has the sign of the orientation times their determinant at the saddle with the saddle field. -/
theorem exists_triple_levelVector
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {Y : ℝ × ℂ} (hY : axes Y ∈ (F.e i).target) (hc : F.point i Y ∈ F.crossing) {o : ℤ}
    (ho : 0 < (o : ℝ) * LinearMap.det (F.reading i L Y).toLinearMap) :
    ∃ d : ℝ, 0 < (o : ℝ) * d ∧ ∀ V₁ V₂ : ℝ × ℂ,
      triple (L (F.exitMap i (axes Y)) (w (F.exitMap i (axes Y)))) (F.levelVector i L Y V₁)
        (F.levelVector i L Y V₂) = d * triple (saddleField Y) V₁ V₂ := by
  set T := F.time (F.point i Y)
  set B : ℝ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun τ => F.reading i (F.carried L τ) Y with hB
  have hd : ∀ s, MDifferentiable (𝓡 3) (𝓡 3) (F.Θ s) := fun s =>
    (F.contMDiff_flow_at s).mdifferentiable (by simp)
  have hi : ∀ τ, Injective (B τ) := fun τ => F.reading_injective i (F.carried L τ)
    (fun q _ _ e => F.mfderiv_flow_injective τ q (hLi _ e)) hY
  have hsymm := (contMDiffOn_symm_of_mem_maximalAtlas (F.linear i).1).contMDiffAt
    ((F.e i).open_target.mem_nhds hY)
  have hcont : Continuous B := by
    refine continuous_clm_apply.2 fun h => ?_
    set Φ : ℝ × R3 → M := fun p => F.Θ p.1 ((F.e i).symm p.2) with hΦ
    have hopen : IsOpen {p : ℝ × R3 | p.2 ∈ (F.e i).target} :=
      (F.e i).open_target.preimage continuous_snd
    have hΦd : ContMDiffOn 𝓘(ℝ, ℝ × R3) (𝓡 3) ∞ Φ {p | p.2 ∈ (F.e i).target} := fun p hp =>
      (F.contMDiff.contMDiffAt.comp p ((contDiffAt_fst (𝕜 := ℝ)).contMDiffAt.prodMk
        (((contMDiffOn_symm_of_mem_maximalAtlas (F.linear i).1).contMDiffAt
          ((F.e i).open_target.mem_nhds hp)).comp p contDiffAt_snd.contMDiffAt))).contMDiffWithinAt
    have htan : ContinuousOn (tangentMap 𝓘(ℝ, ℝ × R3) (𝓡 3) Φ)
        (Bundle.TotalSpace.proj ⁻¹' {p | p.2 ∈ (F.e i).target}) :=
      (hΦd.continuousOn_tangentMapWithin (by simp) hopen.uniqueMDiffOn).congr fun a ha =>
        (tangentMapWithin_eq_tangentMap (hopen.uniqueMDiffWithinAt ha)
          ((hΦd.contMDiffAt (hopen.mem_nhds ha)).mdifferentiableAt (by simp))).symm
    have hvec : Continuous fun τ : ℝ =>
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × R3)).symm
          ((τ, axes Y), ((0 : ℝ), axes h)) : TangentBundle 𝓘(ℝ, ℝ × R3) (ℝ × R3)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × R3)).symm.continuous.comp (by fun_prop)
    refine (hLc.comp (htan.comp_continuous hvec fun τ => hY)).congr fun τ => ?_
    have hin : HasMFDerivAt 𝓘(ℝ, R3) 𝓘(ℝ, ℝ × R3) (fun y : R3 => (τ, y)) (axes Y)
        (ContinuousLinearMap.inr ℝ ℝ R3) :=
      ((hasFDerivAt_const τ (axes Y)).prodMk (hasFDerivAt_id _)).hasMFDerivAt
    have h1 := ((hΦd.contMDiffAt (hopen.mem_nhds (show (τ, axes Y).2 ∈ _ from hY))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (axes Y) hin
    have h2 := (hd τ ((F.e i).symm (axes Y))).hasMFDerivAt.comp (axes Y)
      (hsymm.mdifferentiableAt (by simp)).hasMFDerivAt
    exact congrArg (fun A => L _ (A (axes h))) (hasMFDerivAt_unique h1 h2)
  have hdet : Continuous fun τ => LinearMap.det (B τ).toLinearMap :=
    ContinuousLinearMap.continuous_det.comp hcont
  have hne : ∀ τ, LinearMap.det (B τ).toLinearMap ≠ 0 := fun τ =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (B τ).toLinearMap
      ⟨hi τ, LinearMap.injective_iff_surjective.1 (hi τ)⟩)).ne_zero
  have h0 : B 0 = F.reading i L Y := by
    refine ContinuousLinearMap.ext fun h => ?_
    show L (F.Θ 0 (F.point i Y)) (mfderiv (𝓡 3) (𝓡 3) (F.Θ 0) (F.point i Y) _) = _
    have key : ∀ f : M → M, f = id →
        ∀ v : TangentSpace (𝓡 3) (F.point i Y),
          L (f (F.point i Y)) (mfderiv (𝓡 3) (𝓡 3) f (F.point i Y) v) = L (F.point i Y) v := by
      rintro f rfl v
      rw [mfderiv_id]
      rfl
    exact key _ (funext F.flow_zero) _
  refine ⟨LinearMap.det (B T).toLinearMap, ?_, fun V₁ V₂ => ?_⟩
  · have hC : Continuous fun τ => (o : ℝ) * LinearMap.det (B τ).toLinearMap :=
      continuous_const.mul hdet
    have ho0 : (o : ℝ) ≠ 0 := fun e => by simp [e] at ho
    by_contra hle
    obtain ⟨τ, hτ⟩ := mem_range_of_exists_le_of_exists_ge hC ⟨T, not_lt.1 hle⟩
      ⟨0, le_of_lt (by rw [h0]; exact ho)⟩
    exact hne τ ((mul_eq_zero.1 hτ).resolve_left ho0)
  · have hN : B T (saddleField Y) = L (F.exitMap i (axes Y)) (w (F.exitMap i (axes Y))) := by
      rw [hB, F.reading_saddleField i _ hY]
      exact congrArg (L _) (mfderiv_flow_field hd F.flow_zero F.integral F.flow_add T _)
    have hlv : ∀ V, ∃ c : ℝ, F.levelVector i L Y V =
        c • L (F.exitMap i (axes Y)) (w (F.exitMap i (axes Y))) + B T V := fun V => by
      set V' : TangentSpace (𝓡 3) (F.point i Y) :=
        mfderiv (𝓡 3) (𝓡 3) (F.e i).symm (axes Y) (axes V) with hV'
      refine ⟨(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.time (F.point i Y) V'), ?_⟩
      have hcomp := mfderiv_comp_apply (f := (F.e i).symm) (g := F.exit) (axes Y)
        ((F.contMDiffAt_exit hc).mdifferentiableAt (by simp))
        (hsymm.mdifferentiableAt (by simp)) (axes V)
      have h := congrArg (L (F.exitMap i (axes Y))) (hcomp.trans (F.mfderiv_exit_apply hc V'))
      refine h.trans ((map_add (L (F.exitMap i (axes Y))) _ _).trans ?_)
      congr 1
      exact map_smul (L (F.exitMap i (axes Y))) _ _
    obtain ⟨a, ha⟩ := hlv V₁
    obtain ⟨b, hb⟩ := hlv V₂
    rw [ha, hb, triple_add_left, ← hN]
    exact triple_map (B T).toLinearMap _ _ _

end LowerFlow

end FloerAnalysis.SpinClass
