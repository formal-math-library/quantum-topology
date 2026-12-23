import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.OuterGauge
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.PantsModel
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.LocalGauge

/-!
# Flat connections on the pair of pants with prescribed ends

For three rotations that compose to one another there is a flat `su(2)` connection on the twice
punctured plane which is a multiple of the angle form times a fixed axis near each hole and far
out (there about `-2`); twisted along the fibre it is abelian at the three ends and has
Chern–Simons integral `-4π² k (α₃ - α₁ - α₂)`.

## Main definitions and results

* `Gauge.planarConnection`: the connection; `Gauge.exists_pantsModel_ends`: its three ends.
-/

noncomputable section

open Matrix Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Gauge

/-- The sector connection in the gauge `G`. -/
def planarConnection (u₁ u₂ : Matrix (Fin 2) (Fin 2) ℂ) (α₁ α₂ : ℝ)
    (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (G z)ᴴ * sectorConnection u₁ u₂ α₁ α₂ z v * G z + Canon.pureGauge G z v

variable {u u₁ u₂ u₃ : Matrix (Fin 2) (Fin 2) ℂ} {α₁ α₂ α₃ : ℝ}
  {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}

theorem conjTranspose_conjAxis (u : Matrix (Fin 2) (Fin 2) ℂ) : (conjAxis u)ᴴ = -conjAxis u := by
  simp [conjAxis, conjTranspose_suAxis, mul_assoc]

theorem trace_conjAxis (hu : u ∈ unitaryGroup (Fin 2) ℂ) : (conjAxis u).trace = 0 := by
  rw [conjAxis, trace_mul_comm, ← mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hu,
    one_mul, trace_suAxis]

theorem re_trace_conjAxis_mul_self (hu : u ∈ unitaryGroup (Fin 2) ℂ) :
    (conjAxis u * conjAxis u).trace.re = -2 := by
  have h : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hu
  have e : conjAxis u * conjAxis u = u * (suAxis * suAxis) * uᴴ := by
    simp only [conjAxis, mul_assoc]
    rw [← mul_assoc uᴴ u, h, one_mul]
  rw [e, trace_mul_comm, ← mul_assoc, h, one_mul, trace_suAxis_mul_self]
  simp

/-- The two forms of the sector connection have disjoint supports. -/
theorem sectorForm_eq_zero_or (z : ℂ) :
    (∀ v, sectorForm z v = 0) ∨ ∀ v, sectorForm (-z) (-v) = 0 := by
  by_cases h : 3 / 2 < ‖z + 2‖ ∧ -2 < z.re
  · exact Or.inl (sectorForm_eq_zero h.1 h.2)
  refine Or.inr fun v => sectorForm_eq_zero ?_ ?_ (-v)
  · rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · have h4 : ‖(z + 2) + (-z + 2)‖ = 4 := by norm_num [show z + 2 + (-z + 2) = (4 : ℂ) by ring]
      have := norm_add_le (z + 2) (-z + 2)
      linarith
    · have := (le_abs_self _).trans (Complex.abs_re_le_norm (-z + 2))
      simp at this
      linarith
  · rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · have := (le_abs_self _).trans (Complex.abs_re_le_norm (z + 2))
      simp at this ⊢
      linarith
    · simp
      linarith

theorem contDiffAt_sectorForm_neg (hz : z ≠ 2) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun y => sectorForm (-y) (-v)) z :=
  (contDiffAt_sectorForm (z := -z) (fun h => hz (neg_inj.1 h)) (-v)).comp z contDiffAt_id.neg

theorem contDiffAt_sectorConnection (hz : z ≠ -2 ∧ z ≠ 2) (v : ℂ) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => sectorConnection u₁ u₂ α₁ α₂ y v i j) z := by
  simp only [sectorConnection, Matrix.add_apply, Matrix.smul_apply]
  exact ((contDiffAt_const.mul (contDiffAt_sectorForm hz.1 v)).smul contDiffAt_const).add
    ((contDiffAt_const.mul (contDiffAt_sectorForm_neg hz.2 v)).smul contDiffAt_const)

/-- The sector connection is flat. -/
theorem curvature_sectorConnection (hz : z ≠ -2 ∧ z ≠ 2) (v w : ℂ) :
    Canon.curvature (sectorConnection u₁ u₂ α₁ α₂) z v w = 0 := by
  have hd : ∀ a b : ℂ, Canon.directionalDerivative (sectorConnection u₁ u₂ α₁ α₂) z a b =
      (α₁ * fderiv ℝ (fun y => sectorForm y b) z a) • conjAxis u₁ +
        (α₂ * fderiv ℝ (fun y => sectorForm (-y) (-b)) z a) • conjAxis u₂ := by
    intro a b
    ext i j
    have h1 := ((contDiffAt_sectorForm hz.1 b).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((contDiffAt_sectorForm_neg hz.2 b).differentiableAt (by simp)).hasFDerivAt
    have h : HasFDerivAt (fun y => sectorConnection u₁ u₂ α₁ α₂ y b i j) _ z :=
      ((h1.const_mul α₁).smul_const (conjAxis u₁ i j)).add
        ((h2.const_mul α₂).smul_const (conjAxis u₂ i j))
    simp [Canon.directionalDerivative, h.fderiv]
  have hneg : ∀ a b : ℂ, fderiv ℝ (fun y => sectorForm (-y) (-b)) z a =
      fderiv ℝ (fun y => sectorForm y (-b)) (-z) (-a) := by
    intro a b
    have h := (((contDiffAt_sectorForm (z := -z) (fun h => hz.2 (neg_inj.1 h)) (-b)).differentiableAt
      (by simp)).hasFDerivAt.comp z (hasFDerivAt_id (𝕜 := ℝ) z).neg).fderiv
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L a) h).trans (by simp)
  rw [Canon.curvature, hd, hd, fderiv_sectorForm_comm hz.1 w v, hneg, hneg,
    fderiv_sectorForm_comm (z := -z) (fun h => hz.2 (neg_inj.1 h)) (-w) (-v), sub_self, zero_add]
  rcases sectorForm_eq_zero_or z with h | h <;>
    simp [sectorConnection, h, smul_smul, mul_comm]

theorem contDiffAt_planarConnection (hG : ∀ i j, ContDiff ℝ ∞ fun y => G y i j)
    (hz : z ≠ -2 ∧ z ≠ 2) (v : ℂ) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => planarConnection u₁ u₂ α₁ α₂ G y v i j) z := by
  have hs : ∀ p q, ContDiffAt ℝ ∞ (fun y => (G y)ᴴ p q) z := fun p q =>
    Complex.conjCLE.contDiff.contDiffAt.comp z (hG q p).contDiffAt
  have hd : ∀ p q, ContDiffAt ℝ ∞ (fun y => Canon.matrixDeriv G y v p q) z := fun p q =>
    (((hG p q).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).contDiffAt
  simp only [planarConnection, Canon.pureGauge, Matrix.add_apply, Matrix.mul_apply]
  exact (ContDiffAt.sum fun l _ => (ContDiffAt.sum fun p _ =>
    (hs i p).mul (contDiffAt_sectorConnection hz v p l)).mul (hG l j).contDiffAt).add
    (ContDiffAt.sum fun p _ => (hs i p).mul (hd p j))

/-- The planar connection is flat. -/
theorem curvature_planarConnection (hG : ∀ i j, ContDiff ℝ ∞ fun y => G y i j)
    (hu : ∀ y, (G y)ᴴ * G y = 1) (hz : z ≠ -2 ∧ z ≠ 2) (v w : ℂ) :
    Canon.curvature (planarConnection u₁ u₂ α₁ α₂ G) z v w = 0 := by
  refine (Canon.curvature_gaugeTransformed (g := G)
    (fun i j => ((hG i j).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt)
    (.of_forall hu)
    (fun v i j => (contDiffAt_sectorConnection hz v i j).differentiableAt (by simp)) v w).trans ?_
  rw [curvature_sectorConnection hz, mul_zero, zero_mul]

theorem planarConnection_zero (z : ℂ) : planarConnection u₁ u₂ α₁ α₂ G z 0 = 0 := by
  have h : Canon.matrixDeriv G z 0 = 0 := by
    ext i j
    simp [Canon.matrixDeriv]
  simp [planarConnection, sectorConnection, sectorForm, Canon.pureGauge, h]

/-- The planar connection takes values in `su(2)`. -/
theorem planarConnection_mem_su (h₁ : u₁ ∈ unitaryGroup (Fin 2) ℂ)
    (h₂ : u₂ ∈ unitaryGroup (Fin 2) ℂ) (hG : ∀ i j, ContDiff ℝ ∞ fun y => G y i j)
    (hS : ∀ y, G y ∈ specialUnitaryGroup (Fin 2) ℂ) (z v : ℂ) :
    (planarConnection u₁ u₂ α₁ α₂ G z v)ᴴ = -planarConnection u₁ u₂ α₁ α₂ G z v ∧
      (planarConnection u₁ u₂ α₁ α₂ G z v).trace = 0 := by
  have hu : ∀ y, (G y)ᴴ * G y = 1 := fun y =>
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hS y)).1
  have hd : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) z := fun i j =>
    (hG i j).differentiable (by simp) z
  set A := sectorConnection u₁ u₂ α₁ α₂ z v
  have hA : Aᴴ = -A := by
    simp [A, sectorConnection, conjTranspose_conjAxis, add_comm]
  have hA' : A.trace = 0 := by
    simp [A, sectorConnection, trace_conjAxis h₁, trace_conjAxis h₂]
  refine ⟨?_, ?_⟩
  · simp only [planarConnection, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, Canon.pureGauge_conjTranspose hd (.of_forall hu)]
    rw [hA, neg_mul, mul_neg, ← mul_assoc, neg_add]
  · rw [planarConnection, trace_add, trace_mul_comm, ← mul_assoc,
      mul_eq_one_comm.1 (hu z), one_mul, hA', zero_add,
      Canon.trace_pureGauge_eq_zero hd (hu z)
        (.of_forall fun y => (mem_specialUnitaryGroup_iff.1 (hS y)).2)]

theorem conjAxis_gauge (g u : Matrix (Fin 2) (Fin 2) ℂ) :
    conjAxis (gᴴ * u) = gᴴ * conjAxis u * g := by
  simp [conjAxis, mul_assoc]

/-- Where the gauge is constant and one form is absent the connection lies along one axis. -/
theorem planarConnection_of_const {W : Set ℂ} (hW : IsOpen W) {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ y ∈ W, G y = g) (hz : z ∈ W) (v : ℂ) :
    planarConnection u₁ u₂ α₁ α₂ G z v = gᴴ * sectorConnection u₁ u₂ α₁ α₂ z v * g := by
  have h : Canon.matrixDeriv G z v = 0 := by
    ext i j
    have e : (fun y => G y i j) =ᶠ[𝓝 z] fun _ => g i j := by
      filter_upwards [hW.mem_nhds hz] with y hy
      rw [hG y hy]
    simp [Canon.matrixDeriv, e.fderiv_eq]
  rw [planarConnection, Canon.pureGauge, h, mul_zero, add_zero, hG z hz]

/-- The path parameter: `0` about the left hole, `1` about the right one, `2` far out. -/
def pantsParameter (z : ℂ) : ℝ :=
  (1 - radialCutoff 5 z) * Real.smoothTransition (z.re / 2 + 1 / 2) + 2 * radialCutoff 5 z

theorem contDiff_pantsParameter : ContDiff ℝ ∞ pantsParameter :=
  ((contDiff_const.sub (contDiff_radialCutoff 5)).mul (Real.smoothTransition.contDiff.comp
    ((Complex.reCLM.contDiff.div_const 2).add contDiff_const))).add
    (contDiff_const.mul (contDiff_radialCutoff 5))

theorem norm_lt_three_of_disc {z c : ℂ} (h : ‖z - c‖ < 1) (hc : ‖c‖ = 2) : ‖z‖ < 3 := by
  have := norm_le_norm_add_norm_sub' z c
  linarith

/-- **The flat connection on the pants and its three ends.** -/
theorem exists_pantsModel_ends (k : ℤ) (h₁ : u₁ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (h₂ : u₂ ∈ specialUnitaryGroup (Fin 2) ℂ) (h₃ : u₃ ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hrel : conjRotation u₃ (2 * Real.pi * α₃) = conjRotation u₂ (Real.pi * α₂) *
      conjRotation u₁ (2 * Real.pi * α₁) * conjRotation u₂ (Real.pi * α₂)) :
    ∃ (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ)
      (γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j, ContDiff ℝ ∞ fun y => G y i j) ∧ (∀ y, G y ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      g ∈ specialUnitaryGroup (Fin 2) ℂ ∧ (∀ y, ‖y‖ ≤ 5 → G y = g) ∧
      (∀ y, 26 ≤ ‖y‖ ^ 2 → G y = outerGauge u₁ u₂ u₃ α₁ α₂ α₃ y) ∧
      (∀ i j, ContDiff ℝ ∞ fun s => γ s i j) ∧ (∀ s, γ s ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ (t : Fin 3 → ℝ), ‖planeProj t + 2‖ < 1 → ∀ v,
        pantsModel k γ pantsParameter (planarConnection u₁ u₂ α₁ α₂ G) t v =
          (α₁ * (planeProj v / (planeProj t + 2)).im + Real.pi * k * v 2) •
            conjAxis (gᴴ * u₁)) ∧
      (∀ (t : Fin 3 → ℝ), ‖planeProj t - 2‖ < 1 → ∀ v,
        pantsModel k γ pantsParameter (planarConnection u₁ u₂ α₁ α₂ G) t v =
          (α₂ * (planeProj v / (planeProj t - 2)).im + Real.pi * k * v 2) •
            conjAxis (gᴴ * u₂)) ∧
      (∀ (t : Fin 3 → ℝ), 6 < ‖planeProj t‖ → ∀ v,
        pantsModel k γ pantsParameter (planarConnection u₁ u₂ α₁ α₂ G) t v =
          (α₃ * (planeProj v / (planeProj t + 2)).im + Real.pi * k * v 2) • conjAxis u₃) ∧
      ∫ t in pantsSlab, Canon.chernSimonsDensity
          (pantsModel k γ pantsParameter (planarConnection u₁ u₂ α₁ α₂ G)) t =
        -(4 * Real.pi ^ 2 * k * (α₃ - α₁ - α₂)) := by
  obtain ⟨G, g, hG, hS, hin, hout⟩ := exists_planarGauge h₁ h₂ h₃ hrel
  have hg : g ∈ specialUnitaryGroup (Fin 2) ℂ := hin 0 (by simp) ▸ hS 0
  have hg' : gᴴ ∈ specialUnitaryGroup (Fin 2) ℂ :=
    (star (⟨g, hg⟩ : specialUnitaryGroup (Fin 2) ℂ)).2
  have hv₁ := mul_mem hg' h₁
  have hv₂ := mul_mem hg' h₂
  obtain ⟨γ, hγ, hγS, e₀, e₁, e₂⟩ := exists_path_specialUnitary hv₁ hv₂ h₃
  have hu : ∀ s, (γ s)ᴴ * γ s = 1 := fun s =>
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hγS s)).1
  have hW₁ : IsOpen {y : ℂ | ‖y + 2‖ < 1} :=
    isOpen_lt (continuous_id.add continuous_const).norm continuous_const
  have hW₂ : IsOpen {y : ℂ | ‖y - 2‖ < 1} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hW₃ : IsOpen {y : ℂ | 6 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hn₁ : ∀ y : ℂ, ‖y + 2‖ < 1 → ‖y‖ < 3 := fun y hy =>
    norm_lt_three_of_disc (c := -2) (by simpa using hy) (by simp)
  have hn₂ : ∀ y : ℂ, ‖y - 2‖ < 1 → ‖y‖ < 3 := fun y hy =>
    norm_lt_three_of_disc (c := 2) hy (by simp)
  have hs₁ : ∀ y ∈ {y : ℂ | ‖y + 2‖ < 1}, γ (pantsParameter y) = γ 0 := fun y hy => by
    have h := (Complex.abs_re_le_norm (y + 2)).trans_lt hy
    rw [abs_lt] at h
    simp at h
    rw [pantsParameter, radialCutoff_of_le (by linarith [hn₁ y hy]),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  have hs₂ : ∀ y ∈ {y : ℂ | ‖y - 2‖ < 1}, γ (pantsParameter y) = γ 1 := fun y hy => by
    have h := (Complex.abs_re_le_norm (y - 2)).trans_lt hy
    rw [abs_lt] at h
    simp at h
    rw [pantsParameter, radialCutoff_of_le (by linarith [hn₂ y hy]),
      Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  have hs₃ : ∀ y ∈ {y : ℂ | 6 < ‖y‖}, γ (pantsParameter y) = γ 2 := fun y (hy : 6 < ‖y‖) => by
    rw [pantsParameter, radialCutoff_of_ge (by nlinarith)]
    simp
  have ha₁ : ∀ y ∈ {y : ℂ | ‖y + 2‖ < 1}, ∀ w, planarConnection u₁ u₂ α₁ α₂ G y w =
      (α₁ * (w / (y + 2)).im) • (γ 0 * suAxis * (γ 0)ᴴ) := fun y hy w => by
    have hz : sectorForm (-y) (-w) = 0 := by
      have h := (Complex.abs_re_le_norm (y + 2)).trans_lt hy
      rw [abs_lt] at h
      simp at h
      refine sectorForm_eq_zero ?_ (by simp; linarith) _
      have := (le_abs_self _).trans (Complex.abs_re_le_norm (-y + 2))
      simp at this
      linarith
    rw [planarConnection_of_const hW₁
      (fun x hx => hin x (by linarith [hn₁ x hx])) hy, sectorConnection, hz,
      sectorForm_of_lt_one hy, mul_zero, zero_smul, add_zero, e₀, ← conjAxis, conjAxis_gauge,
      mul_smul_comm, smul_mul_assoc]
  have ha₂ : ∀ y ∈ {y : ℂ | ‖y - 2‖ < 1}, ∀ w, planarConnection u₁ u₂ α₁ α₂ G y w =
      (α₂ * (w / (y - 2)).im) • (γ 1 * suAxis * (γ 1)ᴴ) := fun y hy w => by
    have hy' : ‖-y + 2‖ < 1 := by rwa [show -y + 2 = -(y - 2) by ring, norm_neg]
    have hz : sectorForm y w = 0 := by
      have h := (Complex.abs_re_le_norm (y - 2)).trans_lt hy
      rw [abs_lt] at h
      simp at h
      refine sectorForm_eq_zero ?_ (by linarith) _
      have := (le_abs_self _).trans (Complex.abs_re_le_norm (y + 2))
      simp at this
      linarith
    rw [planarConnection_of_const hW₂
      (fun x hx => hin x (by linarith [hn₂ x hx])) hy, sectorConnection, hz,
      sectorForm_of_lt_one hy', mul_zero, zero_smul, zero_add, e₁, ← conjAxis, conjAxis_gauge,
      mul_smul_comm, smul_mul_assoc, show -y + 2 = -(y - 2) by ring, neg_div_neg_eq]
  have ha₃ : ∀ y ∈ {y : ℂ | 6 < ‖y‖}, ∀ w, planarConnection u₁ u₂ α₁ α₂ G y w =
      (α₃ * (w / (y + 2)).im) • (γ 2 * suAxis * (γ 2)ᴴ) := fun y (hy : 6 < ‖y‖) w => by
    have hp : Canon.pureGauge G y w =
        Canon.pureGauge (outerGauge u₁ u₂ u₃ α₁ α₂ α₃) y w := by
      rw [Canon.pureGauge, Canon.pureGauge, hout y (by nlinarith)]
      refine congrArg (HMul.hMul _) ?_
      ext i j
      have e : (fun x => G x i j) =ᶠ[𝓝 y] fun x => outerGauge u₁ u₂ u₃ α₁ α₂ α₃ x i j := by
        filter_upwards [hW₃.mem_nhds hy] with x (hx : 6 < ‖x‖)
        rw [hout x (by nlinarith)]
      simp [Canon.matrixDeriv, e.fderiv_eq]
    rw [planarConnection, hp, hout y (by nlinarith), e₂]
    exact gaugeTransformed_outerGauge (mem_specialUnitaryGroup_iff.1 h₁).1
      (mem_specialUnitaryGroup_iff.1 h₂).1 (mem_specialUnitaryGroup_iff.1 h₃).1 hrel
      (by linarith) w
  have hc : ∀ (s₀ : ℝ) (y w : ℂ) (l : ℝ), γ (pantsParameter y) = γ s₀ →
      planarConnection u₁ u₂ α₁ α₂ G y w = l • (γ s₀ * suAxis * (γ s₀)ᴴ) →
      axisComponent k γ pantsParameter (planarConnection u₁ u₂ α₁ α₂ G) y w =
        -2 * Real.pi * k * l := by
    intro s₀ y w l hs ha
    rw [axisComponent, hs, ha, mul_smul_comm, trace_smul, ← conjAxis, Complex.smul_re,
      re_trace_conjAxis_mul_self (mem_specialUnitaryGroup_iff.1 (hγS s₀)).1]
    simp only [smul_eq_mul]
    ring
  refine ⟨G, g, γ, hG, hS, hg, hin, hout, hγ, hγS, fun t ht v => ?_, fun t ht v => ?_,
    fun t ht v => ?_, ?_⟩
  · rw [pantsModel_of_abelian hu hW₁ hs₁ ha₁ ht, e₀, ← conjAxis]
  · rw [pantsModel_of_abelian hu hW₂ hs₂ ha₂ ht, e₁, ← conjAxis]
  · rw [pantsModel_of_abelian hu hW₃ hs₃ ha₃ ht, e₂, ← conjAxis]
  · rw [setIntegral_pantsModel (C₁ := -2 * Real.pi * k * α₁) (C₂ := -2 * Real.pi * k * α₂)
      (C₃ := -2 * Real.pi * k * α₃) hγ contDiff_pantsParameter hu
      (fun v i j y hy => (contDiffAt_planarConnection hG hy v i j).contDiffWithinAt)
      planarConnection_zero
      (fun y w _ hy => (hc 0 y w _ (hs₁ y hy) (ha₁ y hy w)).trans (mul_assoc _ _ _).symm)
      (fun y w _ hy => (hc 1 y w _ (hs₂ y hy) (ha₂ y hy w)).trans (mul_assoc _ _ _).symm)
      fun y w hy => (hc 2 y w _ (hs₃ y (show 6 < ‖y‖ by linarith))
        (ha₃ y (show 6 < ‖y‖ by linarith) w)).trans (mul_assoc _ _ _).symm]
    ring

end Gauge

end
