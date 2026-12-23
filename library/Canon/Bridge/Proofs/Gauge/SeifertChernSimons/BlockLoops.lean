import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.LoopTransport
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.BlockCoords
import Canon.Lemmas.Gauge.SeifertLeadingTerm.FibreData

/-!
# The transport of the connection along the fibre and around the ends

Inside a solid torus of Seifert blocks the circle around the end and the fibre are homotopic to
lines in polar coordinates, along which the model connection has one axis.

## Main results

* `Manifold3.SeifertBlocks.isPathConnected_domain`.
* `Gauge.trace_ringLoop`, `Gauge.transport_fibreLoop`.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set Metric Manifold3 Manifold3.SeifertBlocks

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The pants are path connected. -/
theorem isPathConnected_domain : IsPathConnected domain := by
  have hne : ∀ {w : ℂ}, w.im ≠ 0 → ‖w‖ < 4 → w ∈ domain := fun {w} hi hn =>
    ⟨mem_ball_zero_iff.2 hn, fun h => hi (by
      rcases h with h | h
      · simp [h]
      · rw [mem_singleton_iff] at h
        simp [h])⟩
  have half : ∀ σ : ℝ, σ ≠ 0 → Convex ℝ (ball (0 : ℂ) 4 ∩ {w | 0 < σ * w.im}) ∧
      ball (0 : ℂ) 4 ∩ {w | 0 < σ * w.im} ⊆ domain := fun σ hσ =>
    ⟨(convex_ball _ _).inter (convex_halfSpace_gt
      ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩ 0),
      fun w hw => hne (fun h => by simp [h] at hw) (mem_ball_zero_iff.1 hw.1)⟩
  have hI : Complex.I ∈ domain := hne (by simp) (by norm_num)
  have up : ∀ w ∈ ball (0 : ℂ) 4 ∩ {w | 0 < (1 : ℝ) * w.im}, JoinedIn domain Complex.I w :=
    fun w hw => (JoinedIn.of_segment_subset
      ((half 1 one_ne_zero).1.segment_subset ⟨by simp, by simp⟩ hw)).mono (half 1 one_ne_zero).2
  have vertical : ∀ z ∈ domain, z.im = 0 → ∀ e : ℝ, |e| + ‖z‖ < 4 →
      JoinedIn domain z (z + e * Complex.I) := fun z hz him e he => by
    refine JoinedIn.of_segment_subset fun w hw => ?_
    rw [segment_eq_image'] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    rcases eq_or_ne (θ * e) 0 with h0 | h0
    · have : z + θ • (z + e * Complex.I - z) = z := by
        apply Complex.ext <;> simp [h0]
      show z + θ • (z + e * Complex.I - z) ∈ domain
      rw [this]
      exact hz
    · refine hne (by simpa [him] using h0) ?_
      calc ‖z + θ • (z + e * Complex.I - z)‖ ≤ ‖z‖ + ‖θ • (z + e * Complex.I - z)‖ :=
            norm_add_le _ _
        _ ≤ ‖z‖ + |e| := by
            refine add_le_add le_rfl ?_
            simp [abs_of_nonneg hθ.1]
            exact mul_le_of_le_one_left (abs_nonneg e) hθ.2
        _ < 4 := by linarith
  refine ⟨Complex.I, hI, fun {z} hz => ?_⟩
  have hz4 : ‖z‖ < 4 := mem_ball_zero_iff.1 hz.1
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h2 : (2 : ℂ) ∈ domain := by
      refine ⟨mem_ball_zero_iff.2 (by norm_num), fun h => ?_⟩
      rcases h with h | h
      · norm_num at h
      · rw [mem_singleton_iff] at h
        norm_num at h
    have lo : JoinedIn domain ((2 : ℂ) + (-1 : ℝ) * Complex.I) z :=
      (JoinedIn.of_segment_subset ((half (-1) (by norm_num)).1.segment_subset
        ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_add_le _ _) (by norm_num)), by simp⟩
        ⟨hz.1, by simpa using h⟩)).mono (half (-1) (by norm_num)).2
    exact ((up _ ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_add_le _ _) (by norm_num)),
      by simp⟩).trans (vertical 2 h2 (by simp) 1 (by norm_num)).symm).trans
      ((vertical 2 h2 (by simp) (-1) (by norm_num)).trans lo)
  · set e := (4 - ‖z‖) / 2
    have he : 0 < e := half_pos (by linarith)
    refine (up _ ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_add_le _ _) ?_), by simp [h, he]⟩).trans
      (vertical z hz h e (by rw [abs_of_pos he]; simp only [e]; linarith)).symm
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg he.le]
    simp only [e]
    linarith
  · exact up z ⟨hz.1, by simpa using h⟩

/-- The circles vary continuously. -/
theorem continuous_ring (i : Fin 3) : Continuous fun p : ℝ × ℝ => ring i p.1 p.2 := by
  have ho : Continuous outerRadius := continuous_const.mul (Continuous.sqrt
    ((continuous_const.add (Real.continuous_exp.pow 2)).div
      (continuous_const.add (continuous_const.mul (Real.continuous_exp.pow 2))) fun u => by
        positivity))
  have hi : Continuous innerRadius := Real.continuous_exp.div
    (continuous_const.mul ((continuous_const.mul
      (continuous_const.add (Real.continuous_exp.pow 2))).sqrt)) fun u => by positivity
  fin_cases i <;> simp only [ring, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- A line on the torus of radius `1/4` in a solid torus, the angles in turns. -/
def torusLine (B : SeifertBlocks o α β a b) (i : Fin 3) (x y s : ℝ) : M :=
  B.torus i (Gauge.blockChart (1 / 4) 0 (Gauge.polarChart ![1, x * s, y * s]))

theorem torusLine_eq (B : SeifertBlocks o α β a b) (i : Fin 3) (x y s : ℝ) :
    B.torusLine i x y s = B.pants ((α i : ℝ) * (2 * Real.pi * (x * s)) +
      (a i : ℝ) * (2 * Real.pi * (y * s)), ring i (Real.log (1 / 4))
        ((β i : ℝ) * (2 * Real.pi * (x * s)) + (b i : ℝ) * (2 * Real.pi * (y * s)))) := by
  rw [← B.torus_exp, torusLine]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [Gauge.blockChart, Gauge.polarChart_two]
  · simp only [Gauge.blockChart, Gauge.planeProj_polarChart, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log (show (0 : ℝ) < 1 / 4 by norm_num)]
    simp [Complex.real_smul]

theorem contMDiff_torusLine (B : SeifertBlocks o α β a b) (i : Fin 3) (x y : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (B.torusLine i x y) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => (![1, x * s, y * s] : Fin 3 → ℝ) := by
    refine contDiff_pi.2 fun j => ?_
    fin_cases j <;> simp <;> fun_prop
  exact (B.contMDiff_torus i).comp
    ((Gauge.contDiff_blockChart _ _).comp (Gauge.contDiff_polarChart.comp h)).contMDiff

end Manifold3.SeifertBlocks

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} {v : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
  {m l : Fin 3 → ℝ}

theorem trace_ringLoop (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hv : ∀ i, v i ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hline : ∀ i x y s, A (B.torusLine i x y s)
        ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (B.torusLine i x y) s 1] =
      (2 * Real.pi * (m i * x + l i * y)) • conjAxis (v i)) (i : Fin 3) :
    Matrix.trace (τ.toFun (B.ringLoop i) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * Real.cos (2 * Real.pi * (l i * α i - m i * a i)) : ℝ) := by
  let H : C(ℝ × ℝ, M) := ⟨fun p => B.pants (0, ring i p.1 (p.2 * (2 * Real.pi))),
    continuous_iff_continuousAt.2 fun p => (B.continuousAt_pants (ring_mem_domain i _ _)).comp
      (f := fun p : ℝ × ℝ => ((0 : ℝ), ring i p.1 (p.2 * (2 * Real.pi))))
      (continuous_const.prodMk ((continuous_ring i).comp
        (continuous_fst.prodMk (continuous_snd.mul continuous_const)))).continuousAt⟩
  have hper : ∀ u, H (u, 1) = H (u, 0) := fun u => by
    have : ring i u (2 * Real.pi) = ring i u 0 := by
      fin_cases i <;> simp [ring, Complex.exp_neg]
    simp [H, this]
  have hline' : ∀ s : ℝ, B.torusLine i (-(a i : ℝ)) (α i) s = H (Real.log (1 / 4), s) := fun s => by
    have hd : (α i : ℝ) * b i - β i * a i = 1 := mod_cast B.det i
    rw [torusLine_eq]
    simp only [H, ContinuousMap.coe_mk]
    congr 2
    · ring
    · congr 1
      linear_combination (2 * Real.pi * s) * hd
  let c := B.torusLine i (-(a i : ℝ)) (α i)
  have hcc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c := contMDiff_torusLine B i _ _
  let γ : Path (c 0) (c 1) := ((Path.segment (0 : ℝ) 1).map hcc.continuous)
  have hγ : ∀ t : unitInterval, γ t = c t := fun t => by
    simp [γ, Path.segment_apply, AffineMap.lineMap_apply_module]
  obtain ⟨w, hw⟩ := τ.exists_conj_of_periodic H hper (Real.log (1 / 4)) 0 γ
    (fun t => (hγ t).trans (hline' t)) (B.ringLoop i) (fun t => rfl)
  have hu : (v i)ᴴ * v i = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (hv i)).1
  rw [hw, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_cycle, ← Submonoid.coe_mul,
    mul_inv_cancel, Submonoid.coe_one, one_mul, hτ.toFun_eq_conjRotation hA hcc (hv i)
      (fun s => hline i _ _ s) γ hγ, conjRotation, Matrix.trace_mul_cycle,
    hu, one_mul]
  simp [diagonalRotation, Matrix.trace_fin_two, Complex.ext_iff]
  ring_nf
  simp

theorem transport_fibreLoop (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hv : ∀ i, v i ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hline : ∀ i x y s, A (B.torusLine i x y s)
        ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (B.torusLine i x y) s 1] =
      (2 * Real.pi * (m i * x + l i * y)) • conjAxis (v i)) {k : ℤ}
    (hk : 2 * (m 0 * b 0 - l 0 * β 0) = k) {z : ℂ} (hz : z ∈ domain) :
    (τ.toFun (B.fibreLoop hz) : Matrix (Fin 2) (Fin 2) ℂ) = ((-1 : ℝ) ^ k) • 1 := by
  set z₁ := ring 0 (Real.log (1 / 4)) 0
  obtain ⟨p, hp⟩ := isPathConnected_domain.joinedIn z₁ (ring_mem_domain _ _ _) z hz
  have hmem : ∀ u, p.extend u ∈ domain := fun u => hp _
  let H : C(ℝ × ℝ, M) := ⟨fun q => B.pants (q.2 * (2 * Real.pi), p.extend q.1),
    continuous_iff_continuousAt.2 fun q => (B.continuousAt_pants (hmem q.1)).comp
      (f := fun q : ℝ × ℝ => (q.2 * (2 * Real.pi), p.extend q.1))
      ((continuous_snd.mul continuous_const).prodMk
        (p.continuous_extend.comp continuous_fst)).continuousAt⟩
  have hper : ∀ u, H (u, 1) = H (u, 0) := fun u => by
    simpa [H] using B.pants_add_int 0 (hmem u) 1
  have hline' : ∀ s : ℝ, B.torusLine 0 (b 0) (-(β 0 : ℝ)) s = H (0, s) := fun s => by
    have hd : (α 0 : ℝ) * b 0 - β 0 * a 0 = 1 := mod_cast B.det 0
    rw [torusLine_eq]
    simp only [H, ContinuousMap.coe_mk, Path.extend_zero, z₁]
    congr 2
    · linear_combination (2 * Real.pi * s) * hd
    · congr 1
      ring
  let c := B.torusLine 0 (b 0 : ℝ) (-(β 0 : ℝ))
  have hcc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c := contMDiff_torusLine B 0 _ _
  let γ : Path (c 0) (c 1) := ((Path.segment (0 : ℝ) 1).map hcc.continuous)
  have hγ : ∀ t : unitInterval, γ t = c t := fun t => by
    simp [γ, Path.segment_apply, AffineMap.lineMap_apply_module]
  obtain ⟨w, hw⟩ := τ.exists_conj_of_periodic H hper 0 1 γ
    (fun t => (hγ t).trans (hline' t)) (B.fibreLoop hz) (fun t => by
      simp [H, SeifertBlocks.fibreLoop])
  have hu : v 0 * (v 0)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (hv 0)).1
  have hr : (τ.toFun γ : Matrix (Fin 2) (Fin 2) ℂ) = ((-1 : ℝ) ^ k) • 1 := by
    rw [hτ.toFun_eq_conjRotation hA hcc (hv 0) (fun s => hline 0 _ _ s) γ hγ, conjRotation,
      show 2 * Real.pi * (m 0 * b 0 + l 0 * -(β 0 : ℝ)) = k * Real.pi by
        rw [← hk]; ring,
      diagonalRotation_int_mul_pi, mul_smul_comm, mul_one, smul_mul_assoc, hu]
  rw [hw, Submonoid.coe_mul, Submonoid.coe_mul, hr, mul_smul_comm, mul_one, smul_mul_assoc,
    ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]

end Gauge

end
