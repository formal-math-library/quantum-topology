/-
Solutions of Cauchy-Riemann equations on a compact surface with boundary are smooth.
-/
import Canon.Lemmas.BareCurves.Linear.Bounds
import Canon.Lemmas.BareCurves.Linear.EdgeSmooth
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth

/-!
# Regularity

A function with derivative in `L⁴` that is real on the boundary and solves a Cauchy-Riemann equation
with smooth right-hand side is smooth.

## Main results

* `BareCurves.contMDiffAt_inclusion`: it is smooth near every point and solves the equation there.
* `BareCurves.mem_range_ofMap`: it is the class of a smooth function.
-/

open FloerAnalysis Filter MeasureTheory Metric Set SkeinCount Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace BareCurves

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ} {F G : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Limits of continuous functions in a chart. -/
theorem tendsto_eLpNorm_sub {x : S} {h : ℕ → C(S, F)} {θ : ChartSpace F x}
    (hh : Tendsto (fun i => pull x (h i)) atTop (𝓝 θ)) (T : F →L[ℝ] G) {U : Set (ℝ × ℝ)}
    (hU : U ⊆ piece x) : Tendsto (fun i => eLpNorm ((fun q => T (h i (param x q))) -
      fun q => T (θ.1 q)) 4 (volume.restrict U)) atTop (𝓝 0) := by
  have h1 : ∀ i, eLpNorm ((fun q => T (h i (param x q))) - fun q => T (θ.1 q)) 4
      (volume.restrict U) ≤ ‖T‖₊ * eLpNorm ((pull x (h i)).1 - θ.1 : ℝ × ℝ → F) 4
        (volume.restrict (piece x)) := fun i => by
    have h2 : eLpNorm (fun q => h i (param x q) - θ.1 q) 4 (volume.restrict U) ≤
        eLpNorm ((pull x (h i)).1 - θ.1 : ℝ × ℝ → F) 4 (volume.restrict (piece x)) := by
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hU le_rfl)).trans_eq
        (eLpNorm_congr_ae ?_)
      filter_upwards [(memLp_comp_param x (h i)).coeFn_toLp] with q hq
      exact congrArg (fun a => a - θ.1 q) hq.symm
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := ‖T‖₊)
      (g := fun q => h i (param x q) - θ.1 q) (Eventually.of_forall fun q => ?_) 4).trans ?_
    · rw [Pi.sub_apply, ← map_sub]
      exact T.le_opNNNorm _
    · rw [ENNReal.smul_def, smul_eq_mul]
      gcongr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun i => zero_le) h1
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun i => pull x (h i)) θ).1 hh
  simpa using ENNReal.Tendsto.const_mul (a := (‖T‖₊ : ℝ≥0∞)) h2 (Or.inr ENNReal.coe_ne_top)

/-- The derivative of a function in a chart is a weak derivative. -/
theorem hasWeakPartial_chartGradient (u : MapSpace S n) (x : Centre S) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUx : U ⊆ piece x.1) (hUp : U ⊆ {q | 0 < q.1})
    (hU1 : ∀ q ∈ U, bump x.1 (param x.1 q) = 1)
    (e : ℝ × ℝ) : HasWeakPartial U e (inclusion S n u ∘ param x.1)
      fun q => (chartGradient x u).1 q e := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → realFunctions S n, Tendsto (fun i => ofMap S n (w i)) atTop (𝓝 u) := by
    obtain ⟨y, hy, hyu⟩ := mem_closure_iff_seq_limit.1 (denseRange_ofMap S n u)
    choose w hw using hy
    exact ⟨w, by simpa only [hw] using hyu⟩
  have hUp' : ∀ {H : Type} [NormedAddCommGroup H] {g : ℝ × ℝ → H},
      MemLp g 4 (volume.restrict (piece x.1)) → MemLp g 4 (volume.restrict U) := fun hg =>
    hg.mono_measure (Measure.restrict_mono hUx le_rfl)
  have e1 : Tendsto (fun i => pull x.1 (toMap (w i))) atTop (𝓝 (pull x.1 (inclusion S n u))) :=
    ((((pull x.1).comp (inclusion S n)).continuous.tendsto u).comp hw).congr fun i =>
      congrArg (pull x.1) (inclusion_ofMap (w i))
  have e2 : Tendsto (fun i => pull x.1 (gradient x.1 (w i))) atTop (𝓝 (chartGradient x u)) :=
    (((chartGradient x).continuous.tendsto u).comp hw).congr fun i => chartGradient_ofMap x (w i)
  have h1 := tendsto_eLpNorm_sub e1 (ContinuousLinearMap.id ℝ (Fin n → ℂ)) hUx
  have h2 := tendsto_eLpNorm_sub e2 (ContinuousLinearMap.apply ℝ (Fin n → ℂ) e) hUx
  have h3 : HasWeakPartial U e (fun q => (pull x.1 (inclusion S n u)).1 q)
      fun q => (chartGradient x u).1 q e := by
    refine HasWeakPartial.of_tendsto (fun i => ?_)
      (fun i => hUp' (memLp_comp_param x.1 (toMap (w i))))
      (fun i => (ContinuousLinearMap.apply ℝ (Fin n → ℂ) e).comp_memLp'
        (hUp' (memLp_comp_param x.1 (gradient x.1 (w i)))))
      (hUp' (Lp.memLp (pull x.1 (inclusion S n u))))
      ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) e).comp_memLp'
        (hUp' (Lp.memLp (chartGradient x u)))) h1 h2
    refine (hasWeakPartial_fderiv (f := (w i).1 ∘ param x.1) (((contDiffOn_comp_param (w i).2.1
      x.1).mono (interior_subset.trans (hUx.trans (piece_subset x.1)))).of_le
        (by simp))).congr .rfl ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with q hq
    have h4 : halfPlane ∈ 𝓝 q := by
      filter_upwards [hU.mem_nhds hq] with r hr
      exact le_of_lt (show 0 < r.1 from hUp hr)
    have h5 : gradient x.1 (w i) (param x.1 q) = bump x.1 (param x.1 q) •
      fderivWithin ℝ ((w i).1 ∘ param x.1) halfPlane (coord x.1 (param x.1 q)) := rfl
    rw [hU1 q hq, one_smul, coord_param (piece_subset x.1 (hUx hq)),
      fderivWithin_of_mem_nhds h4] at h5
    exact (congrArg (fun T => T e) h5).symm
  exact h3.congr (ae_restrict_of_ae_restrict_of_subset hUx
    (memLp_comp_param x.1 (inclusion S n u)).coeFn_toLp) .rfl

/-- The functions of the Banach space are real on the boundary. -/
theorem inclusion_im (u : MapSpace S n) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) (k : Fin n) :
    (inclusion S n u p k).im = 0 :=
  (denseRange_ofMap S n).induction_on u (isClosed_eq (Complex.continuous_im.comp
    ((continuous_apply k).comp ((continuous_eval_const p).comp
      (inclusion S n).continuous))) continuous_const) fun w => w.2.2 p hp k

/-- The equation in a chart, almost everywhere. -/
theorem ae_eq_of_operator_eq {A : potentials S n} {u : MapSpace S n} {f : antilinearForms S n}
    (h : operator A u = ofForm S n f) (x : Centre S) : ∀ᵐ q ∂volume.restrict (piece x.1),
      (chartGradient x u).1 q (1, 0) + Complex.I • (chartGradient x u).1 q (0, 1) =
        component x.1 f (param x.1 q) -
          symbol x.1 A (param x.1 q) (inclusion S n u (param x.1 q)) := by
  have h1 : postcomp (conjPart n) x.1 (chartGradient x u) +
      pull x.1 (evalMap (symbol x.1 A) (inclusion S n u)) = pull x.1 (component x.1 f) := by
    rw [← chartForm_operator, h, chartForm_ofForm]
  have h2 := Lp.coeFn_add (postcomp (conjPart n) x.1 (chartGradient x u))
    (pull x.1 (evalMap (symbol x.1 A) (inclusion S n u)))
  filter_upwards [h2, (conjPart n).coeFn_compLpL (p := 4) (chartGradient x u),
    (memLp_comp_param x.1 (evalMap (symbol x.1 A) (inclusion S n u))).coeFn_toLp,
    (memLp_comp_param x.1 (component x.1 f)).coeFn_toLp] with q a b c d
  have a' : (pull x.1 (component x.1 f)).1 q = (postcomp (conjPart n) x.1 (chartGradient x u)).1 q +
      (pull x.1 (evalMap (symbol x.1 A) (inclusion S n u))).1 q := by
    rw [← h1]
    exact a
  exact eq_sub_of_add_eq ((congrArg₂ (· + ·) b.symm c.symm).trans (a'.symm.trans d))

/-- **Regularity.** A solution with smooth right-hand side is smooth near each point. -/
theorem contMDiffAt_inclusion {A : potentials S n} {u : MapSpace S n} {f : antilinearForms S n}
    (h : operator A u = ofForm S n f) (p₀ : S) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ (inclusion S n u) p₀ ∧
      dbar (inclusion S n u) p₀ + A.1 p₀ (inclusion S n u p₀) = f.1 p₀ := by
  obtain ⟨x, r, hr, hp₀, hpiece, hone⟩ := exists_ball_subset p₀
  set V := ball (coord x.1 p₀) r with hV
  set U : Set (ℝ × ℝ) := {q | 0 < q.1} ∩ V with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter isOpen_ball
  have hUV : U ⊆ halfPlane ∩ V := inter_subset_inter_left _ fun q hq =>
    le_of_lt (show 0 < q.1 from hq)
  have hreg : halfPlane ∩ V ⊆ region x.1 := hpiece.trans (piece_subset x.1)
  set v := inclusion S n u ∘ param x.1 with hv
  have hvc : ContinuousOn v (halfPlane ∩ V) :=
    (inclusion S n u).continuous.comp_continuousOn ((continuousOn_param x.1).mono hreg)
  have hf : ContDiffOn ℝ ∞ (component x.1 f ∘ param x.1) (halfPlane ∩ V) :=
    (contDiffOn_comp_param (contMDiff_smul_apply_inward x.1 f) x.1).mono hreg
  have hb : ContDiffOn ℝ ∞ (symbol x.1 A ∘ param x.1) (halfPlane ∩ V) :=
    contDiffOn_clm_apply.2 fun z =>
      (contDiffOn_comp_param (contMDiff_smul_apply_inward x.1 ⟨_, A.2 z⟩) x.1).mono hreg
  have hw := hasWeakPartial_chartGradient u x hUo (hUV.trans hpiece) inter_subset_left
    fun q hq => hone q (hUV hq)
  have hmem : ∀ e : ℝ × ℝ, ∀ K ⊆ U, IsCompact K →
      MemLp (fun q => (chartGradient x u).1 q e) 4 (volume.restrict K) := fun e K hK _ =>
    (ContinuousLinearMap.apply ℝ (Fin n → ℂ) e).comp_memLp'
      ((Lp.memLp (chartGradient x u)).mono_measure
        (Measure.restrict_mono (hK.trans (hUV.trans hpiece)) le_rfl))
  obtain ⟨hsm, he⟩ := contDiffOn_of_weak_quasilinear (p := 4) (by norm_num) (by simp) hUo
    (hUo.prod (isOpen_univ (X := Fin n → ℂ)))
    (A := fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ))
    (B := fun y => component x.1 f (param x.1 y.1) - symbol x.1 A (param x.1 y.1) y.2)
    contDiffOn_const (((hf.mono hUV).comp contDiffOn_fst fun y hy => hy.1).sub
      (((hb.mono hUV).comp contDiffOn_fst fun y hy => hy.1).clm_apply contDiffOn_snd))
    (fun y _ z => by simp [smul_smul]) (hvc.mono hUV) (fun q hq => ⟨hq, mem_univ _⟩)
    (hmem _) (hmem _) (hw _) (hw _)
    (ae_restrict_of_ae_restrict_of_subset (hUV.trans hpiece) (ae_eq_of_operator_eq h x))
  have hq₀ : coord x.1 p₀ ∈ halfPlane ∩ V := ⟨coord_mem_halfPlane x.1 p₀, mem_ball_self hr⟩
  obtain ⟨h1, h2⟩ := contDiffWithinAt_of_equation isOpen_ball hb hf hvc (fun t k ht =>
    inclusion_im u ((param_mem_boundary_iff (hreg ⟨show (0 : ℝ) ≤ 0 from le_rfl, ht⟩)).2 rfl) k)
      hsm (fun q hq => eq_sub_iff_add_eq.1 (he q hq)) hq₀
  have h3 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ (inclusion S n u) p₀ := by
    refine (contMDiffAt_comp_coord h1 hp₀).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds' (I := 𝓡∂ 2) hp₀] with p hp
    exact congrArg (inclusion S n u) (param_coord hp).symm
  have h4 : bump x.1 p₀ = 1 := by
    rw [← param_coord hp₀]
    exact hone _ hq₀
  have h5 := dbar_inward (w := inclusion S n u) (coord_mem hp₀) (by
    rw [param_coord hp₀]
    exact h3.mdifferentiableAt (by simp))
  have h6 : component x.1 f p₀ = bump x.1 p₀ • f.1 p₀ (inward x.1 p₀) := rfl
  have h7 : symbol x.1 A p₀ (inclusion S n u p₀) =
    bump x.1 p₀ • A.1 p₀ (inclusion S n u p₀) (inward x.1 p₀) := rfl
  have h8 : ∀ w, (dbar (inclusion S n u) p₀ + A.1 p₀ (inclusion S n u p₀)) w =
    dbar (inclusion S n u) p₀ w + A.1 p₀ (inclusion S n u p₀) w := fun w => rfl
  rw [hv] at h2
  simp only [Function.comp_apply, param_coord hp₀] at h2
  rw [h6, h7, h4, one_smul, one_smul] at h2
  rw [param_coord hp₀] at h5
  refine ⟨h3, eq_of_apply_inward hp₀ (fun w => ?_) (f.2.2 p₀) ?_⟩
  · rw [h8, h8, dbar_turn, (A.2 (inclusion S n u p₀)).2 p₀ w, smul_add]
  · rw [h8, h5]
    exact h2

/-- **Solutions are smooth.** -/
theorem mem_range_ofMap {A : potentials S n} {u : MapSpace S n} {f : antilinearForms S n}
    (h : operator A u = ofForm S n f) : u ∈ LinearMap.range (ofMap S n) := by
  let w : realFunctions S n := ⟨inclusion S n u, fun p => (contMDiffAt_inclusion h p).1,
    fun p hp k => inclusion_im u hp k⟩
  have h1 : operator A (ofMap S n w) = ofForm S n f := by
    rw [operator_ofMap]
    exact congrArg (ofForm S n) (Subtype.ext (funext fun p => (contMDiffAt_inclusion h p).2))
  have h2 : inclusion S n (u - ofMap S n w) = 0 := by
    rw [map_sub, inclusion_ofMap]
    exact sub_self (inclusion S n u)
  have h3 : operator 0 (u - ofMap S n w) = 0 := by
    rw [operator_eq_of_inclusion_eq_zero h2 0 A, map_sub, h, h1, sub_self]
  obtain ⟨C, hC⟩ := exists_norm_le S n
  have h4 := hC (u - ofMap S n w)
  rw [h2, h3, norm_zero, norm_zero, add_zero, mul_zero] at h4
  exact ⟨w, (sub_eq_zero.1 (norm_le_zero_iff.1 h4)).symm⟩

end BareCurves

end
