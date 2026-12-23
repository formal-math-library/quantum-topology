/-
The terms of interpolating data along curves of paths with ends.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermLift
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingLocallyFramed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory

/-!
# Terms along curves of paths

A curve of paths with ends is continuous in every order, uniformly in the time, so the lifts of the
term of interpolating data along it are continuous in its parameter and the framings of the switch
squares along it stay framings.

## Main results

* `FarTopology.InstantonClosed.IsEndCurve.eventually_norm_embed_sub_le`: the curve in an order.
* `FarTopology.InstantonClosed.exists_curveLifts`: the lifts along a curve.
* `FarTopology.InstantonClosed.exists_isContinuousFraming_curve`: framings stay framings.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {α β : Form M}

omit [ConnectedSpace M] in
/-- At the trivial connection the connection less the base is the connection. -/
theorem connectionEmbed_trivial (n : ℕ) {c : Form M} (hc : IsConnection c) :
    connectionEmbed e isConnection_trivial n hc = (trivialScale e).embed n (formField e c hc) :=
  congrArg _ (toPair_injective (by rw [toPair_formField, toPair_formField, sub_zero]))

omit [ConnectedSpace M] in
/-- An order of the field of a form is bounded by the suprema of the derivatives of its
components. -/
theorem exists_norm_embed_formField_le_sup (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Form M) (hb : IsConnection b) (δ : ℝ), 0 ≤ δ →
      (∀ w : List (Fin 3), w.length ≤ n → ∀ a x, ‖e.iteratedDeriv w (b a) x‖ ≤ δ) →
        ‖(trivialScale e).embed n (formField e b hb)‖ ≤ C * δ := by
  obtain ⟨C, hC, hle⟩ := exists_norm_embed_formField_le (e := e) isConnection_trivial n
  obtain ⟨V, hV, hsup⟩ := exists_jetNorm_le_of_sup (e := e) n
  refine ⟨C * (3 * V), by positivity, fun b hb δ hδ h => ?_⟩
  refine (hle b hb).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    hsup (b a) δ hδ fun w hw x => h w hw a x) hC).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

omit [ConnectedSpace M] in
/-- **A curve of paths in an order** is continuous, uniformly in time with one exponential
weight. -/
theorem IsEndCurve.eventually_norm_embed_sub_le {B : ℝ → ℝ → Form M}
    (hB : IsEndCurve e α β B) (n : ℕ) :
    ∃ δ > 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
      ∀ t (hτ : IsConnection (B τ t)) (hσ : IsConnection (B σ t)),
        ‖(trivialScale e).embed n (formField e (B τ t) hτ) -
            (trivialScale e).embed n (formField e (B σ t) hσ)‖ ≤
          ε * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, h⟩ := hB.2
  obtain ⟨C, hC, hle⟩ := exists_norm_embed_formField_le_sup (e := e) n
  refine ⟨δ, hδ, fun σ hσ ε hε => ?_⟩
  have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ, ∀ w ∈ {w : List (Fin 3) | w.length ≤ n}, ∀ t a x,
      ‖e.iteratedDeriv w (B τ t a - B σ t a) x‖ ≤ ε / (C + 1) * Real.exp (-δ * |t|) :=
    (List.finite_length_le (Fin 3) n).eventually_all.2 fun w _ => h σ hσ w _ (by positivity)
  filter_upwards [hev] with τ hτ t hτc hσc
  have hd : IsConnection (B τ t - B σ t) := isConnection_sub_base hτc hσc
  rw [← map_sub, show formField e (B τ t) hτc - formField e (B σ t) hσc =
    formField e (B τ t - B σ t) hd from toPair_injective (by
      rw [map_sub, toPair_formField, toPair_formField, toPair_formField, Prod.mk_sub_mk,
        sub_zero])]
  refine (hle _ hd _ (mul_nonneg (div_nonneg hε.le (by linarith)) (Real.exp_pos _).le)
    fun w hw a x => hτ w hw t a x).trans ?_
  rw [← mul_assoc, mul_div_assoc']
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [div_le_iff₀ (by linarith)]
  nlinarith

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- **The lifts along a curve.**  The term of interpolating data along a curve of paths with ends
has lifts to every order from the second continuous in the parameter. -/
theorem exists_curveLifts {B : ℝ → ℝ → Form M} (hB : IsEndCurve e α β B) (hα : IsConnection α)
    (hβ : IsConnection β) {n : ℕ} (hn : 2 ≤ n) :
    ∃ Bn : Icc (0 : ℝ) 1 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous Bn ∧ ∀ z t u, Bn z t ((trivialScale e).embed n u) =
        (trivialScale e).embed n (homotopyTerm H t ((hB.1 z z.2).1 t) u) := by
  have hz : ∀ z : Icc (0 : ℝ) 1,
      ∃ Bz : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        ∀ t u, Bz t ((trivialScale e).embed n u) =
          (trivialScale e).embed n (homotopyTerm H t ((hB.1 z z.2).1 t) u) := fun z => by
    obtain ⟨-, hs, hm, hp⟩ := hB.1 z z.2
    obtain ⟨B₀, hB₀⟩ :=
      exists_isZeroOrderPath_homotopyTerm H (hB.1 z z.2).1 hs hm hp hα hβ
    obtain ⟨Bs, hBs, hl⟩ := hB₀.exists_lifts
    obtain ⟨C, hC⟩ := (hBs n hn 0).exists_bound
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Bs n) (hBs n hn 0).continuous C hC,
      fun t u => (trivialScale e).injective_inclusion_pow n ?_⟩
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, hl n hn, inclusion_pow_embed_self,
      inclusion_pow_embed_self, hB₀.apply_coe]
  choose Bn hBn using hz
  refine ⟨Bn, continuous_iff_continuousAt.2 fun z₀ => ?_, hBn⟩
  obtain ⟨Γ, hΓ, hΓL⟩ := exists_homotopyTermLift H hn
  have hval : ∀ z t, Bn z t =
      Γ t ((trivialScale e).embed n (formField e (B z t) ((hB.1 z z.2).1 t))) := fun z t =>
    SolvableOperator.ext_embed (hT := trivialScale e) (m := n) fun u => by rw [hBn, hΓ]
  obtain ⟨C, δ, -, -, -, hC⟩ :=
    exists_bound_connectionEmbed isConnection_trivial (hB.1 z₀ z₀.2) hα hβ n
  simp only [connectionEmbed_trivial] at hC
  obtain ⟨L, hL, hLb⟩ := hΓL (C + 1)
  obtain ⟨δ', hδ', hcurve⟩ := hB.eventually_norm_embed_sub_le n
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set η := min 1 (ε / (2 * (L + 1)))
  have hη : 0 < η := lt_min one_pos (div_pos hε (by linarith))
  filter_upwards [(continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
    (x := z₀) (s := univ) (t := Icc (0 : ℝ) 1) fun z _ => z.2).mono_left
      (nhdsWithin_univ z₀).ge |>.eventually (hcurve z₀ z₀.2 η hη)] with z hz
  have hd : ∀ t, ‖(trivialScale e).embed n (formField e (B z t) ((hB.1 z z.2).1 t)) -
      (trivialScale e).embed n (formField e (B z₀ t) ((hB.1 z₀ z₀.2).1 t))‖ ≤ η := fun t =>
    (hz t _ _).trans (mul_le_of_le_one_right hη.le
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_)
    (show L * η < ε by
      have h := min_le_right 1 (ε / (2 * (L + 1)))
      rw [le_div_iff₀ (by linarith)] at h
      nlinarith)
  rw [dist_eq_norm, hval, hval]
  refine (hLb t _ _ ((norm_le_norm_sub_add _ _).trans
    ((add_le_add ((hd t).trans (min_le_left _ _)) (hC t)).trans_eq (add_comm _ _)))
    ((hC t).trans (le_add_of_nonneg_right zero_le_one))).trans
      (mul_le_mul_of_nonneg_left (hd t) hL)

/-- **Framings stay framings along curves.**  Along a curve of paths between ends, the late one of
injective Hessian, a border which frames a switch square frames continuously those of the nearby
parameters and centres. -/
theorem exists_isContinuousFraming_curve {B : ℝ → ℝ → Form M} (hB : IsEndCurve e α β B)
    (hα : IsConnection α) (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P' π' hβ)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (p : ℝ × ℝ) {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (switchOperator (fun t => H.operatorAt t (B σ t)) p)
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
      (fun z : ℝ × ℝ × ℝ => switchOperator (fun t => H.operatorAt t (B z.1 t)) z.2)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
  obtain ⟨-, -, h⟩ := exists_isFraming_operatorAt (Z := Icc (0 : ℝ) 1) H
    (A := fun z => B z) (fun z => hB.1 z z.2) (fun n hn => exists_curveLifts H hB hα hβ hn)
    hα hβ hinj (⟨σ, hσ⟩, p)
  obtain ⟨V, hV, hgV⟩ := h g hg
  set γ : ℝ × ℝ × ℝ → Icc (0 : ℝ) 1 × ℝ × ℝ :=
    fun z => (projIcc 0 1 zero_le_one z.1, z.2)
  have hγ : Continuous γ :=
    ((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk continuous_snd
  have hγ₀ : γ (σ, p) = (⟨σ, hσ⟩, p) := Prod.ext (projIcc_of_mem zero_le_one hσ) rfl
  refine ⟨γ ⁻¹' V ∩ Icc (0 : ℝ) 1 ×ˢ univ, inter_mem (mem_nhdsWithin_of_mem_nhds
    (hγ.continuousAt.preimage_mem_nhds (hγ₀ ▸ hV))) self_mem_nhdsWithin, ?_⟩
  obtain ⟨h₁, h₂⟩ := hgV.comp (γ := γ) (R := γ ⁻¹' V ∩ Icc (0 : ℝ) 1 ×ˢ univ) hγ.continuousOn
    fun z hz => hz.1
  have heq : ∀ z ∈ γ ⁻¹' V ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      switchOperator (fun t => H.operatorAt t (B (γ z).1 t)) (γ z).2 =
        switchOperator (fun t => H.operatorAt t (B z.1 t)) z.2 := fun z hz => by
    simp only [γ, projIcc_of_mem zero_le_one hz.2.1]
  exact ⟨fun z hz => (congrArg (fun D => g.IsFraming D _ _ _) (heq z hz)).mp (h₁ z hz),
    fun f hf y =>
    ⟨(h₂ f hf y).1.congr fun z hz => by simp only [heq z hz],
      fun q hq => ((h₂ f hf y).2 q hq).congr fun z hz => by simp only [heq z hz]⟩⟩

end FarTopology.InstantonClosed

end
