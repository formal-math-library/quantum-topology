/-
The sections of solutions with a parameter glued to a trajectory, with their bounds.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.WeightedHalfLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.TimeMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathComponents

/-!
# Glued solutions with a parameter

Along fixed frames let gradients depend on a parameter and be those of a perturbation outside an
interval of times, and let a trajectory of the perturbation be spliced before or after a solution
at one parameter.  Weighted corrections of the spliced fields, exponentially small and slowly
moving in the length, which solve the equation at parameters exponentially near the first one,
are fields of decaying sections which solve that equation near the spliced paths.  The sections
are small and move slowly with the length, and the parameters are continuous.

## Main results

* `FarTopology.InstantonClosed.map_fields_preglue_before`,
  `FarTopology.InstantonClosed.map_fields_preglue_after`: the spliced fields along frames.
* `FarTopology.InstantonClosed.exists_parameterSections_before`,
  `FarTopology.InstantonClosed.exists_parameterSections_after`: the sections and their bounds.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} {R : ℝ} {η : Form M} {L L' : ℝ → Form M}

/-- **The fields of a trajectory spliced before a path** are the spliced fields, along frames that
rest before the time `-R`, in every order of the scale and around any point. -/
theorem map_fields_preglue_before {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Ψ : PairFields e →ₗ[ℝ] X) (hFl : ∀ t, t ≤ -R → F t = e) (hη : IsConnection η)
    (hL : ∀ t, IsConnection (L t)) (hL' : ∀ t, IsConnection (L' t)) (b : X) {T : ℝ}
    (hT : R + 1 ≤ T) (s : ℝ) :
    Ψ (frameFields e (F s) (formField (F s) (preglue η L L' T (s + T))
        (isConnection_preglue hη hL hL' T _))) =
      preglue b (fun u => Ψ (formField e (L u) (hL u)))
        (fun u => Ψ (frameFields e (F u) (formField (F u) (L' u) (hL' u)))) T (s + T) := by
  rw [map_fields_preglue Ψ hη hL hL' (f := F s) (f₁ := e) (f₂ := F (s + T - T))
    (fun h => (hFl s (by linarith)).symm) fun _ => by rw [add_sub_cancel_right]]
  rw [frameFields_self, preglue]
  module

/-- The gauge fixing rows of a trajectory and a path splice to that of the spliced form. -/
theorem preglue_gaugeRow_before {n : ℕ} [T2Space M]
    (hFl : ∀ t, t ≤ -R → F t = e)
    (hη : IsConnection η) (hL : ∀ t, IsConnection (L t)) (hL' : ∀ t, IsConnection (L' t)) {T : ℝ}
    (hT : R + 1 ≤ T) (s : ℝ) :
    preglue (0 : Completion (PairFields e))
        (fun u => (trivialScale e).embed n
          (formPart (extendedHessianEnd isConnection_trivial (formField e (L u) (hL u))) -
            extendedHessianEnd isConnection_trivial (formField e (L u) (hL u))))
        (fun u => (trivialScale e).embed n
          (formPart (frameHessian e (F u)
              (frameFields e (F u) (formField (F u) (L' u) (hL' u)))) -
            frameHessian e (F u)
              (frameFields e (F u) (formField (F u) (L' u) (hL' u))))) T (s + T) =
      (trivialScale e).embed n
        (formPart (frameHessian e (F s) (frameFields e (F s) (formField (F s)
            (preglue η L L' T (s + T)) (isConnection_preglue hη hL hL' T _)))) -
          frameHessian e (F s) (frameFields e (F s) (formField (F s)
            (preglue η L L' T (s + T)) (isConnection_preglue hη hL hL' T _)))) := by
  have h := map_fields_preglue_before (((trivialScale e).embed n).comp
    (formPart.comp (frameHessian e (F s)) - frameHessian e (F s))) hFl hη hL hL' 0 hT s
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h
  rw [h, preglue, preglue, add_sub_cancel_right]
  rcases le_or_gt 1 (s + T) with hs | hs
  · simp [spliceCutOff_of_ge hs]
  · simp only [hFl s (by linarith), frameHessian_self]

/-- **The fields of a path spliced to a trajectory after it** are the spliced fields, along frames
that rest after the time `R`, in every order of the scale and around any point. -/
theorem map_fields_preglue_after {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Ψ : PairFields e →ₗ[ℝ] X) (hFr : ∀ t, R ≤ t → F t = e) (hη : IsConnection η)
    (hL : ∀ t, IsConnection (L t)) (hL' : ∀ t, IsConnection (L' t)) (b : X) {T : ℝ}
    (hT : R + 1 ≤ T) (s : ℝ) :
    Ψ (frameFields e (F s) (formField (F s) (preglue η L L' T (s - T))
        (isConnection_preglue hη hL hL' T _))) =
      preglue b (fun u => Ψ (frameFields e (F u) (formField (F u) (L u) (hL u))))
        (fun u => Ψ (formField e (L' u) (hL' u))) T (s - T) := by
  rw [map_fields_preglue Ψ hη hL hL' (f := F s) (f₁ := F (s - T + T)) (f₂ := e)
    (fun _ => by rw [sub_add_cancel]) fun h => (hFr s (by linarith)).symm]
  rw [frameFields_self, preglue]
  module

/-- The gauge fixing rows of a path and a trajectory splice to that of the spliced form. -/
theorem preglue_gaugeRow_after {n : ℕ} [T2Space M]
    (hFr : ∀ t, R ≤ t → F t = e)
    (hη : IsConnection η) (hL : ∀ t, IsConnection (L t)) (hL' : ∀ t, IsConnection (L' t)) {T : ℝ}
    (hT : R + 1 ≤ T) (s : ℝ) :
    preglue (0 : Completion (PairFields e))
        (fun u => (trivialScale e).embed n
          (formPart (frameHessian e (F u)
              (frameFields e (F u) (formField (F u) (L u) (hL u)))) -
            frameHessian e (F u)
              (frameFields e (F u) (formField (F u) (L u) (hL u)))))
        (fun u => (trivialScale e).embed n
          (formPart (extendedHessianEnd isConnection_trivial (formField e (L' u) (hL' u))) -
            extendedHessianEnd isConnection_trivial (formField e (L' u) (hL' u)))) T (s - T) =
      (trivialScale e).embed n
        (formPart (frameHessian e (F s) (frameFields e (F s) (formField (F s)
            (preglue η L L' T (s - T)) (isConnection_preglue hη hL hL' T _)))) -
          frameHessian e (F s) (frameFields e (F s) (formField (F s)
            (preglue η L L' T (s - T)) (isConnection_preglue hη hL hL' T _)))) := by
  have h := map_fields_preglue_after (((trivialScale e).embed n).comp
    (formPart.comp (frameHessian e (F s)) - frameHessian e (F s))) hFr hη hL hL' 0 hT s
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h
  rw [h, preglue, preglue, sub_add_cancel]
  rcases le_or_gt (s - T) (-1) with hs | hs
  · simp [spliceCutOff_of_le hs]
  · simp only [hFr s (by linarith), frameHessian_self]

variable [T2Space M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → ℝ → Form M → Form M} (hG : ∀ r t b, IsConnection b → IsConnection (G r t b))
  {r₀ : ℝ} (hFe : ∀ t, R ≤ |t| → F t = e) (hGπ : ∀ r t, R ≤ |t| → G r t = P.gradient π)
  {Φ : ℕ → ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e)}
  {Λ : ℕ → ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hΦ : ∀ k, 2 ≤ k → IsTimeMap (Φ k))
  (hΦv : ∀ k, 2 ≤ k → ∀ t r u, Φ k (t, (r, (trivialScale e).embed k u)) =
    (trivialScale e).embed k (movingTerm e F hF (hG r) t u))
  (hΦR : ∀ k, 2 ≤ k → ∀ t r x, (trivialScale e).inclusion (Φ (k + 1) (t, (r, x))) =
    Φ k (t, (r, (trivialScale e).inclusion x)))
  (hΛs : ∀ k, 2 ≤ k → ∀ j, IsBddSmooth j (Λ k))
  (hΛ : ∀ k, 2 ≤ k → ∀ t u v,
    Λ k t ((trivialScale e).embed k u) ((trivialScale e).embed k v) =
      (trivialScale e).embed k
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap u v - formPart (bracketMap u v))))
  (hΛR : ∀ k, 2 ≤ k → ∀ t x y, (trivialScale e).inclusion (Λ (k + 1) t x y) =
    Λ k t ((trivialScale e).inclusion x) ((trivialScale e).inclusion y))

include hF hG hFe hGπ hΦ hΦv hΦR hΛs hΛ hΛR

/-- **The solutions with a parameter glued to a trajectory before them.**  Weighted corrections of
the spliced fields with parameters at most `C exp (-μ T)` away, all moving at most at that speed,
are at all large lengths fields of sections which solve the equation at the parameter near the
spliced path; they are at most `ρ T` and move at most at that speed, with weight `exp (-δ |t|)`
on the functions, where `ρ` tends to zero and bounds the change of the parameter. -/
theorem exists_parameterSections_before {α γ : Form M} (hα : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ)
    (hL : InstantonFloer.Closed.IsFlowLine P π α η L)
    (hL' : IsPathSolution e F (G r₀) η γ L')
    {n : ℕ} (hn : 3 ≤ n) {φ₀ d₀ φ₁ d₁ : ℝ → ℝ} {δ C₀ μ C T₀ : ℝ} (hδ : 0 < δ)
    (hμ : 2 * δ < μ) (hT₀ : 0 ≤ T₀)
    (hφ₀ : ∀ s, HasDerivAt φ₀ (d₀ s) s ∧ 0 ≤ φ₀ s ∧ δ * s - C₀ ≤ φ₀ s)
    (hφ₁ : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ 0 ≤ φ₁ s ∧ -δ * s - C₀ ≤ φ₁ s)
    (hd₀ : ∀ j, IsBddSmooth j d₀) (hd₁ : ∀ j, IsBddSmooth j d₁)
    {sp : ℝ → ℝ} {w v P₀ : ℝ → ℝ →ᵇ Completion (PairFields e)}
    (hglue : ∀ T, T₀ ≤ T →
      (∀ s, P₀ T s = (trivialScale e).embed n (frameFields e (F s) (formField (F s)
        (preglue η L L' T (s + T)) (isConnection_preglue hη hL.1 hL'.1 T _)))) ∧
      (∀ s, v T s = Real.exp (-(φ₀ s + φ₁ (s + 2 * T))) • w T s) ∧
      IsWeakPath toCompletion (movingOrderHessian e F n) 0
        (fun s => preglue 0
            (fun u => (trivialScale e).embed n
              (formPart (extendedHessianEnd isConnection_trivial (formField e (L u) (hL.1 u))) -
                extendedHessianEnd isConnection_trivial (formField e (L u) (hL.1 u))))
            (fun u => (trivialScale e).embed n
              (formPart (frameHessian e (F u)
                  (frameFields e (F u) (formField (F u) (L' u) (hL'.1 u)))) -
                frameHessian e (F u)
                  (frameFields e (F u) (formField (F u) (L' u) (hL'.1 u))))) T (s + T) +
          Φ n (s, (r₀ + sp T, P₀ T s + v T s)) + Λ n s (P₀ T s) (v T s))
        fun s => P₀ T s + v T s)
    (hsp : ∀ T, T₀ ≤ T → |sp T| ≤ C * Real.exp (-μ * T))
    (hw : ∀ T, T₀ ≤ T → ‖w T‖ ≤ C * Real.exp (-μ * T))
    (hlip : ∀ T T', T₀ ≤ T → T ≤ T' → |sp T - sp T'| ≤ C * Real.exp (-μ * T) * |T - T'| ∧
      ‖w T - w T'‖ ≤ C * Real.exp (-μ * T) * |T - T'|) :
    ∃ (T₁ : ℝ) (u : ℝ → smoothPaths M) (ρ : ℝ → ℝ), T₀ ≤ T₁ ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K) ∧ ContinuousOn (fun T => r₀ + sp T) (Ici T₁) ∧
      ∀ T, T₁ ≤ T → |r₀ + sp T - r₀| ≤ ρ T ∧ (u T : PairPath M) ∈ sections e ∧
        (∀ t, (trivialScale e).embed n (pathPairFields e F (u T) t) =
          Real.exp (-(φ₀ t + φ₁ (t + 2 * T))) • w T t) ∧
        (∀ t i x, deriv (fun s => preglue η L L' T (s + T) i x) t -
            pathField e F (G (r₀ + sp T)) t (preglue η L L' T (t + T)) i x +
          (pathLinearization e F (G (r₀ + sp T)) (fun s => preglue η L L' T (s + T))
            (u T : PairPath M) t).2 i x -
            (pathRemainder e F (G (r₀ + sp T)) t (preglue η L L' T (t + T))
              ((u T : PairPath M) t)).2 i x = 0) ∧
        (∀ t x, ‖((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x‖ ≤ ρ T ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x‖ ≤ ρ T) ∧
        ∀ T' ∈ Icc T (T + 1), ∀ t x,
          ‖((u T : PairPath M) t).1 x - ((u T' : PairPath M) t).1 x‖ ≤
            ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x - e.deriv i ((u T' : PairPath M) t).1 x‖ ≤
              ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x - ((u T' : PairPath M) t).2 i x‖ ≤ ρ T * |T - T'| ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x -
              e.deriv a (((u T' : PairPath M) t).2 i) x‖ ≤ ρ T * |T - T'| := by
  have hFl : ∀ t, t ≤ -R → F t = e := fun t ht => hFe t (by linarith [neg_le_abs t])
  have hFr : ∀ t, R ≤ t → F t = e := fun t ht => hFe t (ht.trans (le_abs_self t))
  have hfar : ∀ r t, R < |t| → ∀ A, pathField e F (G r) t A = vectorField P π A :=
    fun r t ht A => pathField_of_lt_abs hFe (fun s hs => hGπ r s hs.le) ht A
  set T₁ := max T₀ (|R| + 1) with hT₁
  have hT : ∀ T, T₁ ≤ T → T₀ ≤ T ∧ R + 1 ≤ T ∧ 1 ≤ T := fun T h =>
    ⟨(le_max_left _ _).trans h, by linarith [(le_max_right T₀ _).trans h, le_abs_self R],
      by linarith [(le_max_right T₀ _).trans h, abs_nonneg R]⟩
  have key : ∀ T, ∃ u : smoothPaths M, T₁ ≤ T → (u : PairPath M) ∈ sections e ∧
      (∀ t, (trivialScale e).embed n (pathPairFields e F u t) =
        Real.exp (-(φ₀ t + φ₁ (t + 2 * T))) • w T t) ∧
      ∀ t a x, deriv (fun s => preglue η L L' T (s + T) a x) t -
          pathField e F (G (r₀ + sp T)) t (preglue η L L' T (t + T)) a x +
        (pathLinearization e F (G (r₀ + sp T)) (fun s => preglue η L L' T (s + T))
          (u : PairPath M) t).2 a x -
          (pathRemainder e F (G (r₀ + sp T)) t (preglue η L L' T (t + T))
            ((u : PairPath M) t)).2 a x = 0 := by
    intro T
    by_cases hT' : T₁ ≤ T
    swap
    · exact ⟨0, fun h => absurd h hT'⟩
    obtain ⟨hT0, hTR, hT1⟩ := hT T hT'
    obtain ⟨hP, hv, heq⟩ := hglue T hT0
    have hΦT : ∀ k, 2 ≤ k →
        IsTimeMap fun z : ℝ × Completion (PairFields e) => Φ k (z.1, (r₀ + sp T, z.2)) :=
      fun k hk => (hΦ k hk).comp ((IsTimeMap.const (r₀ + sp T)).prod IsTimeMap.position)
    refine (exists_correctionSection hF (hG (r₀ + sp T)) (R := R) hFl hFr
      (Φ := fun k z => Φ k (z.1, (r₀ + sp T, z.2)))
      (fun k hk => (hΦT k hk).contDiff) (fun k hk => (hΦT k hk).bound)
      (fun k hk t u => hΦv k hk t _ u) (fun k hk t x => hΦR k hk t _ x) hΛs hΛ hΛR
      ((isEndPath_preglue hα hγ hη hL.1 hL.2.1 hL'.1 hL'.2.1 hL.2.2.2.1 hL'.2.2.2.2
        T).comp_add_time hα hγ T) hα hγ (r := 2 * T + |R| + 2) (fun t ht a x => ?_) hn
      (φ := fun s => φ₀ s + φ₁ (s + 2 * T)) (d := fun s => d₀ s + d₁ (s + 2 * T))
      (c := C₀ + δ * (2 * T))
      (fun t => (hφ₀ t).1.add ((hφ₁ _).1.comp_add_const t (2 * T)))
      (fun j => (hd₀ j).add
        (by simpa only [sub_neg_eq_add] using (hd₁ j).comp_sub_const (-(2 * T))))
      hδ (fun t => ?_)
      (u₀ := P₀ T + v T) (Pn := P₀ T) (gn := _) (v := v T)
      (fun t => hP t) (fun t => preglue_gaugeRow_before hFl hη hL.1 hL'.1 hTR t)
      (fun t => rfl) ⟨‖w T‖, fun t => ?_⟩
      (by simpa only [sub_neg_eq_add] using heq)).imp
        fun u hu _ => ⟨hu.1, fun t => (hu.2.1 t).trans (hv t), hu.2.2⟩
    · have htR : R < |t| := by linarith [le_abs_self R]
      rw [hfar _ t htR]
      rcases abs_choice t with h | h <;> rw [h] at ht
      · rw [(deriv_preglue_comp a x).2 (by linarith [abs_nonneg R]), hL'.2.2.1,
          preglue_of_ge η L L' T (by linarith [abs_nonneg R])]
        simp only [add_sub_cancel_right]
        rw [hfar _ t htR]
      · rw [(deriv_preglue_comp a x).1 (by linarith [abs_nonneg R]), hL.2.2.1,
          preglue_of_le η L L' T (by linarith [abs_nonneg R])]
    · rcases abs_choice t with h | h <;> rw [h]
      · nlinarith [(hφ₀ t).2.2, (hφ₁ (t + 2 * T)).2.1]
      · nlinarith [(hφ₁ (t + 2 * T)).2.2, (hφ₀ t).2.1]
    · rw [hv, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
      exact (w T).norm_coe_le_norm t
  choose u hu using key
  obtain ⟨D, hD⟩ : ∃ D, ∀ s, |d₁ s| ≤ D := (hd₁ 0).2.imp fun D h s => by
    simpa using h s
  obtain ⟨ρ, hρ, hanti, hb⟩ := exists_weightedHalfLine_bounds_of_sign hF (C' := C)
    (fun t ht => (hFl t ht).trans (hFl _ le_rfl).symm)
    (fun t ht => (hFr t ht).trans (hFr _ le_rfl).symm)
    (φ₀ := fun s => φ₀ (-s)) (φ₁ := fun s => φ₁ (-s)) (d₁ := fun s => -d₁ (-s)) (σ := -1)
    (by simp) hn (δ := δ) (C₀ := C₀) (D := D) hδ.le hμ
    (fun s => by simpa using (hφ₀ (-s)).2) (fun s => by simpa using (hφ₁ (-s)).2)
    fun s => ⟨((hφ₁ (-s)).1.comp s (hasDerivAt_neg s)).congr_deriv (mul_neg_one _),
      by simpa using hD (-s)⟩
  have hb' := hb T₁ u w (hT₀.trans (le_max_left _ _))
    (fun T h t => ((hu T h).2.1 t).trans (by simp [add_comm]))
    (fun T h => hw T (hT T h).1) fun T T' h h' => (hlip T T' (hT T h).1 h').2
  have hexp : Tendsto (fun T => |C| * Real.exp (-μ * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -μ < 0 by linarith))).const_mul |C|
  have hle : ∀ T, T₁ ≤ T → |C| * Real.exp (-μ * T) ≤ |C| := fun T h =>
    mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 (by nlinarith [(hT T h).2.2]))
  refine ⟨T₁, u, fun T => max (ρ T) (|C| * Real.exp (-μ * T)), le_max_left _ _,
    by simpa using hρ.max hexp,
    ⟨max (ρ T₁) |C|, fun T h => max_le_max (hanti h) (hle T h)⟩, ?_, fun T h => ?_⟩
  · refine continuousOn_const.add (LipschitzOnWith.continuousOn (K := Real.toNNReal |C|) ?_)
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (abs_nonneg C), Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · exact ((hlip x y (hT x hx).1 h).1).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans (hle x hx))
        (abs_nonneg _))
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact ((hlip y x (hT y hy).1 h).1).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans (hle y hy))
        (abs_nonneg _))
  obtain ⟨hb₁, hb₂⟩ := hb' T h
  refine ⟨?_, (hu T h).1, (hu T h).2.1, (hu T h).2.2, fun t x => ?_, fun T' hT' t x => ?_⟩
  · rw [add_sub_cancel_left]
    exact ((hsp T (hT T h).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.exp_pos _).le)).trans (le_max_right _ _)
  · have hm : ρ T ≤ max (ρ T) (|C| * Real.exp (-μ * T)) := le_max_left _ _
    obtain ⟨h1, h2⟩ := hb₁ t x
    exact ⟨h1.trans (by gcongr), fun i => ⟨(h2 i).1.trans (by gcongr), (h2 i).2.1.trans hm,
      fun a => ((h2 i).2.2 a).trans hm⟩⟩
  · have hm : ρ T ≤ max (ρ T) (|C| * Real.exp (-μ * T)) := le_max_left _ _
    obtain ⟨h1, h2⟩ := hb₂ T' hT' t x
    exact ⟨h1.trans (by gcongr), fun i => ⟨(h2 i).1.trans (by gcongr),
      (h2 i).2.1.trans (by gcongr), fun a => ((h2 i).2.2 a).trans (by gcongr)⟩⟩

/-- **The solutions with a parameter glued to a trajectory after them.**  Weighted corrections of
the spliced fields with parameters at most `C exp (-μ T)` away, all moving at most at that speed,
are at all large lengths fields of sections which solve the equation at the parameter near the
spliced path; they are at most `ρ T` and move at most at that speed, with weight `exp (-δ |t|)`
on the functions, where `ρ` tends to zero and bounds the change of the parameter. -/
theorem exists_parameterSections_after {α γ : Form M} (hα : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ)
    (hL : IsPathSolution e F (G r₀) α η L)
    (hL' : InstantonFloer.Closed.IsFlowLine P π η γ L')
    {n : ℕ} (hn : 3 ≤ n) {φ₀ d₀ φ₁ d₁ : ℝ → ℝ} {δ C₀ μ C T₀ : ℝ} (hδ : 0 < δ)
    (hμ : 2 * δ < μ) (hT₀ : 0 ≤ T₀)
    (hφ₀ : ∀ s, HasDerivAt φ₀ (d₀ s) s ∧ 0 ≤ φ₀ s ∧ -δ * s - C₀ ≤ φ₀ s)
    (hφ₁ : ∀ s, HasDerivAt φ₁ (d₁ s) s ∧ 0 ≤ φ₁ s ∧ δ * s - C₀ ≤ φ₁ s)
    (hd₀ : ∀ j, IsBddSmooth j d₀) (hd₁ : ∀ j, IsBddSmooth j d₁)
    {sp : ℝ → ℝ} {w v P₀ : ℝ → ℝ →ᵇ Completion (PairFields e)}
    (hglue : ∀ T, T₀ ≤ T →
      (∀ s, P₀ T s = (trivialScale e).embed n (frameFields e (F s) (formField (F s)
        (preglue η L L' T (s - T)) (isConnection_preglue hη hL.1 hL'.1 T _)))) ∧
      (∀ s, v T s = Real.exp (-(φ₀ s + φ₁ (s - 2 * T))) • w T s) ∧
      IsWeakPath toCompletion (movingOrderHessian e F n) 0
        (fun s => preglue 0
            (fun u => (trivialScale e).embed n
              (formPart (frameHessian e (F u)
                  (frameFields e (F u) (formField (F u) (L u) (hL.1 u)))) -
                frameHessian e (F u)
                  (frameFields e (F u) (formField (F u) (L u) (hL.1 u)))))
            (fun u => (trivialScale e).embed n
              (formPart (extendedHessianEnd isConnection_trivial (formField e (L' u) (hL'.1 u))) -
                extendedHessianEnd isConnection_trivial (formField e (L' u) (hL'.1 u)))) T (s - T) +
          Φ n (s, (r₀ + sp T, P₀ T s + v T s)) + Λ n s (P₀ T s) (v T s))
        fun s => P₀ T s + v T s)
    (hsp : ∀ T, T₀ ≤ T → |sp T| ≤ C * Real.exp (-μ * T))
    (hw : ∀ T, T₀ ≤ T → ‖w T‖ ≤ C * Real.exp (-μ * T))
    (hlip : ∀ T T', T₀ ≤ T → T ≤ T' → |sp T - sp T'| ≤ C * Real.exp (-μ * T) * |T - T'| ∧
      ‖w T - w T'‖ ≤ C * Real.exp (-μ * T) * |T - T'|) :
    ∃ (T₁ : ℝ) (u : ℝ → smoothPaths M) (ρ : ℝ → ℝ), T₀ ≤ T₁ ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K) ∧ ContinuousOn (fun T => r₀ + sp T) (Ici T₁) ∧
      ∀ T, T₁ ≤ T → |r₀ + sp T - r₀| ≤ ρ T ∧ (u T : PairPath M) ∈ sections e ∧
        (∀ t, (trivialScale e).embed n (pathPairFields e F (u T) t) =
          Real.exp (-(φ₀ t + φ₁ (t - 2 * T))) • w T t) ∧
        (∀ t i x, deriv (fun s => preglue η L L' T (s - T) i x) t -
            pathField e F (G (r₀ + sp T)) t (preglue η L L' T (t - T)) i x +
          (pathLinearization e F (G (r₀ + sp T)) (fun s => preglue η L L' T (s - T))
            (u T : PairPath M) t).2 i x -
            (pathRemainder e F (G (r₀ + sp T)) t (preglue η L L' T (t - T))
              ((u T : PairPath M) t)).2 i x = 0) ∧
        (∀ t x, ‖((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x‖ ≤ ρ T ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x‖ ≤ ρ T) ∧
        ∀ T' ∈ Icc T (T + 1), ∀ t x,
          ‖((u T : PairPath M) t).1 x - ((u T' : PairPath M) t).1 x‖ ≤
            ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i ((u T : PairPath M) t).1 x - e.deriv i ((u T' : PairPath M) t).1 x‖ ≤
              ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
            ‖((u T : PairPath M) t).2 i x - ((u T' : PairPath M) t).2 i x‖ ≤ ρ T * |T - T'| ∧
            ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x -
              e.deriv a (((u T' : PairPath M) t).2 i) x‖ ≤ ρ T * |T - T'| := by
  have hFl : ∀ t, t ≤ -R → F t = e := fun t ht => hFe t (by linarith [neg_le_abs t])
  have hFr : ∀ t, R ≤ t → F t = e := fun t ht => hFe t (ht.trans (le_abs_self t))
  have hfar : ∀ r t, R < |t| → ∀ A, pathField e F (G r) t A = vectorField P π A :=
    fun r t ht A => pathField_of_lt_abs hFe (fun s hs => hGπ r s hs.le) ht A
  set T₁ := max T₀ (|R| + 1) with hT₁
  have hT : ∀ T, T₁ ≤ T → T₀ ≤ T ∧ R + 1 ≤ T ∧ 1 ≤ T := fun T h =>
    ⟨(le_max_left _ _).trans h, by linarith [(le_max_right T₀ _).trans h, le_abs_self R],
      by linarith [(le_max_right T₀ _).trans h, abs_nonneg R]⟩
  have key : ∀ T, ∃ u : smoothPaths M, T₁ ≤ T → (u : PairPath M) ∈ sections e ∧
      (∀ t, (trivialScale e).embed n (pathPairFields e F u t) =
        Real.exp (-(φ₀ t + φ₁ (t - 2 * T))) • w T t) ∧
      ∀ t a x, deriv (fun s => preglue η L L' T (s - T) a x) t -
          pathField e F (G (r₀ + sp T)) t (preglue η L L' T (t - T)) a x +
        (pathLinearization e F (G (r₀ + sp T)) (fun s => preglue η L L' T (s - T))
          (u : PairPath M) t).2 a x -
          (pathRemainder e F (G (r₀ + sp T)) t (preglue η L L' T (t - T))
            ((u : PairPath M) t)).2 a x = 0 := by
    intro T
    by_cases hT' : T₁ ≤ T
    swap
    · exact ⟨0, fun h => absurd h hT'⟩
    obtain ⟨hT0, hTR, hT1⟩ := hT T hT'
    obtain ⟨hP, hv, heq⟩ := hglue T hT0
    have hΦT : ∀ k, 2 ≤ k →
        IsTimeMap fun z : ℝ × Completion (PairFields e) => Φ k (z.1, (r₀ + sp T, z.2)) :=
      fun k hk => (hΦ k hk).comp ((IsTimeMap.const (r₀ + sp T)).prod IsTimeMap.position)
    refine (exists_correctionSection hF (hG (r₀ + sp T)) (R := R) hFl hFr
      (Φ := fun k z => Φ k (z.1, (r₀ + sp T, z.2)))
      (fun k hk => (hΦT k hk).contDiff) (fun k hk => (hΦT k hk).bound)
      (fun k hk t u => hΦv k hk t _ u) (fun k hk t x => hΦR k hk t _ x) hΛs hΛ hΛR
      ((isEndPath_preglue hα hγ hη hL.1 hL.2.1 hL'.1 hL'.2.1 hL.2.2.2.1 hL'.2.2.2.2
        T).comp_add_time hα hγ (-T)) hα hγ (r := 2 * T + |R| + 2) (fun t ht a x => ?_) hn
      (φ := fun s => φ₀ s + φ₁ (s - 2 * T)) (d := fun s => d₀ s + d₁ (s - 2 * T))
      (c := C₀ + δ * (2 * T))
      (fun t => (hφ₀ t).1.add ((hφ₁ _).1.comp_sub_const t (2 * T)))
      (fun j => (hd₀ j).add ((hd₁ j).comp_sub_const (2 * T)))
      hδ (fun t => ?_)
      (u₀ := P₀ T + v T) (Pn := P₀ T) (gn := _) (v := v T)
      (fun t => hP t) (fun t => preglue_gaugeRow_after hFr hη hL.1 hL'.1 hTR t)
      (fun t => rfl) ⟨‖w T‖, fun t => ?_⟩
      (by simpa only [sub_neg_eq_add] using heq)).imp
        fun u hu _ => ⟨hu.1, fun t => (hu.2.1 t).trans (hv t), hu.2.2⟩
    · have htR : R < |t| := by linarith [le_abs_self R]
      rw [hfar _ t htR]
      rcases abs_choice t with h | h <;> rw [h] at ht
      · rw [(deriv_preglue_comp a x).2 (by linarith [abs_nonneg R]), hL'.2.2.1,
          preglue_of_ge η L L' T (by linarith [abs_nonneg R])]
      · rw [(deriv_preglue_comp a x).1 (by linarith [abs_nonneg R]), hL.2.2.1,
          preglue_of_le η L L' T (by linarith [abs_nonneg R])]
        simp only [neg_add_cancel_right]
        rw [hfar _ t htR]
    · rcases abs_choice t with h | h <;> rw [h]
      · nlinarith [(hφ₁ (t - 2 * T)).2.2, (hφ₀ t).2.1]
      · nlinarith [(hφ₀ t).2.2, (hφ₁ (t - 2 * T)).2.1]
    · rw [hv, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
      exact (w T).norm_coe_le_norm t
  choose u hu using key
  obtain ⟨D, hD⟩ : ∃ D, ∀ s, |d₁ s| ≤ D := (hd₁ 0).2.imp fun D h s => by
    simpa using h s
  obtain ⟨ρ, hρ, hanti, hb⟩ := exists_weightedHalfLine_bounds_of_sign hF (C' := C)
    (fun t ht => (hFl t ht).trans (hFl _ le_rfl).symm)
    (fun t ht => (hFr t ht).trans (hFr _ le_rfl).symm)
    (φ₀ := φ₀) (φ₁ := φ₁) (d₁ := d₁) (σ := 1)
    abs_one hn (δ := δ) (C₀ := C₀) (D := D) hδ.le hμ
    (fun s => (hφ₀ s).2) (fun s => (hφ₁ s).2) fun s => ⟨(hφ₁ s).1, hD s⟩
  have hb' := hb T₁ u w (hT₀.trans (le_max_left _ _))
    (fun T h t => ((hu T h).2.1 t).trans (by rw [one_mul]))
    (fun T h => hw T (hT T h).1) fun T T' h h' => (hlip T T' (hT T h).1 h').2
  have hexp : Tendsto (fun T => |C| * Real.exp (-μ * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -μ < 0 by linarith))).const_mul |C|
  have hle : ∀ T, T₁ ≤ T → |C| * Real.exp (-μ * T) ≤ |C| := fun T h =>
    mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 (by nlinarith [(hT T h).2.2]))
  refine ⟨T₁, u, fun T => max (ρ T) (|C| * Real.exp (-μ * T)), le_max_left _ _,
    by simpa using hρ.max hexp,
    ⟨max (ρ T₁) |C|, fun T h => max_le_max (hanti h) (hle T h)⟩, ?_, fun T h => ?_⟩
  · refine continuousOn_const.add (LipschitzOnWith.continuousOn (K := Real.toNNReal |C|) ?_)
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (abs_nonneg C), Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · exact ((hlip x y (hT x hx).1 h).1).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans (hle x hx))
        (abs_nonneg _))
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact ((hlip y x (hT y hy).1 h).1).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans (hle y hy))
        (abs_nonneg _))
  obtain ⟨hb₁, hb₂⟩ := hb' T h
  refine ⟨?_, (hu T h).1, (hu T h).2.1, (hu T h).2.2, fun t x => ?_, fun T' hT' t x => ?_⟩
  · rw [add_sub_cancel_left]
    exact ((hsp T (hT T h).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.exp_pos _).le)).trans (le_max_right _ _)
  · have hm : ρ T ≤ max (ρ T) (|C| * Real.exp (-μ * T)) := le_max_left _ _
    obtain ⟨h1, h2⟩ := hb₁ t x
    exact ⟨h1.trans (by gcongr), fun i => ⟨(h2 i).1.trans (by gcongr), (h2 i).2.1.trans hm,
      fun a => ((h2 i).2.2 a).trans hm⟩⟩
  · have hm : ρ T ≤ max (ρ T) (|C| * Real.exp (-μ * T)) := le_max_left _ _
    obtain ⟨h1, h2⟩ := hb₂ T' hT' t x
    exact ⟨h1.trans (by gcongr), fun i => ⟨(h2 i).1.trans (by gcongr),
      (h2 i).2.1.trans (by gcongr), fun a => ((h2 i).2.2 a).trans (by gcongr)⟩⟩

end FarTopology.InstantonClosed

end
