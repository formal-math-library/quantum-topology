/-
A contraction as time dependent data on fields, and the change of its term with the parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.TwoGradientSliceData

/-!
# A contraction as data on fields

At fixed frames a contraction with smooth coefficients at rest far out is two gradients of smooth
segments of perturbations.  So it is data on fields with one constant for all parameters in the unit
interval, and its term changes with the parameter by the column of the parameter, up to the square
of the change and the change times the distance of the connections.

* `FarTopology.InstantonClosed.exists_norm_slice_sub_le`: segments at rest far out to second order.
* `FarTopology.InstantonClosed.exists_isSliceData_contraction`: the data.
* `FarTopology.InstantonClosed.exists_column_contraction`: the column.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- **Segments at rest far out to second order**: bounded with their velocity in the parameter, and
changing by it up to the square of the change, uniformly in time. -/
theorem exists_norm_slice_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : ℝ × ℝ → X} {p : X} {R : ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hout : ∀ r t, R < |t| → Φ (r, t) = p) :
    ∃ N, 0 ≤ N ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ‖Φ (r, t)‖ ≤ N ∧ ‖fderiv ℝ Φ (r, t) (1, 0)‖ ≤ N ∧
      (R < |t| → fderiv ℝ Φ (r, t) (1, 0) = 0) ∧
      ∀ s, r + s ∈ Icc (0 : ℝ) 1 →
        ‖Φ (r + s, t) - Φ (r, t) - s • fderiv ℝ Φ (r, t) (1, 0)‖ ≤ N * |s| ^ 2 := by
  set D : ℝ × ℝ → X := fun q => fderiv ℝ Φ q (1, 0)
  have hD : ∀ q : ℝ × ℝ, HasDerivAt (fun s => Φ (s, q.2)) (D q) q.1 := fun q =>
    ((hΦ.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hD0 : ∀ r t, R < |t| → D (r, t) = 0 := fun r t ht => (hD (r, t)).unique
    ((hasDerivAt_const r p).congr_of_eventuallyEq (.of_forall fun s => hout s t ht))
  have hDs : ContDiff ℝ ∞ D := (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  set D₂ : ℝ × ℝ → X := fun q => fderiv ℝ D q (1, 0)
  have hD₂ : ∀ q : ℝ × ℝ, HasDerivAt (fun s => D (s, q.2)) (D₂ q) q.1 := fun q => by
    have h : HasFDerivAt D (fderiv ℝ D q) q := ((hDs.differentiable (by simp)) q).hasFDerivAt
    exact h.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hD₂0 : ∀ r t, R < |t| → D₂ (r, t) = 0 := fun r t ht => (hD₂ (r, t)).unique
    ((hasDerivAt_const r (0 : X)).congr_of_eventuallyEq (.of_forall fun s => hD0 s t ht))
  have hD₂s : Continuous D₂ :=
    ((hDs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hb : ∀ {f : ℝ × ℝ → X}, Continuous f → (∀ q : ℝ × ℝ, R < |q.2| → ‖f q‖ ≤ ‖p‖) →
      ∃ N, ‖p‖ ≤ N ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ‖f (r, t)‖ ≤ N := fun {f} hf hfo => by
    obtain ⟨N, hN⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max N ‖p‖, le_max_right _ _, fun r hr t => ?_⟩
    rcases lt_or_ge R |t| with h | h
    · exact (hfo _ h).trans (le_max_right _ _)
    · exact (hN (r, t) ⟨hr, abs_le.1 h⟩).trans (le_max_left _ _)
  obtain ⟨N₀, hN₀, hΦN⟩ := hb hΦ.continuous fun q hq => by rw [hout q.1 q.2 hq]
  obtain ⟨N₁, hN₁, hDN⟩ := hb hDs.continuous fun q hq => by simp [D, hD0 q.1 q.2 hq]
  obtain ⟨N₂, hN₂, hD₂N⟩ := hb hD₂s fun q hq => by simp [hD₂0 q.1 q.2 hq]
  have hp := norm_nonneg p
  refine ⟨N₀ + N₁ + N₂, by linarith, fun r hr t => ⟨(hΦN r hr t).trans (by linarith),
    (hDN r hr t).trans (by linarith), hD0 r t, fun s hs => ?_⟩⟩
  set S := uIcc r (r + s)
  have hS : S ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hr hs
  have hlip : ∀ u ∈ S, ‖D (u, t) - D (r, t)‖ ≤ N₂ * |s| := fun u hu =>
    ((convex_uIcc r (r + s)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => D (u, t)) (fun w _ => (hD₂ (w, t)).hasDerivWithinAt)
      (fun w hw => hD₂N w (hS hw) t) left_mem_uIcc hu).trans <| by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((abs_sub_left_of_mem_uIcc hu).trans (by simp))
          (hp.trans hN₂)
  have h := (convex_uIcc r (r + s)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => Φ (u, t) - u • D (r, t))
    (fun w _ => ((hD (w, t)).sub ((hasDerivAt_id' w).smul_const (D (r, t)))).hasDerivWithinAt)
    (fun w hw => by simpa using hlip w hw) left_mem_uIcc right_mem_uIcc
  rw [show Φ (r + s, t) - (r + s) • D (r, t) - (Φ (r, t) - r • D (r, t)) =
      Φ (r + s, t) - Φ (r, t) - s • D (r, t) by rw [add_smul]; abel, Real.norm_eq_abs,
    add_sub_cancel_left] at h
  refine h.trans ?_
  rw [pow_two, ← mul_assoc]
  gcongr
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)

variable {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e)

include hF hT hρ hc hρout hFe

/-- **A contraction is data on fields**, with one constant for all parameters in the interval. -/
theorem exists_isSliceData_contraction :
    ∃ K₁, 0 ≤ K₁ ∧ ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F (contractionGradient H K T c r) K₁ := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hρ hc hρout
  obtain ⟨N, hN0, hN⟩ := exists_norm_slice_sub_le hΦ fun r t ht => (hfar r t ht).1
  obtain ⟨N', hN0', hN'⟩ := exists_norm_slice_sub_le hΦ' fun r t ht => (hfar r t ht).2
  obtain ⟨K₁, hK₁, h⟩ :=
    exists_isSliceData_twoGradient (P := P) (P' := P') hF hFe (add_nonneg hN0 hN0')
  exact ⟨K₁, hK₁, fun r hr => h (hΦ.continuous.comp (Continuous.prodMk_right r))
    (hΦ'.continuous.comp (Continuous.prodMk_right r))
    (fun t => (hN r hr t).1.trans (le_add_of_nonneg_right hN0'))
    (fun t => (hN' r hr t).1.trans (le_add_of_nonneg_left hN0)) (hG r)⟩

/-- **The column of the parameter is the change of the term**, up to the square of the change of
the parameter and the change times the distance of the connections. -/
theorem exists_column_contraction : ∃ K₃, 0 ≤ K₃ ∧
    ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → ∀ {α β : Form M} {Z : ℝ → Form M}
      (hZ : IsPathSolution e F (contractionGradient H K T c r) α β Z),
    ∃ v : ℝ → formFields e, Continuous v ∧ (∀ t, t ∉ Icc (-(T + 2)) (T + 2) → v t = 0) ∧
      (∀ t, (toPair (v t : PairFields e)).2 =
        -(parameterColumn e (fun _ => F) (contractionGradient H K T c) r Z t).2) ∧
      ∀ {K₀ K₁ : ℝ} (hD : IsSliceData e F (contractionGradient H K T c r) K₀) (s : ℝ)
        (hD' : IsSliceData e F (contractionGradient H K T c (r + s)) K₁),
        r + s ∈ Icc (0 : ℝ) 1 → ∀ t (B : Form M) (hB : IsConnection B),
        (∀ i y, ‖B i y - Z t i y‖ ≤ 1) →
        ‖moverField hD' t hB - moverField hD t hB - s • v t‖ ≤
          K₃ * |s| * (|s| + ‖diffField e (hZ.1 t) hB‖) := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hρ hc hρout
  obtain ⟨N, hN0, hN⟩ := exists_norm_slice_sub_le hΦ fun r t ht => (hfar r t ht).1
  obtain ⟨N', hN0', hN'⟩ := exists_norm_slice_sub_le hΦ' fun r t ht => (hfar r t ht).2
  obtain ⟨Kc, hKc, hcolb⟩ :=
    exists_norm_moverField_sub_le_twoGradient (P := P) (P' := P') hF hFe
  refine ⟨Kc * (N + N'), by positivity, fun {r} hr {α β Z} hZ => ?_⟩
  set η : ℝ → P.Element := fun t => fderiv ℝ Φ (r, t) (1, 0)
  set η' : ℝ → P'.Element := fun t => fderiv ℝ Φ' (r, t) (1, 0)
  have hcont : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ψ : ℝ × ℝ → X},
      ContDiff ℝ ∞ Ψ → Continuous fun t => fderiv ℝ Ψ (r, t) (1, 0) := fun hΨ =>
    ((hΨ.continuous_fderiv (by simp)).comp (Continuous.prodMk_right r)).clm_apply continuous_const
  set ζ : ℝ → (sumFamily P (movedFamily e P')).Element :=
    fun t => sumElement (η t) (movedElement e (η' t))
  set σ : ℝ → ℝ → (sumFamily P (movedFamily e P')).Element :=
    fun q t => sumElement (Φ (q, t)) (movedElement e (Φ' (q, t)))
  have hζ : ∀ t, HasDerivAt (fun q => σ q t) (ζ t) r := fun t => hasDerivAt_sumElement_moved
    (((hΦ.differentiable (by simp)) (r, t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r t)))
    (((hΦ'.differentiable (by simp)) (r, t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r t)))
  refine ⟨segmentColumn (F := F) hZ.1 ζ,
    continuous_segmentColumn hF hZ (continuous_sumElement_moved (hcont hΦ) (hcont hΦ')),
    fun t ht => segmentColumn_eq_zero hZ.1 ?_, fun t => ?_, fun hD s hD' hrs t B hB hclose => ?_⟩
  · have h : T + 1 < |t| := by
      rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    simp only [ζ, η, η', (hN r hr t).2.2.1 h, (hN' r hr t).2.2.1 h]
    refine Subtype.ext (funext fun i => ?_)
    show Sum.elim (0 : P.Element).1 (0 : P'.Element).1 (sumIndex i) = (0 : ℝ)
    cases sumIndex i <;> rfl
  · funext a x
    have hd := deriv_pathField_segment (F := F)
      (G := fun q t => (sumFamily P (movedFamily e P')).gradient (σ q t)) (fun _ _ _ _ => rfl)
      hZ.1 (hζ t) a x
    rw [← hd]
    simp only [parameterColumn, Prod.neg_mk, neg_neg, Pi.neg_apply]
    refine congrArg (fun f : ℝ → ℍ[ℝ] => deriv f r) (funext fun q => ?_)
    simp only [pathField, pathGradient_congr_isConnection (G' := contractionGradient H K T c q)
      (fun u X hX => ((hG q u X hX).trans (gradient_sumElement_moved _ _ hX).symm).symm) t
      (hZ.1 t), σ]
  · have hA₁ := isConnection_matForm (F t) e (hZ.1 t)
    have hpg : ∀ X : Form M, IsConnection X →
        (sumFamily P (movedFamily e P')).gradient (ζ t) X = P.gradient (η t) X +
          matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') X)) :=
      fun X hX => gradient_sumElement_moved _ _ hX
    have hv : IsConnection (pathGradient e F (fun _ X => P.gradient (η t) X +
        matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') X))) t
          (Z t)) := by
      rw [pathGradient_eq, ← hpg _ hA₁]
      exact isConnection_matForm_cofactor e _
        ((sumFamily P (movedFamily e P')).isConnection_gradient (ζ t) hA₁)
    have he : toFormFields e _ hv = segmentColumn (F := F) hZ.1 ζ t := formFields_ext <| by
      simp [segmentColumn, pathGradient_eq, hpg _ hA₁]
    have h := hcolb hD hD' (hG r) (hG (r + s)) t s (η t) (η' t) (hZ.1 t) hB hv hclose
    rw [he] at h
    refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (?_ : _ ≤ (N + N') * |s| * (|s| + ‖diffField e (hZ.1 t) hB‖)) hKc) (by ring))
    have h₁ : P.norm (Φ (r + s, t) - Φ (r, t) - s • η t) ≤ N * |s| ^ 2 := (hN r hr t).2.2.2 s hrs
    have h₂ : P'.norm (Φ' (r + s, t) - Φ' (r, t) - s • η' t) ≤ N' * |s| ^ 2 :=
      (hN' r hr t).2.2.2 s hrs
    have h₃ : P.norm (η t) + P'.norm (η' t) ≤ N + N' := add_le_add (hN r hr t).2.1 (hN' r hr t).2.1
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (abs_nonneg s))
      (norm_nonneg (diffField e (hZ.1 t) hB))]

end FarTopology.InstantonClosed

end
