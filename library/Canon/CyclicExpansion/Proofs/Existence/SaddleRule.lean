import Canon.CyclicExpansion.Proofs.Existence.ArcAngle
import Canon.CyclicExpansion.Proofs.Existence.ColourExponential
import Canon.CyclicExpansion.Proofs.Existence.SaddleExistence
import Canon.CyclicExpansion.Proofs.Existence.SaddlePhase

/-!
# The rule of a saddle for the values of coloured curve systems

Beside coloured fibres the skein relation relates two strands and two turns with the same pairs
wound once. The windings are phases, the same for both, so the values of the two systems are in the
ratio of the quantum dimensions of the colours in the middle.

## Main results

* `Canon.CurveSystem.sectorValue_saddle`: the rule of a saddle.
-/

noncomputable section

open Set Filter Function Topology Polynomial
open scoped Manifold ContDiff

namespace Canon

open Skein.Torus (planeManifoldOrientation)

namespace Saddle

theorem windStep_of_le_neg {u : ℝ} (hu : u ≤ -(31 / 20)) :
    (∃ n : ℤ, windStep 1 u = n) ∧ ∃ n : ℤ, windStep (-1) u = n :=
  ⟨⟨1, by rw [Int.cast_one]; exact windStep_one_of_le (by linarith)⟩, ⟨0, by
    rw [Int.cast_zero, windStep, ramp_eq_one (by norm_num) (by linarith), sub_self]⟩⟩

theorem exists_windStep_eq_int {u : ℝ} (hu : u ∉ Ioo (-(31 / 20) : ℝ) (31 / 20)) :
    (∃ n : ℤ, windStep 1 u = n) ∧ ∃ n : ℤ, windStep (-1) u = n := by
  rcases le_or_gt u (-(31 / 20)) with h | h
  · exact windStep_of_le_neg h
  · obtain ⟨h1, h2⟩ := windStep_of_le_neg (u := -u)
      (neg_le_neg (not_lt.1 fun h' => hu ⟨h, h'⟩))
    rw [windStep_neg_one] at h2 ⊢
    rw [neg_neg] at h2
    exact ⟨h2, h1⟩

theorem injective_turn (ε : ℝ) (hε : ε ≠ 0) :
    Injective fun u => (turnAbscissa u, ε * turnHeight u) := by
  intro p q e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e2' := mul_left_cancel₀ hε e2
  have key : ∀ {p q : ℝ}, turnAbscissa p = turnAbscissa q → turnHeight p = turnHeight q →
      |p| < |q| → False := fun {p q} e1 e2 h => by
    rcases le_or_gt |q| (3 / 10) with hq | hq
    · rw [turnAbscissa_of_le (h.le.trans hq), turnAbscissa_of_le hq] at e1
      exact h.ne (congrArg _ e1)
    · have := turnHeight_lt_turnHeight (abs_nonneg p) h hq
      rw [turnHeight_abs, turnHeight_abs] at this
      exact this.ne e2
  rcases lt_trichotomy |p| |q| with h | h | h
  · exact (key e1 e2' h).elim
  · rcases abs_eq_abs.1 h with h | h
    · exact h
    · rw [h, turnAbscissa_neg] at e1
      rw [h, turnAbscissa_eq_zero_iff.1 (by linarith : turnAbscissa q = 0), neg_zero]
  · exact (key e1.symm e2'.symm h).elim

theorem deriv_turn_ne_zero (ε : ℝ) (hε : ε ≠ 0) (u : ℝ) :
    deriv (fun u => (turnAbscissa u, ε * turnHeight u)) u ≠ 0 := by
  rw [((contDiff_turnAbscissa.differentiable (by simp) u).hasDerivAt.prodMk
    ((contDiff_turnHeight.differentiable (by simp) u).hasDerivAt.const_mul ε)).deriv]
  intro e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rcases le_or_gt |u| (3 / 10) with h | h
  · rw [deriv_turnAbscissa h] at e1
    exact one_ne_zero e1
  · have hd : deriv turnHeight u ≠ 0 := by
      rw [← blendHeight_one]
      rcases le_total 0 u with h0 | h0
      · exact deriv_blendHeight_ne (by rwa [abs_of_nonneg h0] at h)
      · have e := deriv_comp_neg (f := blendHeight 1) (x := u)
        rw [show (fun x => blendHeight 1 (-x)) = blendHeight 1 from
          funext (blendHeight_neg 1)] at e
        rw [e, neg_ne_zero]
        exact deriv_blendHeight_ne (by rwa [abs_of_nonpos h0] at h)
    exact hd ((mul_eq_zero.1 e2).resolve_left hε)

theorem strandPair_subset_range : strandPair ⊆
    range (fun u : ℝ => ((1 : ℝ) / 2, u)) ∪ range fun u : ℝ => ((-1 : ℝ) / 2, u) := by
  intro p hp
  rcases mem_strandPair_iff.1 hp with h | h
  · exact .inl ⟨p.2, Prod.ext h.symm rfl⟩
  · exact .inr ⟨p.2, Prod.ext (by rw [h]; norm_num) rfl⟩

end Saddle

namespace CurveSystem

open Saddle (windStep turnAbscissa turnHeight rectangle bigRect)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ} {r : ℕ}
  {C C' : CurveSystem X} {σ σ' : X → ℤ} {w : ℝ × ℝ → X}

omit [T2Space X] [ConnectedSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- The colours of the turns: the old ones outside, the middle one spread between them. -/
theorem turn_colours (hσ' : C'.IsColouring σ') (hwo : IsOpenEmbedding w)
    (hC' : w ⁻¹' C'.support = turnPair) {p : ℝ × ℝ} (hp : saddleProfile p.2 < 4 * p.1 ^ 2) :
    σ' (w p) = σ' (w (0, 0)) := by
  have hmem : ∀ q : ℝ × ℝ, w q ∈ C'.support ↔ 4 * q.1 ^ 2 = saddleProfile q.2 := fun q =>
    Set.ext_iff.1 hC' q
  have h0 : ∀ y : ℝ, saddleProfile 0 ≤ saddleProfile y := fun y =>
    Saddle.saddleProfile_mono (by nlinarith)
  have hz : saddleProfile 0 < 0 := by
    simp [saddleProfile, Real.smoothTransition.zero_of_nonpos]
  -- to the horizontal axis along the segment, then to the origin
  have hseg : ∀ a b : ℝ × ℝ, (∀ z ∈ segment ℝ a b, saddleProfile z.2 < 4 * z.1 ^ 2) →
      σ' (w a) = σ' (w b) := fun a b h => by
    have hoff : ∀ z ∈ segment ℝ a b, w z ∉ C'.support := fun z hz' hc =>
      (h z hz').ne' ((hmem z).1 hc)
    refine hσ'.eqOn_region (connectedComponentIn_mem_regions (hoff a (left_mem_segment _ _ _)))
      (mem_connectedComponentIn (hoff a (left_mem_segment _ _ _))) ?_
    refine ((convex_segment a b).isPreconnected.image w
      hwo.continuous.continuousOn).subset_connectedComponentIn ⟨a, left_mem_segment _ _ _, rfl⟩ ?_
      ⟨b, right_mem_segment _ _ _, rfl⟩
    rintro _ ⟨z, hz', rfl⟩ hc
    exact hoff z hz' hc
  rw [hseg p (p.1, 0) ?_, hseg (p.1, 0) (0, 0) ?_]
  · intro z hz'
    rw [← Prod.image_mk_segment_left] at hz'
    obtain ⟨x, -, rfl⟩ := hz'
    nlinarith
  · intro z hz'
    rw [← Prod.image_mk_segment_right] at hz'
    obtain ⟨y, hy, rfl⟩ := hz'
    refine lt_of_le_of_lt (Saddle.saddleProfile_mono ?_) hp
    rw [segment_eq_uIcc] at hy
    refine sq_le_sq.2 ?_
    have := abs_sub_right_of_mem_uIcc hy
    simpa [abs_sub_comm] using this

omit [ConnectedSpace X] in
/-- The windings of the two pairs of arcs and the values they give. -/
theorem exists_wound_values {C : CurveSystem X} {σ : X → ℤ}
    {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r) (hΨ : SkeinModule.KillsTop r Ψ)
    (hσ : C.IsColouring σ) (hσr : ∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ)) {S : Finset X}
    (hS : ↑S ⊆ C.supportᶜ)
    (hSm : ∀ x ∉ C.support, ∃ j ∈ S, j ∈ connectedComponentIn C.supportᶜ x)
    (hwo : IsOpenEmbedding w) (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwp : IsOrientationPreserving planeManifoldOrientation o w)
    {γ γ' : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hinj : Injective γ) (himm : ∀ u, deriv γ u ≠ 0)
    (hopp : ∀ u, γ' u = -γ (-u))
    (hdisj : ∀ u v, γ u ≠ γ' v) (hC : w ⁻¹' C.support = range γ ∪ range γ')
    {R : ℝ} (hR : 31 / 20 ≤ R) (hrect : ∀ u, γ u ∈ rectangle ↔ u ∈ Ioo (-R) R)
    {u₀ : ℝ} {l₀ r₀ : ℤ}
    (hside : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      σ (w (γ u₀ + h • (-(deriv γ u₀).2, (deriv γ u₀).1))) = l₀ ∧
      σ (w (γ u₀ - h • (-(deriv γ u₀).2, (deriv γ u₀).1))) = r₀ ∧
      σ (w (-(γ u₀ + h • (-(deriv γ u₀).2, (deriv γ u₀).1)))) = l₀ ∧
      σ (w (-(γ u₀ - h • (-(deriv γ u₀).2, (deriv γ u₀).1)))) = r₀)
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (hd : Disjoint L.image (fibreMarksOf C.support S).link.image)
    (hL : L.support = circleTangentPoint '' (C.support \ w '' rectangle) ∪
      (Saddle.chartBand w γ (windStep 1) (fun _ => 0) (fun _ => 1) '' Ioo (-R) R ∪
        Saddle.chartBand w γ' (windStep (-1)) (fun _ => 0) (fun _ => 1) '' Ioo (-R) R)) :
    projValue Ψ (L.union (fibreMarksOf C.support S).link hd)
        (C.liftColour fun x => colourIdempotent A r (σ x)) =
      windingPhase A (-1) l₀ r₀ * windingPhase A (-1) l₀ r₀ * sectorValue r Ψ C σ := by
  -- the second arc is the first turned by a half turn
  obtain ⟨i, θ, b, hθ, hθb, hrange, hon, hoff, hq⟩ :=
    exists_arcAngle (C := C) (σ := σ) hwo hws hwp hγ hinj himm
      (range_subset_iff.2 fun u => hC.symm.subset (.inl ⟨u, rfl⟩))
      (u₀ := u₀) (l₀ := l₀) (r₀ := r₀) (hside.mono fun h hh => ⟨hh.1, hh.2.1⟩)
  have hd' : ∀ u, deriv (fun v => -γ v) u = -deriv γ u := fun u =>
    ((hγ.differentiable (by simp) u).hasDerivAt.neg).deriv
  obtain ⟨i', θ', b', hθ', hθb', hrange', hon', hoff', hq'⟩ :=
    exists_arcAngle (C := C) (σ := σ) hwo hws hwp (γ := fun v => -γ v) hγ.neg
      (neg_injective.comp hinj) (fun u => by rw [hd']; exact neg_ne_zero.2 (himm u))
      (range_subset_iff.2 fun u => hC.symm.subset (.inr ⟨-u, by rw [hopp, neg_neg]⟩))
      (u₀ := u₀) (l₀ := l₀) (r₀ := r₀) (hside.mono fun h hh => by
        have e : ((-(-(deriv γ u₀).2), -(deriv γ u₀).1) : ℝ × ℝ) =
            -(-(deriv γ u₀).2, (deriv γ u₀).1) := rfl
        rw [hd', Prod.snd_neg, Prod.fst_neg, e, smul_neg]
        constructor
        · rw [← neg_add]; exact hh.2.2.1
        · rw [show -γ u₀ - -(h • (-(deriv γ u₀).2, (deriv γ u₀).1)) =
            -(γ u₀ - h • (-(deriv γ u₀).2, (deriv γ u₀).1)) by abel]
          exact hh.2.2.2)
  have hflat : ∀ p θ, Saddle.chartPoint w p θ 0 1 = angledPoint (w p) θ := fun p θ =>
    Saddle.chartPoint_flat hws p θ
  have hrect' : ∀ u, γ' u ∈ rectangle ↔ u ∈ Ioo (-R) R := fun u => by
    have hm : -γ (-u) ∈ rectangle ↔ γ (-u) ∈ rectangle := by
      simp only [mem_prod, mem_Ioo, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rw [hopp, hm, hrect]
    exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hint : ∀ u ∉ Ioo (-R) R, u ∉ Ioo (-(31 / 20) : ℝ) (31 / 20) := fun u hu h =>
    hu ⟨by linarith [h.1], by linarith [h.2]⟩
  refine projValue_two_arcs hA hr hΨ hσ hσr hS hSm (R := w '' rectangle)
    (γ := ![w ∘ γ, w ∘ γ']) (η := ![windStep 1, windStep (-1)]) (J := ![Ioo (-R) R, Ioo (-R) R])
    (fun u v h => hdisj u v (hwo.injective h)) ?_ (fun k u => ?_) (fun k u hu => ?_)
    (i := ![i, i']) (θ := ![θ, θ']) (b := ![b, b']) (fun k => ?_) (fun k t => ?_) (fun k => ?_)
    (fun k t u h => ?_) (fun k t h => ?_) (fun k l s h => ?_) hd ?_
  · rintro _ ⟨hc, p, -, rfl⟩
    rcases hC.subset hc with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact .inl ⟨u, rfl⟩
    · exact .inr ⟨u, rfl⟩
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact hwo.injective.mem_set_image.trans (hrect u)
    · exact hwo.injective.mem_set_image.trans (hrect' u)
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact (Saddle.exists_windStep_eq_int (hint u hu)).1
    · exact (Saddle.exists_windStep_eq_int (hint u hu)).2
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [hθ, hθ']
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [hθb t, hθb' t]
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact hrange
    · rintro _ ⟨u, rfl⟩
      exact hrange' ⟨-u, congrArg w (hopp u).symm⟩
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact hon t u h
    · obtain ⟨n, hn⟩ := hon' t (-u) (h.trans (congrArg w (hopp u)))
      exact ⟨n, hn.trans (congrArg (· + _) (Saddle.windStep_neg_one u).symm)⟩
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact hoff t h
    · refine hoff' t fun ⟨u, hu⟩ => h ⟨-u, ?_⟩
      change w (γ' (-u)) = _
      rw [hopp, neg_neg]
      exact hu
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [hq A l s h, hq' A l s h]
  · rw [hL]
    exact congrArg _ (congrArg₂ (· ∪ ·) (image_congr fun u _ => hflat _ _)
      (image_congr fun u _ => hflat _ _))

/-- The algebra of the phases. -/
theorem saddle_ratio (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r) {s t : ℤ}
    (hst : |s - t| = 1) {V V' : ℂ}
    (h : (A : ℂ) * V + ((A⁻¹ : ℂˣ) : ℂ) * V' = ((A⁻¹ : ℂˣ) : ℂ) *
        (windingPhase A (-1) t s * windingPhase A (-1) t s * V) +
      (A : ℂ) * (windingPhase A (-1) t s * windingPhase A (-1) t s * V')) :
    quantumDim A t * V = quantumDim A s * V' := by
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ s = t + ε :=
    ⟨s - t, (abs_eq zero_le_one).1 hst, by ring⟩
  have hQ : windingPhase A (-1) t (t + ε) * windingPhase A (-1) t (t + ε) =
      ((A ^ (4 * ε * t + 2) : ℂˣ) : ℂ) := by
    rw [windingPhase, ← Units.val_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add,
      show (-1 : ℤ) + -1 = 2 * (-1) by ring, (even_two_mul (-1 : ℤ)).neg_one_zpow, one_mul]
    congr 2
    rcases hε with rfl | rfl <;> ring
  rw [hQ] at h
  have hk : ∀ k l : ℤ, ((A ^ k : ℂˣ) : ℂ) * ((A ^ l : ℂˣ) : ℂ) = ((A ^ (k + l) : ℂˣ) : ℂ) :=
    fun k l => by rw [zpow_add, Units.val_mul]
  have hA1 : (A : ℂ) = ((A ^ (1 : ℤ) : ℂˣ) : ℂ) := by rw [zpow_one]
  rw [hA1, ← zpow_neg_one] at h
  -- divide by the middle power
  have h2 : (((A ^ (-(2 * ε * t)) : ℂˣ) : ℂ) - ((A ^ (2 * ε * t) : ℂˣ) : ℂ)) * V =
      (((A ^ (2 * ε * t + 2) : ℂˣ) : ℂ) - ((A ^ (-(2 * ε * t + 2)) : ℂˣ) : ℂ)) * V' := by
    refine mul_left_cancel₀ (A ^ (2 * ε * t + 1) : ℂˣ).ne_zero ?_
    simp only [sub_mul, mul_sub, ← mul_assoc, hk] at h ⊢
    ring_nf at h ⊢
    linear_combination h
  have hbr : ColourExponential.bracket A t * V = -ColourExponential.bracket A (t + ε) * V' := by
    rcases hε with rfl | rfl <;> simp only [ColourExponential.bracket] <;> ring_nf at h2 ⊢ <;>
      first
        | linear_combination -h2
        | linear_combination h2
  refine mul_left_cancel₀ (ColourExponential.bracket_one_ne_zero hr hA) ?_
  have ht := ColourExponential.quantumDim_mul A t
  have hs := ColourExponential.quantumDim_mul A (t + ε)
  have hsign : (((-1 : ℂˣ) ^ (t + ε - 1) : ℂˣ) : ℂ) = -(((-1 : ℂˣ) ^ (t - 1) : ℂˣ) : ℂ) := by
    rw [show t + ε - 1 = t - 1 + ε by ring, zpow_add]
    rcases hε with rfl | rfl <;> simp
  rw [hsign] at hs
  linear_combination V * ht - V' * hs + (((-1 : ℂˣ) ^ (t - 1) : ℂˣ) : ℂ) * hbr

/-- The rule of a saddle in a positive window. -/
theorem sectorValue_saddle_of_positive
    {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r) (hΨ : SkeinModule.KillsTop r Ψ)
    (hwo : IsOpenEmbedding w) (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwp : IsOrientationPreserving planeManifoldOrientation o w)
    (hσ : C.IsColouring σ) (hσ' : C'.IsColouring σ') (hC : w ⁻¹' C.support = strandPair)
    (hC' : w ⁻¹' C'.support = turnPair) (hout : C.support \ range w = C'.support \ range w)
    (heq : EqOn σ σ' (C.support ∪ w '' (Icc (-1) 1 ×ˢ Icc (-1) 1))ᶜ)
    (hl : σ (w (-1, 0)) = σ' (w (0, 0))) (hrt : σ (w (1, 0)) = σ' (w (0, 0))) :
    quantumDim A (σ (w (0, 0))) * sectorValue r Ψ C σ =
      quantumDim A (σ' (w (0, 0))) * sectorValue r Ψ C' σ' := by
  classical
  obtain ⟨hcs, hct, hst⟩ := window_colours hσ hwo hC (hl.trans hrt.symm)
  set s := σ' (w (0, 0))
  set t := σ (w (0, 0))
  rw [hl] at hcs hst
  obtain ⟨S, hS, hSC, hSC'⟩ := exists_points_outside_window o hwo hC hC' hout
  have hbox : w '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ w '' bigRect :=
    image_mono (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hSσ : EqOn σ σ' S := fun y hy => heq fun h =>
    hS y hy (h.elim (fun h => .inl (.inl h)) fun h => .inr (hbox h))
  have hSsub : ↑S ⊆ C.supportᶜ := fun y hy h => hS y hy (.inl (.inl h))
  have hSsub' : ↑S ⊆ C'.supportᶜ := fun y hy h => hS y hy (.inl (.inr h))
  by_cases hrange : ∀ y ∈ S, σ y ∈ Ioo 0 (r : ℤ)
  swap
  · obtain ⟨y, hy, hy'⟩ := by simpa only [not_forall, exists_prop] using hrange
    rw [sectorValue, dif_neg fun h => hy' (h.1 y (hSsub hy)), sectorValue,
      dif_neg fun h => hy' (hSσ hy ▸ h.1 y (hSsub' hy)), mul_zero, mul_zero]
  have hσr : ∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ) := fun x hx => by
    obtain ⟨j, hj, hjx⟩ := hSC x hx
    rw [← eq_of_mem_connectedComponentIn hσ.eventually_eq hjx]
    exact hrange j hj
  have hσr' : ∀ x ∉ C'.support, σ' x ∈ Ioo 0 (r : ℤ) := fun x hx => by
    obtain ⟨j, hj, hjx⟩ := hSC' x hx
    rw [← eq_of_mem_connectedComponentIn hσ'.eventually_eq hjx, ← hSσ hj]
    exact hrange j hj
  obtain ⟨LS, LT, hdS, hdT, hLS, hLT, hrel⟩ := exists_saddle_values Ψ hwo hws hwp hC hC' hout
    hS fun x => colourIdempotent A r (σ x)
  have hc' : EqOn (fun x => colourIdempotent A r (σ x)) (fun x => colourIdempotent A r (σ' x))
      ↑S := fun y hy => congrArg (colourIdempotent A r) (hSσ hy)
  -- the strands
  have hVS : projValue Ψ (LS.union _ hdS) (C.liftColour fun x => colourIdempotent A r (σ x)) =
      windingPhase A (-1) t s * windingPhase A (-1) t s * sectorValue r Ψ C σ := by
    have hd : deriv (fun u : ℝ => ((1 : ℝ) / 2, u)) 1 = (0, 1) :=
      ((hasDerivAt_const (1 : ℝ) ((1 : ℝ) / 2)).prodMk (hasDerivAt_id (1 : ℝ))).deriv
    refine exists_wound_values hA hr hΨ hσ hσr hSsub hSC hwo hws hwp
      (γ := fun u => (1 / 2, u)) (γ' := fun u => (-1 / 2, u))
      (contDiff_const.prodMk contDiff_id) (fun u v h => (Prod.mk.inj h).2)
      (fun u => by
        rw [show deriv (fun v : ℝ => ((1 : ℝ) / 2, v)) u = (0, 1) from
          ((hasDerivAt_const u ((1 : ℝ) / 2)).prodMk (hasDerivAt_id u)).deriv]
        exact fun h => one_ne_zero (Prod.mk.inj h).2)
      (fun u => by simp; norm_num) (fun u v h => by norm_num at h) ?_ (R := 2) (by norm_num)
      (fun u => by norm_num) (u₀ := 1) ?_ hdS hLS
    · rw [hC]
      refine subset_antisymm Saddle.strandPair_subset_range ?_
      rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;> exact Saddle.mem_strandPair_iff.2 (by norm_num)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with h hh
      obtain ⟨h0, h1⟩ := hh
      rw [hd]
      refine ⟨hct _ ?_, hcs _ ?_, hct _ ?_, hcs _ ?_⟩ <;>
        simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.fst_neg, smul_eq_mul] <;>
        nlinarith
  -- the turns
  have hVT : projValue Ψ (LT.union _ hdT) (C'.liftColour fun x => colourIdempotent A r (σ x)) =
      windingPhase A (-1) t s * windingPhase A (-1) t s * sectorValue r Ψ C' σ' := by
    have e : projValue Ψ (LT.union _ hdT) (C'.liftColour fun x => colourIdempotent A r (σ x)) =
        projValue Ψ (LT.union _ hdT) (C'.liftColour fun x => colourIdempotent A r (σ' x)) := by
      refine congrArg Ψ (congrArg (SkeinModule.threadEach _ A _) (funext fun i => ?_))
      change C'.liftColour _ (Fin.append LT.band _ i 0).proj.1 =
        C'.liftColour _ (Fin.append LT.band _ i 0).proj.1
      change Fin (LT.numComponents + (fibreMarksOf C'.support S).num) at i
      induction i using Fin.addCases with
      | left i =>
        erw [Fin.append_left]
        have hx : (LT.band i 0).proj.1 ∈ C'.support := by
          have hz : LT.band i 0 ∈ LT.support := mem_iUnion.2 ⟨i, 0, rfl⟩
          rw [hLT] at hz
          rcases hz with ⟨x, hx, e⟩ | ⟨u, -, e⟩ | ⟨u, -, e⟩ <;> rw [← e]
          · exact hx.1
          all_goals refine hC'.symm.subset (Saddle.turnPair_eq.symm.subset ?_)
          exacts [.inl ⟨u, by simp⟩, .inr ⟨u, by simp⟩]
        rw [liftColour_of_mem _ hx, liftColour_of_mem _ hx]
      | right j =>
        erw [Fin.append_right]
        have hj := (fibreMarksOf C'.support S).notMem j
        change C'.liftColour _ ((fibreMarksOf C'.support S).frame j).proj =
          C'.liftColour _ ((fibreMarksOf C'.support S).frame j).proj
        exact (liftColour_of_notMem _ hj).trans
          ((hc' (proj_fibreMarksOf_mem j)).trans
            (liftColour_of_notMem (fun x => colourIdempotent A r (σ' x)) hj).symm)
    rw [e]
    have h15 : deriv (fun u => (turnAbscissa u, 1 * turnHeight u)) 1 = (0, 1) := by
      have e1 : turnAbscissa =ᶠ[𝓝 (1 : ℝ)] fun _ => 1 / 2 := by
        filter_upwards [Ioi_mem_nhds (show (2 / 5 : ℝ) < 1 by norm_num)] with u hu
        exact Saddle.turnAbscissa_of_ge hu.le
      have e2 : (fun u => 1 * turnHeight u) =ᶠ[𝓝 (1 : ℝ)] fun u => u + 9 / 20 := by
        filter_upwards [Ioi_mem_nhds (show (2 / 5 : ℝ) < 1 by norm_num)] with u hu
        have hu' : (2 / 5 : ℝ) < u := hu
        rw [one_mul, Saddle.turnHeight_of_ge (by rw [abs_of_pos (by linarith)]; linarith),
          abs_of_pos (by linarith)]
      exact (((hasDerivAt_const (1 : ℝ) ((1 : ℝ) / 2)).congr_of_eventuallyEq e1).prodMk
        (((hasDerivAt_id (1 : ℝ)).add_const (9 / 20 : ℝ)).congr_of_eventuallyEq e2)).deriv
    refine exists_wound_values hA hr hΨ hσ' hσr' hSsub' hSC' hwo hws hwp
      (γ := fun u => (turnAbscissa u, 1 * turnHeight u))
      (γ' := fun u => (turnAbscissa u, -1 * turnHeight u))
      (Saddle.contDiff_turnAbscissa.prodMk (contDiff_const.mul Saddle.contDiff_turnHeight))
      (Saddle.injective_turn 1 one_ne_zero) (Saddle.deriv_turn_ne_zero 1 one_ne_zero)
      (fun u => by simp [Saddle.turnAbscissa_neg, Saddle.turnHeight_neg])
      (fun u v h => by
        have := (Prod.mk.inj h).2
        linarith [Saddle.turnHeight_pos u, Saddle.turnHeight_pos v]) ?_
      (R := 31 / 20) le_rfl (fun u => ?_)
      (u₀ := 1) ?_ hdT hLT
    · rw [hC', Saddle.turnPair_eq]
      simp
    · constructor
      · rintro ⟨-, -, h2⟩
        rw [one_mul] at h2
        exact abs_lt.1 ((Saddle.turnHeight_lt_two_iff u).1 h2)
      · intro hu
        obtain ⟨a, a'⟩ := abs_le.1 (Saddle.abs_turnAbscissa_le u)
        have h2 := (Saddle.turnHeight_lt_two_iff u).2 (abs_lt.2 hu)
        have h0 := Saddle.turnHeight_pos u
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with h hh
      obtain ⟨h0, h1⟩ := hh
      have hx : turnAbscissa 1 = 1 / 2 := Saddle.turnAbscissa_of_ge (by norm_num)
      have hy : turnHeight 1 = 29 / 20 := by
        rw [Saddle.turnHeight_of_ge (by norm_num)]; norm_num
      rw [h15, hx, hy]
      have hpr : ∀ y : ℝ, 1 ≤ |y| → saddleProfile y = 1 := fun y hy => by
        rw [saddleProfile, Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs y])]
        norm_num
      have hpocket : ∀ p : ℝ × ℝ, 1 < |p.2| → 4 * p.1 ^ 2 < 1 → σ' (w p) = t := fun p hp hp' => by
        rw [← heq, hct p hp']
        rintro (h' | ⟨q, hq, e⟩)
        · exact hp'.ne ((Set.ext_iff.1 hC p).1 h')
        · rw [hwo.injective e] at hq
          exact hp.not_ge (abs_le.2 hq.2)
      refine ⟨hpocket _ ?_ ?_, turn_colours hσ' hwo hC' ?_, hpocket _ ?_ ?_,
        turn_colours hσ' hwo hC' ?_⟩ <;>
        simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.fst_neg, Prod.snd_neg,
          smul_eq_mul, mul_one, mul_zero, mul_neg, one_mul, add_zero, sub_zero, abs_neg] <;>
        first
          | (norm_num; done)
          | nlinarith
          | (rw [hpr _ (by norm_num)]; nlinarith)
  rw [hVS, hVT] at hrel
  rw [← sectorValue_eq_pointsValue o hA (by omega) hΨ hσ.eventually_eq hσr hSsub hSC,
    pointsValue_congr hc',
    ← sectorValue_eq_pointsValue o hA (by omega) hΨ hσ'.eventually_eq hσr' hSsub' hSC'] at hrel
  exact saddle_ratio hA hr hst hrel

/-- The rule of a saddle. -/
theorem sectorValue_saddle {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r) (hΨ : SkeinModule.KillsTop r Ψ)
    (hwo : IsOpenEmbedding w) (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p))
    (hσ : C.IsColouring σ) (hσ' : C'.IsColouring σ') (hC : w ⁻¹' C.support = strandPair)
    (hC' : w ⁻¹' C'.support = turnPair) (hout : C.support \ range w = C'.support \ range w)
    (heq : EqOn σ σ' (C.support ∪ w '' (Icc (-1) 1 ×ˢ Icc (-1) 1))ᶜ)
    (hl : σ (w (-1, 0)) = σ' (w (0, 0))) (hrt : σ (w (1, 0)) = σ' (w (0, 0))) :
    quantumDim A (σ (w (0, 0))) * sectorValue r Ψ C σ =
      quantumDim A (σ' (w (0, 0))) * sectorValue r Ψ C' σ' := by
  rcases exists_orientedWindow o hws hwi with hwp | hwp
  · exact sectorValue_saddle_of_positive hA hr hΨ hwo hws hwp hσ hσ' hC hC' hout heq hl hrt
  · have h0 : (w ∘ Saddle.flip) (0, 0) = w (0, 0) := by simp [Saddle.flip_apply]
    have hrange : range (w ∘ Saddle.flip) = range w :=
      Saddle.flip.surjective.range_comp w
    rw [← h0]
    refine sectorValue_saddle_of_positive hA hr hΨ
      (hwo.comp Saddle.flip.toHomeomorph.isOpenEmbedding)
      (hws.comp Saddle.flip.contDiff.contMDiff) hwp hσ hσ' ?_ ?_ (by rwa [hrange]) ?_ ?_ ?_
    · rw [preimage_comp, hC, Saddle.preimage_flip_strandPair]
    · rw [preimage_comp, hC', Saddle.preimage_flip_turnPair]
    · rwa [image_comp, Saddle.image_flip_box]
    · rw [h0]
      simpa [Saddle.flip_apply] using hrt
    · rw [h0]
      simpa [Saddle.flip_apply] using hl

end CurveSystem

end Canon

end
