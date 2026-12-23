/-
Signs of discs for a moving complex structure near a parameter.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.AdaptedReps
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.MovingEnds
import Canon.Lemmas.FloerAnalysis.TR.PathFamily

/-!
# Signs near a parameter

Diffeomorphisms that move with a parameter carry two tori to others, and frames of the image tori
move with them.  Over every loop of a crossing the signs that these frames define at the complex
structures of the images are near the first parameter those that the frames of the two tori define
at the pulled back structures: both are transported along a path of adapted representatives, whose
operators are normal forms with moving ends.

## Main results

* `FarFloer.Signs.AreMovingFrames.eventually_orientationSign_eq`: the signs agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Sutured

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ} {x : X}
  {Y : ℝ → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace (Fin d → ℂ) (Y a)]
  [∀ a, IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (Y a)] [∀ a, IsManifold 𝓘(ℂ, Fin d → ℂ) ω (Y a)]
  {Tα' Tβ' : ∀ a, Set (Y a)} {Φ : ∀ a, X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y a}
  {F' : ∀ a, FramedTori (d := d) (Tα' a) (Tβ' a)} {A B : ℝ → X → Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **Signs near the parameter.**  Over every loop of a crossing the signs that moving frames define
at the complex structures agree near the parameter with those of the first frames. -/
theorem AreMovingFrames.eventually_orientationSign_eq (hM : AreMovingFrames Φ F F' A B t₀)
    (hsys : IsSignSystem sgn) (hins : IsNormalised sgn) (hfl : HasFlatCharts (d := d) Tα Tβ)
    (hK : ∀ a, Intertwines (Φ a) (K a) (complexPath d (Y a))) (hK₀ : K t₀ = complexPath d X)
    (hKs : ∀ z : X, ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (K b.1) z b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)))
    (ht : ∀ᶠ a in 𝓝 t₀, IsTamedPath Tα Tβ (K a))
    (ht' : ∀ a, IsTamedPath (Tα' a) (Tβ' a) (complexPath d (Y a))) (hx : x ∈ Tα ∩ Tβ)
    (φ : WhitneyClass Tα Tβ x x) :
    ∀ᶠ a in 𝓝 t₀, ∃ (q : StripRep d X) (b : StripBorder d), q.IsOver φ ∧
      b.IsFraming (q.operator (K a)) (stripSections d) (stripTargets d) (stripForms d) ∧
      orientationSign sgn (F' a) (Φ a x) (Φ a x) (complexPath d (Y a)) (pushRep (Φ a) q) b =
        orientationSign sgn F x x (K a) q b := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF := hM.extendsLocally
  obtain ⟨k, R, r, hr, hrF⟩ := exists_isFramedRep hfl hF hx hx φ
  obtain ⟨N, hNc, hN, hN₀, hNu⟩ := hM.exists_fields hr hrF hK hK₀ fun z => (hKs z).continuousOn
  obtain ⟨S₀, hS⟩ := exists_movingPotential (d := d) k
  let θ : ℝ → Fin d → ℝ := fun a => (F' a).angle (Φ a x)
  have hθ : Continuous θ := hM.continuous_angle x hx
  let S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a p => S₀ p + diagI (θ a)
  let q : ℝ → StripRep d X := fun a => withFrame r (N a) (S a)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ht.and hNu)
  have hq : ∀ a ∈ Metric.ball t₀ ε, (q a).IsOver φ := fun a ha =>
    (hN a).isOver (hM.image_α a) (hM.image_β a) hr hrF (hball a ha).2 (hS (θ a)).1.contDiffOn
      (hS (θ a)).2
  have hop : ∀ a ∈ Metric.ball t₀ ε, (q a).operator (K a) = modelOperator (S a) := fun a ha =>
    operator_withFrame fun p hp => ⟨(hball a ha).2 p hp,
      frameStructure_pushRep (hK a) r ▸ (hN a).map_mulI p hp⟩
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun a ha => ?_⟩
  -- the path from the parameter to `a`
  let α : ℝ → ℝ := fun τ => t₀ + τ * (a - t₀)
  have hα : ∀ τ ∈ Icc (0 : ℝ) 1, α τ ∈ Metric.ball t₀ ε := fun τ hτ => by
    rw [Metric.mem_ball, Real.dist_eq] at ha ⊢
    simp only [α, add_sub_cancel_left, abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans_lt ha
  have hαc : Continuous α := by fun_prop
  have hα0 : α 0 = t₀ := by simp [α]
  have hα1 : α 1 = a := by simp [α]
  have hKc : ContinuousOn (fun τ => K (α τ)) (Icc 0 1) :=
    (continuousOn_smoothFamily isOpen_univ hKs).comp hαc.continuousOn (mapsTo_univ _ _)
  have hSc : Continuous fun τ => diagI (θ (α τ)) := continuous_diagI.comp (hθ.comp hαc)
  have hS₀ : ContDiffOn ℝ ∞ S₀ strip := by
    simpa using (hS 0).1.contDiffOn.sub (contDiffOn_const (c := diagI 0))
  have hfam : StripRep.IsContinuousFamily (fun τ => q (α τ)) x x := by
    refine isContinuousFamily_withFrame (R := R) hr
      (hNc.comp (f := fun a : ℝ × (ℝ × ℝ) => (α a.1, a.2)) (by fun_prop)
        fun a ha => ⟨mem_univ _, ha.2⟩)
      ((hS₀.continuousOn.comp continuousOn_snd fun a ha => ha.2).add
        (hSc.comp continuous_fst).continuousOn) (fun s hs t => ⟨fun ht =>
      (hrF.left s hs t ht).1, fun ht => (hrF.right s hs t ht).1⟩) (fun s hs t => ⟨fun ht =>
        (hrF.left s hs t ht).2.trans (hrF.left s hs _ le_rfl).2.symm, fun ht =>
          (hrF.right s hs t ht).2.trans (hrF.right s hs _ le_rfl).2.symm⟩)
      (fun τ _ s hs t => ⟨fun ht => (((hN _).late s hs t).1 ht).trans
        (((hN _).late s hs _).1 le_rfl).symm, fun ht => (((hN _).late s hs t).2 ht).trans
          (((hN _).late s hs _).2 le_rfl).symm⟩) fun τ _ s hs t => ?_
    have hR := hrF.one_le
    exact ⟨fun ht => (((hS _).2 s t).1 (ht.trans (neg_le_neg hR))).trans
      (((hS _).2 s (-R)).1 (neg_le_neg hR)).symm, fun ht => (((hS _).2 s t).2 (hR.trans ht)).trans
        (((hS _).2 s R).2 hR).symm⟩
  -- framings at its ends and the transported sign
  obtain ⟨b₀, hb₀⟩ := (hball _ (hα 0 h0)).1.exists_framing hF (hq _ (hα 0 h0))
  obtain ⟨b₁, hb₁⟩ := (hball _ (hα 1 h1)).1.exists_framing hF (hq _ (hα 1 h1))
  have hT : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (K (α τ)) ∧ (q (α τ)).IsOver φ := fun τ hτ =>
    ⟨(hball _ (hα τ hτ)).1, hq _ (hα τ hτ)⟩
  obtain ⟨σ, hσ⟩ := exists_transportSign_of_tamed hF hT hKc hfam b₀ b₁
  have hX := orientationSign_transport (J := fun τ => K (α τ)) (r := fun τ => q (α τ)) hF
    hsys.isModelSign hT hKc hfam (fun _ _ _ _ _ _ _ h₀ h₁ hf hg hs =>
      gaugeSign_transport (hT 0 h0).1.complex hF hsys.isModelSign (fun τ hτ => (hT τ hτ).2) hfam h₀
        h₁ hf hg hs) hb₀ hb₁ hσ
  have hfr : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → ∀ {b : StripBorder d},
      b.IsFraming ((q (α τ)).operator (K (α τ))) (stripSections d) (stripTargets d)
        (stripForms d) → IsModelFraming b (S (α τ)) := fun hτ b hb => by
    rwa [hop _ (hα _ hτ)] at hb
  have hSup : IsSupContinuous (fun τ => S (α τ)) (Icc 0 1) := by
    intro τ₀ hτ₀ ε hε
    filter_upwards [Metric.continuousWithinAt_iff'.1 (hSc.continuousOn τ₀ hτ₀) ε hε] with τ hτ p _
    simpa only [S, add_sub_add_left_eq_sub, ← dist_eq_norm] using hτ.le
  have hY := hsys.transport_of_shift hins k (a := fun τ => θ (α τ)) (S := fun τ => S (α τ))
    (hθ.comp hαc).continuousOn (fun τ _ => (F' (α τ)).isGeneric _ (mem_inter_of_isOver
      (isOver_pushRep (hM.image_α _) (hM.image_β _) rfl rfl hr)).1) (fun τ _ => (hS _).1) hSup
    (hfr h0 hb₀) (hfr h1 hb₁) (transportSign_congr (fun τ hτ u _ => by rw [hop _ (hα τ hτ)]) hσ)
  have e₀ : orientationSign sgn F x x (K (α 0)) (q (α 0)) b₀ =
      sgn (θ (α 0)) (shiftEnd k (θ (α 0))) (S (α 0)) b₀ := by
    rw [hα0] at hb₀ ⊢
    rw [hK₀] at hb₀ ⊢
    rw [orientationSign_complexPath (hK₀ ▸ ht.self_of_nhds) hF (hq _ (Metric.mem_ball_self hε))
      hsys.isModelSign (hrF.withFrame_of_one hN₀).isGauge hb₀, gaugeSign_one,
      show θ t₀ = F.angle x from hM.angle_eq x hx]
    rfl
  refine hα1 ▸ ⟨q (α 1), b₁, hq _ (hα 1 h1), hb₁, ?_⟩
  rw [(hN _).orientationSign_eq (hM.image_α _) (hM.image_β _) hr hrF (hM.extendsLocally' _) (ht' _)
    (hK _) hsys.isModelSign (hq _ (hα 1 h1)) hb₁]
  exact hY.trans ((congrArg (σ * ·) e₀.symm).trans hX.symm)

end FarFloer.Signs
