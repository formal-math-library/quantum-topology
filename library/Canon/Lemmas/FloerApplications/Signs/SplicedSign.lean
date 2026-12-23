/-
The orientation in the ball around two spliced pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.BallSign
import Canon.Lemmas.FloerApplications.Signs.GluedCutSign
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedBall

/-!
# The orientation near two spliced pieces

Two pieces of joinings in joined charts are cut off late without a change of their orientations.
Moved far apart the cut sections lie in the ball on which the spliced equation is controlled, so
every decaying section of that ball has as orientation the product of the two.

## Main results

* `FarFloer.Signs.isStraightJoining_glue`: straight joinings glue.
* `FarFloer.Signs.exists_familySign_splicedSection`: the orientation in the spliced ball.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (fieldOperator glueJoining gluedBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {L₁ L₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S₁ S₂ : ℝ}

/-- Straight joinings glue. -/
theorem isStraightJoining_glue (h₁ : IsStraightJoining Tα Tβ L₁ S₁)
    (h₂ : IsStraightJoining Tα Tβ L₂ S₂) (hLL : L₁ S₁ = L₂ (-S₂)) {T : ℝ}
    (hT : |S₁| + |S₂| < T) :
    IsStraightJoining Tα Tβ (glueJoining L₁ L₂ T) (T + (|S₁| + |S₂|)) := by
  refine ⟨h₁.toIsTamedJoining.glue h₂.toIsTamedJoining hLL hT, fun t => ?_, fun t => ?_⟩ <;>
    simp only [Orientation.glueJoining] <;> split_ifs
  exacts [h₁.straightα _, h₂.straightα _, h₁.straightβ _, h₂.straightβ _]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}

/-- Cut-offs up to longer and longer times tend to the identity on each section. -/
theorem tendsto_middleCutoff
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj) (hp' : p ≠ ⊤)
    (ξ : TR.StripSections d p) :
    Tendsto (fun R => hW.cut (isCutoff_middleCutoff R) ξ) atTop (𝓝 ξ) := by
  obtain ⟨C, hC⟩ := exists_slope_middleCutoff
  refine hW.tendsto_cut hp' isCutoff_middleCutoff hC (fun t => ?_) ξ
  filter_upwards [eventually_gt_atTop |t|] with R hR
  have hev : middleCutoff R =ᶠ[𝓝 t] fun _ => 1 :=
    mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds hR) fun u hu =>
      middleCutoff_eq_one (le_of_lt hu)
  exact ⟨middleCutoff_eq_one hR.le, hev.deriv_eq.trans (deriv_const _ _)⟩

/-- A cut-off that is one where a cut and translated section does not vanish keeps it. -/
theorem cut_shift_cut {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ) {R s : ℝ} (ξ : TR.StripSections d p)
    (h : ∀ t, |t + s| ≤ R + 1 → χ t = 1) :
    hW.cut hχ (hW.shift s (hW.cut (isCutoff_middleCutoff R) ξ)) =
      hW.shift s (hW.cut (isCutoff_middleCutoff R) ξ) :=
  Orientation.eq_of_rep_eqOn fun q hq => by
    have hq' : ((q.1, q.2 + s) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨hq.1, mem_univ _⟩
    rw [rep_cut hW hχ _ hq, rep_shift hW s _ hq, rep_cut hW _ _ hq']
    by_cases ht : |q.2 + s| ≤ R + 1
    · rw [h q.2 ht, one_smul]
    · rw [middleCutoff_eq_zero (le_of_lt (not_le.1 ht)), zero_smul, smul_zero]

/-- A cut-off and a translation increase a norm by at most one plus the slope. -/
theorem norm_cut_shift_le {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ) {C : ℝ}
    (hC : ∀ t, |deriv χ t| ≤ C) (s : ℝ) (ξ : TR.StripSections d p) :
    ‖hW.cut hχ (hW.shift s ξ)‖ ≤ (1 + C) * ‖ξ‖ := by
  refine ((hW.cut hχ).le_of_opNorm_le (hW.norm_cut_le hχ hC) _).trans_eq ?_
  rw [hW.norm_shift]

/-- Two summands fixed by the cuts are near the cut summands of nearby vectors. -/
theorem norm_add_sub_le_of_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' g g' : E →L[ℝ] E} {a b x y : E} {C : ℝ} (ha : g (f a) = f a) (hb : g' (f' b) = f' b)
    (h₁ : ∀ v, ‖g (f v)‖ ≤ C * ‖v‖) (h₂ : ∀ v, ‖g' (f' v)‖ ≤ C * ‖v‖) :
    ‖(f a + f' b) - (g (f x) + g' (f' y))‖ ≤ C * (‖a - x‖ + ‖b - y‖) := by
  rw [← ha, ← hb, add_sub_add_comm, ← map_sub, ← map_sub, ← map_sub, ← map_sub, mul_add]
  exact norm_add_le_of_le (h₁ _) (h₂ _)

/-- Two sections cut off and moved far apart are near the spliced section. -/
theorem exists_norm_cut_sub_splicedSection_le (P₁ P₂ : GLUA.Piece hW) :
    ∃ C, ∀ R T, R + 3 ≤ T →
      ‖(hW.shift T (hW.cut (isCutoff_middleCutoff R) P₁.sol) +
          hW.shift (-T) (hW.cut (isCutoff_middleCutoff R) P₂.sol)) -
        GLUA.splicedSection P₁ P₂ T‖ ≤
      C * (‖hW.cut (isCutoff_middleCutoff R) P₁.sol - P₁.sol‖ +
        ‖hW.cut (isCutoff_middleCutoff R) P₂.sol - P₂.sol‖) := by
  obtain ⟨A₁, hA₁⟩ := GLUA.isCutoff_leftCutoff.exists_slope
  obtain ⟨A₂, hA₂⟩ := GLUA.isCutoff_rightCutoff.exists_slope
  refine ⟨max (1 + A₁) (1 + A₂), fun R T hT => ?_⟩
  have e₁ := cut_shift_cut (hW := hW) GLUA.isCutoff_leftCutoff (R := R) (s := T) P₁.sol fun t ht =>
    GLUA.leftCutoff_eq_one (by linarith [(abs_le.1 ht).2])
  have e₂ := cut_shift_cut (hW := hW) GLUA.isCutoff_rightCutoff (R := R) (s := -T) P₂.sol
    fun t ht => GLUA.rightCutoff_eq_one (by linarith [(abs_le.1 ht).1])
  exact norm_add_sub_le_of_fixed (f := hW.shift T) (f' := hW.shift (-T))
    (g := hW.cut GLUA.isCutoff_leftCutoff) (g' := hW.cut GLUA.isCutoff_rightCutoff) e₁ e₂
    (fun v => (norm_cut_shift_le _ hA₁ _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    fun v => (norm_cut_shift_le _ hA₂ _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Two cut sections moved far apart and added decay, with the sum of their values. -/
theorem isDecayingSection_shift_add {ρ A T : ℝ} {c₁ c₂ : TR.StripSections d p}
    (h₁ : IsDecayingSection ρ (CR.rep c₁)) (h₂ : IsDecayingSection ρ (CR.rep c₂))
    (v₁ : ∀ q ∈ HeegaardFloer.strip, A ≤ |q.2| → CR.rep c₁ q = 0)
    (v₂ : ∀ q ∈ HeegaardFloer.strip, A ≤ |q.2| → CR.rep c₂ q = 0) (hT : A ≤ T) (hT0 : 0 ≤ T) :
    IsDecayingSection ρ (CR.rep (hW.shift T c₁ + hW.shift (-T) c₂)) ∧
      ∀ q ∈ HeegaardFloer.strip, CR.rep (hW.shift T c₁ + hW.shift (-T) c₂) q =
        CR.rep c₁ (q + (0, T)) + CR.rep c₂ (q + (0, -T)) := by
  have hrep : ∀ q ∈ HeegaardFloer.strip, CR.rep (hW.shift T c₁ + hW.shift (-T) c₂) q =
      CR.rep c₁ (q + (0, T)) + CR.rep c₂ (q + (0, -T)) := fun q hq => by
    rw [map_add, Pi.add_apply, rep_shift hW T _ hq, rep_shift hW (-T) _ hq]
    simp [Prod.add_def]
  refine ⟨isDecayingSection_congr (isDecayingSection_add (isDecayingSection_comp_shift h₁ T)
    (isDecayingSection_comp_shift h₂ (-T)) fun q hq => ?_) hrep, hrep⟩
  by_cases hq0 : q.2 ≤ 0
  · refine .inr (v₂ _ ⟨by simpa using hq.1, mem_univ _⟩ ?_)
    simp only [Prod.snd_add]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · refine .inl (v₁ _ ⟨by simpa using hq.1, mem_univ _⟩ ?_)
    simp only [Prod.snd_add]
    rw [abs_of_nonneg (by linarith)]
    linarith

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' a'' : ↥(Tα ∩ Tβ)} {φ₁ : WhitneyClass Tα Tβ (a : X) a'}
  {φ₂ : WhitneyClass Tα Tβ (a' : X) a''}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}
  {P₁ P₂ : GLUA.Piece hW} {b₁ b₂ : StripBorder d}

/-- **The orientation in the spliced ball.**  Let the borders frame at every decaying section of a
controlled ball of their piece, and the glued border at those of a controlled ball of the spliced
equation.  Then for long necks the decaying sections near the spliced section have the product
of the orientations of the two pieces. -/
theorem exists_familySign_splicedSection (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hp' : p ≠ ⊤) (hL₁ : IsStraightJoining Tα Tβ L₁ S₁)
    (hL₂ : IsStraightJoining Tα Tβ L₂ S₂) (hLL : L₁ S₁ = L₂ (-S₂))
    (h : GLUB.IsJoinedChart Tα Tβ (a : X) a' a'' Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hJ : GLUA.IsJoined P₁ P₂ R')
    (hf₁ : IsDecayingSection ρ (CR.rep P₁.sol)) (hf₂ : IsDecayingSection ρ (CR.rep P₂.sol))
    (u₁ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ (a : X) a' u})
    (u₂ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ (a' : X) a'' u})
    (hu₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁.1 q = Φ₁ (q, CR.rep P₁.sol q))
    (hu₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂.1 q = Φ₂ (q, CR.rep P₂.sol q))
    (hφ₁ : Quot.mk _ u₁ = φ₁) (hφ₂ : Quot.mk _ u₂ = φ₂)
    (hm₁ : b₁.m = 0) (hm₂ : b₂.m = 0)
    (hQ₁ : ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ, EqOn ξ ξ' HeegaardFloer.strip → b₁.Q ξ = b₁.Q ξ')
    (hQ₂ : ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ, EqOn ξ ξ' HeegaardFloer.strip → b₂.Q ξ = b₂.Q ξ')
    (hfr₁ : ∀ {δ m M : ℝ} {ζ : TR.StripSections d p},
      GLUA.IsControlledBall hW.jets P₁.coeff P₁.functional P₁.sol δ m M → ζ ∈ ball P₁.sol δ →
      IsDecayingSection ρ (CR.rep ζ) → b₁.IsFraming
        (fieldOperator (Orientation.familyLead (memberRep Φ₁ L₁ (CR.rep ζ)) L₁)
          (memberRep Φ₁ L₁ (CR.rep ζ)).potential) (stripSections d) (stripTargets d) (stripForms d))
    (hfr₂ : ∀ {δ m M : ℝ} {ζ : TR.StripSections d p},
      GLUA.IsControlledBall hW.jets P₂.coeff P₂.functional P₂.sol δ m M → ζ ∈ ball P₂.sol δ →
      IsDecayingSection ρ (CR.rep ζ) → b₂.IsFraming
        (fieldOperator (Orientation.familyLead (memberRep Φ₂ L₂ (CR.rep ζ)) L₂)
          (memberRep Φ₂ L₂ (CR.rep ζ)).potential) (stripSections d) (stripTargets d) (stripForms d))
    (hfrT : ∀ {T δ m M : ℝ} {ζ : TR.StripSections d p}, R < T → |S₁| + |S₂| < T →
      GLUA.IsControlledBall hW.jets
        (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
        (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M →
      ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ → IsDecayingSection ρ (CR.rep ζ) →
      (gluedBorder b₁ b₂ T).IsFraming
        (fieldOperator
          (Orientation.familyLead
            (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) (CR.rep ζ))
            (glueJoining L₁ L₂ T))
          (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) (CR.rep ζ)).potential)
        (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ δ > 0, ∃ m > 0, ∃ M, ∀ᶠ T in atTop,
      GLUA.IsControlledBall hW.jets
        (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
        (GLUA.splicedFunctional P₁ P₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M ∧
      ∀ ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ, IsDecayingSection ρ (CR.rep ζ) →
        Orientation.familySign o (juxtapose φ₁ φ₂)
            (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) (CR.rep ζ))
            (glueJoining L₁ L₂ T) (gluedBorder b₁ b₂ T) =
          Orientation.familySign o φ₁ (memberRep Φ₁ L₁ (CR.rep P₁.sol)) L₁ b₁ *
            Orientation.familySign o φ₂ (memberRep Φ₂ L₂ (CR.rep P₂.sol)) L₂ b₂ := by
  obtain ⟨δ, hδ, m, hm, M, hball⟩ := GLUA.exists_isControlledBall_splicedSection hp' hJ
  obtain ⟨δ₁, hδ₁, m₁, -, M₁, hball₁⟩ := P₁.exists_isControlledBall_sol
  obtain ⟨δ₂, hδ₂, m₂, -, M₂, hball₂⟩ := P₂.exists_isControlledBall_sol
  obtain ⟨C, hC⟩ := exists_norm_cut_sub_splicedSection_le P₁ P₂
  have t₁ := tendsto_middleCutoff hW hp' P₁.sol
  have t₂ := tendsto_middleCutoff hW hp' P₂.sol
  have hlim : Tendsto (fun A => C * (‖hW.cut (isCutoff_middleCutoff A) P₁.sol - P₁.sol‖ +
      ‖hW.cut (isCutoff_middleCutoff A) P₂.sol - P₂.sol‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 t₁).add
      (tendsto_iff_norm_sub_tendsto_zero.1 t₂)).const_mul C
  obtain ⟨A, ⟨⟨hc₁b, hc₂b⟩, hclose⟩, hA⟩ := ((((t₁.eventually_mem (ball_mem_nhds _ hδ₁)).and
    (t₂.eventually_mem (ball_mem_nhds _ hδ₂))).and (hlim.eventually_lt_const hδ)).and
      (eventually_ge_atTop 0)).exists
  have hd₁ := isDecayingSection_cut (hW := hW) hf₁ A
  have hd₂ := isDecayingSection_cut (hW := hW) hf₂ A
  have hvan : ∀ ξ : TR.StripSections d p, ∀ q ∈ HeegaardFloer.strip, A + 1 ≤ |q.2| →
      CR.rep (hW.cut (isCutoff_middleCutoff A) ξ) q = 0 := fun ξ q hq hA => by
    rw [rep_cut hW _ _ hq, middleCutoff_eq_zero hA, zero_smul]
  have hover₁ : ∀ g, IsDecayingSection ρ g → (memberRep Φ₁ L₁ g).IsOver φ₁ := fun g hg =>
    hφ₁ ▸ hL₁.isOver_of_ball h.fst a.2 a'.2 hg hf₁.isBallSection u₁.2 hu₁
  have hover₂ : ∀ g, IsDecayingSection ρ g → (memberRep Φ₂ L₂ g).IsOver φ₂ := fun g hg =>
    hφ₂ ▸ hL₂.isOver_of_ball h.snd a'.2 a''.2 hg hf₂.isBallSection u₂.2 hu₂
  have s₁ := familySign_eq_of_mem_ball (o := o) hI hF hL₁ h.fst hover₁
    (fun ζ => hfr₁ hball₁) (mem_ball_self hδ₁) hc₁b hf₁ hd₁
  have s₂ := familySign_eq_of_mem_ball (o := o) hI hF hL₂ h.snd hover₂
    (fun ζ => hfr₂ hball₂) (mem_ball_self hδ₂) hc₂b hf₂ hd₂
  obtain ⟨T₁, hT₁⟩ := exists_familySign_glue_cut (o := o) hI hF hL₁ hL₂ hLL h
    (show 0 ≤ A + 1 by linarith) hd₁ hd₂ (hvan _) (hvan _) (hover₁ _ hd₁) (hover₂ _ hd₂) hm₁ hm₂
    hQ₁ hQ₂ (hfr₁ hball₁ hc₁b hd₁) (hfr₂ hball₂ hc₂b hd₂)
  refine ⟨δ, hδ, m, hm, M, ?_⟩
  filter_upwards [hball, eventually_ge_atTop T₁, eventually_ge_atTop (A + 3),
    eventually_gt_atTop R, eventually_gt_atTop (|S₁| + |S₂|)] with T hb hT hTA hTR hTS
  refine ⟨hb, fun ζ hζ hdec => ?_⟩
  obtain ⟨hd₀, hrep⟩ := isDecayingSection_shift_add (hW := hW) hd₁ hd₂ (hvan _) (hvan _)
    (show A + 1 ≤ T by linarith) (show 0 ≤ T by linarith)
  have hmem := mem_ball_iff_norm.2 ((hC A T hTA).trans_lt hclose)
  have hLT := isStraightJoining_glue hL₁ hL₂ hLL hTS
  have hD := h.isDiscChart_glue hTR
  have hoverT : ∀ g, IsDecayingSection ρ g →
      (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) g).IsOver (juxtapose φ₁ φ₂) := by
    intro g hg
    obtain ⟨v, hv, hvu⟩ :=
      GLUB.exists_whitneyDisk_of_isBallSection hD a.2 a''.2 hg.isBallSection
    rw [← hφ₁, ← hφ₂, ← h.mk_eq_juxtapose hTR a.2 a'.2 a''.2 hf₁.isBallSection hf₂.isBallSection
      hg.isBallSection (w := ⟨v, hv⟩) hu₁ hu₂ hvu]
    exact hLT.isOver hD hg hv hvu
  rw [familySign_eq_of_mem_ball hI hF hLT hD hoverT (fun ζ => hfrT hTR hTS hb) hmem hζ hd₀ hdec,
    hT₁ T hT _ hrep _ (hoverT _ hd₀) (hfrT hTR hTS hb hmem hd₀), s₁, s₂]

end FarFloer.Signs
