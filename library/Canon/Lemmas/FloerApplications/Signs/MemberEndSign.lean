/-
The direction of the solutions at an end that breaks off a disc.
-/
import Canon.Lemmas.FloerApplications.Signs.EvalPiece
import Canon.Lemmas.FloerApplications.Signs.SplicedDirection
import Canon.Lemmas.FloerApplications.Signs.ValueGrowth
import Canon.Lemmas.FloerAnalysis.GLUB.BrokenTimes

/-!
# The signs of the ends

An injective half line of members of a joining that breaks into a disc of the path of one end and a
member of index zero runs, far out, in one direction.  It is the product of the orientation of
the disc by a form that grows along it and that of the member, and on the other side the opposite
of that product.

## Main results

* `FarFloer.Signs.forall_isDirectedAt_disc_member`: the disc before the member.
* `FarFloer.Signs.forall_isDirectedAt_member_disc`: the disc after it.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (glueJoining gluedBorder noBorder)
open FloerAnalysis.GLUB (stripCurve splice IsSplicedAt)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' a'' : ↥(Tα ∩ Tβ)} {φ₁ : WhitneyClass Tα Tβ (a : X) a'}
  {φ₂ : WhitneyClass Tα Tβ (a' : X) a''} {χ : WhitneyClass Tα Tβ (a : X) a''}
  {P₁ P₂ : GLUA.Piece hW}
  {u₁ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ (a : X) a' u}}
  {u₂ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ (a' : X) a'' u}}
  {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {v T₀ : ℝ}

variable (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
  (hK : IsStraightJoining Tα Tβ K S) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hsmooth : ∀ τ : ℝ, ∀ w ∈ discs (fun t => K (t + τ)) Tα Tβ (a : X) a'' χ,
    IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧
      HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w (a : X) a'')
  (hC : GLUB.IsOrientingFamily (positiveCoordinates o p K χ))
  (h : GLUB.IsJoinedChart Tα Tβ (a : X) a' a'' Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
  (hJ : GLUA.IsJoined P₁ P₂ R')
  (hf₁ : IsDecayingSection ρ (CR.rep P₁.sol)) (hf₂ : IsDecayingSection ρ (CR.rep P₂.sol))
  (hu₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁.1 q = Φ₁ (q, CR.rep P₁.sol q))
  (hu₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂.1 q = Φ₂ (q, CR.rep P₂.sol q))
  (hφ₁ : Quot.mk _ u₁ = φ₁) (hφ₂ : Quot.mk _ u₂ = φ₂) (hχ : juxtapose φ₁ φ₂ = χ)
  (hp₀ : p₀ ∈ HeegaardFloer.strip) (hv : 0 < v)
  {γ : ℝ → discs K Tα Tβ (a : X) a'' χ} {l₀ : ℝ} (hc : ContinuousOn γ (Ioi l₀))
  (hi : InjOn γ (Ioi l₀))
include hI hF hK hp hp' hsmooth hC h hr hJ hf₁ hf₂ hu₁ hu₂ hφ₁ hφ₂ hχ hp₀ hv hc hi

/-- **The disc before the member.** -/
theorem forall_isDirectedAt_disc_member
    (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ (fun _ => K (-S)) r)
    (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ K r) (hrank : P₂.rank = 0)
    (hb : Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ₁ fun _ => K (-S)) P₁.sol w, ℓ (CR.rep w p₀)))
    (hder : HasDerivAt (fun h => coordinate Ψ₁ p₀ ℓ h u₁.1) v 0)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε
      (-(T₀ + l)) 0 (stripCurve id (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (positiveCoordinates o p K χ) γ
      (Orientation.familySign o φ₁ (memberRep Φ₁ (fun _ => K (-S)) (CR.rep P₁.sol))
          (fun _ => K (-S)) (evalBorder p₀ ℓ) *
        Orientation.familySign o φ₂ (memberRep Φ₂ K (CR.rep P₂.sol)) K (noBorder d)) l := by
  subst hχ
  have hL₁ : IsStraightJoining Tα Tβ (fun _ => K (-S)) 0 := hK.of_path ⟨-S, rfl⟩ 0
  obtain ⟨Q, hQc, hQs, e, he, hQe⟩ := exists_evalPiece hp hp' P₁ hp₀ ℓ
    (by rw [← fderiv_equation_sol P₁ hc₁]; exact hb)
  rw [← hQs] at hf₁ hu₁ ⊢
  rw [← hQc] at hc₁
  have hJ' : GLUA.IsJoined Q P₂ R' := hJ.congr hQc rfl hQs rfl
  have : Subsingleton (Fin P₂.rank → ℝ) := by rw [hrank]; infer_instance
  have he' : Function.Bijective fun z : (Fin Q.rank → ℝ) × (Fin P₂.rank → ℝ) => e z.1 :=
    ⟨fun x y hxy => Prod.ext (he.1 hxy) (Subsingleton.elim _ _), fun z =>
      (he.2 z).elim fun w hw => ⟨(w, 0), hw⟩⟩
  have heℓ : ∀ T w, (fun z : (Fin Q.rank → ℝ) × (Fin P₂.rank → ℝ) => e z.1)
      (GLUA.splicedFunctional Q P₂ T w) = ℓ (CR.rep w (p₀.1, p₀.2 - T)) := fun T w => by
    show e (Q.functional (hW.shift (-T) w)) = _
    rw [(hQe _).1, rep_shift hW _ _ hp₀, sub_eq_add_neg]
  have hfun : ∀ (T m' : ℝ) (w : StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m') →
        ‖GLUA.splicedFunctional Q P₂ T w‖ ≤ ‖ℓ‖ * m' := fun T m' w hw => by
    refine norm_prod_le_iff.2 ⟨(hQe (hW.shift (-T) w)).2.trans ?_, ?_⟩
    · rw [rep_shift hW _ _ hp₀, ← Real.norm_eq_abs]
      exact (ℓ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hw _ ⟨hp₀.1, mem_univ _⟩) (norm_nonneg _))
    · show ‖P₂.functional (hW.shift T w)‖ ≤ _
      rw [Subsingleton.elim (P₂.functional (hW.shift T w)) 0, norm_zero]
      exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hw p₀ hp₀))
  obtain ⟨δ, hδ, m, hm, M, hball⟩ := exists_familySign_splicedSection (o := o) (P₁ := Q)
    (P₂ := P₂) (b₁ := evalBorder p₀ ℓ) (b₂ := noBorder d) hI hF hp' hL₁ hK rfl h hJ' hf₁ hf₂ u₁
    u₂ hu₁ hu₂ hφ₁ hφ₂ rfl rfl
    (fun ξ ξ' hξ => funext fun _ => congrArg ℓ (hξ hp₀))
    (fun _ _ _ => funext fun i => i.elim0)
    (fun hb' hζ hd => isFraming_eval_of_mem_ball hF hL₁ hp hp' h.fst hc₁ hb' hp₀ he
      (fun w => (hQe w).1) hζ hd)
    (fun hb' hζ hd => isFraming_noBorder_of_mem_ball hF hK hp hp' h.snd hc₂ hb' hζ hd)
    (fun {T} _ _ _ _ hTR hTS hb' hζ hd => by
      rw [gluedBorder_evalBorder_noBorder]
      exact isFraming_eval_of_mem_ball hF (isStraightJoining_glue hL₁ hK rfl hTS) hp hp'
        (h.isDiscChart_glue hTR) (isFamilyCoefficients_glue h hTR hr hc₁ hc₂) hb'
        (p₀ := (p₀.1, p₀.2 - T)) ⟨hp₀.1, mem_univ _⟩ he' (heℓ T) hζ hd)
  obtain ⟨δ₁, hδ₁, m₁, -, M₁, hb₁⟩ := Q.exists_isControlledBall_sol
  obtain ⟨δ₂, hδ₂, m₂, -, M₂, hb₂⟩ := P₂.exists_isControlledBall_sol
  have h₁ := Orientation.familySign_eq_one_or (o := o) hI hF hL₁.toIsTamedJoining
    (hφ₁ ▸ hL₁.isOver h.fst hf₁ u₁.2 hu₁)
    (isFraming_eval_of_mem_ball hF hL₁ hp hp' h.fst hc₁ hb₁ hp₀ he (fun w => (hQe w).1)
      (mem_ball_self hδ₁) hf₁)
  have h₂ := Orientation.familySign_eq_one_or (o := o) hI hF hK.toIsTamedJoining
    (hφ₂ ▸ hK.isOver h.snd hf₂ u₂.2 hu₂)
    (isFraming_noBorder_of_mem_ball hF hK hp hp' h.snd hc₂ hb₂ (mem_ball_self hδ₂) hf₂)
  rw [← one_mul (Orientation.familySign o φ₁ _ _ _ * _)]
  refine forall_isDirectedAt_of_splices (τ := fun T => -T) hI hF hK hp hp' hsmooth hC hL₁ hK rfl
    ?_ h hr hc₁ hc₂ hJ' hf₁ hf₂ hu₁ hu₂ (q₀ := fun T => (p₀.1, p₀.2 - T))
    (fun T => ⟨hp₀.1, mem_univ _⟩) he' heℓ hfun ?_ ⟨δ, hδ, m, hm, M, ?_⟩ hc hi (.inl rfl) ?_ hl
  · filter_upwards [eventually_ge_atTop S] with T hT
    funext t
    simp only [glueJoining]
    split_ifs with ht
    · exact hK.eq_bot _ (by linarith)
    · rw [sub_eq_add_neg]
  · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] <;> simp
  · exact hball.mono fun T hT => ⟨hT.1, fun ζ hζ hd => by
      rw [← gluedBorder_evalBorder_noBorder]
      exact hT.2 ζ hζ hd⟩
  intro ε hε
  obtain ⟨η, hη, G, hclose⟩ := GLUB.exists_dist_splice_le
    (GLUB.hasLimits_stripCurve continuous_id u₁.2) (GLUB.hasLimits_stripCurve continuous_id u₂.2)
    (GLUB.continuous_stripCurve continuous_id _) (GLUB.continuous_stripCurve continuous_id _)
    (half_pos hε)
  obtain ⟨s, ⟨hs0, hsη⟩, ε', hε', hgrow⟩ := exists_forall_value_lt h.fst hp₀
    (by
      rw [hu₁ p₀ hp₀]
      exact (h.fst.left_inv _ (h.fst.subset_source
        (mk_mem_prod hp₀ (mem_ball_zero_iff.2 (hf₁.norm_lt hp₀))))).1)
    hv hder (k := 1) (.inl rfl) hη
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hsp (min (ε / 2) (ε' / 2)) (by positivity))
  filter_upwards [eventually_gt_atTop G, eventually_gt_atTop 0, eventually_gt_atTop p₀.2,
    eventually_gt_atTop (p₀.2 + s), eventually_gt_atTop ((L + T₀) / 2),
    eventually_gt_atTop ((l₀ + T₀) / 2)] with T hTG hT0 hTp hTs hTL hTl
  have hnear : ∀ u ∈ Icc (2 * T - T₀) (2 * T - T₀ + s), ∀ x t,
      dist (stripCurve id (translate (-T) (γ u).1) x t) (splice (stripCurve id u₁.1)
        (stripCurve id u₂.1) (-T - (u - (2 * T - T₀))) T x t) ≤ min (ε / 2) (ε' / 2) :=
    fun u hu x t => by
      have := ((hL u (by linarith [hu.1])).shift (-T)).2 x t
      rw [show -(T₀ + u) - -T = -T - (u - (2 * T - T₀)) by ring, zero_sub, neg_neg] at this
      simpa [stripCurve, GLUB.translate_stripPointIn] using this
  have hval : ∀ u ∈ Icc (2 * T - T₀) (2 * T - T₀ + s),
      coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (p₀.1, p₀.2 - T) ℓ (-T) (γ u).1 =
        ℓ (Ψ₁ (p₀, stripForm (translate (-T) (γ u).1) (p₀.1, p₀.2 - T))) ∧
      dist (stripForm (translate (-T) (γ u).1) (p₀.1, p₀.2 - T))
        (stripForm u₁.1 (p₀.1, p₀.2 + (u - (2 * T - T₀)))) < ε' := fun u hu => by
    refine ⟨by simp [coordinate, GLUB.glueTime, hTp.le], ?_⟩
    have := hnear u hu ⟨p₀.1, hp₀.1⟩ (p₀.2 - T)
    simp only [splice, stripCurve, id_eq, GLUB.apply_stripPointIn] at this
    rw [if_pos (by linarith [hu.2]), show p₀.2 - T - (-T - (u - (2 * T - T₀))) =
      p₀.2 + (u - (2 * T - T₀)) by ring] at this
    exact this.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε'))
  refine ⟨2 * T - T₀, by linarith, 2 * T - T₀ + s, by linarith, fun u hu x t => ?_, ?_⟩
  · refine (dist_triangle _ _ _).trans ((add_le_add ((hnear u hu x t).trans (min_le_left _ _))
      ((dist_comm _ _).trans_le (hclose (-T) T _ T (by linarith) ?_ (by simpa using hη.le)
        x t))).trans (by linarith))
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  obtain ⟨e₀, d₀⟩ := hval _ (left_mem_Icc.2 (by linarith))
  obtain ⟨e₁, d₁⟩ := hval _ (right_mem_Icc.2 (by linarith))
  rw [e₀, e₁]
  simpa using hgrow _ _ (by simpa using d₀) (by simpa using d₁)

/-- **The disc after the member.** -/
theorem forall_isDirectedAt_member_disc
    (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ K r)
    (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ (fun _ => K S) r) (hrank : P₁.rank = 0)
    (hb : Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ₂ fun _ => K S) P₂.sol w, ℓ (CR.rep w p₀)))
    (hder : HasDerivAt (fun h => coordinate Ψ₂ p₀ ℓ h u₂.1) v 0)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε
      0 (T₀ + l) (stripCurve id (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (positiveCoordinates o p K χ) γ
      (-(Orientation.familySign o φ₁ (memberRep Φ₁ K (CR.rep P₁.sol)) K (noBorder d) *
        Orientation.familySign o φ₂ (memberRep Φ₂ (fun _ => K S) (CR.rep P₂.sol)) (fun _ => K S)
          (evalBorder p₀ ℓ))) l := by
  subst hχ
  have hL₂ : IsStraightJoining Tα Tβ (fun _ => K S) 0 := hK.of_path ⟨S, rfl⟩ 0
  obtain ⟨Q, hQc, hQs, e, he, hQe⟩ := exists_evalPiece hp hp' P₂ hp₀ ℓ
    (by rw [← fderiv_equation_sol P₂ hc₂]; exact hb)
  rw [← hQs] at hf₂ hu₂ ⊢
  rw [← hQc] at hc₂
  have hJ' : GLUA.IsJoined P₁ Q R' := hJ.congr rfl hQc rfl hQs
  have : Subsingleton (Fin P₁.rank → ℝ) := by rw [hrank]; infer_instance
  have he' : Function.Bijective fun z : (Fin P₁.rank → ℝ) × (Fin Q.rank → ℝ) => e z.2 :=
    ⟨fun x y hxy => Prod.ext (Subsingleton.elim _ _) (he.1 hxy), fun z =>
      (he.2 z).elim fun w hw => ⟨(0, w), hw⟩⟩
  have heℓ : ∀ T w, (fun z : (Fin P₁.rank → ℝ) × (Fin Q.rank → ℝ) => e z.2)
      (GLUA.splicedFunctional P₁ Q T w) = ℓ (CR.rep w (p₀.1, p₀.2 + T)) := fun T w => by
    show e (Q.functional (hW.shift T w)) = _
    rw [(hQe _).1, rep_shift hW _ _ hp₀]
  have hfun : ∀ (T m' : ℝ) (w : StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m') →
        ‖GLUA.splicedFunctional P₁ Q T w‖ ≤ ‖ℓ‖ * m' := fun T m' w hw => by
    refine norm_prod_le_iff.2 ⟨?_, (hQe (hW.shift T w)).2.trans ?_⟩
    · show ‖P₁.functional (hW.shift (-T) w)‖ ≤ _
      rw [Subsingleton.elim (P₁.functional (hW.shift (-T) w)) 0, norm_zero]
      exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hw p₀ hp₀))
    · rw [rep_shift hW _ _ hp₀, ← Real.norm_eq_abs]
      exact (ℓ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hw _ ⟨hp₀.1, mem_univ _⟩) (norm_nonneg _))
  obtain ⟨δ, hδ, m, hm, M, hball⟩ := exists_familySign_splicedSection (o := o) (P₁ := P₁)
    (P₂ := Q) (b₁ := noBorder d) (b₂ := evalBorder p₀ ℓ) hI hF hp' hK hL₂ rfl h hJ' hf₁ hf₂ u₁
    u₂ hu₁ hu₂ hφ₁ hφ₂ rfl rfl
    (fun _ _ _ => funext fun i => i.elim0)
    (fun ξ ξ' hξ => funext fun _ => congrArg ℓ (hξ hp₀))
    (fun hb' hζ hd => isFraming_noBorder_of_mem_ball hF hK hp hp' h.fst hc₁ hb' hζ hd)
    (fun hb' hζ hd => isFraming_eval_of_mem_ball hF hL₂ hp hp' h.snd hc₂ hb' hp₀ he
      (fun w => (hQe w).1) hζ hd)
    (fun {T} _ _ _ _ hTR hTS hb' hζ hd => by
      rw [gluedBorder_noBorder_evalBorder]
      exact isFraming_eval_of_mem_ball hF (isStraightJoining_glue hK hL₂ rfl hTS) hp hp'
        (h.isDiscChart_glue hTR) (isFamilyCoefficients_glue h hTR hr hc₁ hc₂) hb'
        (p₀ := (p₀.1, p₀.2 + T)) ⟨hp₀.1, mem_univ _⟩ he' (heℓ T) hζ hd)
  obtain ⟨δ₁, hδ₁, m₁, -, M₁, hb₁⟩ := P₁.exists_isControlledBall_sol
  obtain ⟨δ₂, hδ₂, m₂, -, M₂, hb₂⟩ := Q.exists_isControlledBall_sol
  have h₁ := Orientation.familySign_eq_one_or (o := o) hI hF hK.toIsTamedJoining
    (hφ₁ ▸ hK.isOver h.fst hf₁ u₁.2 hu₁)
    (isFraming_noBorder_of_mem_ball hF hK hp hp' h.fst hc₁ hb₁ (mem_ball_self hδ₁) hf₁)
  have h₂ := Orientation.familySign_eq_one_or (o := o) hI hF hL₂.toIsTamedJoining
    (hφ₂ ▸ hL₂.isOver h.snd hf₂ u₂.2 hu₂)
    (isFraming_eval_of_mem_ball hF hL₂ hp hp' h.snd hc₂ hb₂ hp₀ he (fun w => (hQe w).1)
      (mem_ball_self hδ₂) hf₂)
  rw [← neg_one_mul (Orientation.familySign o φ₁ _ _ _ * _)]
  refine forall_isDirectedAt_of_splices (τ := fun T => T) hI hF hK hp hp' hsmooth hC hK hL₂ rfl
    ?_ h hr hc₁ hc₂ hJ' hf₁ hf₂ hu₁ hu₂ (q₀ := fun T => (p₀.1, p₀.2 + T))
    (fun T => ⟨hp₀.1, mem_univ _⟩) he' heℓ hfun ?_ ⟨δ, hδ, m, hm, M, ?_⟩ hc hi (.inr rfl) ?_ hl
  · filter_upwards [eventually_ge_atTop S] with T hT
    funext t
    simp only [glueJoining]
    split_ifs with ht
    · rfl
    · exact hK.eq_top _ (by linarith)
  · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] <;> simp
  · exact hball.mono fun T hT => ⟨hT.1, fun ζ hζ hd => by
      rw [← gluedBorder_noBorder_evalBorder]
      exact hT.2 ζ hζ hd⟩
  intro ε hε
  obtain ⟨η, hη, G, hclose⟩ := GLUB.exists_dist_splice_le
    (GLUB.hasLimits_stripCurve continuous_id u₁.2) (GLUB.hasLimits_stripCurve continuous_id u₂.2)
    (GLUB.continuous_stripCurve continuous_id _) (GLUB.continuous_stripCurve continuous_id _)
    (half_pos hε)
  obtain ⟨s, ⟨hs0, hsη⟩, ε', hε', hgrow⟩ := exists_forall_value_lt h.snd hp₀
    (by
      rw [hu₂ p₀ hp₀]
      exact (h.snd.left_inv _ (h.snd.subset_source
        (mk_mem_prod hp₀ (mem_ball_zero_iff.2 (hf₂.norm_lt hp₀))))).1)
    hv hder (k := -1) (.inr rfl) hη
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hsp (min (ε / 2) (ε' / 2)) (by positivity))
  filter_upwards [eventually_gt_atTop G, eventually_gt_atTop 0, eventually_gt_atTop (-p₀.2),
    eventually_gt_atTop (-p₀.2 + s), eventually_gt_atTop ((L + T₀) / 2),
    eventually_gt_atTop ((l₀ + T₀) / 2)] with T hTG hT0 hTp hTs hTL hTl
  have hnear : ∀ u ∈ Icc (2 * T - T₀) (2 * T - T₀ + s), ∀ x t,
      dist (stripCurve id (translate T (γ u).1) x t) (splice (stripCurve id u₁.1)
        (stripCurve id u₂.1) (-T) (T + (u - (2 * T - T₀))) x t) ≤ min (ε / 2) (ε' / 2) :=
    fun u hu x t => by
      have := ((hL u (by linarith [hu.1])).shift T).2 x t
      rw [show T₀ + u - T = T + (u - (2 * T - T₀)) by ring, zero_sub] at this
      simpa [stripCurve, GLUB.translate_stripPointIn] using this
  have hval : ∀ u ∈ Icc (2 * T - T₀) (2 * T - T₀ + s),
      coordinate (GLUB.glueTime T Ψ₁ Ψ₂) (p₀.1, p₀.2 + T) ℓ T (γ u).1 =
        ℓ (Ψ₂ (p₀, stripForm (translate T (γ u).1) (p₀.1, p₀.2 + T))) ∧
      dist (stripForm (translate T (γ u).1) (p₀.1, p₀.2 + T))
        (stripForm u₂.1 (p₀.1, p₀.2 + -1 * (u - (2 * T - T₀)))) < ε' := fun u hu => by
    refine ⟨by simp [coordinate, GLUB.glueTime, show ¬ p₀.2 + T ≤ 0 by linarith], ?_⟩
    have := hnear u hu ⟨p₀.1, hp₀.1⟩ (p₀.2 + T)
    simp only [splice, stripCurve, id_eq, GLUB.apply_stripPointIn] at this
    rw [if_neg (by linarith [hu.1, hu.2]), show p₀.2 + T - (T + (u - (2 * T - T₀))) =
      p₀.2 + -1 * (u - (2 * T - T₀)) by ring] at this
    exact this.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε'))
  refine ⟨2 * T - T₀, by linarith, 2 * T - T₀ + s, by linarith, fun u hu x t => ?_, ?_⟩
  · refine (dist_triangle _ _ _).trans ((add_le_add ((hnear u hu x t).trans (min_le_left _ _))
      ((dist_comm _ _).trans_le (hclose (-T) T (-T) _ (by linarith) (by simpa using hη.le) ?_
        x t))).trans (by linarith))
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  obtain ⟨e₀, d₀⟩ := hval _ (left_mem_Icc.2 (by linarith))
  obtain ⟨e₁, d₁⟩ := hval _ (right_mem_Icc.2 (by linarith))
  rw [e₀, e₁]
  simpa using hgrow _ _ (by simpa using d₀) (by simpa using d₁)

end FarFloer.Signs
