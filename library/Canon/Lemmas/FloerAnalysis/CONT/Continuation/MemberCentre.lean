/-
Gluing a disc of a path and a solution of a joining family, with the centre of the disc.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberPiece
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.SplicedMember
import Canon.Lemmas.FloerAnalysis.GLUA.GluedExistence
import Canon.Lemmas.FloerAnalysis.GLUA.PairPieces
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedClose
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# The solutions near a disc and a solution

A piece of a disc of `J₀` with its centre functional and a piece without normalisations of a
solution of a family `K` that joins `J₀` to `J₁` are glued in joined charts.  For every long time
`T` there is exactly one solution of `K` that is uniformly near the disc moved to `-T` followed by
the solution, and at which the centre of the disc vanishes at `-T`; the same holds on the side of
`J₁`.  This is what the ends of the solutions of index one need at a pair.

## Main results

* `FloerAnalysis.Continuation.exists_disc_near_splice`: existence, with the normalisations.
* `FloerAnalysis.Continuation.exists_forall_eq_of_near_splice`: uniqueness.
* `FloerAnalysis.Continuation.exists_centre_disc_member`,
  `FloerAnalysis.Continuation.exists_centre_member_disc`: gluing at a pair, on either side.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip EndomorphismPath IsWhitneyDisk WhitneyClass)

noncomputable section

namespace FloerAnalysis.Continuation

open GLUB (stripPointIn apply_stripPointIn translate_stripPointIn stripCurve IsSplicedAt IsCentre
  glueTime)

section Centre

variable {X : Type*} [MetricSpace X] {S : Set C(closedBall (0 : ℂ) 1, X)}
  {f₁ f₂ : Icc (0 : ℝ) 1 → ℝ → X} {pick : ℝ → ℝ → ℝ}
  {Φc : ↥(univ : Set C(closedBall (0 : ℂ) 1, X)) → ℝ → ℝ}

/-- A centre functional of all maps is one on every space of maps. -/
theorem centre_restrict
    (h : IsCentre (fun (v : (univ : Set C(closedBall (0 : ℂ) 1, X))) s t =>
      v.1 (stripPointIn s t)) f₁ f₂ pick Φc) :
    Continuous (fun z : S × ℝ => Φc ⟨z.1.1, mem_univ _⟩ z.2) ∧
      ∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : S) (a b : ℝ),
        IsSplicedAt f₁ f₂ ε a b (stripCurve id u.1) →
          ∃ t, |t - pick a b| ≤ η ∧ Φc ⟨u.1, mem_univ _⟩ t = 0 ∧
            ∀ t', |t' - pick a b| ≤ δ → Φc ⟨u.1, mem_univ _⟩ t' = 0 → t' = t := by
  refine ⟨h.continuous.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk
    fun _ => mem_univ _).prodMk continuous_snd), ?_⟩
  obtain ⟨δ, hδ, hu⟩ := h.exists_unique
  exact ⟨δ, hδ, fun η hη => (hu η hη).imp fun ε hε =>
    ⟨hε.1, fun u a b hab => hε.2 ⟨u.1, mem_univ _⟩ a b hab⟩⟩

/-- The centre of a translate is the moved centre. -/
theorem centre_translate
    (h : IsCentre (fun (v : (univ : Set C(closedBall (0 : ℂ) 1, X))) s t =>
      v.1 (stripPointIn s t)) f₁ f₂ pick Φc) (τ : ℝ) (v : C(closedBall (0 : ℂ) 1, X)) (t : ℝ) :
    Φc ⟨translate τ v, mem_univ _⟩ t = Φc ⟨v, mem_univ _⟩ (t + τ) :=
  h.shift ⟨v, mem_univ _⟩ ⟨translate τ v, mem_univ _⟩ τ
    (fun s t => translate_stripPointIn τ v s t) t

/-- Closeness to a splice moves with the translations. -/
theorem dist_splice_translate_iff {v : C(closedBall (0 : ℂ) 1, X)} {a b τ ε : ℝ} :
    (∀ s t, dist (stripCurve id (translate τ v) s t) (GLUB.splice f₁ f₂ a b s t) ≤ ε) ↔
      ∀ s t, dist (stripCurve id v s t) (GLUB.splice f₁ f₂ (a + τ) (b + τ) s t) ≤ ε := by
  have key : ∀ s t, stripCurve id (translate τ v) s t = stripCurve id v s (t + τ) ∧
      GLUB.splice f₁ f₂ a b s t = GLUB.splice f₁ f₂ (a + τ) (b + τ) s (t + τ) := fun s t =>
    ⟨translate_stripPointIn τ v s t, by simp [← GLUB.splice_sub f₁ f₂ (a + τ) (b + τ) τ s t]⟩
  refine ⟨fun h s t => ?_, fun h s t => ?_⟩
  · have h' := h s (t - τ)
    rw [(key s (t - τ)).1, (key s (t - τ)).2, sub_add_cancel] at h'
    exact h'
  · rw [(key s t).1, (key s t).2]
    exact h s (t + τ)

omit [MetricSpace X] in
/-- A translation of maps is injective. -/
theorem eq_of_translate_eq [TopologicalSpace X] [T2Space X] {τ : ℝ}
    {v v' : C(closedBall (0 : ℂ) 1, X)} (h : translate τ v = translate τ v') : v = v' :=
  GLUB.eq_of_forall_stripPointIn fun s t => by
    have h' := DFunLike.congr_fun h (stripPointIn s (t - τ))
    rwa [translate_stripPointIn, translate_stripPointIn, sub_add_cancel] at h'

end Centre

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Tα Tβ : Set X} {x y z : X}
  {K L₁ L₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T₀ : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
  {P₁ P₂ : GLUA.Piece hW} {τ : ℝ → ℝ}
  {u₁ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
  {u₂ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z u}}
  {χ : WhitneyClass Tα Tβ x z}

/-- **Existence.**  For every long neck a disc of the family, moved, is uniformly near the splice
of the two pieces, and its increment over the spliced section has both normalisations. -/
theorem exists_disc_near_splice (hp : 2 < p) (hp' : p ≠ ⊤) (hK : IsPathJoining K J₀ J₁ T₀)
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ L₁ r) (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ L₂ r)
    (hsplit : ∀ T, T₀ ≤ T → (∀ t ≤ 0, K (t + τ T) = L₁ (t + T)) ∧
      ∀ t, 0 < t → K (t + τ T) = L₂ (t - T))
    (hjoin : GLUA.IsJoined P₁ P₂ R')
    (hn₁ : ∀ q ∈ strip, (q, stripForm u₁.1 q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁.1 q)‖ ≤ r / 2)
    (hn₂ : ∀ q ∈ strip, (q, stripForm u₂.1 q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂.1 q)‖ ≤ r / 2)
    (hsol₁ : EqOn (CR.rep P₁.sol) (fun q => Ψ₁ (q, stripForm u₁.1 q)) strip)
    (hsol₂ : EqOn (CR.rep P₂.sol) (fun q => Ψ₂ (q, stripForm u₂.1 q)) strip)
    (hχ : χ = juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁ : ℝ, ∀ T > T₁, ∃ v ∈ discs K Tα Tβ x z χ, ∃ η : TR.StripSections d p,
      P₁.functional (hW.shift (-T) η) = 0 ∧ P₂.functional (hW.shift T η) = 0 ∧
      EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + η))
        (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm (translate (τ T) v) q)) strip ∧
      ∀ s t, dist (stripCurve id (translate (τ T) v) s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε := by
  obtain ⟨m₀, -, η, hη, hev⟩ := GLUA.exists_spliced_zero_of_pieces
    GLUA.restrict_strip_eq_prod hp' hjoin
  have hr0 : 0 < r := hc₁.radius_eq ▸ P₁.coeff.radius_pos
  have hb₁ : ∀ q ∈ strip, ‖CR.rep P₁.sol q‖ ≤ r / 2 := fun q hq => hsol₁ hq ▸ (hn₁ q hq).2
  have hb₂ : ∀ q ∈ strip, ‖CR.rep P₂.sol q‖ ≤ r / 2 := fun q hq => hsol₂ hq ▸ (hn₂ q hq).2
  have hf₁ : ∀ q ∈ strip, stripForm u₁.1 q = Φ₁ (q, CR.rep P₁.sol q) := fun q hq => by
    rw [hsol₁ hq]; exact ((h.fst.right_inv _ (hn₁ q hq).1).2).symm
  have hf₂ : ∀ q ∈ strip, stripForm u₂.1 q = Φ₂ (q, CR.rep P₂.sol q) := fun q hq => by
    rw [hsol₂ hq]; exact ((h.snd.right_inv _ (hn₂ q hq).1).2).symm
  obtain ⟨m, hm, T₁, hclose⟩ := GLUA.exists_dist_glue_splice_le h (r := r / 2) (by linarith)
    (f₁ := stripCurve id u₁.1) (f₂ := stripCurve id u₂.1) hb₁ hb₂
    (fun δ hδ => (TR.exists_norm_rep_le_of_large hp hp' P₁.sol hδ).imp fun T hT q hq hqT =>
      hT q hq (hqT.trans (le_abs_self _)))
    (fun δ hδ => (TR.exists_norm_rep_le_of_large hp hp' P₂.sol hδ).imp fun T hT q hq hqT =>
      hT q hq (by linarith [neg_le_abs q.2]))
    (fun s t => (apply_stripPointIn u₁.1 s t).trans (hf₁ _ ⟨s.2, mem_univ _⟩))
    (fun s t => (apply_stripPointIn u₂.1 s t).trans (hf₂ _ ⟨s.2, mem_univ _⟩)) hε
  obtain ⟨C, -, hC⟩ := TR.exists_norm_rep_le (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) hp hp'
  have hsmall : ∀ᶠ T in atTop, C * ‖η T‖ ≤ min m (r / 2) := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hη).const_mul C
    rw [mul_zero] at this
    exact this.eventually_le_const (lt_min hm (half_pos hr0))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hev.and hsmall)
  refine ⟨max (max T₁ T₂) (max R T₀), fun T hT => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hT
  obtain ⟨⟨hT₁, hT₂'⟩, hTR, hTK⟩ := hT
  obtain ⟨⟨⟨hop, hl₁, hl₂, -⟩, -⟩, hηs⟩ := hT₂ T hT₂'.le
  set ζ := GLUA.splicedSection P₁ P₂ T + η T with hζ
  have hηb : ∀ q ∈ strip, ‖CR.rep (η T) q‖ ≤ min m (r / 2) := fun q hq => (hC (η T) q hq).trans hηs
  have hrep : ∀ q ∈ strip, CR.rep ζ q =
      GLUA.preSection T (CR.rep P₁.sol) (CR.rep P₂.sol) q + CR.rep (η T) q := fun q hq => by
    rw [hζ, map_add, Pi.add_apply, GLUB.rep_splicedSection P₁ P₂ T hq]
  have hζb : ∀ q, ‖CR.rep ζ q‖ ≤ r := fun q => by
    by_cases hq : q ∈ strip
    · have hmem : ∀ c : ℝ, q + (0, c) ∈ strip := fun c => ⟨by simpa using hq.1, mem_univ _⟩
      have hpre : ‖GLUA.preSection T (CR.rep P₁.sol) (CR.rep P₂.sol) q‖ ≤ r / 2 := by
        rcases le_total q.2 0 with h0 | h0
        · exact ((GLUA.norm_preSection_sub_le T q).1 h0).1.trans (hb₁ _ (hmem T))
        · exact ((GLUA.norm_preSection_sub_le T q).2 h0).1.trans (hb₂ _ (hmem (-T)))
      rw [hrep q hq]
      exact (norm_add_le _ _).trans (by linarith [(hηb q hq).trans (min_le_right m (r / 2))])
    · rw [CR.rep_of_notMem ζ hq, norm_zero]
      exact hr0.le
  have hball : ∀ {P : GLUA.Piece hW}, (∀ q ∈ strip, ‖CR.rep P.sol q‖ ≤ r / 2) →
      GLUB.IsBallSection ρ (CR.rep P.sol) := fun hP =>
    GLUA.isBallSection_rep hp hp' _ fun q hq => by linarith [hP q hq]
  obtain ⟨h₁, h₂⟩ := hsplit T hTK.le
  obtain ⟨v, hv, hform⟩ := exists_disc_of_spliced_zero hp hp' hK h hTR hr hc₁ hc₂ h₁ h₂ hx hy hz
    (hball hb₁) (hball hb₂) hf₁ hf₂ hζb hop
  have hw : ∀ q ∈ strip, stripForm (translate (τ T) v) q = glueTime T Φ₁ Φ₂ (q, CR.rep ζ q) :=
    fun q hq => by
      rw [stripForm_translate _ _ hq, hform (q.1, q.2 + τ T) ⟨hq.1, mem_univ _⟩]
      simp
  refine ⟨v, hχ ▸ hv, η T, hl₁, hl₂, fun q hq => ?_, fun s t => ?_⟩
  · have hD := h.isDiscChart_glue hTR
    show CR.rep ζ q = glueTime T Ψ₁ Ψ₂ (q, stripForm (translate (τ T) v) q)
    rw [hw q hq]
    exact ((hD.left_inv (q, _)
      (hD.subset_source ⟨hq, mem_ball_zero_iff.2 ((hζb q).trans_lt hr)⟩)).2).symm
  · have hst : (((s : ℝ), t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
    have := (hclose T hT₁ (CR.rep (η T)) (fun q hq => (hηb q hq).trans (min_le_left _ _)) s t).2
    rw [← hrep _ hst, ← hw _ hst] at this
    rwa [stripCurve, id_eq, apply_stripPointIn]

/-- **Uniqueness.**  At a long neck two discs of the family that, moved, are uniformly near the
splice and whose increments there have both normalisations are equal. -/
theorem exists_forall_eq_of_near_splice (hp : 2 < p) (hp' : p ≠ ⊤)
    (hK : IsPathJoining K J₀ J₁ T₀)
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ L₁ r) (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ L₂ r)
    (hsplit : ∀ T, T₀ ≤ T → (∀ t ≤ 0, K (t + τ T) = L₁ (t + T)) ∧
      ∀ t, 0 < t → K (t + τ T) = L₂ (t - T))
    (hjoin : GLUA.IsJoined P₁ P₂ R')
    (hn₁ : ∀ q ∈ strip, (q, stripForm u₁.1 q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁.1 q)‖ ≤ r / 2)
    (hn₂ : ∀ q ∈ strip, (q, stripForm u₂.1 q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂.1 q)‖ ≤ r / 2)
    (hsol₁ : EqOn (CR.rep P₁.sol) (fun q => Ψ₁ (q, stripForm u₁.1 q)) strip)
    (hsol₂ : EqOn (CR.rep P₂.sol) (fun q => Ψ₂ (q, stripForm u₂.1 q)) strip)
    (hsmooth : ∀ c, ∀ w ∈ discs (fun t => K (t + c)) Tα Tβ x z χ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x z) :
    ∃ ε > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∀ v ∈ discs K Tα Tβ x z χ, ∀ v' ∈ discs K Tα Tβ x z χ,
      (∀ s t, dist (stripCurve id (translate (τ T) v) s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε) →
      (∀ η : TR.StripSections d p, EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + η))
          (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm (translate (τ T) v) q)) strip →
        P₁.functional (hW.shift (-T) η) = 0 ∧ P₂.functional (hW.shift T η) = 0) →
      (∀ s t, dist (stripCurve id (translate (τ T) v') s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε) →
      (∀ η : TR.StripSections d p, EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + η))
          (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm (translate (τ T) v') q)) strip →
        P₁.functional (hW.shift (-T) η) = 0 ∧ P₂.functional (hW.shift T η) = 0) →
      v = v' := by
  obtain ⟨m, hm, η, -, hev⟩ := GLUA.exists_spliced_zero_of_pieces
    GLUA.restrict_strip_eq_prod hp' hjoin
  have hr0 : 0 < r := hc₁.radius_eq ▸ P₁.coeff.radius_pos
  have hb₁ : ∀ q ∈ strip, ‖CR.rep P₁.sol q‖ ≤ r / 2 := fun q hq => hsol₁ hq ▸ (hn₁ q hq).2
  have hb₂ : ∀ q ∈ strip, ‖CR.rep P₂.sol q‖ ≤ r / 2 := fun q hq => hsol₂ hq ▸ (hn₂ q hq).2
  obtain ⟨ε, hε, T₁, hnear⟩ := GLUA.exists_dist_preSection_le h
    (f₁ := stripCurve id u₁.1) (f₂ := stripCurve id u₂.1) (show r / 2 < ρ by linarith) hb₁ hb₂
    (fun δ hδ => (TR.exists_norm_rep_le_of_large hp hp' P₁.sol hδ).imp fun T hT q hq hqT =>
      hT q hq (hqT.trans (le_abs_self _)))
    (fun δ hδ => (TR.exists_norm_rep_le_of_large hp hp' P₂.sol hδ).imp fun T hT q hq hqT =>
      hT q hq (by linarith [neg_le_abs q.2]))
    (fun s t => by
      have hq : (((s : ℝ), t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
      rw [hsol₁ hq, (h.fst.right_inv _ (hn₁ _ hq).1).2]
      exact apply_stripPointIn u₁.1 s t)
    (fun s t => by
      have hq : (((s : ℝ), t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
      rw [hsol₂ hq, (h.snd.right_inv _ (hn₂ _ hq).1).2]
      exact apply_stripPointIn u₂.1 s t)
    (lt_min hm (half_pos hr0))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hev
  refine ⟨ε, hε, max (max T₁ T₂) (max R T₀), fun T hT v hv v' hv' hd hN hd' hN' => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hT
  obtain ⟨⟨hT₁, hT₂'⟩, hTR, hTK⟩ := hT
  obtain ⟨-, huniq⟩ := hT₂ T hT₂'.le
  obtain ⟨h₁, h₂⟩ := hsplit T hTK.le
  have key : ∀ v ∈ discs K Tα Tβ x z χ,
      (∀ s t, dist (stripCurve id (translate (τ T) v) s t)
        (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-T) T s t) ≤ ε) →
      (∀ η : TR.StripSections d p, EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + η))
          (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm (translate (τ T) v) q)) strip →
        P₁.functional (hW.shift (-T) η) = 0 ∧ P₂.functional (hW.shift T η) = 0) →
      ∀ q ∈ strip, stripForm (translate (τ T) v) q =
        glueTime T Φ₁ Φ₂ (q, CR.rep (GLUA.splicedSection P₁ P₂ T + η T) q) := by
    intro v hv hd hN
    have hw := translate_mem_discs hK hv (τ T)
    set w := translate (τ T) v
    obtain ⟨hsm, hends⟩ := hsmooth (τ T) w hw
    have hk : ∀ q ∈ strip, (q, stripForm w q) ∈ GLUB.glueSet T R W₁ W₂ ∧
        glueTime T Φ₁ Φ₂ (q, glueTime T Ψ₁ Ψ₂ (q, stripForm w q)) = stripForm w q ∧
        ‖glueTime T Ψ₁ Ψ₂ (q, stripForm w q) -
          CR.rep (GLUA.splicedSection P₁ P₂ T) q‖ ≤ min m (r / 2) := fun q hq => by
      have h' := hnear T hT₁ (stripCurve id w) hd ⟨q.1, hq.1⟩ q.2
      rw [GLUB.rep_splicedSection P₁ P₂ T hq]
      simpa only [stripCurve, id_eq, apply_stripPointIn, Prod.mk.eta] using h'
    obtain ⟨ξ, hξ, hop⟩ := exists_spliced_zero_of_disc (hW := hW) hK h hTR hr hc₁ hc₂ h₁ h₂ hw
      (TR.contMDiffOn_stripForm_of_smooth hsm) hends fun q hq => ⟨(hk q hq).1, by
        have hpre : ‖CR.rep (GLUA.splicedSection P₁ P₂ T) q‖ ≤ r / 2 := by
          rw [GLUB.rep_splicedSection P₁ P₂ T hq]
          rcases le_total q.2 0 with h0 | h0
          · exact ((GLUA.norm_preSection_sub_le T q).1 h0).1.trans
              (hb₁ _ ⟨by simpa using hq.1, mem_univ _⟩)
          · exact ((GLUA.norm_preSection_sub_le T q).2 h0).1.trans
              (hb₂ _ ⟨by simpa using hq.1, mem_univ _⟩)
        linarith [norm_le_norm_add_norm_sub' (glueTime T Ψ₁ Ψ₂ (q, stripForm w q))
          (CR.rep (GLUA.splicedSection P₁ P₂ T) q), (hk q hq).2.2, min_le_right m (r / 2)]⟩
    have hadd : GLUA.splicedSection P₁ P₂ T + (ξ - GLUA.splicedSection P₁ P₂ T) = ξ :=
      add_sub_cancel _ _
    have hrep : EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T + (ξ - GLUA.splicedSection P₁ P₂ T)))
        (fun q => glueTime T Ψ₁ Ψ₂ (q, stripForm w q)) strip := hadd.symm ▸ fun q hq => hξ q hq
    obtain ⟨hl₁, hl₂⟩ := hN (ξ - GLUA.splicedSection P₁ P₂ T) hrep
    have hη : ξ - GLUA.splicedSection P₁ P₂ T = η T := by
      refine huniq _ (hadd.symm ▸ hop) hl₁ hl₂ ?_
      filter_upwards [hW.coeFn_jets (ξ - GLUA.splicedSection P₁ P₂ T),
        CR.rep_ae_eq (ξ - GLUA.splicedSection P₁ P₂ T), ae_restrict_mem CR.measurableSet_strip]
        with q hj h' hq
      rw [show hW.jets.val (ξ - GLUA.splicedSection P₁ P₂ T) q =
        CR.rep (ξ - GLUA.splicedSection P₁ P₂ T) q from hj.1.trans h', map_sub, Pi.sub_apply,
        hξ q hq]
      exact (hk q hq).2.2.trans (min_le_left _ _)
    intro q hq
    rw [← hη, hrep hq]
    exact ((hk q hq).2.1).symm
  refine eq_of_translate_eq (τ := τ T) (GLUB.eq_of_forall_stripPointIn fun s t => ?_)
  rw [apply_stripPointIn, apply_stripPointIn, key v hv hd hN _ ⟨s.2, mem_univ _⟩,
    key v' hv' hd' hN' _ ⟨s.2, mem_univ _⟩]

variable {Φc : ↥(univ : Set C(closedBall (0 : ℂ) 1, X)) → ℝ → ℝ}

/-- **A disc of `J₀` and a solution.**  A centre functional of the disc has near every splice
with the solution at time zero exactly one zero, and for every large `T` exactly one solution is
near the splice at `(-T, 0)` with a zero at `-T`. -/
theorem exists_centre_disc_member (hp : 2 < p) (hp' : p ≠ ⊤) (hK : IsPathJoining K J₀ J₁ T₀)
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hP : GLUA.IsCentredPiece P₁ Φ₁ Ψ₁ J₀ R r u₁.1 Φc)
    (hn₁ : ∀ q ∈ strip, (q, stripForm u₁.1 q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁.1 q)‖ ≤ r / 2)
    (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ K r) (hrank : P₂.rank = 0)
    (hn₂ : ∀ q ∈ strip, (q, stripForm u₂.1 q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂.1 q)‖ ≤ r / 2)
    (hsol₂ : EqOn (CR.rep P₂.sol) (fun q => Ψ₂ (q, stripForm u₂.1 q)) strip)
    (hjoin : GLUA.IsJoined P₁ P₂ R') (hχ : χ = juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂))
    (hsmooth : ∀ c, ∀ w ∈ discs (fun t => K (t + c)) Tα Tβ x z χ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x z) :
    ∃ C : discs K Tα Tβ x z χ → ℝ → ℝ,
      Continuous (fun q : discs K Tα Tβ x z χ × ℝ => C q.1 q.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : discs K Tα Tβ x z χ) t,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε t 0 (stripCurve id u.1) →
          ∃ t', |t' - t| ≤ η ∧ C u t' = 0 ∧ ∀ t'', |t'' - t| ≤ δ → C u t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∃ u : discs K Tα Tβ x z χ,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε (-T) 0 (stripCurve id u.1) ∧
          C u (-T) = 0) ∧
      ∃ ε > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∀ u u' : discs K Tα Tβ x z χ,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε (-T) 0 (stripCurve id u.1) →
          C u (-T) = 0 →
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε (-T) 0 (stripCurve id u'.1) →
          C u' (-T) = 0 → u = u' := by
  have hC := hP.isCentre_fst (stripCurve id u₂.1)
  obtain ⟨hcont, δ, hδ, hu⟩ := centre_restrict (S := discs K Tα Tβ x z χ) hC
  have hc₁ := isFamilyCoefficients_of_isClampedChart h.fst hr hP.isClamped
  have hsplit : ∀ T, T₀ ≤ T → (∀ t ≤ 0, K (t + -T) = (fun _ => J₀) (t + T)) ∧
      ∀ t, 0 < t → K (t + -T) = K (t - T) := fun T hT => hK.split_disc_member hT
  obtain ⟨ε₁, hε₁, T₁, hcen⟩ := hP.centre_left (P₂ := P₂) (Ψ₂ := Ψ₂) (stripCurve id u₂.1)
  refine ⟨_, hcont, ⟨δ, hδ, fun η hη => (hu η hη).imp fun ε hε =>
    ⟨hε.1, fun u t hut => hε.2 u t 0 hut⟩⟩, fun ε hε => ?_, ?_⟩
  · obtain ⟨T₂, hex⟩ := exists_disc_near_splice (τ := fun T => -T) hp hp' hK h hr hx hy hz hc₁ hc₂
      hsplit hjoin hn₁ hn₂ hP.rep_sol hsol₂ hχ (lt_min hε hε₁)
    refine ⟨max (2 * max T₁ T₂) ε⁻¹, fun T hT => ?_⟩
    simp only [gt_iff_lt, max_lt_iff, mul_max_of_nonneg _ _ (zero_le_two (α := ℝ))] at hT
    obtain ⟨⟨hT₁, hT₂⟩, hTε⟩ := hT
    obtain ⟨v, hv, η, hl₁, -, hrep, hd⟩ := hex (T / 2) (by linarith)
    refine ⟨⟨v, hv⟩, ⟨by simpa using hTε, fun s t => ?_⟩, ?_⟩
    · have h' := dist_splice_translate_iff.1 hd s t
      rw [show -(T / 2) + -(T / 2) = -T by ring, add_neg_cancel] at h'
      exact h'.trans (min_le_left _ _)
    · have h0 := (hcen (T / 2) (by linarith) ⟨translate (-(T / 2)) v, mem_univ _⟩ η hrep
        fun s t => (hd s t).trans (min_le_right _ _)).2 hl₁
      rwa [centre_translate hC, show -(T / 2) + -(T / 2) = -T by ring] at h0
  · obtain ⟨ε₂, hε₂, T₂, huniq⟩ := exists_forall_eq_of_near_splice (τ := fun T => -T) hp hp' hK h
      hr hc₁ hc₂ hsplit hjoin hn₁ hn₂ hP.rep_sol hsol₂ hsmooth
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, 2 * max T₁ T₂, fun T hT u u' hu₁ h0 hu₂ h0' => ?_⟩
    simp only [gt_iff_lt, max_lt_iff, mul_max_of_nonneg _ _ (zero_le_two (α := ℝ))] at hT
    have hmove : ∀ w : discs K Tα Tβ x z χ, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1)
        (min ε₁ ε₂) (-T) 0 (stripCurve id w.1) →
        ∀ s t, dist (stripCurve id (translate (-(T / 2)) w.1) s t)
          (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-(T / 2)) (T / 2) s t) ≤
            min ε₁ ε₂ := fun w hw => dist_splice_translate_iff.2 fun s t => by
      rw [show -(T / 2) + -(T / 2) = -T by ring, add_neg_cancel]
      exact hw.2 s t
    have hfun : ∀ w : discs K Tα Tβ x z χ, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1)
        (min ε₁ ε₂) (-T) 0 (stripCurve id w.1) → Φc ⟨w.1, mem_univ _⟩ (-T) = 0 →
        ∀ η : TR.StripSections d p, EqOn (CR.rep (GLUA.splicedSection P₁ P₂ (T / 2) + η))
          (fun q => glueTime (T / 2) Ψ₁ Ψ₂ (q, stripForm (translate (-(T / 2)) w.1) q)) strip →
        P₁.functional (hW.shift (-(T / 2)) η) = 0 ∧ P₂.functional (hW.shift (T / 2) η) = 0 := by
      refine fun w hw hw0 η hη => ⟨(hcen (T / 2) (by linarith [hT.1])
        ⟨translate (-(T / 2)) w.1, mem_univ _⟩ η hη
        fun s t => (hmove w hw s t).trans (min_le_left _ _)).1 ?_,
        GLUA.Piece.functional_of_rank_eq_zero hrank _⟩
      rwa [centre_translate hC, show -(T / 2) + -(T / 2) = -T by ring]
    exact Subtype.ext (huniq (T / 2) (by linarith [hT.2]) u.1 u.2 u'.1 u'.2
      (fun s t => (hmove u hu₁ s t).trans (min_le_right _ _)) (hfun u hu₁ h0)
      (fun s t => (hmove u' hu₂ s t).trans (min_le_right _ _)) (hfun u' hu₂ h0'))

/-- **A solution and a disc of `J₁`.**  The mirror image of
`FloerAnalysis.Continuation.exists_centre_disc_member`. -/
theorem exists_centre_member_disc (hp : 2 < p) (hp' : p ≠ ⊤) (hK : IsPathJoining K J₀ J₁ T₀)
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ K r) (hrank : P₁.rank = 0)
    (hn₁ : ∀ q ∈ strip, (q, stripForm u₁.1 q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm u₁.1 q)‖ ≤ r / 2)
    (hsol₁ : EqOn (CR.rep P₁.sol) (fun q => Ψ₁ (q, stripForm u₁.1 q)) strip)
    (hP : GLUA.IsCentredPiece P₂ Φ₂ Ψ₂ J₁ R r u₂.1 Φc)
    (hn₂ : ∀ q ∈ strip, (q, stripForm u₂.1 q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm u₂.1 q)‖ ≤ r / 2)
    (hjoin : GLUA.IsJoined P₁ P₂ R') (hχ : χ = juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂))
    (hsmooth : ∀ c, ∀ w ∈ discs (fun t => K (t + c)) Tα Tβ x z χ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x z) :
    ∃ C : discs K Tα Tβ x z χ → ℝ → ℝ,
      Continuous (fun q : discs K Tα Tβ x z χ × ℝ => C q.1 q.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : discs K Tα Tβ x z χ) t,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε 0 t (stripCurve id u.1) →
          ∃ t', |t' - t| ≤ η ∧ C u t' = 0 ∧ ∀ t'', |t'' - t| ≤ δ → C u t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∃ u : discs K Tα Tβ x z χ,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε 0 T (stripCurve id u.1) ∧
          C u T = 0) ∧
      ∃ ε > 0, ∃ T₁ : ℝ, ∀ T > T₁, ∀ u u' : discs K Tα Tβ x z χ,
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε 0 T (stripCurve id u.1) →
          C u T = 0 →
        IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε 0 T (stripCurve id u'.1) →
          C u' T = 0 → u = u' := by
  have hC := hP.isCentre_snd (stripCurve id u₁.1)
  obtain ⟨hcont, δ, hδ, hu⟩ := centre_restrict (S := discs K Tα Tβ x z χ) hC
  have hc₂ := isFamilyCoefficients_of_isClampedChart h.snd hr hP.isClamped
  have hsplit : ∀ T, T₀ ≤ T → (∀ t ≤ 0, K (t + id T) = K (t + T)) ∧
      ∀ t, 0 < t → K (t + id T) = (fun _ => J₁) (t - T) := fun T hT => hK.split_member_disc hT
  obtain ⟨ε₁, hε₁, T₁, hcen⟩ := hP.centre_right (P₁ := P₁) (Ψ₁ := Ψ₁) (stripCurve id u₁.1)
  refine ⟨_, hcont, ⟨δ, hδ, fun η hη => (hu η hη).imp fun ε hε =>
    ⟨hε.1, fun u t hut => hε.2 u 0 t hut⟩⟩, fun ε hε => ?_, ?_⟩
  · obtain ⟨T₂, hex⟩ := exists_disc_near_splice (τ := id) hp hp' hK h hr hx hy hz hc₁ hc₂
      hsplit hjoin hn₁ hn₂ hsol₁ hP.rep_sol hχ (lt_min hε hε₁)
    refine ⟨max (2 * max T₁ T₂) ε⁻¹, fun T hT => ?_⟩
    simp only [gt_iff_lt, max_lt_iff, mul_max_of_nonneg _ _ (zero_le_two (α := ℝ))] at hT
    obtain ⟨⟨hT₁, hT₂⟩, hTε⟩ := hT
    obtain ⟨v, hv, η, -, hl₂, hrep, hd⟩ := hex (T / 2) (by linarith)
    refine ⟨⟨v, hv⟩, ⟨by simpa using hTε, fun s t => ?_⟩, ?_⟩
    · have h' := dist_splice_translate_iff.1 hd s t
      rw [id_eq, neg_add_cancel, add_halves] at h'
      exact h'.trans (min_le_left _ _)
    · have h0 := (hcen (T / 2) (by linarith) ⟨translate (id (T / 2)) v, mem_univ _⟩ η hrep
        fun s t => (hd s t).trans (min_le_right _ _)).2 hl₂
      rwa [centre_translate hC, id_eq, add_halves] at h0
  · obtain ⟨ε₂, hε₂, T₂, huniq⟩ := exists_forall_eq_of_near_splice (τ := id) hp hp' hK h
      hr hc₁ hc₂ hsplit hjoin hn₁ hn₂ hsol₁ hP.rep_sol hsmooth
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, 2 * max T₁ T₂, fun T hT u u' hu₁ h0 hu₂ h0' => ?_⟩
    simp only [gt_iff_lt, max_lt_iff, mul_max_of_nonneg _ _ (zero_le_two (α := ℝ))] at hT
    have hmove : ∀ w : discs K Tα Tβ x z χ, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1)
        (min ε₁ ε₂) 0 T (stripCurve id w.1) →
        ∀ s t, dist (stripCurve id (translate (id (T / 2)) w.1) s t)
          (GLUB.splice (stripCurve id u₁.1) (stripCurve id u₂.1) (-(T / 2)) (T / 2) s t) ≤
            min ε₁ ε₂ := fun w hw => dist_splice_translate_iff.2 fun s t => by
      rw [id_eq, neg_add_cancel, add_halves]
      exact hw.2 s t
    have hfun : ∀ w : discs K Tα Tβ x z χ, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1)
        (min ε₁ ε₂) 0 T (stripCurve id w.1) → Φc ⟨w.1, mem_univ _⟩ T = 0 →
        ∀ η : TR.StripSections d p, EqOn (CR.rep (GLUA.splicedSection P₁ P₂ (T / 2) + η))
          (fun q => glueTime (T / 2) Ψ₁ Ψ₂ (q, stripForm (translate (id (T / 2)) w.1) q)) strip →
        P₁.functional (hW.shift (-(T / 2)) η) = 0 ∧ P₂.functional (hW.shift (T / 2) η) = 0 := by
      refine fun w hw hw0 η hη => ⟨GLUA.Piece.functional_of_rank_eq_zero hrank _,
        (hcen (T / 2) (by linarith [hT.1]) ⟨translate (id (T / 2)) w.1, mem_univ _⟩ η hη
          fun s t => (hmove w hw s t).trans (min_le_left _ _)).1 ?_⟩
      rwa [centre_translate hC, id_eq, add_halves]
    exact Subtype.ext (huniq (T / 2) (by linarith [hT.2]) u.1 u.2 u'.1 u'.2
      (fun s t => (hmove u hu₁ s t).trans (min_le_right _ _)) (hfun u hu₁ h0)
      (fun s t => (hmove u' hu₂ s t).trans (min_le_right _ _)) (hfun u' hu₂ h0'))

end FloerAnalysis.Continuation
