/-
The orientation at two sections that vanish late, glued in joined charts.
-/
import Canon.Lemmas.FloerApplications.Signs.CutSection
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyGlue

/-!
# Glued cut sections

In joined charts the representative of two sections that vanish late, moved apart and added, is
the glued one of their representatives that stand still.  So its orientation for the glued
joining is the product of theirs.

## Main results

* `FarFloer.Signs.agreeAt_memberRep_glue`: the representatives agree on the strip.
* `FarFloer.Signs.gluedBorder_evalBorder_noBorder`: an evaluation moves with its side.
* `FarFloer.Signs.exists_familySign_glue_cut`: the orientation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (fieldOperator glueJoining gluedBorder noBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The border glued from two that have no unknown and see only the strip sees only the strip. -/
theorem gluedBorder_congr {b₁ b₂ : StripBorder d} (hm₁ : b₁.m = 0) (hm₂ : b₂.m = 0)
    (h₁ : ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ, EqOn ξ ξ' HeegaardFloer.strip → b₁.Q ξ = b₁.Q ξ')
    (h₂ : ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ, EqOn ξ ξ' HeegaardFloer.strip → b₂.Q ξ = b₂.Q ξ') (T : ℝ) :
    (gluedBorder b₁ b₂ T).m = 0 ∧ ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ,
      EqOn ξ ξ' HeegaardFloer.strip → (gluedBorder b₁ b₂ T).Q ξ = (gluedBorder b₁ b₂ T).Q ξ' := by
  obtain ⟨m₁, n₁, ψ₁, Q₁, A₁⟩ := b₁
  obtain ⟨m₂, n₂, ψ₂, Q₂, A₂⟩ := b₂
  obtain rfl : m₁ = 0 := hm₁
  obtain rfl : m₂ = 0 := hm₂
  refine ⟨rfl, fun ξ ξ' h => ?_⟩
  show Fin.append (Q₁ (stripShift T ξ)) (Q₂ (stripShift (-T) ξ)) =
    Fin.append (Q₁ (stripShift T ξ')) (Q₂ (stripShift (-T) ξ'))
  exact congrArg₂ Fin.append
    (h₁ (stripShift T ξ) (stripShift T ξ') fun q hq => h ⟨hq.1, mem_univ _⟩)
    (h₂ (stripShift (-T) ξ) (stripShift (-T) ξ') fun q hq => h ⟨hq.1, mem_univ _⟩)

/-- Borders without unknowns are equal when their equations are. -/
theorem border_ext {n : ℕ} {ψ ψ' : Fin 0 → ℝ × ℝ → Fin d → ℂ}
    {Q Q' : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {A A' : Matrix (Fin n) (Fin 0) ℝ} (h : Q = Q') :
    (⟨0, n, ψ, Q, A⟩ : StripBorder d) = ⟨0, n, ψ', Q', A'⟩ := by
  obtain rfl : ψ = ψ' := funext fun j => j.elim0
  obtain rfl : A = A' := Matrix.ext fun _ j => j.elim0
  rw [h]

/-- An evaluation on the first side, glued with the empty border, is the moved evaluation. -/
theorem gluedBorder_evalBorder_noBorder (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (T : ℝ) :
    gluedBorder (evalBorder p₀ ℓ) (noBorder d) T = evalBorder (p₀.1, p₀.2 - T) ℓ := by
  show (⟨0, 1, _, fun u => Fin.append (fun _ : Fin 1 => ℓ (stripShift T u p₀)) Fin.elim0, _⟩ :
    StripBorder d) = ⟨0, 1, Fin.elim0, fun u _ => ℓ (u (p₀.1, p₀.2 - T)), 0⟩
  refine border_ext (funext fun u => funext fun i => ?_)
  obtain rfl : i = Fin.castAdd 0 (0 : Fin 1) := Fin.ext (by have := i.isLt; simp)
  rw [Fin.append_left]
  rfl

/-- An evaluation on the second side, glued with the empty border, is the moved evaluation. -/
theorem gluedBorder_noBorder_evalBorder (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (T : ℝ) :
    gluedBorder (noBorder d) (evalBorder p₀ ℓ) T = evalBorder (p₀.1, p₀.2 + T) ℓ := by
  show (⟨0, 1, _, fun u => Fin.append Fin.elim0 (fun _ : Fin 1 => ℓ (stripShift (-T) u p₀)), _⟩ :
    StripBorder d) = ⟨0, 1, Fin.elim0, fun u _ => ℓ (u (p₀.1, p₀.2 + T)), 0⟩
  refine border_ext (funext fun u => funext fun i => ?_)
  obtain rfl : i = Fin.natAdd 0 (0 : Fin 1) := Fin.ext (by have := i.isLt; simp)
  rw [Fin.append_right]
  simp [stripShift]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R₀ T S₁ S₂ : ℝ}
  {L₁ L₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {f₁ f₂ g : ℝ × ℝ → Fin d → ℂ}
  {r₁ r₂ : StripRep d X}

/-- The chart family glued at a time before which it is the first one has there its fibre
derivatives. -/
theorem fibreDeriv_glue (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hT : R < T) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) {v : Fin d → ℂ}
    (hv : v ∈ ball (0 : Fin d → ℂ) ρ) :
    GLUB.fibreDeriv (GLUB.glueTime T Φ₁ Φ₂) (q, v) =
      if q.2 ≤ 0 then GLUB.fibreDeriv Φ₁ (q + (0, T), v)
      else GLUB.fibreDeriv Φ₂ (q + (0, -T), v) := by
  have hD := h.isDiscChart_glue hT
  have hs : ∀ c : ℝ, q + (0, c) ∈ HeegaardFloer.strip := fun c =>
    ⟨by simpa using hq.1, mem_univ _⟩
  split_ifs with h0
  · exact fibreDeriv_eq_of_static hD h.fst (hD.subset_source ⟨hq, hv⟩)
      (h.fst.subset_source ⟨hs T, hv⟩) (.of_forall fun u => if_pos h0)
  · exact fibreDeriv_eq_of_static hD h.snd (hD.subset_source ⟨hq, hv⟩)
      (h.snd.subset_source ⟨hs (-T), hv⟩) (.of_forall fun u => if_neg h0)

/-- **The glued representative.**  The representative of two sections that vanish late, moved
apart and added, is on the strip the glued one of representatives equal to theirs. -/
theorem agreeAt_memberRep_glue
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hT : R < T)
    (hR₀ : 0 ≤ R₀) (hTR₀ : R₀ < T) (hg₁ : IsDecayingSection ρ f₁) (hg₂ : IsDecayingSection ρ f₂)
    (hf₁ : ∀ q ∈ HeegaardFloer.strip, R₀ ≤ |q.2| → f₁ q = 0)
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, R₀ ≤ |q.2| → f₂ q = 0)
    (hg : ∀ q ∈ HeegaardFloer.strip, g q = f₁ (q + (0, T)) + f₂ (q + (0, -T)))
    (hr₁ : ∀ q ∈ HeegaardFloer.strip, AgreeAt r₁ (memberRep Φ₁ L₁ f₁) q q)
    (hr₂ : ∀ q ∈ HeegaardFloer.strip, AgreeAt r₂ (memberRep Φ₂ L₂ f₂) q q) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) :
    AgreeAt (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) g) (r₁.glue r₂ T) q q := by
  have hs : ∀ a ∈ HeegaardFloer.strip, ∀ c : ℝ, a + (0, c) ∈ HeegaardFloer.strip := fun a ha c =>
    ⟨by simpa using ha.1, mem_univ _⟩
  set O₁ := {a : ℝ × ℝ | a.2 < T - R₀}
  set O₂ := {a : ℝ × ℝ | R₀ - T < a.2}
  have hg' : EqOn g (fun a => f₁ (a + (0, T))) (O₁ ∩ HeegaardFloer.strip) ∧
      EqOn g (fun a => f₂ (a + (0, -T))) (O₂ ∩ HeegaardFloer.strip) := by
    constructor <;> rintro a ⟨ha, has⟩ <;> rw [hg a has]
    · rw [hf₂ _ (hs a has (-T)) (by
        rw [Prod.snd_add, abs_of_nonpos (by have := show a.2 < T - R₀ from ha; simp only; linarith)]
        have := show a.2 < T - R₀ from ha
        simp only; linarith), add_zero]
    · rw [hf₁ _ (hs a has T) (by
        rw [Prod.snd_add, abs_of_nonneg (by have := show R₀ - T < a.2 from ha; simp only; linarith)]
        have := show R₀ - T < a.2 from ha
        simp only; linarith), zero_add]
  have hD := h.isDiscChart_glue hT
  have key : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
      (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (f : ℝ × ℝ → Fin d → ℂ) (r : StripRep d X)
      (c : ℝ) (O : Set (ℝ × ℝ)), IsOpen O → q ∈ O → IsDecayingSection ρ f →
      EqOn g (fun a => f (a + (0, c))) (O ∩ HeegaardFloer.strip) →
      (∀ q ∈ HeegaardFloer.strip, AgreeAt r (memberRep Φ L f) q q) →
      (∀ v, GLUB.glueTime T Φ₁ Φ₂ (q, v) = Φ (q + (0, c), v)) →
      (∀ v ∈ ball (0 : Fin d → ℂ) ρ, GLUB.fibreDeriv (GLUB.glueTime T Φ₁ Φ₂) (q, v) =
        GLUB.fibreDeriv Φ (q + (0, c), v)) →
      (∀ v ∈ ball (0 : Fin d → ℂ) ρ,
        GLUB.chartA (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T q.2) (q, v) =
          GLUB.chartA Φ (L (q.2 + c)) (q + (0, c), v) ∧
        GLUB.chartB (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T q.2) (q, v) =
          GLUB.chartB Φ (L (q.2 + c)) (q + (0, c), v)) →
      (r₁.glue r₂ T).map q = r.map (q + (0, c)) → (r₁.glue r₂ T).frame q = r.frame (q + (0, c)) →
      (r₁.glue r₂ T).coframe q = r.coframe (q + (0, c)) →
      (r₁.glue r₂ T).potential q = r.potential (q + (0, c)) →
      AgreeAt (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) g) (r₁.glue r₂ T) q q := by
    intro Φ L f r c O hO hqO hfd heq hr hmap hfr hco e₁ e₂ e₃ e₄
    obtain ⟨k₁, k₂, k₃, k₄⟩ := hr _ (hs q hq c)
    have hgq : g q = f (q + (0, c)) := heq ⟨hqO, hq⟩
    have hball : f (q + (0, c)) ∈ ball (0 : Fin d → ℂ) ρ :=
      mem_ball_zero_iff.2 (hfd.norm_lt (hs q hq c))
    have hframe : (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) g).frame q =
        (memberRep Φ L f).frame (q + (0, c)) := by
      rw [frame_memberRep, frame_memberRep, hgq, hfr _ hball]
    refine ⟨?_, hframe.trans (k₂.symm.trans e₂.symm), ?_, ?_⟩
    · rw [e₁, k₁, map_memberRep, map_memberRep, hgq, hmap]
    · rw [e₃, k₃]
      exact congrArg ContinuousLinearMap.inverse hframe
    · rw [e₄, k₄, potential_memberRep, potential_memberRep, hgq]
      have hev : g =ᶠ[𝓝[HeegaardFloer.strip] q] fun a => f (a + (0, c)) :=
        mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hqO))
          self_mem_nhdsWithin) fun a ha => heq ha
      rw [hev.fderivWithin_eq_of_mem hq, fderivWithin_comp_shift]
      simp only [potentialField]
      rw [Filter.EventuallyEq.fderiv_eq
          (mem_of_superset (isOpen_ball.mem_nhds hball) fun v hv => (hco v hv).1),
        Filter.EventuallyEq.fderiv_eq
          (mem_of_superset (isOpen_ball.mem_nhds hball) fun v hv => (hco v hv).2)]
      simp only [Prod.snd_add]
  have hc := fun v (hv : v ∈ ball (0 : Fin d → ℂ) ρ) =>
    h.coefficients_glue (T := T) (glueJoining L₁ L₂ T q.2)
      (q := (q, v)) (hD.subset_source ⟨hq, hv⟩)
  by_cases h0 : q.2 ≤ 0
  · refine key Φ₁ L₁ f₁ r₁ T O₁ (isOpen_lt continuous_snd continuous_const)
      (show q.2 < T - R₀ by linarith) hg₁ hg'.1 hr₁ (fun v => if_pos h0)
      (fun v hv => (fibreDeriv_glue h hT hq hv).trans (if_pos h0)) (fun v hv => ?_) ?_ ?_ ?_ ?_
    · obtain ⟨ea, eb⟩ := hc v hv
      rw [ea, eb]
      simp only [GLUB.glueTime, if_pos h0, glueJoining, and_self]
    all_goals
      simp only [StripRep.glue, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
        if_pos h0]
      exact congrArg _ (Prod.ext (by simp) (by simp))
  · refine key Φ₂ L₂ f₂ r₂ (-T) O₂ (isOpen_lt continuous_const continuous_snd)
      (show R₀ - T < q.2 by linarith) hg₂ hg'.2 hr₂ (fun v => if_neg h0)
      (fun v hv => (fibreDeriv_glue h hT hq hv).trans (if_neg h0)) (fun v hv => ?_) ?_ ?_ ?_ ?_
    · obtain ⟨ea, eb⟩ := hc v hv
      rw [ea, eb]
      simp only [GLUB.glueTime, if_neg h0, glueJoining, sub_eq_add_neg, and_self]
    all_goals
      simp only [StripRep.glue, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
        if_neg h0]
      exact congrArg _ (Prod.ext (by simp) (by simp [sub_eq_add_neg]))

variable [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' a'' : ↥(Tα ∩ Tβ)} {φ₁ : WhitneyClass Tα Tβ (a : X) a'}
  {φ₂ : WhitneyClass Tα Tβ (a' : X) a''} {b₁ b₂ : StripBorder d}

/-- **The orientation at glued cut sections.** -/
theorem exists_familySign_glue_cut (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK₁ : IsStraightJoining Tα Tβ L₁ S₁) (hK₂ : IsStraightJoining Tα Tβ L₂ S₂)
    (hLL : L₁ S₁ = L₂ (-S₂))
    (h : GLUB.IsJoinedChart Tα Tβ (a : X) a' a'' Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hR₀ : 0 ≤ R₀) (hg₁ : IsDecayingSection ρ f₁) (hg₂ : IsDecayingSection ρ f₂)
    (hf₁ : ∀ q ∈ HeegaardFloer.strip, R₀ ≤ |q.2| → f₁ q = 0)
    (hf₂ : ∀ q ∈ HeegaardFloer.strip, R₀ ≤ |q.2| → f₂ q = 0)
    (hr₁ : (memberRep Φ₁ L₁ f₁).IsOver φ₁) (hr₂ : (memberRep Φ₂ L₂ f₂).IsOver φ₂)
    (hm₁ : b₁.m = 0) (hm₂ : b₂.m = 0)
    (hQ₁ : ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ, EqOn ξ ξ' HeegaardFloer.strip → b₁.Q ξ = b₁.Q ξ')
    (hQ₂ : ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ, EqOn ξ ξ' HeegaardFloer.strip → b₂.Q ξ = b₂.Q ξ')
    (hb₁ : b₁.IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ₁ L₁ f₁) L₁)
        (memberRep Φ₁ L₁ f₁).potential) (stripSections d) (stripTargets d) (stripForms d))
    (hb₂ : b₂.IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ₂ L₂ f₂) L₂)
        (memberRep Φ₂ L₂ f₂).potential) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₁ : ℝ, ∀ T ≥ T₁, ∀ g : ℝ × ℝ → Fin d → ℂ,
      (∀ q ∈ HeegaardFloer.strip, g q = f₁ (q + (0, T)) + f₂ (q + (0, -T))) →
      ∀ ψ : WhitneyClass Tα Tβ (a : X) a'',
      (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) g).IsOver ψ →
      (gluedBorder b₁ b₂ T).IsFraming
        (fieldOperator
          (Orientation.familyLead (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) g)
            (glueJoining L₁ L₂ T))
          (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) g).potential)
        (stripSections d) (stripTargets d) (stripForms d) →
      Orientation.familySign o ψ (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) g)
          (glueJoining L₁ L₂ T) (gluedBorder b₁ b₂ T) =
        Orientation.familySign o φ₁ (memberRep Φ₁ L₁ f₁) L₁ b₁ *
          Orientation.familySign o φ₂ (memberRep Φ₂ L₂ f₂) L₂ b₂ := by
  have hR := h.fst.time_nonneg
  set R' := max (max S₁ S₂) (max R R₀) + 1
  have hle : S₁ ≤ R' ∧ S₂ ≤ R' ∧ R + 1 ≤ R' ∧ R₀ < R' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [le_max_left (max S₁ S₂) (max R R₀),
      le_max_right (max S₁ S₂) (max R R₀), le_max_left S₁ S₂, le_max_right S₁ S₂, le_max_left R R₀,
      le_max_right R R₀]
  have hR' : 0 < R' := by linarith [hle.2.2.2]
  set r₁ := stillRep (memberRep Φ₁ L₁ f₁) R' with hr₁d
  set r₂ := stillRep (memberRep Φ₂ L₂ f₂) R' with hr₂d
  have e₁ : ∀ q ∈ HeegaardFloer.strip, AgreeAt r₁ (memberRep Φ₁ L₁ f₁) q q := fun q hq =>
    agreeAt_stillRep (fun p hp hpR =>
      agreeAt_memberRep_clamp hK₁ h.fst hf₁ hle.2.2.2 hle.2.2.1 hle.1 hp hpR) hq
  have e₂ : ∀ q ∈ HeegaardFloer.strip, AgreeAt r₂ (memberRep Φ₂ L₂ f₂) q q := fun q hq =>
    agreeAt_stillRep (fun p hp hpR =>
      agreeAt_memberRep_clamp hK₂ h.snd hf₂ hle.2.2.2 hle.2.2.1 hle.2.1 hp hpR) hq
  have hseam : ∀ s ∈ Icc (0 : ℝ) 1, r₁.frame (s, |R'|) = r₂.frame (s, -|R'|) := fun s hs => by
    rw [abs_of_pos hR', (e₁ (s, R') ⟨hs, mem_univ _⟩).2.1, (e₂ (s, -R') ⟨hs, mem_univ _⟩).2.1,
      frame_memberRep, frame_memberRep,
      hf₁ (s, R') ⟨hs, mem_univ _⟩ (by simp only; rw [abs_of_pos hR']; linarith [hle.2.2.2]),
      hf₂ (s, -R') ⟨hs, mem_univ _⟩ (by
        simp only; rw [abs_neg, abs_of_pos hR']; linarith [hle.2.2.2])]
    exact fibreDeriv_seam h hs (by linarith [hle.2.2.1]) (by linarith [hle.2.2.1])
  have hb₁' := hb₁
  have hb₂' := hb₂
  rw [← fieldOperator_congr_strip (K := L₁) e₁] at hb₁'
  rw [← fieldOperator_congr_strip (K := L₂) e₂] at hb₂'
  obtain ⟨L₀, hL₀⟩ := Orientation.exists_familySign_glue (o := o) hI hF hK₁.toIsTamedJoining
    hK₂.toIsTamedJoining hLL (isOver_congr_strip hr₁ e₁) (isOver_congr_strip hr₂ e₂)
    (isStaticBeyond_stillRep hR') (isStaticBeyond_stillRep hR') hseam hb₁' hb₂'
  refine ⟨max (max L₀ (R + 1)) (max (R₀ + 1) (|S₁| + |S₂| + 1)), fun T hT g hg ψ hψ hgb => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨hTL, hTR⟩, hTR₀, hTS⟩ := hT
  have e := fun q (hq : q ∈ HeegaardFloer.strip) => agreeAt_memberRep_glue (L₁ := L₁) (L₂ := L₂) h
    (show R < T by linarith) hR₀ (show R₀ < T by linarith) hg₁ hg₂ hf₁ hf₂ hg e₁ e₂ hq
  have e' : ∀ q ∈ HeegaardFloer.strip, AgreeAt (r₁.glue r₂ T)
      (memberRep (GLUB.glueTime T Φ₁ Φ₂) (glueJoining L₁ L₂ T) g) q q := fun q hq =>
    ⟨(e q hq).1.symm, (e q hq).2.1.symm, (e q hq).2.2.1.symm, (e q hq).2.2.2.symm⟩
  obtain ⟨hgm, hgQ⟩ := gluedBorder_congr hm₁ hm₂ hQ₁ hQ₂ T
  rw [← familySign_congr_strip hI hF
      (hK₁.toIsTamedJoining.glue hK₂.toIsTamedJoining hLL (show |S₁| + |S₂| < T by linarith))
      hψ e' hgm hgQ hgb,
    hL₀ T hTL ψ (isOver_congr_strip hψ e'),
    familySign_congr_strip hI hF hK₁.toIsTamedJoining hr₁ e₁ hm₁ hQ₁ hb₁,
    familySign_congr_strip hI hF hK₂.toIsTamedJoining hr₂ e₂ hm₂ hQ₂ hb₂]
  simp only [StripRep.gluingSign, hm₁, zero_mul, pow_zero, one_mul, ite_self]

end FarFloer.Signs
