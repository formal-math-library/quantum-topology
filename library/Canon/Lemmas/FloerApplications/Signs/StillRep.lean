/-
Representatives read at the nearest point of a compact part of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberJoining
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyReframe
import Canon.Lemmas.FloerAnalysis.GLUB.JoinedPieces

/-!
# Representatives that stand still

A representative that does not depend on the time on the strip beyond `R` is there equal to the
one read at the nearest point of the part of the strip up to the time `R`, which stands still
beyond `R` at all points of the plane.  Representatives that are equal on the strip lie over the
same classes and orient alike.

## Main definitions

* `FarFloer.Signs.stillRep r R`: the representative read at the nearest point.

## Main results

* `FarFloer.Signs.isStaticBeyond_stillRep`: it stands still.
* `FarFloer.Signs.isOver_congr_strip`: classes see only the strip.
* `FarFloer.Signs.familySign_congr_strip`: orientations see only the strip.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (fieldOperator)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r q : StripRep d X} {R : ℝ}

/-- The representative `r` read at the nearest point of the part of the strip up to the time
`R`. -/
def stillRep (r : StripRep d X) (R : ℝ) : StripRep d X :=
  (fun p => r.map (GLUB.clampStrip R p), fun p => r.frame (GLUB.clampStrip R p),
    fun p => r.coframe (GLUB.clampStrip R p), fun p => r.potential (GLUB.clampStrip R p))

/-- Two representatives are the same at a point. -/
def AgreeAt (q r : StripRep d X) (p p' : ℝ × ℝ) : Prop :=
  q.map p = r.map p' ∧ q.frame p = r.frame p' ∧ q.coframe p = r.coframe p' ∧
    q.potential p = r.potential p'

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The representative read at the nearest point stands still beyond `R`. -/
theorem isStaticBeyond_stillRep (hR : 0 < R) : (stillRep r R).IsStaticBeyond R := by
  intro s t t' htt ht ht'
  have h : GLUB.clampStrip R (s, t) = GLUB.clampStrip R (s, t') := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht
      have h' : 0 ≤ t' := nonneg_of_mul_nonneg_right htt (hR.trans_le ht)
      rw [abs_of_nonneg h'] at ht'
      rw [GLUB.clampStrip_of_le hR.le ht, GLUB.clampStrip_of_le hR.le ht']
    · rw [abs_of_nonpos h0] at ht
      have h' : t' ≤ 0 := nonpos_of_mul_nonneg_right htt (by linarith)
      rw [abs_of_nonpos h'] at ht'
      rw [GLUB.clampStrip_of_le_neg hR.le (show t ≤ -R by linarith),
        GLUB.clampStrip_of_le_neg hR.le (show t' ≤ -R by linarith)]
  exact ⟨congrArg r.map h, congrArg r.frame h, congrArg r.potential h⟩

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A representative that does not depend on the time on the strip beyond `R` is there the one
read at the nearest point. -/
theorem agreeAt_stillRep
    (h : ∀ p ∈ HeegaardFloer.strip, R ≤ |p.2| → AgreeAt r r p (GLUB.clampTime R p))
    {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) : AgreeAt (stillRep r R) r p p := by
  suffices AgreeAt r r p (GLUB.clampTime R p) by
    rw [← GLUB.clampStrip_of_mem (R := R) hp.1] at this
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩
  by_cases hRp : R ≤ |p.2|
  · exact h p hp hRp
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 hRp)
    have : GLUB.clampTime R p = p := by
      simp only [GLUB.clampTime, min_eq_right h₂.le, max_eq_right h₁.le]
    rw [this]
    exact ⟨rfl, rfl, rfl, rfl⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- A representative equal on the strip to one over a class lies over that class. -/
theorem isOver_congr_strip {x y : X} {φ : WhitneyClass Tα Tβ x y} (hr : r.IsOver φ)
    (h : ∀ p ∈ HeegaardFloer.strip, AgreeAt q r p p) : q.IsOver φ := by
  obtain ⟨⟨u, hu, hφ, hmap⟩, hinv, hsm, hpot, himg, hx, hy⟩ := hr
  refine ⟨⟨u, hu, hφ, fun p hp => (h p hp).1.trans (hmap p hp)⟩, fun p hp => ?_,
    hsm.congr fun a ha => ?_, hpot.congr fun p hp => (h p hp).2.2.2, fun t => ?_,
    hasEnd_congr_late hx (T₀ := 0) fun p hp _ => ⟨(h p hp).1, (h p hp).2.1, (h p hp).2.2.2⟩,
    hasEnd_congr_late hy (T₀ := 0) fun p hp _ => ⟨(h p hp).1, (h p hp).2.1, (h p hp).2.2.2⟩⟩
  · rw [(h p hp).2.1, (h p hp).2.2.1]
    exact hinv p hp
  · obtain ⟨h₁, h₂, -, -⟩ := h a.1 ha.1
    show (⟨_, _⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X) = _
    rw [h₁, h₂]
  · obtain ⟨h₁, h₂, -, -⟩ := h (1, t) ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
    obtain ⟨k₁, k₂, -, -⟩ := h (0, t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
    rw [h₁, h₂, k₁, k₂]
    exact himg t

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {f : StripBorder d}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The operators of representatives equal on the strip are equal. -/
theorem fieldOperator_congr_strip (h : ∀ p ∈ HeegaardFloer.strip, AgreeAt q r p p) :
    fieldOperator (Orientation.familyLead q K) q.potential = fieldOperator
      (Orientation.familyLead r K) r.potential := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h p hp
    simp only [Orientation.fieldOperator, if_pos hp, Orientation.familyLead, Orientation.lead,
      h₁, h₂, h₃, h₄]
  · simp only [Orientation.fieldOperator, if_neg hp]

/-- Representatives equal on the strip orient a border that sees only the strip alike. -/
theorem familySign_congr_strip (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK : Orientation.IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
    (h : ∀ p ∈ HeegaardFloer.strip, AgreeAt q r p p) (hm : f.m = 0)
    (hQ : ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ, EqOn ξ ξ' HeegaardFloer.strip → f.Q ξ = f.Q ξ')
    (hf : f.IsFraming (fieldOperator (Orientation.familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    Orientation.familySign o φ q K f = Orientation.familySign o φ r K f := by
  have hq := isOver_congr_strip hr h
  have hmap : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - 0) := fun p hp => by
    rw [sub_zero]
    exact (h p hp).1
  have hid : ∀ ξ : ℝ × ℝ → Fin d → ℂ, ∀ p ∈ HeegaardFloer.strip, r.reframe q 0 ξ p = ξ p := by
    intro ξ p hp
    simp only [StripRep.reframe, sub_zero, (h p hp).2.2.1]
    exact DFunLike.congr_fun (hr.2.1 p hp).2 (ξ p)
  have hid' : ∀ ξ : ℝ × ℝ → Fin d → ℂ, ∀ p ∈ HeegaardFloer.strip,
      q.reframe r (-0) ξ p = ξ p := by
    intro ξ p hp
    simp only [StripRep.reframe, neg_zero, sub_zero, (h p hp).2.1]
    exact DFunLike.congr_fun (hr.2.1 p hp).2 (ξ p)
  have hop : ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      fieldOperator (Orientation.familyLead q fun t => K (t - 0)) q.potential (r.reframe q 0 ξ) p =
        r.reframe q 0 (fieldOperator (Orientation.familyLead r K) r.potential ξ) p := by
    intro ξ hξ p hp
    simp only [sub_zero]
    rw [fieldOperator_congr_strip h, hid _ p hp]
    simp only [Orientation.fieldOperator, if_pos hp, hid ξ p hp]
    rw [fderivWithin_congr (fun p' hp' => hid ξ p' hp') (hid ξ p hp)]
  have key := Orientation.familySign_reframe (o := o) hI hF hK hr hq hmap hop hf
  have e : f.transport (r.reframe q 0) (q.reframe r (-0)) = f := by
    obtain ⟨m, n, ψ, Q, M⟩ := f
    obtain rfl : m = 0 := hm
    show (⟨0, n, _, fun u => Q (q.reframe r (-0) u), M⟩ : StripBorder d) = _
    rw [show (fun j : Fin 0 => r.reframe q 0 (ψ j)) = ψ from funext fun j => j.elim0,
      show (fun u => Q (q.reframe r (-0) u)) = Q from funext fun u => hQ _ _ fun p hp =>
        hid' u p hp]
  rw [e] at key
  simpa only [sub_zero] using key

end FarFloer.Signs
