/-
The staged loop of swings at a rest.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.AllArcs
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Phases

/-!
# The staged loop

At a rest all crossings are marked at double points off the arc and all arcs are tracked at free
points off it.  So the loop of swings, carried between such places, is carried with all crossings
marked and all arc pieces tracked.

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_offArc_places`: the places of all crossings and arcs
  lie on the rest.
* `FloerLinks.Sweep.IsSweepRest.exists_stagedLoop`: **the staged loop.**
-/

noncomputable section

open GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops FloerLinks.TraceMatching FloerLinks.LocalMaps
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

namespace IsSweepRest

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂)

include h

/-- **The far end of the arc is not double.** -/
theorem not_isDouble_finish : ¬ IsDouble M (M i b) := by
  rintro ⟨hx, y, hy, hne, hxy⟩
  obtain ⟨j, η, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨z, hz⟩ := exists_reduced i a b j η
  rw [← (M.periodic j).int_mul z η] at hne hxy
  rcases hz with ⟨rfl, hu⟩ | hu
  · exact h.not_isDouble_arc hu ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, hx, hne.symm, hxy.symm⟩
  -- both are at the pole of the ball
  have hpole : ∀ k u, OffArc i a b k u → M k u 0 = -1 → M k u = !₂[-1, 0, 0] := by
    intro k u hk e
    have hn := h.turned.inside k u hk
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three] at hn
    rw [h.cycled, cycleMap_apply] at e ⊢
    simp only [Real.norm_eq_abs, sq_abs] at hn
    simp only [Matrix.cons_val_zero] at e
    have h₀ : L k u 0 = 0 := by nlinarith
    have h₁ : L k u 1 = 0 := by nlinarith
    ext l
    fin_cases l <;> simp [e, h₀, h₁]
  refine hne ?_
  have hb : OffArc i a b i b := .inr ⟨le_rfl, by linarith [h.turned.lt_period]⟩
  rw [hpole i b hb h.finish, hpole j _ hu ((congrArg Prod.fst hxy).trans h.finish)]

/-- **The places of all crossings and all arcs lie on the rest.** -/
theorem exists_offArc_places (d : SameLink.Drawing M) :
    ∃ (P : Type) (_ : Finite P) (A : Fin d.diagram.numCrossings → Fin n × ℝ) (T : P → Fin n × ℝ),
      IsRestPlaces M i a b A T ∧ ∀ f : Link.Isotopy M M, IsCarriedBetween N k f A A T T →
        ∃ (P' : Type) (π : P' → d.diagram.Piece),
          (∀ q, IsArcPiece q → ∃ p, π p = q) ∧ IsCarriedIsotopy N k d d id id π π f := by
  classical
  obtain ⟨P, hfin, A₀, τ₀, hA₀, hτ₀, hall⟩ := exists_arcPoints (N := N) (k := k) d
  choose z hz using fun x => h.exists_offArc_of_isDouble (hA₀ x)
  choose w hw using fun p => exists_reduced i a b (τ₀ p).1 (τ₀ p).2
  set A : Fin d.diagram.numCrossings → Fin n × ℝ :=
    fun x => ((A₀ x).1, (A₀ x).2 + z x * (2 * Real.pi))
  set τ : P → Fin n × ℝ := fun p => ((τ₀ p).1, (τ₀ p).2 + w p * (2 * Real.pi))
  set T : P → Fin n × ℝ := fun p =>
    if OffArc i a b (τ p).1 (τ p).2 then τ p else ((τ p).1, b)
  have hAeq : ∀ x, M (A x).1 (A x).2 = M (A₀ x).1 (A₀ x).2 := fun x =>
    (M.periodic _).int_mul (z x) _
  have hτeq : ∀ p, M (τ p).1 (τ p).2 = M (τ₀ p).1 (τ₀ p).2 := fun p =>
    (M.periodic _).int_mul (w p) _
  have hA : ∀ x, OffArc i a b (A x).1 (A x).2 ∧ IsDouble M (M (A x).1 (A x).2) := fun x =>
    ⟨hz x, hAeq x ▸ hA₀ x⟩
  have hτ : ∀ p, ¬ IsDouble M (M (τ p).1 (τ p).2) := fun p => hτeq p ▸ hτ₀ p
  -- the run of a tracked point to the rest
  have hrun : ∀ p, (T p).1 = (τ p).1 ∧ OffArc i a b (T p).1 (T p).2 ∧
      ∀ r ∈ uIcc (τ p).2 (T p).2, ¬ IsDouble M (M (τ p).1 r) := by
    intro p
    by_cases hoff : OffArc i a b (τ p).1 (τ p).2
    · rw [show T p = τ p from if_pos hoff]
      exact ⟨rfl, hoff, fun r hr => by rw [uIcc_self, mem_singleton_iff] at hr; exact hr ▸ hτ p⟩
    · obtain ⟨hi, hu⟩ : (τ p).1 = i ∧ (τ p).2 ∈ Ioo a b :=
        (hw p).resolve_right fun g => hoff g
      rw [show T p = ((τ p).1, b) from if_neg hoff]
      refine ⟨rfl, .inr ⟨le_rfl, by linarith [h.turned.lt_period]⟩, fun r hr => ?_⟩
      rw [hi]
      rw [uIcc_of_le hu.2.le] at hr
      rcases hr.2.eq_or_lt with rfl | hlt
      exacts [h.not_isDouble_finish, h.not_isDouble_arc ⟨hu.1.trans_le hr.1, hlt⟩]
  have hfree : RunsFree M A τ T := fun p => by
    obtain ⟨hc, -, hr⟩ := hrun p
    refine ⟨hc, hτ p, hr _ right_mem_uIcc, fun r hr' x e => hr r hr' ?_⟩
    by_cases he : M (A x).1 (A x).2 = M (τ p).1 r
    · exact he ▸ (hA x).2
    · exact ⟨mem_iUnion.2 ⟨_, r, rfl⟩, _, mem_iUnion.2 ⟨_, _, rfl⟩, he, e⟩
  refine ⟨P, hfin, A, T, ⟨hA, fun p => ⟨(hrun p).2.1, ?_⟩⟩, fun f hf => hall f ?_⟩
  · rw [(hrun p).1]
    exact (hrun p).2.2 _ right_mem_uIcc
  · exact fun _ _ _ _ _ _ ha hb => hf.slide hfree hfree
      (ha.congr (fun x => (hAeq x).symm) fun p => (hτeq p).symm)
      (hb.congr (fun x => (hAeq x).symm) fun p => (hτeq p).symm)

/-- **The staged loop at a rest**, given the local steps at the special levels. -/
theorem exists_stagedLoop (hN : 2 ≤ N) (d : SameLink.Drawing M)
    (hstep : ∀ {P : Type} [Finite P] {A : Fin d.diagram.numCrossings → Fin n × ℝ} {σ : ℝ},
      σ = 1 ∨ σ = -1 → ∀ {Q : ℝ → Link (𝓡 3) Space n} (hQ : Link.IsLinkFamily Q),
      (∀ t j θ, Q t j θ = sweptCurve M i ρ σ (sideLine c σ t) j θ) →
      ∀ {T : P → Fin n × ℝ}, IsRestPlaces M i a b A T → ∀ t₀,
      (t₀ = M i θ₁ 0 ∨ t₀ = M i θ₂ 0 ∨ ∃ j θ, OffArc i a b j θ ∧
        (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) ∧ level M c σ j θ = t₀) →
      (∀ p, level M c σ (T p).1 (T p).2 ≠ t₀) →
      ∃ δ > 0, ∀ t t', t₀ - δ < t → t < t₀ → t₀ < t' → t' < t₀ + δ →
        IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q t = Q t) (rfl : Q t' = Q t'))
          A A T T) :
    ∃ g : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2) ∧ (∀ t z, 1 ≤ ‖g t z‖) ∧
      (∀ z, g 0 z = 1) ∧ (∀ z, g 1 z = 1) ∧
      (∀ t z, ∀ s : ℝ, 0 ≤ s → g t z ≠ -(s • turnDirection t)) ∧
      ∃ (Q : ℝ → Link (𝓡 3) Space n) (hQ : Link.IsLinkFamily Q) (h0 : Q 0 = M) (h1 : Q 1 = M),
        (∀ t j θ, OffArc i a b j θ → Q t j θ = cycleMap (L j θ)) ∧
        (∀ t, ∀ θ ∈ Icc a b, Q t i θ = cycleMap (swungPoint (g t (L i θ 2)) (L i θ))) ∧
        ∃ (P : Type) (π : P → d.diagram.Piece), (∀ p, IsArcPiece p → ∃ q, π q = p) ∧
          IsCarriedIsotopy N k d d id id π π (Link.Isotopy.alongTo hQ h0 h1) := by
  have hre : ContDiff ℝ ∞ loopRe := Complex.reCLM.contDiff.comp contDiff_swingLoop
  obtain ⟨Q, hQ, hQeq⟩ := h.exists_sweptFamily (V := ℝ) (r := fun t _ => loopRe t) (s := loopIm)
    (hre.comp contDiff_fst) (Complex.imCLM.contDiff.comp contDiff_swingLoop)
    fun t _ => one_le_norm_swingLoop t
  have hend : ∀ t, swingLoop t = 1 → Q t = M := fun t ht => Link.ext fun j θ => by
    rw [hQeq, sweptCurve, show loopRe t = 1 from congrArg Complex.re ht,
      show loopIm t = 0 from congrArg Complex.im ht]
    ext l
    by_cases hj : j = i <;> fin_cases l <;> simp [hj]
  obtain ⟨P, _, A, T, hAT, hall⟩ := h.exists_offArc_places (N := N) (k := k) d
  have hloop := h.isCarriedBetween_loop (A := A) (fun hσ _ hQ' => hstep hσ hQ') hN hQ hQeq hAT
  have hto : ∀ x y (hx : Q 0 = x) (hy : Q 1 = y),
      IsCarriedBetween N k (Link.Isotopy.alongTo hQ hx hy) A A T T := by
    rintro x y rfl rfl
    exact hloop
  refine ⟨fun t _ => swingLoop t, contDiff_swingLoop.comp contDiff_fst,
    fun t _ => one_le_norm_swingLoop t, fun _ => swingLoop_zero, fun _ => swingLoop_one,
    fun t _ s hs => swingLoop_ne_opposite t hs, Q, hQ, hend 0 swingLoop_zero, hend 1 swingLoop_one,
    fun t j θ hoff => ?_, fun t θ hθ => ?_, hall _ (hto M M _ _)⟩
  · rw [h.swept_off (hQeq t) hoff, h.cycled]
  · rw [hQeq, h.sweptCurve_eq, h.turned.swungCurve_arc h.radius _ hθ]
    rfl

end IsSweepRest

end FloerLinks.Sweep
