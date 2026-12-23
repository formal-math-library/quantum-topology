/-
The bumped step at a double point, by its sign.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Steps

/-!
# Bumped steps at double points

A double point of the rest has an upper and a lower branch off the arc, which cross transversally,
so with a positive or with a negative sign.  The bumped steps for the two signs give one for every
double point.

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_bump_of_double`: the bumped step at a double point.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks.SphereLoops
open Diagram (PlaneDiagram vertProj planeDet SameParam)
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {α P : Type*}

/-- **The branches at a double point cross transversally.** -/
theorem planeDet_ne_zero_of_double {M : Link (𝓡 3) Space n}
    (hM : ∃ D : PlaneDiagram n, D.IsProjectionOf M) {j l : Fin n} {θ η : ℝ}
    (hne : M j θ ≠ M l η) (hp : planeProj (M j θ) = planeProj (M l η)) :
    planeDet (deriv (fun u => vertProj (M j u)) θ) (deriv (fun u => vertProj (M l u)) η) ≠ 0 := by
  obtain ⟨D, hD⟩ := hM
  have hfun : ∀ o, (D o : ℝ → _) = fun u => vertProj (M o u) := fun o => funext (hD.1 o)
  have hv : vertProj (M j θ) = vertProj (M l η) :=
    PiLp.ext fun q => by
      fin_cases q
      exacts [congrArg Prod.fst hp, congrArg Prod.snd hp]
  have hsame : ¬ SameParam j l θ η := by
    rintro ⟨rfl, m, hm⟩
    exact hne (by rw [show θ = η + m * (2 * Real.pi) by linarith, (M.periodic j).int_mul m η])
  have hli := D.transversal' j l θ η ((hD.1 j θ).trans (hv.trans (hD.1 l η).symm)) hsame
  rw [show D.toFun j = _ from hfun j, show D.toFun l = _ from hfun l] at hli
  generalize deriv (fun u => vertProj (M j u)) θ = u at hli
  generalize deriv (fun u => vertProj (M l u)) η = v at hli
  intro h0
  rw [planeDet] at h0
  rw [LinearIndependent.pair_iff] at hli
  have key₁ := hli (v 1) (-u 1) (PiLp.ext fun q => by fin_cases q <;> simp <;> linarith)
  have key₀ := hli (v 0) (-u 0) (PiLp.ext fun q => by fin_cases q <;> simp <;> linarith)
  refine one_ne_zero (hli 1 0 ?_).1
  rw [one_smul, zero_smul, add_zero]
  exact PiLp.ext fun q => by fin_cases q <;> simp [neg_eq_zero.1 key₀.2, neg_eq_zero.1 key₁.2]

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ σ : ℝ}

/-- **The bumped step at a double point of the rest**, from the steps at a positive and at a
negative one. -/
theorem IsSweepRest.exists_bump_of_double (h : IsSweepRest L M i a b ρ c θ₁ θ₂)
    {A : α → Fin n × ℝ} {T : P → Fin n × ℝ}
    (hpositive : ∀ {j l : Fin n} {θ η : ℝ}, OffArc i a b j θ → OffArc i a b l η →
      planeProj (M j θ) = planeProj (M l η) → M l η 2 < M j θ 2 →
      0 < planeDet (deriv (fun u => vertProj (M j u)) θ) (deriv (fun u => vertProj (M l u)) η) →
      (∀ p, level M c σ (T p).1 (T p).2 ≠ level M c σ j θ) →
      HasBumpedStep N k M i ρ c σ (level M c σ j θ) (M j θ 0) A T)
    (hnegative : ∀ {j l : Fin n} {θ η : ℝ}, OffArc i a b j θ → OffArc i a b l η →
      planeProj (M j θ) = planeProj (M l η) → M l η 2 < M j θ 2 →
      planeDet (deriv (fun u => vertProj (M j u)) θ) (deriv (fun u => vertProj (M l u)) η) < 0 →
      (∀ p, level M c σ (T p).1 (T p).2 ≠ level M c σ j θ) →
      HasBumpedStep N k M i ρ c σ (level M c σ j θ) (M j θ 0) A T)
    {j : Fin n} {θ t₀ : ℝ} (hoff : OffArc i a b j θ) (hd : IsDouble M (M j θ))
    (hl : level M c σ j θ = t₀) (hT : ∀ p, level M c σ (T p).1 (T p).2 ≠ t₀) :
    HasBumpedStep N k M i ρ c σ t₀ (M j θ 0) A T := by
  obtain ⟨-, y, hy, hne, hp⟩ := id hd
  obtain ⟨l, η₀, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨z, hz⟩ := h.exists_offArc_of_isDouble (j := l) (θ := η₀)
    ⟨mem_iUnion.2 ⟨l, η₀, rfl⟩, _, mem_iUnion.2 ⟨j, θ, rfl⟩, hne.symm, hp.symm⟩
  set η := η₀ + z * (2 * Real.pi) with hη
  have hper : M l η = M l η₀ := (M.periodic l).int_mul z η₀
  rw [← hper] at hne hp
  have hX : M l η 0 = M j θ 0 := congrArg Prod.fst hp
  have hY : M l η 1 = M j θ 1 := congrArg Prod.snd hp
  have hlevel : level M c σ l η = level M c σ j θ := by rw [level, level, hX, hY]
  have main : ∀ {j l : Fin n} {θ η : ℝ}, OffArc i a b j θ → OffArc i a b l η →
      planeProj (M j θ) = planeProj (M l η) → M l η 2 < M j θ 2 →
      (∀ p, level M c σ (T p).1 (T p).2 ≠ level M c σ j θ) →
      HasBumpedStep N k M i ρ c σ (level M c σ j θ) (M j θ 0) A T :=
    fun {j l θ η} hj hl hp hlt hT => by
      rcases (planeDet_ne_zero_of_double h.projection
        (fun e => hlt.ne' (by rw [e])) hp).lt_or_gt with hs | hs
      exacts [hnegative hj hl hp hlt hs hT, hpositive hj hl hp hlt hs hT]
  subst hl
  rcases lt_trichotomy (M l η 2) (M j θ 2) with hlt | heq | hlt
  · exact main hoff hz hp.symm hlt hT
  · exact absurd (PiLp.ext fun q => by fin_cases q <;> assumption) hne
  · rw [← hlevel, ← hX]
    exact main hz hoff hp hlt (hlevel.symm ▸ hT)

end FloerLinks.Sweep
