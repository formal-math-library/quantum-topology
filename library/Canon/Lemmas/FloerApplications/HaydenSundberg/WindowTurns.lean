/-
The two turns that a band leaves in a placed window.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowSaddle
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowStrands

/-!
# The turns of a band

A link has the turns of a band in a placed window if, in the part `|x| ≤ 1`, `|q| < 1` of it, it
is the level curve `x² = c² π (q² - 1/16)` of the band at the time `1` at the height of the window
and runs along it as the top of the band does.  The top of a band has these turns, and they stay
under changes outside them.

## Main definitions and results

* `FarFloer.HaydenSundberg.HasTurns`; `FarFloer.HaydenSundberg.IsWindowTop.hasTurns`;
  `FarFloer.HaydenSundberg.HasTurns.of_sameOff`.
* `FarFloer.HaydenSundberg.deriv_bandLevel_pos`: the turns rise strictly.
-/

open scoped Manifold ContDiff
open TopologicalFour.BallSurfaces Set Diagram

noncomputable section

namespace FarFloer.HaydenSundberg

variable {n m : ℕ} {c z : ℝ}
  {e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))}

/-- The link `K` is, in the window that `e` places at the height `z` and over the places in `R`
there, the level of the band at the time `1`, with its direction. -/
structure HasTurns (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) (z c : ℝ)
    (R : Set (ℝ × ℝ)) : Prop where
  /-- The points. -/
  mem_iff : ∀ p : EuclideanSpace ℝ (Fin 3), (p 0, p 1) ∈ R →
    |windowCoord e (p 0, p 1) 0| < 1 → |windowCoord e (p 0, p 1) 1| < 1 →
      (p ∈ K.carrier ↔ p 2 = z ∧ windowCoord e (p 0, p 1) 0 ^ 2 =
        c ^ 2 * bandLevel (windowCoord e (p 0, p 1) 1) 1)
  /-- The directions. -/
  velocity : ∀ i θ, (K i θ 0, K i θ 1) ∈ R → |windowCoord e (K i θ 0, K i θ 1) 0| < 1 →
    |windowCoord e (K i θ 0, K i θ 1) 1| < 1 →
      ∃ a : ℝ, 0 < a ∧ deriv (K i) θ 2 = 0 ∧ vertProj (deriv (K i) θ) =
        a • e.linear !₂[c ^ 2 * deriv (fun q => bandLevel q 1) (windowCoord e (K i θ 0, K i θ 1) 1),
          2 * windowCoord e (K i θ 0, K i θ 1) 0]

/-- **The top of a band has the turns.** -/
theorem IsWindowTop.hasTurns
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsBandWindow L c) (hK : IsWindowTop L c K)
    {H : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hH : ∀ i t, H i t = windowPlacement e z (K i t)) (R : Set (ℝ × ℝ)) :
    HasTurns H e z c R where
  mem_iff p _ h0 h1 := by
    obtain ⟨e0, e1⟩ := symm_windowPlacement_apply (e := e) (z := z) p
    rw [← e0] at h0
    rw [← e1] at h1
    rw [← symm_mem_carrier_iff hH, hK.mem_carrier,
      hL.mem_windowCarrier_iff_of_mem_unitSquare 1 h0.le h1.le, ← e0, ← e1]
    refine and_congr_left fun _ => ?_
    have := windowPlacement_apply_two e z ((windowPlacement e z).symm p)
    rw [(windowPlacement e z).apply_symm_apply] at this
    constructor <;> intro <;> linarith
  velocity i θ _ h0 h1 := by
    have hsymm : (windowPlacement e z).symm (H i θ) = K i θ := by
      rw [hH, (windowPlacement e z).symm_apply_apply]
    obtain ⟨e0, e1⟩ := symm_windowPlacement_apply (e := e) (z := z) (H i θ)
    rw [hsymm] at e0 e1
    rw [← e0] at h0
    rw [← e1] at h1
    obtain ⟨a, ha, had⟩ := hK.inside i θ h0 h1
    have hdK : DifferentiableAt ℝ (K i) θ := ((K.contDiff i).differentiable (by simp)) θ
    have hdH : DifferentiableAt ℝ (H i) θ := ((H.contDiff i).differentiable (by simp)) θ
    have hc : ∀ {γ : ℝ → (EuclideanSpace ℝ (Fin 3))} {t}, DifferentiableAt ℝ γ t →
        deriv (fun s => γ s 2) t = deriv γ t 2 := fun {γ t} hγ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        hγ.hasDerivAt).deriv
    refine ⟨a, ha, ?_, ?_⟩
    · rw [← hc hdH, show (fun s => H i s 2) = fun s => K i s 2 + z from funext fun s => by
        rw [hH, windowPlacement_apply_two], deriv_add_const, hc hdK, had]
      simp [levelField, point]
    · have hp : DifferentiableAt ℝ (fun s => vertProj (K i s)) θ :=
        ((contDiff_vertProj_comp (K.contDiff i)).differentiable (by simp)) θ
      rw [← deriv_vertProj_comp hdH, show (fun s => vertProj (H i s)) =
        fun s => e (vertProj (K i s)) from funext fun s => by
          rw [hH]; exact vertProj_pointOver _ _,
        deriv_affineEquiv_comp _ hp, deriv_vertProj_comp hdK, had, vertProj_smul, map_smul,
        ← e0, ← e1]
      congr 2

/-- The turns over fewer places. -/
theorem HasTurns.mono {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {R R' : Set (ℝ × ℝ)} (h : HasTurns K e z c R) (hR : R' ⊆ R) : HasTurns K e z c R' :=
  ⟨fun p hp => h.mem_iff p (hR hp), fun i θ hp => h.velocity i θ (hR hp)⟩

/-- The turns stay under changes outside them. -/
theorem HasTurns.of_sameOff
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {P R R' : Set (ℝ × ℝ)} (hK : SameOff K' K P) (h : HasTurns K e z c R)
    (hR : R' ⊆ R) (hP : ∀ q ∈ R', |windowCoord e q 0| < 1 → |windowCoord e q 1| < 1 → q ∉ P) :
    HasTurns K' e z c R' where
  mem_iff p hp h0 h1 := (hK.mem_iff p (hP _ hp h0 h1)).trans (h.mem_iff p (hR hp) h0 h1)
  velocity k s hp h0 h1 := by
    have hnot := hP _ hp h0 h1
    obtain ⟨i, θ, hiθ⟩ := Knot.Link.mem_carrier.1
      ((hK.mem_iff _ hnot).1 (Knot.Link.apply_mem_carrier K' k s))
    obtain ⟨a, ha, had⟩ := hK.direction k s i θ hiθ.symm hnot
    obtain ⟨b, hb, hb2, hbd⟩ :=
      h.velocity i θ (by rw [hiθ]; exact hR hp) (by rwa [hiθ]) (by rwa [hiθ])
    refine ⟨a * b, mul_pos ha hb, by simp [had, hb2], ?_⟩
    rw [had, vertProj_smul, hbd, smul_smul, hiθ]

/-- Below the height of the strands the level of the band rises strictly. -/
theorem deriv_bandLevel_pos {q : ℝ} (h0 : 0 < q) (h1 : q ^ 2 < 5 / 16) :
    0 < deriv (fun q => bandLevel q 1) q := by
  have hS : ContDiff ℝ ∞ (Knot.smoothStep (1 / 8) (1 / 4)) := Knot.contDiff_smoothStep _ _
  have hfun : (fun q => bandLevel q 1) = fun q => bandShape (q ^ 2 - 1 / 16) :=
    funext fun q => bandLevel_of_ge q (by norm_num)
  set u := q ^ 2 - 1 / 16 with hu
  have hSd : HasDerivAt (Knot.smoothStep (1 / 8) (1 / 4))
      (deriv (Knot.smoothStep (1 / 8) (1 / 4)) u) u :=
    ((hS.differentiable (by simp)) u).hasDerivAt
  set D := deriv (Knot.smoothStep (1 / 8) (1 / 4)) u
  set S := Knot.smoothStep (1 / 8) (1 / 4) u
  have hb : HasDerivAt bandShape (4 * (1 - S) + D * (1 - 4 * u)) u :=
    (((hSd.const_sub 1).mul ((hasDerivAt_id u).const_mul 4)).add hSd).congr_deriv (by
      simp [S]; ring)
  have hq : HasDerivAt (fun q : ℝ => q ^ 2 - 1 / 16) (2 * q) q := by
    simpa using ((hasDerivAt_pow 2 q).sub_const (1 / 16 : ℝ))
  rw [hfun, show deriv (fun q => bandShape (q ^ 2 - 1 / 16)) q =
    (4 * (1 - S) + D * (1 - 4 * u)) * (2 * q) from
    (HasDerivAt.comp (h := fun q : ℝ => q ^ 2 - 1 / 16) q hb hq).deriv]
  have hS1 : S < 1 := Real.smoothTransition.lt_one_of_lt_one (by
    rw [div_lt_one (by norm_num), hu]; linarith)
  have hD : 0 ≤ D := (Knot.monotone_smoothStep (by norm_num)).deriv_nonneg
  exact mul_pos (by nlinarith [mul_nonneg hD (show 0 ≤ 1 - 4 * u by rw [hu]; linarith)])
    (by linarith)

end FarFloer.HaydenSundberg

end
