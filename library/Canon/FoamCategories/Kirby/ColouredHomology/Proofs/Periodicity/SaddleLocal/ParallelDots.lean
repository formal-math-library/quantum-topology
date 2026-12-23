/-
Dots on parallels along motions.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Sheets
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionDots

/-!
# Dots on parallels along motions

The straight picture of depth `1` is the standing layer of the parallels, so a dot on a parallel
followed by a motion is the motion followed by the dot on the strand to which the parallel went.

## Main results

* `FoamCat.KirbyColour.comp_parallelDot_of_isMotionMap`: dots on parallels along motions.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna (copyRadius Strand cable)

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ} {k : (Fin n → ℕ) × (Fin n → ℕ)}

private theorem levelRadius_one_zero : levelRadius 1 0 = 1 / 2 := by
  rw [levelRadius, zero_sub, neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- **The straight picture of depth `1`** is the standing layer of the parallels. -/
theorem planarShape_straight_eq {P : Parallel m → ℝ → ℂ}
    (h : Lasagna.Shape.IsMotion (fun q : Parallel m => q.1) (fun q => parallelSign q.2) P)
    (hP : ∀ q, P q 0 = (copyRadius q.2 : ℂ)) :
    planarShape 1 Sigma.fst (straightCurve (m := m) 1) =
      Lasagna.Shape.motionShape (fun q : Parallel m => q.1) (fun q => parallelSign q.2) P (1 / 2)
        fun _ => 0 := by
  have key : ∀ a : Parallel m,
      Lasagna.Shape.arc a.1 (stripCurve (radialCurve 1 (straightCurve 1 a)) 0) (Icc 0 1) =
        Lasagna.Shape.graph a.1 (fun _ => (copyRadius a.2 : ℂ)) (parallelSign a.2)
          (Icc (1 / 2) 1) := fun a => by
    set H : ℝ → ℝ := fun u => levelRadius 1 (orient a.2 u)
    have hH : ∀ u, HasDerivAt H
        (levelRadius 1 (orient a.2 u) * Real.log 2 * parallelSign a.2) u := fun u =>
      (hasDerivAt_levelRadius 1 _).comp u (hasDerivAt_orient a.2 u)
    have e : stripCurve (radialCurve 1 (straightCurve 1 a)) 0 =
        fun u => (H u, (copyRadius a.2 : ℂ)) := funext fun u => by
      simp [stripCurve, radialCurve, straightCurve, H]
    rw [e, Lasagna.Shape.arc_eq_graph a.1 (H := H) (w := fun _ => (copyRadius a.2 : ℂ))
      (σ := parallelSign a.2) (fun u => (hH u).differentiableAt.prodMk (differentiableAt_const _))
      (fun u => (hH u).differentiableAt) (differentiable_const _) zero_lt_one (fun _ _ => rfl)
      (parallelSign_eq_one_or _) fun u _ => by
        rw [(hH u).deriv, mul_comm, mul_assoc, parallelSign_mul_self, mul_one]
        exact mul_pos (levelRadius_pos _ _) (Real.log_pos (by norm_num))]
    congr 1
    rcases parallelSign_eq_one_or a.2 with e | e <;> simp only [H, orient, e] <;> norm_num <;>
      simp only [levelRadius_one_zero, levelRadius_self] <;>
      first | exact uIcc_of_le (by norm_num) | exact uIcc_of_ge (by norm_num)
  rw [Lasagna.Shape.motionShape_eq h (by norm_num) contDiff_const]
  ext q
  simp only [planarShape, stripShape, Lasagna.Shape.ofCurves, mem_iUnion,
    show ∀ a, P a ∘ (fun _ : ℝ => (0 : ℝ)) = fun _ => (copyRadius a.2 : ℂ) from
      fun a => funext fun _ => hP a, ← key, Lasagna.Shape.arc, mem_ofPred_eq]

variable {R : Type} [CommRing R] {N : ℕ} {A : Lasagna.Theory.{0} R N} {p : ℤ × ℤ}

/-- **Dots on parallels go along with motions.** -/
theorem comp_parallelDot_of_isMotionMap {P : Parallel m → ℝ → ℂ}
    (h : Lasagna.Shape.IsMotion (fun q : Parallel m => q.1) (fun q => parallelSign q.2) P)
    (hP : ∀ q, P q 0 = (copyRadius q.2 : ℂ)) (g : Parallel m ≃ Strand k)
    (hg : ∀ q, (g q).1 = q.1 ∧ (g q).direction = parallelSign q.2 ∧ P q 1 = (g q).point)
    {e : (⨁ d, A.space (framedCable T m) d) →ₗ[R] ⨁ d, A.space (cable T.toSphere k) d}
    (he : A.IsMotionMap (fun q : Parallel m => q.1) (fun q => parallelSign q.2) P T.toSphere
      0 1 e) (a : Parallel m) (hp : Even p.1) (x : A.space Lasagna.roundUnknot p) :
    e ∘ₗ parallelDot T A a x = A.strandDot T.toSphere (g a) x ∘ₗ e := by
  obtain ⟨I, hb, hS, hF, ⟨u, t⟩, ⟨hu, -⟩, hc⟩ := (exists_parallelDotting T a).choose_spec
  refine he.comp_dotMap h (by simpa only [hP] using isPlaced_framedCable T m) g hg
    (fun q => by rw [hb, levelRadius_one_zero]) (planarShape_straight_eq h hP ▸ hS) hF
    (a := a) ⟨levelRadius 1 (orient a.2 u), ⟨?_, ?_⟩, t, ?_⟩ hp x
  · exact levelRadius_one_zero ▸ levelRadius_strictMono 1 (orient_mem_Ioo _ hu).1
  · exact (levelRadius_strictMono 1 (orient_mem_Ioo _ hu).2).trans_eq (levelRadius_self 1)
  · rw [← hc, sweptPoint, hP]
    simp [straightCurve]

end FoamCat.KirbyColour

end
