import Canon.Lemmas.Diagram.EventFreeze
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy

/-!
# Families frozen at an event

Near an event of the projection of a moving link there is a family of links with two parameters.
With the first one only what lies over a small disc follows the time, with the second the rest
catches up.

## Main results

* `ComplementaryLemmas.MoveEvents.exists_frozenFamily`: the family.
-/

noncomputable section

open Knot Set Filter Metric
open Diagram (PlaneDiagram vertProj freeze IsBumpAt IsEventTimeAt)
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas.MoveEvents

variable {n : ℕ}

/-- The identity on the unit interval, cut off to values of absolute value at most two. -/
def clampUnit (w : ℝ) : ℝ := w * (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) w

/-- On the unit interval the cut-off is the identity. -/
theorem clampUnit_of_mem {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : clampUnit w = w := by
  rw [clampUnit, ContDiffBump.one_of_mem_closedBall _ (by
    simpa [abs_of_nonneg hw.1] using hw.2), mul_one]

/-- The cut-off is bounded. -/
theorem abs_clampUnit_le (w : ℝ) : |clampUnit w| ≤ 2 := by
  rw [clampUnit, abs_mul]
  rcases le_total 2 |w| with h | h
  · rw [ContDiffBump.zero_of_le_dist _ (by simpa using h)]
    norm_num
  · rw [abs_of_nonneg (ContDiffBump.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg w) (ContDiffBump.le_one _)).trans h

/-- The cut-off is smooth. -/
theorem contDiff_clampUnit : ContDiff ℝ ∞ clampUnit :=
  contDiff_id.mul (ContDiffBump.contDiff _)

/-- **The family frozen at an event.**  For a small bump `χ` at the point of an event and times
`s < e < t` close to it there is a family of two parameters, the family frozen by `χ`: while the
second parameter is zero it rests outside the disc and has at most one singular position, and at
its end it has the overcrossings of the first diagram outside the disc. -/
theorem exists_frozenFamily {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : Link.IsLinkFamily Φ) {e : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (he' : IsEventTimeAt (fun u i t => vertProj (Φ u i t)) e x) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ x ρ →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
        (∀ u ∈ Icc s t, u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ u)) →
        ∃ K : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, Link.IsLinkFamily K ∧
          (∀ w ∈ Icc (0 : ℝ) 1, ∀ v l θ, K (w, v) l θ = freeze (fun u l => Φ u l) e χ l
            ((s, s + (t - s) * w, Real.smoothTransition v), θ)) ∧
          (∀ w ∈ Icc (0 : ℝ) 1, s + (t - s) * w ≠ e → ∀ v,
            ∃ D : PlaneDiagram n, D.IsProjectionOf (K (w, v))) ∧
          (∀ D : PlaneDiagram n, D.IsProjectionOf (Φ s) → ∃ H : PlaneDiagram n,
            H.IsProjectionOf (K (1, 0)) ∧ ∀ l θ, vertProj (Φ e l θ) ∉ ball x ρ →
              (H.IsOver l θ ↔ D.IsOver l θ)) ∧
          ∀ R, 2 * ρ ≤ R → ∀ w ∈ Icc (0 : ℝ) 1, ∀ l θ,
            (vertProj (K (w, 0) l θ) ∉ closedBall x R ∨ vertProj (Φ s l θ) ∉ closedBall x R) →
              K (w, 0) l θ = Φ s l θ := by
  have hF : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 l p.2 := fun l => by
    have := hΦ l
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at this
  have hper : ∀ u l, Function.Periodic (Φ u l) (2 * Real.pi) := fun u l => (Φ u).periodic l
  obtain ⟨ρ₂, hρ₂, hhyb⟩ := Diagram.exists_hybrid_numberedIsotopic Φ hF he'
  refine ⟨ρ₂, hρ₂, fun ρ hρ hρle χ hχ => ?_⟩
  obtain ⟨δ₂, hδ₂, hhyb⟩ := hhyb ρ hρ hρle χ hχ
  have hfam := (Diagram.eventually_freeze_injective (F := fun u l => Φ u l) (e := e) hF hper
    hχ.contDiff (fun l θ => (Φ e).deriv_ne_zero l θ) fun a b u v h => (Φ e).injective h).and
    (Diagram.eventually_freeze (F := fun u l => Φ u l) (e := e) hF hper (half_pos hρ)
      hχ.contDiff (fun y hy => hχ.eq_one y (ball_subset_closedBall hy))
      (he'.isGenericOn fun l θ => congrArg vertProj (hper e l θ)))
  have hclose : ∀ᶠ u in 𝓝 e, ∀ l θ,
      dist (vertProj (Φ u l θ)) (vertProj (Φ e l θ)) < ρ :=
    eventually_all.2 fun l => Reidemeister.eventually_forall_dist_lt Real.two_pi_pos
      (h := fun z : ℝ × ℝ => vertProj (Φ z.1 l z.2))
      ((Diagram.vertProjL.contDiff.comp (hF l)).continuous)
      (fun u θ => congrArg vertProj (hper u l θ)) e hρ
  obtain ⟨δ₃, hδ₃, hfam⟩ := Metric.eventually_nhds_iff.1 hfam
  obtain ⟨δ₄, hδ₄, hclose⟩ := Metric.eventually_nhds_iff.1 hclose
  obtain ⟨δ, hδ, hd₂, hd₃, hd₄⟩ : ∃ δ > 0, δ ≤ δ₂ ∧ 5 * δ ≤ δ₃ ∧ δ ≤ δ₄ :=
    ⟨min δ₂ (min (δ₃ / 5) δ₄), by positivity, min_le_left _ _,
      by linarith [(min_le_right δ₂ _).trans (min_le_left (δ₃ / 5) δ₄)],
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, hδ, fun s t hs hse het ht hgen => ?_⟩
  have hpair : ∀ w, dist ((s, s + (t - s) * clampUnit w) : ℝ × ℝ) (e, e) < δ₃ := fun w => by
    have hw := abs_le.1 (abs_clampUnit_le w)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ?_)
    constructor <;> nlinarith [hw.1, hw.2]
  have hT : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  let K : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun p =>
    Link.ofContDiff (fun l θ => freeze (fun u l => Φ u l) e χ l
        ((s, s + (t - s) * clampUnit p.1, Real.smoothTransition p.2), θ))
      (fun l => (Diagram.contDiff_freeze hF hχ.contDiff l).comp
        (contDiff_const.prodMk contDiff_id))
      (fun l => Diagram.periodic_freeze hper l _)
      ((hfam (hpair p.1)).1 _ (hT p.2)).1 ((hfam (hpair p.1)).1 _ (hT p.2)).2
  have hval : ∀ w ∈ Icc (0 : ℝ) 1, ∀ v l θ, K (w, v) l θ = freeze (fun u l => Φ u l) e χ l
      ((s, s + (t - s) * w, Real.smoothTransition v), θ) := fun w hw v l θ => by
    show freeze (fun u l => Φ u l) e χ l
      ((s, s + (t - s) * clampUnit w, Real.smoothTransition v), θ) = _
    rw [clampUnit_of_mem hw]
  have hK : Link.IsLinkFamily K := fun l => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact (Diagram.contDiff_freeze (F := fun u l => Φ u l) hF hχ.contDiff l).comp
      ((contDiff_const.prodMk
      ((contDiff_const.add (contDiff_const.mul
        (contDiff_clampUnit.comp (contDiff_fst.comp contDiff_fst)))).prodMk
        (Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_fst)))).prodMk
      contDiff_snd)
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hts : s + (t - s) * 1 = t := by ring
  have hregK : ∀ w ∈ Icc (0 : ℝ) 1, s + (t - s) * w ≠ e → ∀ v,
      ∃ D : PlaneDiagram n, D.IsProjectionOf (K (w, v)) := fun w hw hne v => by
    have hu : s + (t - s) * w ∈ Icc s t := by constructor <;> nlinarith [hw.1, hw.2]
    obtain ⟨D, hD⟩ := hgen _ hu hne
    have hp := hfam (hpair w)
    rw [clampUnit_of_mem hw] at hp
    obtain ⟨L, E, hL, hE⟩ := Diagram.exists_isProjectionOf_of_isGenericOn
      (fun l => (Diagram.contDiff_freeze hF hχ.contDiff l).comp
        (contDiff_const.prodMk contDiff_id))
      (fun l => Diagram.periodic_freeze hper l _) (hp.1 _ (hT v)).1 (hp.1 _ (hT v)).2
      (hp.2 (Diagram.isGenericOn_of_isProjectionOf hD fun _ _ => rfl) _ (hT v))
    exact ⟨E, (Link.ext fun l θ => (hL l θ).trans (hval w hw v l θ).symm : L = K (w, v)) ▸ hE⟩
  refine ⟨K, hK, hval, hregK, fun D hD => ?_, fun R hR w hw l θ hout => ?_⟩
  · obtain ⟨G, hG, hGD⟩ := hhyb s t (by linarith) hse het (by linarith)
    obtain ⟨D', hD'⟩ := hgen t ⟨by linarith, le_rfl⟩ het.ne'
    obtain ⟨H, hH, -, hover⟩ := hGD D D' hD hD'
    have hKG : K (1, 0) = G := Link.ext fun l θ => by
      rw [hval 1 h11, Real.smoothTransition.zero, hts, Diagram.freeze_zero, hG]
    exact ⟨H, hKG ▸ hH, hover⟩
  · rw [hval w hw, Real.smoothTransition.zero, Diagram.freeze_zero] at hout ⊢
    by_cases hθ : vertProj (Φ e l θ) ∈ ball x ρ
    · exfalso
      have hin : ∀ u ∈ Icc s t, vertProj (Φ u l θ) ∈ closedBall x R := fun u hu => by
        rw [mem_closedBall]
        have hu' : dist u e < δ₄ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.1, hu.2]
        linarith [dist_triangle (vertProj (Φ u l θ)) (vertProj (Φ e l θ)) x, hclose hu' l θ,
          mem_ball.1 hθ]
      obtain ⟨c0, c1⟩ := hχ.mem_Icc (vertProj (Φ e l θ))
      have hm : s + (s + (t - s) * w - s) * χ (vertProj (Φ e l θ)) ∈ Icc s t := by
        have h1 : 0 ≤ (t - s) * w := mul_nonneg (by linarith) hw.1
        have h2 : (t - s) * w ≤ t - s := mul_le_of_le_one_right (by linarith) hw.2
        constructor <;> nlinarith
      rcases hout with h | h
      exacts [h (hin _ hm), h (hin s ⟨le_rfl, by linarith⟩)]
    · simp [hχ.eq_zero _ hθ]

end ComplementaryLemmas.MoveEvents
