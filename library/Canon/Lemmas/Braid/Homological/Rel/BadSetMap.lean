import Canon.Lemmas.Braid.Homological.Rel.Torsion
import Canon.Lemmas.Braid.Homological.Rel.Transport

/-!
# The neighbourhoods of the ends under homeomorphisms of the disc

A homeomorphism of the punctured disc is uniformly continuous and permutes the marked points.
Hence it maps a small neighbourhood `Braid.PairConfig.badSet P 2 δ'` of the ends of the
configuration space of pairs into a given neighbourhood `Braid.PairConfig.badSet P 2 δ`, and
its lift maps the part of the Lawrence–Krammer cover above the former into the part above the
latter.  (For the inner radius `2` the condition on the midpoint in the definition of the
neighbourhoods is empty.)

The file also records the consequence of the torsion theorem of
`Canon.Lemmas.Braid.Homological.Rel.Torsion` for the field of fractions `F` of the group ring:
for every small `δ` the map from the homology of the cover to the relative homology modulo the
part above `badSet P r δ` is bijective after extension of scalars to `F`.

## Main statements

* `Braid.PairConfig.exists_mapsTo_badSet`: a homeomorphism of the punctured disc maps small
  neighbourhoods of the ends into a given one.
* `Braid.LKCover.exists_mapsTo_lift_over_badSet`: the same for its lift to the cover.
* `Braid.LKCover.exists_bijective_baseChange_fromCover_badSet`: bijectivity over the field of
  fractions.
-/

open Metric TensorProduct

namespace Braid

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

namespace PairConfig

/-- A homeomorphism of the punctured disc maps every sufficiently small neighbourhood of the
ends of the configuration space into a given neighbourhood of the ends. -/
theorem exists_mapsTo_badSet (h : discHomeoGroup P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, δ' ≤ δ₀ →
      Set.MapsTo (map P h) (badSet P 2 δ') (badSet P 2 δ) := by
  have huc : UniformContinuous (h.1 : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) :=
    CompactSpace.uniformContinuous_of_continuous h.1.continuous
  obtain ⟨η, hη, hh⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  have key : ∀ a b : closedBall (0 : ℂ) 1, ‖(a : ℂ) - (b : ℂ)‖ < η →
      ‖(h.1 a : ℂ) - (h.1 b : ℂ)‖ < δ := by
    intro a b hab
    have h1 := hh (a := a) (b := b) (by rw [Subtype.dist_eq, dist_eq_norm]; exact hab)
    rwa [Subtype.dist_eq, dist_eq_norm] at h1
  refine ⟨η / 2, by positivity, fun δ' hle c => ?_⟩
  induction c using Quotient.inductionOn with
  | _ w =>
    intro hc
    show Quotient.mk (swapSetoid P) (orderedConfigMap P h w) ∈ badSet P 2 δ
    rcases exists_of_mk_mem_badSet hc with ⟨p, hp, h1⟩ | ⟨h1, -⟩
    · -- a point near a marked point goes to a point near the image of the marked point
      have hmem : ((h.1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : closedBall (0 : ℂ) 1) : ℂ) ∈
          punctures P := (h.2.2 _).2 ⟨p, hp, rfl⟩
      obtain ⟨p', hp', hpp'⟩ := hmem
      refine mk_mem_badSet_of_norm_sub_lt hp' ?_
      rw [hpp']
      rcases h1 with h1 | h1
      · exact Or.inl (key w.1.1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ (by linarith))
      · exact Or.inr (key w.1.2 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ (by linarith))
    · -- two points near each other go to two points near each other
      refine mk_mem_badSet_of_norm_sub_lt_of_norm_lt (key w.1.1 w.1.2 (by linarith)) ?_
      have h2 : ‖(h.1 w.1.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (h.1 w.1.1).2
      have h3 : ‖(h.1 w.1.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (h.1 w.1.2).2
      have h4 : ‖((h.1 w.1.1 : ℂ) + (h.1 w.1.2 : ℂ)) / 2‖ =
          ‖(h.1 w.1.1 : ℂ) + (h.1 w.1.2 : ℂ)‖ / 2 := by
        rw [norm_div]
        norm_num
      have h5 := norm_add_le (h.1 w.1.1 : ℂ) (h.1 w.1.2 : ℂ)
      show ‖((h.1 w.1.1 : ℂ) + (h.1 w.1.2 : ℂ)) / 2‖ < 2
      rw [h4]
      linarith

end PairConfig

namespace LKCover

/-- The lift of a homeomorphism of the punctured disc maps the part of the cover above every
sufficiently small neighbourhood of the ends into the part above a given neighbourhood of the
ends. -/
theorem exists_mapsTo_lift_over_badSet (h : discHomeoGroup P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, δ' ≤ δ₀ →
      Set.MapsTo (lift P h) (over P (PairConfig.badSet P 2 δ'))
        (over P (PairConfig.badSet P 2 δ)) := by
  obtain ⟨δ₀, h0, hmaps⟩ := PairConfig.exists_mapsTo_badSet h hδ
  refine ⟨δ₀, h0, fun δ' hle x hx => ?_⟩
  show proj P (lift P h x) ∈ PairConfig.badSet P 2 δ
  rw [show proj P (lift P h x) = PairConfig.map P h (proj P x) from (isLift_liftFun P h).2.1 x]
  exact hmaps δ' hle hx

/-- Let the marked points lie in the open disc of radius `r`.  Over a field of fractions of the
group ring of the covering group, the map from the homology of the cover to the relative
homology modulo the part above `badSet P r δ` is bijective in every positive degree, for every
sufficiently small positive `δ`. -/
theorem exists_bijective_baseChange_fromCover_badSet (P : Finset (Metric.ball (0 : ℂ) 1))
    (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] {r : ℝ}
    (hr : ∀ p ∈ P, ‖(p : ℂ)‖ < r) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ k : ℕ,
      Function.Bijective ((fromCover P (PairConfig.badSet P r δ) (k + 1)).baseChange F) := by
  obtain ⟨lam, hlam, δ₀, h0, h⟩ := exists_smul_subHomology_badSet_eq_zero P hr
  exact ⟨δ₀, h0, fun δ hδ hle k =>
    bijective_baseChange_fromCover F hlam hlam (h δ hδ hle k) (h δ hδ hle (k + 1))⟩

end LKCover

end Braid
