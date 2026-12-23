/-
Vertical knots over immersed curves with finitely many double points.
-/
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Skein.VerticalArc
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Removing the double points of an immersed curve

The source perturbs an immersed closed curve of the surface to a knot of the thickened surface and
gives it the vertical framing.  This is possible for every curve that passes only finitely often
through one of its points a second time.

* `Checks.VerticalKnot.exists_height`: a smooth periodic height function whose values differ by a
  positive amount wherever the curve meets itself.
* `Checks.VerticalKnot.exists_isVerticalKnot`: the vertical knot over the curve.
-/

open scoped Manifold ContDiff
open Set

namespace Checks.VerticalKnot

/-- The cosines of two parameters of a full turn agree only if the parameters agree or are opposite
to each other up to full turns. -/
theorem exists_int_of_cos_eq {s t : ℝ}
    (h : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t)) :
    ∃ k : ℤ, t = s + k ∨ t + s = k := by
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 h
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rcases hk with hk | hk
  · exact ⟨k, Or.inl (mul_left_cancel₀ hp (by linarith))⟩
  · exact ⟨k, Or.inr (mul_left_cancel₀ hp (by linarith))⟩

variable {S : Type*}

/-- A curve of period `1` that meets itself at finitely many parameters has a smooth height
function of period `1` whose values at two parameters of one point differ by more than a fixed
positive number, unless the parameters differ by an integer. -/
theorem exists_height {γ : ℝ → S} (hγ : Function.Periodic γ 1)
    (hfin : {t : ℝ | t ∈ Ico 0 1 ∧ ∃ t' ∈ Ico (0 : ℝ) 1, t' ≠ t ∧ γ t' = γ t}.Finite) :
    ∃ (η : ℝ → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ η ∧ Function.Periodic η 1 ∧
      ∀ t t', γ t = γ t' → (∃ k : ℤ, t' = t + k) ∨ 2 * r < |η t - η t'| := by
  set D := {t : ℝ | t ∈ Ico 0 1 ∧ ∃ t' ∈ Ico (0 : ℝ) 1, t' ≠ t ∧ γ t' = γ t} with hD
  -- a centre off the countably many symmetry axes of pairs of parameters
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ s ∈ D, ∀ t ∈ D, ∀ k : ℤ, s + t - 2 * c ≠ k := by
    have hcount : (⋃ s ∈ D, ⋃ t ∈ D, ⋃ k : ℤ, {(s + t - k) / 2} : Set ℝ).Countable :=
      hfin.countable.biUnion fun s _ => hfin.countable.biUnion fun t _ =>
        countable_iUnion fun k => countable_singleton _
    obtain ⟨c, hc⟩ := (ne_univ_iff_exists_notMem _).1 fun h =>
      Cardinal.not_countable_real (h.symm ▸ hcount)
    refine ⟨c, fun s hs t ht k e => hc (mem_iUnion₂.2 ⟨s, hs, mem_iUnion₂.2 ⟨t, ht,
      mem_iUnion.2 ⟨k, mem_singleton_iff.2 (by linarith)⟩⟩⟩)⟩
  set η : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * (t - c)) with hη
  have hper : Function.Periodic η 1 := fun t => by
    change Real.cos (2 * Real.pi * (t + 1 - c)) = _
    rw [show 2 * Real.pi * (t + 1 - c) = 2 * Real.pi * (t - c) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hne : ∀ s ∈ D, ∀ t ∈ D, s ≠ t → η s ≠ η t := by
    intro s hs t ht hst e
    obtain ⟨k, hk | hk⟩ := exists_int_of_cos_eq e
    · have h1 : t - s = k := by linarith
      have h2 : |(k : ℝ)| < 1 := by
        rw [← h1, abs_lt]
        constructor <;> linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
      have h3 : k = 0 := by
        rw [← Int.cast_abs] at h2
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      rw [h3, Int.cast_zero] at h1
      exact hst (by linarith)
    · exact hc s hs t ht k (by linarith)
  -- the least difference of the heights
  obtain ⟨r, hr, hlt⟩ : ∃ r > 0, ∀ s ∈ D, ∀ t ∈ D, s ≠ t → 2 * r < |η s - η t| := by
    have hf : {x : ℝ | ∃ s ∈ D, ∃ t ∈ D, s ≠ t ∧ |η s - η t| = x}.Finite := by
      refine ((hfin.prod hfin).image fun p => |η p.1 - η p.2|).subset ?_
      rintro x ⟨s, hs, t, ht, -, rfl⟩
      exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    obtain ⟨m, hm, hle⟩ : ∃ m > 0, ∀ x ∈ {x : ℝ | ∃ s ∈ D, ∃ t ∈ D, s ≠ t ∧ |η s - η t| = x},
        m ≤ x := by
      rcases {x : ℝ | ∃ s ∈ D, ∃ t ∈ D, s ≠ t ∧ |η s - η t| = x}.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
      · obtain ⟨m, hm, hle⟩ := exists_min_image _ id hf h
        obtain ⟨s, hs, t, ht, hst, rfl⟩ := hm
        exact ⟨_, abs_pos.2 (sub_ne_zero.2 (hne s hs t ht hst)), hle⟩
    exact ⟨m / 4, by positivity, fun s hs t ht hst =>
      lt_of_lt_of_le (by linarith) (hle _ ⟨s, hs, t, ht, hst, rfl⟩)⟩
  refine ⟨η, r, hr, by fun_prop, hper, fun t t' e => ?_⟩
  have hfr : ∀ u : ℝ, γ (Int.fract u) = γ u ∧ η (Int.fract u) = η u := fun u => by
    have h1 := hγ.sub_int_mul_eq (x := u) ⌊u⌋
    have h2 := hper.sub_int_mul_eq (x := u) ⌊u⌋
    rw [mul_one, Int.self_sub_floor] at h1 h2
    exact ⟨h1, h2⟩
  by_cases h : Int.fract t = Int.fract t'
  · obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h
    exact Or.inl ⟨-k, by push_cast; linarith⟩
  · right
    have hm : ∀ u : ℝ, Int.fract u ∈ Ico (0 : ℝ) 1 := fun u =>
      ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
    have e' : γ (Int.fract t) = γ (Int.fract t') := by rw [(hfr t).1, (hfr t').1, e]
    rw [← (hfr t).2, ← (hfr t').2]
    exact hlt _ ⟨hm t, _, hm t', fun h' => h h'.symm, e'.symm⟩ _ ⟨hm t', _, hm t, h, e'⟩ h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Every immersed closed curve with finitely many double points is the projection of a vertical
knot.**  The curve is smooth of period `1`, its velocity does not vanish, it stays in the interior
of the surface, and it meets itself at finitely many parameters only. -/
theorem exists_isVerticalKnot {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hint : ∀ t, I.IsInteriorPoint (γ t))
    (hfin : {t : ℝ | t ∈ Ico 0 1 ∧ ∃ t' ∈ Ico (0 : ℝ) 1, t' ≠ t ∧ γ t' = γ t}.Finite) :
    ∃ T : Skein.StatedSurfaceTangle I S, T.IsVerticalKnot γ := by
  obtain ⟨η, r, hr, hη, hηp, hsep⟩ := exists_height hp hfin
  have hb := Skein.isBandFamily_verticalBand_fin_one hr hγ hη hp hηp himm hsep hint
  exact ⟨Skein.linkTangle (I.boundary S) ℤˣ hb, η, r, Skein.isTangleParam_of_isBandFamily hb _, rfl,
    fun _ => rfl⟩

end Checks.VerticalKnot
